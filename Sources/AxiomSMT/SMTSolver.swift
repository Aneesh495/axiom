import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT
import AxiomTheories

/// SMT Solver execution result.
public enum SMTResult: String, CustomStringConvertible, Sendable, Equatable {
    case sat = "sat"
    case unsat = "unsat"
    case unknown = "unknown"

    public var description: String {
        return rawValue
    }
}

/// Top-level CDCL(T) Lazy Coordinating SMT Solver.
/// Integrates the industrial CDCL propositional engine with modular First-Order
/// theory solvers (EUF, LRA, LIA, BV, AX) via Tseitin abstraction, lazy lemma
/// instantiation, Nelson-Oppen equality sharing, and dynamic case splitting.
public final class SMTSolver: @unchecked Sendable {
    // Propositional CDCL core
    private var satSolver: SATSolver
    private var tseitin: TseitinTransformer
    private let dtc: DTCManager
    private let nelsonOppen: NelsonOppenEngine
    private let modelGenerator: ModelGenerator
    private let unsatCoreExtractor: UnsatCoreExtractor

    // Individual theory solvers
    public let eufSolver: EUFSolver
    public let lraSolver: LRASolver
    public let liaSolver: LIASolver
    public let bvSolver: BVSolver
    public let arraySolver: ArraySolver

    // Asserted formulas and theory atom mappings
    private var assertedFormulas: [Expr]
    private var atomToPropVar: [Expr: Int32]
    private var propVarToAtom: [Int32: Expr]
    private var nextPropVar: Int32

    // Cached results
    private var lastResult: SMTResult = .unknown
    private var cachedModel: SMTModel?
    private var lastCheckContainsArrays = false
    private var lastCheckPremises: [Expr] = []

    // Incremental scope checkpoints
    private struct ScopeState {
        let formulaCount: Int
        let atomCount: Int
    }
    private var scopeStack: [ScopeState] = []

    public init() {
        self.satSolver = SATSolver()
        self.tseitin = TseitinTransformer()
        self.dtc = DTCManager()
        self.nelsonOppen = NelsonOppenEngine()
        self.modelGenerator = ModelGenerator()
        self.unsatCoreExtractor = UnsatCoreExtractor()

        self.eufSolver = EUFSolver()
        self.lraSolver = LRASolver()
        self.liaSolver = LIASolver()
        self.bvSolver = BVSolver()
        self.arraySolver = ArraySolver()

        self.assertedFormulas = []
        self.atomToPropVar = [:]
        self.propVarToAtom = [:]
        self.nextPropVar = 1

        // Register theory solvers into Nelson-Oppen engine
        nelsonOppen.registerSolver(eufSolver)
        nelsonOppen.registerSolver(lraSolver)
        nelsonOppen.registerSolver(liaSolver)
        nelsonOppen.registerSolver(bvSolver)
        nelsonOppen.registerSolver(arraySolver)
    }

    // MARK: - Incremental Scoping API

    public func push() {
        scopeStack.append(ScopeState(
            formulaCount: assertedFormulas.count,
            atomCount: atomToPropVar.count
        ))
        nelsonOppen.pushScope()
        dtc.pushScope()
    }

    public func pop() {
        guard let snap = scopeStack.popLast() else { return }
        if assertedFormulas.count > snap.formulaCount {
            assertedFormulas.removeSubrange(snap.formulaCount..<assertedFormulas.count)
        }
        nelsonOppen.popScope()
        dtc.popScope()
        lastResult = .unknown
        cachedModel = nil
        lastCheckPremises.removeAll(keepingCapacity: true)
    }

    public func reset() {
        satSolver = SATSolver()
        tseitin = TseitinTransformer()
        dtc.reset()
        nelsonOppen.reset()
        assertedFormulas.removeAll(keepingCapacity: true)
        atomToPropVar.removeAll(keepingCapacity: true)
        propVarToAtom.removeAll(keepingCapacity: true)
        nextPropVar = 1
        scopeStack.removeAll(keepingCapacity: true)
        lastResult = .unknown
        cachedModel = nil
        lastCheckPremises.removeAll(keepingCapacity: true)
    }

    // MARK: - Assertion

    private func flattenConjunctions(_ formulas: [Expr]) -> [Expr] {
        var flat: [Expr] = []
        for f in formulas {
            if case let .and(children) = f {
                flat.append(contentsOf: flattenConjunctions(children))
            } else {
                flat.append(f)
            }
        }
        return flat
    }

    @discardableResult
    public func assert(_ formula: Expr) -> SMTResult {
        // Preserve the original assertion as a certificate premise. The
        // solving loop flattens conjunctions for its internal theory routing.
        assertedFormulas.append(formula)
        lastResult = .unknown
        cachedModel = nil
        lastCheckPremises.removeAll(keepingCapacity: true)
        return .unknown
    }

    // MARK: - Solving Loop

    public func check(assumptions: [Expr] = []) -> SMTResult {
        cachedModel = nil
        atomToPropVar.removeAll(keepingCapacity: true)
        propVarToAtom.removeAll(keepingCapacity: true)
        lastCheckPremises = assertedFormulas + assumptions
        let allFormulas = flattenConjunctions(lastCheckPremises)
        lastCheckContainsArrays = allFormulas.contains(where: containsArrayTerm)
        let incompleteArrayCombination = lastCheckContainsArrays &&
            allFormulas.contains(where: outsideObservedArrayFragment)
        guard !allFormulas.isEmpty else {
            lastResult = .sat
            synthesizeModel()
            return .sat
        }

        if allFormulas.contains(.boolConst(false)) {
            lastResult = .unsat
            return .unsat
        }

        // Distinct lowering is quadratic. Refuse oversized non-Boolean
        // expansions explicitly rather than allocating an unchecked CNF.
        if allFormulas.contains(where: exceedsDistinctExpansion) {
            lastResult = .unknown
            return .unknown
        }

        // 1. If all formulas are purely ground theory literals, Nelson-Oppen is complete
        if isPureTheoryConjunction(formulas: allFormulas) {
            nelsonOppen.pushScope()
            var assertionUnknown = false
            for f in allFormulas {
                let res = nelsonOppen.assertLiteral(f)
                if case .conflict = res {
                    nelsonOppen.popScope()
                    lastResult = .unsat
                    return .unsat
                }
                if case .unknown = res { assertionUnknown = true }
            }

            let noRes = nelsonOppen.checkConsistency()
            if case .conflict = noRes {
                nelsonOppen.popScope()
                lastResult = .unsat
                return .unsat
            }

            if assertionUnknown || noRes == .unknown || incompleteArrayCombination {
                nelsonOppen.popScope()
                lastResult = .unknown
                return .unknown
            }
            lastResult = .sat
            synthesizeModel(formulas: allFormulas)
            nelsonOppen.popScope()
            return .sat
        }

        // 2. Full CDCL(T) Lazy Loop
        let cnfClauses = setupPropositionalAbstraction(formulas: allFormulas)
        satSolver = SATSolver()
        for clause in cnfClauses {
            satSolver.addClause(clause)
        }

        // CDCL(T) Search Loop
        while true {
            let satRes = satSolver.solve()
            switch satRes {
            case .unsat:
                lastResult = .unsat
                return .unsat

            case .unknown:
                lastResult = .unknown
                return .unknown

            case .sat:
                // Extract active theory literals from propositional model
                let activeLiterals = extractActiveTheoryLiterals()

                nelsonOppen.pushScope()
                var conflictOccurred = false
                var theoryUnknown = false
                var conflictExplanation: [Expr] = []

                for lit in activeLiterals {
                    let aRes = nelsonOppen.assertLiteral(lit)
                    if case let .conflict(explanation) = aRes {
                        conflictOccurred = true
                        conflictExplanation = explanation
                        break
                    }
                    if case .unknown = aRes { theoryUnknown = true }
                }

                if !conflictOccurred {
                    let cRes = nelsonOppen.checkConsistency()
                    if case let .conflict(explanation) = cRes {
                        conflictOccurred = true
                        conflictExplanation = explanation
                    }
                    if case .unknown = cRes { theoryUnknown = true }
                }

                if !conflictOccurred {
                    if theoryUnknown || incompleteArrayCombination {
                        // An unresolved arrangement is not a conflict lemma.
                        // Conservatively return unknown rather than prune it.
                        nelsonOppen.popScope()
                        lastResult = .unknown
                        return .unknown
                    }
                    lastResult = .sat
                    synthesizeModel(formulas: allFormulas)
                    nelsonOppen.popScope()
                    return .sat
                }

                // Theory conflict detected: backtrack SAT solver to root, learn lemma clause
                nelsonOppen.popScope()
                let lemmaClause = synthesizeTheoryLemma(explanation: conflictExplanation)
                satSolver.backtrackToRoot()
                if !satSolver.addClause(lemmaClause) {
                    lastResult = .unsat
                    return .unsat
                }
            }
        }
    }

    // MARK: - Model and Proof Inspection

    /// Return an actual checked scalar interpretation when implemented.
    /// A SAT decision in a supported theory need not have a model extractor.
    public func getModel() -> SMTModel? {
        guard lastResult == .sat, !lastCheckContainsArrays,
              let model = cachedModel,
              !lastCheckPremises.contains(where: unsupportedModelTerm),
              lastCheckPremises.allSatisfy({ model.evaluate($0) == .boolConst(true) }) else {
            return nil
        }
        return model
    }

    private func unsupportedModelTerm(_ expr: Expr) -> Bool {
        if case .apply = expr { return true }
        if case let .variable(_, sort) = expr {
            switch sort {
            case .bool, .int, .real, .bitVec: break
            default: return true
            }
        }
        return expr.subterms.contains(where: unsupportedModelTerm)
    }

    public func getUnsatCore() -> UnsatCore? {
        guard lastResult == .unsat else { return nil }
        return unsatCoreExtractor.extractUnsatCore(from: lastCheckPremises)
    }

    // MARK: - Helpers

    private func isTheoryAtom(_ expr: Expr) -> Bool {
        switch expr {
        case .boolConst, .and, .or, .not, .implies, .iff, .xor, .ite:
            return false
        default:
            return true
        }
    }

    private func isPureTheoryLiteral(_ expr: Expr) -> Bool {
        switch expr {
        case let .eq(lhs, rhs):
            return lhs.sort != .bool || rhs.sort != .bool
        case .distinct:
            // Route even a ground non-Boolean distinct through pairwise CNF.
            return false
        case .le, .lt, .ge, .gt, .bvULt, .bvULe, .bvSLt, .bvSLe, .apply:
            return true
        case let .not(inner):
            if case .not = inner { return false }
            return isPureTheoryLiteral(inner)
        case .variable, .boolConst:
            // Propositional literals and constants are not EUF constraints.
            return false
        default:
            return false
        }
    }

    private func exceedsDistinctExpansion(_ expr: Expr) -> Bool {
        if case let .distinct(args) = expr, args.count > 256,
           !args.allSatisfy({ $0.sort == .bool }) { return true }
        return expr.subterms.contains(where: exceedsDistinctExpansion)
    }

    private func isPureTheoryConjunction(formulas: [Expr]) -> Bool {
        for f in formulas {
            if !isPureTheoryLiteral(f) {
                return false
            }
        }
        return true
    }

    private func containsArrayTerm(_ expr: Expr) -> Bool {
        if case .array = expr.sort { return true }
        return expr.subterms.contains(where: containsArrayTerm)
    }

    // The original-literal routing establishes the observed ground
    // single-dimensional uninterpreted index/element fragment. Other
    // combinations are a relaxation: refutations are useful, but an
    // apparently consistent local state is not a complete model.
    private func outsideObservedArrayFragment(_ expr: Expr) -> Bool {
        if case .array(let index, let element) = expr.sort {
            if case .uninterpreted = index, case .uninterpreted = element {} else { return true }
        }
        if expr.sort.isInteger || expr.sort.isReal || expr.sort.isBitVector { return true }
        switch expr {
        case .constArray, .forall, .exists, .apply, .ite: return true
        default: break
        }
        return expr.subterms.contains(where: outsideObservedArrayFragment)
    }

    private func synthesizeModel(formulas: [Expr]? = nil) {
        guard !lastCheckContainsArrays else { return }
        var allVars = Set<Expr>()
        for f in formulas ?? assertedFormulas {
            collectVariables(f, into: &allVars)
        }

        cachedModel = modelGenerator.generateModel(
            variables: allVars,
            satSolver: satSolver,
            propositionIndices: atomToPropVar,
            lraSolver: lraSolver,
            liaSolver: liaSolver,
            bvSolver: bvSolver,
            arraySolver: arraySolver
        )
    }

    private func collectVariables(_ expr: Expr, into set: inout Set<Expr>) {
        if case .variable = expr {
            set.insert(expr)
        }
        for sub in expr.subterms {
            collectVariables(sub, into: &set)
        }
    }

    private func setupPropositionalAbstraction(formulas: [Expr]) -> [[Literal]] {
        atomToPropVar.removeAll(keepingCapacity: true)
        propVarToAtom.removeAll(keepingCapacity: true)
        nextPropVar = 1

        let rootExpr: Expr
        if formulas.isEmpty {
            rootExpr = .boolConst(true)
        } else if formulas.count == 1 {
            rootExpr = formulas[0]
        } else {
            rootExpr = .and(formulas)
        }

        let cnf = tseitin.transform(rootExpr)

        for (atomExpr, varId) in cnf.exprToVar {
            if isTheoryAtom(atomExpr) {
                let satVar = varId - 1 // 0-based SAT variable index
                atomToPropVar[atomExpr] = satVar
                propVarToAtom[satVar] = atomExpr
            }
        }

        return cnf.clauses.map { clause in
            clause.map { Literal(dimacs: $0) }
        }
    }

    private func extractActiveTheoryLiterals() -> [Expr] {
        var active: [Expr] = []
        for (atom, propVar) in atomToPropVar {
            let val = satSolver.trail.value(of: propVar)
            if val == .true {
                active.append(atom)
            } else if val == .false {
                active.append(Expr.not(atom))
            }
        }
        return active
    }

    private func synthesizeTheoryLemma(explanation: [Expr]) -> [Literal] {
        // A congruence explanation may contain derived equalities rather
        // than only original propositional atoms. Blocking a strict subset
        // could discard a satisfiable assignment. Use the complete active
        // assignment as a conservative, sound theory lemma until all theory
        // proof edges can be expanded to original premises.
        var lemmaLits: [Literal] = []
        for (_, propVar) in atomToPropVar {
            let val = satSolver.trail.value(of: propVar)
            if val == .true {
                lemmaLits.append(Literal(variable: propVar, isNegated: true))
            } else if val == .false {
                lemmaLits.append(Literal(variable: propVar, isNegated: false))
            }
        }

        return lemmaLits
    }
}
