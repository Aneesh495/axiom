import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT

/// McCarthy Extensional Array Theory Solver (QF_AX).
/// Implements the standard Read-Over-Write (ROW) axioms and Extensionality (EXT)
/// on top of an underlying congruence closure EUF engine.
///
/// Axioms:
/// 1. ROW1 (Same index): select(store(a, i, v), i) = v
/// 2. ROW2 (Distinct index): i != j implies select(store(a, i, v), j) = select(a, j)
/// 3. EXT (Extensionality): (forall i. select(a, i) = select(b, i)) implies a = b
public final class ArraySolver: TheorySolver, @unchecked Sendable {
    public var theoryId: TheoryId { return .arrays }

    // MARK: - State Management

    private let trail: TheoryTrail
    private let euf: EUFSolver
    private let selectSymbol = SymbolPool.shared.fresh("array-select")
    private let storeSymbol = SymbolPool.shared.fresh("array-store")
    private var isConflicted: Bool = false
    private var conflictExplanation: [Expr] = []

    // Collected array terms
    private var selectTerms: Set<Expr> = []
    private var storeTerms: Set<Expr> = []
    private var arrayDisequalities: [(lhs: Expr, rhs: Expr, originalExpr: Expr)] = []

    // Fresh Skolem index counter for extensionality
    private var skolemCounter: Int = 0
    /// Number of extensional witnesses allocated in the active scope.
    public var extensionalWitnessCount: Int { witnesses.count }
    private var witnesses: [Expr: Expr] = [:]

    // Scope management
    private struct ScopeSnapshot {
        let witnesses: [Expr: Expr]
        let skolemCount: Int
    }
    private var scopeSnapshots: [ScopeSnapshot] = []

    public init() {
        self.trail = TheoryTrail()
        self.euf = EUFSolver()
    }

    // MARK: - TheorySolver Protocol

    public func pushScope() {
        trail.pushScope()
        euf.pushScope()
        scopeSnapshots.append(ScopeSnapshot(
            witnesses: witnesses,
            skolemCount: skolemCounter
        ))
    }

    public func popScope() {
        let _ = trail.popScope()
        euf.popScope()
        if let snap = scopeSnapshots.popLast() {
            skolemCounter = snap.skolemCount
            witnesses = snap.witnesses
        }
        // Rebuild term collections from trail
        rebuildFromTrail()
        isConflicted = false
        conflictExplanation.removeAll(keepingCapacity: true)
    }

    public func reset() {
        trail.reset()
        euf.reset()
        selectTerms.removeAll(keepingCapacity: true)
        storeTerms.removeAll(keepingCapacity: true)
        arrayDisequalities.removeAll(keepingCapacity: true)
        witnesses.removeAll(keepingCapacity: true)
        scopeSnapshots.removeAll(keepingCapacity: true)
        skolemCounter = 0
        isConflicted = false
        conflictExplanation.removeAll(keepingCapacity: true)
    }

    public func assertLiteral(_ literal: Expr) -> TheoryResult {
        if isConflicted {
            return .conflict(explanation: conflictExplanation)
        }

        trail.record(assertion: literal)
        collectArrayTerms(from: literal)

        // Check for array disequality: not (eq a b) where a, b are arrays
        if case let .not(inner) = literal, case let .eq(lhs, rhs) = inner, case .array = lhs.sort {
            arrayDisequalities.append((lhs: lhs, rhs: rhs, originalExpr: literal))
        }

        // Lower to EUF term and assert into congruence closure engine
        let eufLit = lowerToEUF(literal)
        let res = euf.assertLiteral(eufLit)
        if case .conflict = res {
            isConflicted = true
            conflictExplanation = [literal]
            return res
        }

        if case .unknown = res { return .unknown }
        return .consistent
    }

    public func checkConsistency() -> TheoryResult {
        if isConflicted {
            return .conflict(explanation: conflictExplanation)
        }

        // 1. Initial EUF consistency check
        let eufRes = euf.checkConsistency()
        if case .conflict = eufRes {
            isConflicted = true
            conflictExplanation = trail.allAssertions
            return eufRes
        }

        if case .unknown = eufRes { return .unknown }

        // 2. Instantiate Extensionality for asserted array disequalities.
        // A finite sort cannot acquire a new arbitrary domain element.
        var finitePairs: [[(Expr, Expr)]] = []
        var unsupportedFinite = false
        for diseq in arrayDisequalities {
            let lhs = diseq.lhs
            let rhs = diseq.rhs

            // If EUF already made them congruent, conflict!
            let eufLhs = lowerToEUF(lhs)
            let eufRhs = lowerToEUF(rhs)
            if euf.areEquivalent(eufLhs, eufRhs) {
                isConflicted = true
                conflictExplanation = [diseq.originalExpr]
                return .conflict(explanation: conflictExplanation)
            }

            // A single fresh witness suffices for each active disequality.
            // Scope snapshots track exactly which witness facts the EUF
            // trail retains. Recollect selects after a pop even when the
            // extensional disequality assertion itself is already present.
            guard case let .array(indexSort, elementSort) = lhs.sort else { continue }
            if elementSort.isArray { unsupportedFinite = true }
            let finiteDomain: [Expr]?
            switch indexSort {
            case .bool:
                finiteDomain = [.boolConst(false), .boolConst(true)]
            case let .bitVec(width) where width >= 1 && width <= 4:
                finiteDomain = (0..<(1 << width)).map { Expr.bv(width: width, value: UInt64($0)) }
            case .int, .real, .uninterpreted:
                finiteDomain = nil
            default:
                unsupportedFinite = true
                continue
            }
            if let domain = finiteDomain {
                let pairs = domain.map { (Expr.select(array: lhs,index: $0),
                                          Expr.select(array: rhs,index: $0)) }
                for (left,right) in pairs {
                    selectTerms.insert(left)
                    selectTerms.insert(right)
                }
                finitePairs.append(pairs)
                continue
            }
            let existing = witnesses[diseq.originalExpr]
            let skolemIndex: Expr
            if let existing = existing {
                skolemIndex = existing
            } else {
                skolemCounter += 1
                let skolemName = SymbolPool.shared.fresh("ax_skolem_\(skolemCounter)")
                skolemIndex = Expr.variable(name: skolemName, sort: indexSort)
            }

            let selA = Expr.select(array: lhs, index: skolemIndex)
            let selB = Expr.select(array: rhs, index: skolemIndex)
            selectTerms.insert(selA)
            selectTerms.insert(selB)

            if existing != nil { continue }
            let selDiseq = Expr.not(.eq(selA, selB))
            let selRes = euf.assertLiteral(lowerToEUF(selDiseq))
            if case .conflict = selRes {
                isConflicted = true
                conflictExplanation = [diseq.originalExpr]
                return .conflict(explanation: conflictExplanation)
            }
            if case .unknown = selRes { return .unknown }
            witnesses[diseq.originalExpr] = skolemIndex
        }

        // 3. Saturate ROW and finite extensionality together. Only a
        // proved equality can remove a possible finite witness. If all
        // domain values agree, extensionality refutes the disequality;
        // a single remaining value is forced. Otherwise do not claim SAT.
        for _ in 0..<16 {
            let row = solveRowAxioms()
            if case .conflict = row { return row }
            if case .unknown = row { return .unknown }
            var changed = false
            var unresolved = unsupportedFinite
            for pairs in finitePairs {
                if pairs.contains(where: { euf.areDisequal(lowerToEUF($0.0),lowerToEUF($0.1)) }) { continue }
                let remaining = pairs.filter { !euf.areEquivalent(lowerToEUF($0.0),lowerToEUF($0.1)) }
                if remaining.isEmpty {
                    isConflicted = true
                    conflictExplanation = trail.allAssertions
                    return .conflict(explanation: conflictExplanation)
                }
                if remaining.count == 1 {
                    let pair = remaining[0]
                    let result = euf.assertLiteral(lowerToEUF(.not(.eq(pair.0,pair.1))))
                    if case .conflict = result {
                        isConflicted = true
                        conflictExplanation = trail.allAssertions
                        return .conflict(explanation: conflictExplanation)
                    }
                    if case .unknown = result { return .unknown }
                    changed = true
                } else {
                    unresolved = true
                }
            }
            if !changed { return unresolved ? .unknown : .consistent }
        }
        return .unknown
    }

    public func propagateDeductions() -> [TheoryDeduction] {
        return euf.propagateDeductions()
    }

    public func collectSharedTerms() -> [Expr] {
        var shared: Set<Expr> = []
        for lit in trail.allAssertions {
            collectSharedFromExpr(lit, into: &shared)
        }
        return Array(shared)
    }

    /// Check if two expressions are proven equivalent in the Array E-graph.
    public func areEquivalent(_ a: Expr, _ b: Expr) -> Bool {
        return euf.areEquivalent(lowerToEUF(a), lowerToEUF(b))
    }

    // MARK: - McCarthy ROW Axiom Solver

    private func solveRowAxioms() -> TheoryResult {
        // ROW2 introduces a new select on the previous array. Equalities
        // derived by one rule can also enable another rule. Revisit the
        // finite observed closure rather than treating a single pass as SAT.
        var derived: Set<Expr> = []
        var budget = 100_000

        func assertFact(_ fact: Expr) -> TheoryResult {
            guard derived.insert(fact).inserted else { return .consistent }
            return euf.assertLiteral(lowerToEUF(fact))
        }
        func conflict() -> TheoryResult {
            isConflicted = true
            conflictExplanation = trail.allAssertions
            return .conflict(explanation: conflictExplanation)
        }
        func probe(_ relation: Expr, _ row: Expr) -> TheoryResult {
            euf.pushScope()
            defer { euf.popScope() }
            for literal in [relation,row] {
                let result=euf.assertLiteral(lowerToEUF(literal))
                if case .conflict = result { return result }
                if case .unknown = result { return .unknown }
            }
            return euf.checkConsistency()
        }

        for _ in 0..<256 {
            var changed=false
            var unresolved: [(eq: Expr, neq: Expr, row1: Expr, row2: Expr, baseSelect: Expr)] = []
            let stores = Array(storeTerms)
            let selects = Array(selectTerms)
            for storeTerm in stores {
                guard case let .store(array, i, value)=storeTerm else { continue }
                for selectTerm in selects {
                    budget-=1
                    if budget<0 { return .unknown }
                    guard case let .select(arrayAt, j)=selectTerm,
                          euf.areEquivalent(lowerToEUF(storeTerm),lowerToEUF(arrayAt)) else { continue }
                    let eq=Expr.eq(i,j)
                    let neq=Expr.not(eq)
                    let base=Expr.select(array:array,index:j)
                    let row1=Expr.eq(selectTerm,value)
                    let row2=Expr.eq(selectTerm,base)
                    let oldCount=derived.count
                    if euf.areEquivalent(lowerToEUF(i),lowerToEUF(j)) {
                        let res=assertFact(row1)
                        if case .conflict = res { return conflict() }
                        if case .unknown = res { return .unknown }
                    } else if euf.areDisequal(lowerToEUF(i),lowerToEUF(j)) {
                        if selectTerms.insert(base).inserted { changed=true }
                        let res=assertFact(row2)
                        if case .conflict = res { return conflict() }
                        if case .unknown = res { return .unknown }
                    } else {
                        unresolved.append((eq,neq,row1,row2,base))
                    }
                    if derived.count != oldCount { changed=true }
                }
            }
            let res=euf.checkConsistency()
            if case .conflict = res { return conflict() }
            if case .unknown = res { return .unknown }
            // Do not branch on information that a later ROW consequence
            // might already determine.
            if changed { continue }
            if unresolved.isEmpty { return .consistent }

            var forced=false
            for choice in unresolved {
                budget-=1
                if budget<0 { return .unknown }
                let same=probe(choice.eq,choice.row1)
                let different=probe(choice.neq,choice.row2)
                let sameImpossible: Bool
                let differentImpossible: Bool
                if case .conflict = same { sameImpossible=true } else { sameImpossible=false }
                if case .conflict = different { differentImpossible=true } else { differentImpossible=false }
                if sameImpossible && differentImpossible { return conflict() }
                // Only a proved conflict can force the other arrangement.
                // A locally feasible trial is not a global array model.
                if sameImpossible || differentImpossible {
                    let fact=sameImpossible ? choice.neq : choice.eq
                    let result=assertFact(fact)
                    if case .conflict = result { return conflict() }
                    if case .unknown = result { return .unknown }
                    forced=true
                    break
                }
            }
            if !forced { return .unknown }
        }
        return .unknown
    }

    // MARK: - EUF Term Lowering

    /// Lower an AST expression into an EUF-compatible representation where
    /// select and store are represented as uninterpreted function applications.
    private func lowerToEUF(_ expr: Expr) -> Expr {
        switch expr {
        case let .select(array, index):
            let eufArr = lowerToEUF(array)
            let eufIdx = lowerToEUF(index)
            return .apply(function: selectSymbol, arguments: [eufArr, eufIdx], returnSort: expr.sort)

        case let .store(array, index, value):
            let eufArr = lowerToEUF(array)
            let eufIdx = lowerToEUF(index)
            let eufVal = lowerToEUF(value)
            return .apply(function: storeSymbol, arguments: [eufArr, eufIdx, eufVal], returnSort: array.sort)

        case let .eq(lhs, rhs):
            return .eq(lowerToEUF(lhs), lowerToEUF(rhs))

        case let .not(child):
            return .not(lowerToEUF(child))

        case let .and(children):
            return .and(children.map { lowerToEUF($0) })

        case let .or(children):
            return .or(children.map { lowerToEUF($0) })

        case let .apply(sym, args, ret):
            return .apply(function: sym, arguments: args.map { lowerToEUF($0) }, returnSort: ret)

        default:
            return expr
        }
    }

    // MARK: - Term Collection

    private func collectArrayTerms(from expr: Expr) {
        switch expr {
        case .select:
            selectTerms.insert(expr)
        case .store:
            storeTerms.insert(expr)
        default:
            break
        }

        for sub in expr.subterms {
            collectArrayTerms(from: sub)
        }
    }

    private func rebuildFromTrail() {
        selectTerms.removeAll(keepingCapacity: true)
        storeTerms.removeAll(keepingCapacity: true)
        arrayDisequalities.removeAll(keepingCapacity: true)

        for lit in trail.allAssertions {
            collectArrayTerms(from: lit)
            if case let .not(inner) = lit, case let .eq(lhs, rhs) = inner, case .array = lhs.sort {
                arrayDisequalities.append((lhs: lhs, rhs: rhs, originalExpr: lit))
            }
        }
    }

    private func collectSharedFromExpr(_ expr: Expr, into set: inout Set<Expr>) {
        if case .array = expr.sort {
            set.insert(expr)
        }
        for sub in expr.subterms {
            collectSharedFromExpr(sub, into: &set)
        }
    }
}
