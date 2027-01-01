import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT
import AxiomTheories

/// Result of Nelson-Oppen combined theory consistency check.
public enum NelsonOppenResult: Sendable, Equatable {
    case consistent
    case unknown
    case conflict(explanation: [Expr])
}

/// Purifier for mixed-theory First-Order Logic formulas.
/// Replaces alien subterms with fresh proxy variables so that every resulting
/// literal belongs to exactly one theory signature.
public final class Purifier: @unchecked Sendable {
    private var proxyCounter: Int = 0
    private var subtermToProxy: [Expr: Expr] = [:]
    private var proxyDefinitions: [(proxy: Expr, definition: Expr)] = []
    private struct ScopeSnapshot {
        let counter: Int
        let proxies: [Expr: Expr]
        let definitionCount: Int
    }
    private var scopes: [ScopeSnapshot] = []

    public init() {}

    public func reset() {
        proxyCounter = 0
        scopes.removeAll(keepingCapacity: true)
        subtermToProxy.removeAll(keepingCapacity: true)
        proxyDefinitions.removeAll(keepingCapacity: true)
    }

    public func pushScope() {
        scopes.append(ScopeSnapshot(counter: proxyCounter, proxies: subtermToProxy,
                                    definitionCount: proxyDefinitions.count))
    }

    public func popScope() {
        guard let scope = scopes.popLast() else { return }
        proxyCounter = scope.counter
        subtermToProxy = scope.proxies
        proxyDefinitions.removeSubrange(scope.definitionCount..<proxyDefinitions.count)
    }

    /// Purify a top-level constraint literal into pure theory literals and definitions.
    public func purify(literal: Expr) -> (purified: Expr, definitions: [Expr]) {
        let (purifiedExpr, _) = purifyTerm(literal, parentTheory: determineTheory(literal))
        let defEqualities = proxyDefinitions.map { Expr.eq($0.proxy, $0.definition) }
        return (purifiedExpr, defEqualities)
    }

    /// Recursively purify an expression, replacing alien subterms.
    private func purifyTerm(_ expr: Expr, parentTheory: TheoryId?) -> (Expr, TheoryId?) {
        let currentTheory = determineTheory(expr)

        // If this is an alien subterm under a different theory, replace with a fresh proxy variable
        if let parent = parentTheory, let current = currentTheory, parent != current, !isVariableOrConstant(expr) {
            if let existingProxy = subtermToProxy[expr] {
                return (existingProxy, parent)
            }
            proxyCounter += 1
            let proxyName = SymbolPool.shared.fresh("pur_proxy_\(proxyCounter)")
            let proxyVar = Expr.variable(name: proxyName, sort: expr.sort)
            subtermToProxy[expr] = proxyVar

            // Purify the subterm definition recursively
            let (purifiedDef, _) = purifyTerm(expr, parentTheory: current)
            proxyDefinitions.append((proxy: proxyVar, definition: purifiedDef))
            return (proxyVar, parent)
        }

        // Reconstruct expression with purified subterms
        let effectiveTheory = currentTheory ?? parentTheory
        switch expr {
        case let .not(child):
            let (pChild, _) = purifyTerm(child, parentTheory: effectiveTheory)
            return (.not(pChild), effectiveTheory)

        case let .and(children):
            let pChildren = children.map { purifyTerm($0, parentTheory: effectiveTheory).0 }
            return (.and(pChildren), effectiveTheory)

        case let .or(children):
            let pChildren = children.map { purifyTerm($0, parentTheory: effectiveTheory).0 }
            return (.or(pChildren), effectiveTheory)

        case let .eq(lhs, rhs):
            let (pLhs, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pRhs, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.eq(pLhs, pRhs), effectiveTheory)

        case let .apply(symbol, args, retSort):
            let pArgs = args.map { purifyTerm($0, parentTheory: .euf).0 }
            return (.apply(function: symbol, arguments: pArgs, returnSort: retSort), .euf)

        case let .add(args):
            let pArgs = args.map { purifyTerm($0, parentTheory: effectiveTheory).0 }
            return (.add(pArgs), effectiveTheory)

        case let .sub(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pR, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.sub(pL, pR), effectiveTheory)

        case let .mul(args):
            let pArgs = args.map { purifyTerm($0, parentTheory: effectiveTheory).0 }
            return (.mul(pArgs), effectiveTheory)

        case let .le(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pR, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.le(pL, pR), effectiveTheory)

        case let .lt(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pR, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.lt(pL, pR), effectiveTheory)

        case let .ge(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pR, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.ge(pL, pR), effectiveTheory)

        case let .gt(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: effectiveTheory)
            let (pR, _) = purifyTerm(rhs, parentTheory: effectiveTheory)
            return (.gt(pL, pR), effectiveTheory)

        case let .bvAdd(lhs, rhs):
            let (pL, _) = purifyTerm(lhs, parentTheory: .bitvector)
            let (pR, _) = purifyTerm(rhs, parentTheory: .bitvector)
            return (.bvAdd(pL, pR), .bitvector)

        case let .select(array, index):
            let (pArr, _) = purifyTerm(array, parentTheory: .arrays)
            let (pIdx, _) = purifyTerm(index, parentTheory: .arrays)
            return (.select(array: pArr, index: pIdx), .arrays)

        case let .store(array, index, value):
            let (pArr, _) = purifyTerm(array, parentTheory: .arrays)
            let (pIdx, _) = purifyTerm(index, parentTheory: .arrays)
            let (pVal, _) = purifyTerm(value, parentTheory: .arrays)
            return (.store(array: pArr, index: pIdx, value: pVal), .arrays)

        default:
            return (expr, effectiveTheory)
        }
    }

    private func isVariableOrConstant(_ expr: Expr) -> Bool {
        switch expr {
        case .boolConst, .intConst, .realConst, .bvConst, .stringConst, .variable:
            return true
        default:
            return false
        }
    }

    public func determineTheories(_ expr: Expr) -> [TheoryId] {
        switch expr {
        case .apply:
            return [.euf]
        case .add, .sub, .mul, .div, .mod, .neg:
            return expr.sort.isReal ? [.lra] : [.lia]
        case let .le(lhs, _), let .lt(lhs, _), let .ge(lhs, _), let .gt(lhs, _):
            return lhs.sort.isReal ? [.lra] : [.lia]
        case .bvAdd, .bvSub, .bvMul, .bvUDiv, .bvSDiv, .bvURem, .bvSRem,
             .bvAnd, .bvOr, .bvXor, .bvNot, .bvShl, .bvLShr, .bvAShr,
             .bvConcat, .bvExtract, .bvSignExtend, .bvZeroExtend,
             .bvULt, .bvULe, .bvSLt, .bvSLe:
            return [.bitvector]
        case .select, .store, .constArray:
            return [.arrays]
        case let .eq(lhs, _):
            var tids: [TheoryId] = [.euf]
            if lhs.sort.isInteger { tids.append(.lia) }
            else if lhs.sort.isReal { tids.append(.lra) }
            else if lhs.sort.isBitVector { tids.append(.bitvector) }
            else if lhs.sort.isArray { tids.append(.arrays) }
            return tids
        case let .not(child):
            return determineTheories(child)
        default:
            return [.euf]
        }
    }

    public func determineTheory(_ expr: Expr) -> TheoryId? {
        return determineTheories(expr).first
    }
}

/// Nelson-Oppen Equality Sharing Coordinating Engine.
/// Combines independent theory decision procedures by exchanging deduced equalities
/// over purified interface variables until reaching a mutual fixed point or conflict.
public final class NelsonOppenEngine: @unchecked Sendable {
    private var solvers: [TheoryId: TheorySolver]
    private let purifier: Purifier
    private var assertedLiterals: [Expr]
    private var sharedVariables: Set<Expr>
    private var deducedEqualities: Set<Expr>
    private struct ScopeSnapshot {
        let literalCount: Int
        let shared: Set<Expr>
        let deductions: Set<Expr>
    }
    private var scopes: [ScopeSnapshot] = []

    public init() {
        self.solvers = [:]
        self.purifier = Purifier()
        self.assertedLiterals = []
        self.sharedVariables = []
        self.deducedEqualities = []
    }

    public func registerSolver(_ solver: TheorySolver) {
        solvers[solver.theoryId] = solver
    }

    public func getSolver(_ id: TheoryId) -> TheorySolver? {
        return solvers[id]
    }

    public func pushScope() {
        scopes.append(ScopeSnapshot(literalCount: assertedLiterals.count, shared: sharedVariables,
                                    deductions: deducedEqualities))
        purifier.pushScope()
        for solver in solvers.values {
            solver.pushScope()
        }
    }

    public func popScope() {
        guard let scope = scopes.popLast() else { return }
        for solver in solvers.values {
            solver.popScope()
        }
        purifier.popScope()
        assertedLiterals.removeSubrange(scope.literalCount..<assertedLiterals.count)
        sharedVariables = scope.shared
        deducedEqualities = scope.deductions
    }

    public func reset() {
        for solver in solvers.values {
            solver.reset()
        }
        purifier.reset()
        scopes.removeAll(keepingCapacity: true)
        assertedLiterals.removeAll(keepingCapacity: true)
        sharedVariables.removeAll(keepingCapacity: true)
        deducedEqualities.removeAll(keepingCapacity: true)
    }

    /// Assert a literal across the appropriate purified theory solvers.
    public func assertLiteral(_ literal: Expr) -> NelsonOppenResult {
        assertedLiterals.append(literal)

        let (purifiedLit, defs) = purifier.purify(literal: literal)
        let allLiteralsToAssert = [purifiedLit] + defs

        var sawUnknown = false
        // Array ROW operates on original select/store structure and the
        // original index equalities/disequalities. Routing only purified
        // proxies by result sort drops both when element/index sorts are U.
        // All ground equality literals form a sound EUF relaxation here;
        // non-equality arithmetic remains with its own theory solver.
        let isEquality: Bool
        switch literal {
        case .eq: isEquality = true
        case let .not(child):
            if case .eq = child { isEquality = true } else { isEquality = false }
        default: isEquality = false
        }
        if isEquality, let arrays = solvers[.arrays] {
            let result = arrays.assertLiteral(literal)
            if case let .conflict(explanation) = result { return .conflict(explanation: explanation) }
            if case .unknown = result { sawUnknown = true }
        }
        for lit in allLiteralsToAssert {
            let tids = purifier.determineTheories(lit)
            for tid in tids where tid != .arrays {
                guard let solver = solvers[tid] else { continue }
                let res = solver.assertLiteral(lit)
                if case let .conflict(explanation) = res {
                    return .conflict(explanation: explanation)
                }
                if case .unknown = res { sawUnknown = true }
            }
        }

        updateSharedVariables()
        return sawUnknown ? .unknown : .consistent
    }

    /// Execute the Nelson-Oppen equality sharing fixed-point loop.
    public func checkConsistency() -> NelsonOppenResult {
        // A proved conflict takes precedence over an unresolved theory.
        var sawUnknown = false
        for (_, solver) in solvers {
            let res = solver.checkConsistency()
            if case let .conflict(explanation) = res {
                return .conflict(explanation: explanation)
            }
            if case .unknown = res { sawUnknown = true }
        }
        let finiteArithmetic = finiteBooleanArithmeticCheck()
        if let finiteArithmetic, case .conflict = finiteArithmetic { return finiteArithmetic }
        if sawUnknown { return .unknown }

        updateSharedVariables()
        if sharedVariables.count < 2 {
            return finiteArithmetic ?? .consistent
        }

        // Fixed-point equality propagation loop
        var changed = true
        while changed {
            changed = false

            for (tid, solver) in solvers {
                let deductions = solver.propagateDeductions()
                for deduction in deductions {
                    if !deducedEqualities.contains(deduction.literal) {
                        deducedEqualities.insert(deduction.literal)
                        changed = true

                        // In Nelson-Oppen equality sharing, only broadcast equalities over shared interface terms
                        if case let .eq(lhs, rhs) = deduction.literal {
                            guard sharedVariables.contains(lhs) && sharedVariables.contains(rhs) else {
                                continue
                            }
                        }

                        // Broadcast to peer theory solvers that support this sort
                        let targetTheories = purifier.determineTheories(deduction.literal)
                        for targetTid in targetTheories where targetTid != tid {
                            guard let peerSolver = solvers[targetTid] else { continue }
                            let res = peerSolver.assertLiteral(deduction.literal)
                            if case let .conflict(explanation) = res {
                                let filtered = explanation.filter { $0 != deduction.literal }
                                return .conflict(explanation: filtered + deduction.explanation)
                            }
                            if case .unknown = res { return .unknown }
                        }
                    }
                }
            }

            // Run consistency checks after propagation step
            sawUnknown = false
            for (_, solver) in solvers {
                let res = solver.checkConsistency()
                if case let .conflict(explanation) = res {
                    return .conflict(explanation: explanation)
                }
                if case .unknown = res { sawUnknown = true }
            }
            if sawUnknown { return .unknown }
        }

        return finiteArithmetic ?? .consistent
    }

    // Strict ordering implies disequality, including along transitive paths.
    // Share these consequences on original terms so a locally consistent
    // arithmetic assignment cannot hide an impossible finite Boolean domain.
    // Do not infer equality from a chosen arithmetic witness.
    private func finiteBooleanArithmeticCheck() -> NelsonOppenResult? {
        func numericBooleanApplication(_ expr: Expr) -> Bool {
            if case let .apply(_, args, sort) = expr,
               (sort.isInteger || sort.isReal),
               args.contains(where: { $0.sort == .bool }) { return true }
            return expr.subterms.contains(where: numericBooleanApplication)
        }
        guard assertedLiterals.contains(where: numericBooleanApplication),
              let euf = solvers[.euf] else { return nil }
        var graph: [Expr: Set<Expr>] = [:]
        var vertices = Set<Expr>()
        var hasOrdering = false
        var hasInterpretedEquality = false
        var constants = Set<Expr>()
        // Normalize only exact unit-coefficient expressions value + offset.
        // Unsupported sums (two atoms, subtraction of an atom, products)
        // contribute no edge. All offsets are exact rationals.
        typealias OffsetTerm = (atom: Expr?, offset: Rational)
        func offsetTerm(_ expr: Expr) -> OffsetTerm? {
            guard expr.sort.isInteger || expr.sort.isReal else { return nil }
            switch expr {
            case let .intConst(value): return (nil, Rational(value))
            case let .realConst(value): return (nil, value)
            case .variable, .apply, .select: return (expr, .zero)
            case let .add(terms):
                var atom: Expr?
                var offset = Rational.zero
                for term in terms {
                    guard term.sort == expr.sort, let part = offsetTerm(term) else { return nil }
                    if let next = part.atom {
                        guard atom == nil else { return nil }
                        atom = next
                    }
                    offset = offset + part.offset
                }
                return (atom, offset)
            case let .sub(lhs, rhs):
                guard lhs.sort == expr.sort, rhs.sort == expr.sort,
                      let a = offsetTerm(lhs), let b = offsetTerm(rhs), b.atom == nil else { return nil }
                return (a.atom, a.offset - b.offset)
            case let .neg(child):
                guard child.sort == expr.sort, let part = offsetTerm(child), part.atom == nil else { return nil }
                return (nil, Rational.zero - part.offset)
            default: return nil
            }
        }
        var offsets: [Expr: [(Expr, Rational)]] = [:]
        func addOffsetEquality(_ lhs: Expr, _ rhs: Expr) {
            guard lhs.sort == rhs.sort, let l = offsetTerm(lhs), let r = offsetTerm(rhs),
                  let a = l.atom, let b = r.atom else { return }
            // a + l.offset = b + r.offset implies b = a + (l.offset - r.offset).
            let delta = l.offset - r.offset
            offsets[a, default: []].append((b, delta))
            offsets[b, default: []].append((a, Rational.zero - delta))
        }
        func collectConstants(_ expr: Expr) {
            switch expr {
            case .intConst, .realConst: constants.insert(expr)
            default: break
            }
            for child in expr.subterms { collectConstants(child) }
        }
        func hasInterpretedTerm(_ expr: Expr) -> Bool {
            switch expr {
            case .intConst, .realConst, .add, .sub, .mul, .div, .mod, .neg: return true
            default: return expr.subterms.contains(where: hasInterpretedTerm)
            }
        }
        func noteEquality(_ a: Expr, _ b: Expr) {
            if a.sort.isInteger || a.sort.isReal {
                hasInterpretedEquality = hasInterpretedEquality || hasInterpretedTerm(a) || hasInterpretedTerm(b)
            }
        }
        func add(_ lhs: Expr, _ rhs: Expr) {
            hasOrdering = true
            guard lhs.sort == rhs.sort, lhs.sort.isInteger || lhs.sort.isReal else { return }
            vertices.insert(lhs); vertices.insert(rhs)
            graph[lhs, default: []].insert(rhs)
        }
        for literal in assertedLiterals {
            collectConstants(literal)
            switch literal {
            case let .eq(a,b): noteEquality(a,b); addOffsetEquality(a,b)
            case let .lt(a,b): add(a,b)
            case let .gt(a,b): add(b,a)
            case .le, .ge: hasOrdering = true
            case let .not(inner):
                switch inner {
                case let .le(a,b): add(b,a)
                case let .ge(a,b): add(a,b)
                case .lt, .gt: hasOrdering = true
                case let .eq(a,b): noteEquality(a,b)
                default: break
                }
            default: break
            }
        }
        guard hasOrdering || hasInterpretedEquality else { return nil }
        // Bound quadratic reachability exchange; an oversized or unresolved
        // arrangement remains unknown rather than being certified as SAT.
        guard vertices.count <= 128, constants.count <= 128, offsets.count <= 128 else { return .unknown }
        // Distinct exact numeric literals cannot denote one value in the
        // interpreted theory. The EUF relaxation otherwise permits that
        // identification and can incorrectly witness a finite Bool domain.
        let numbers = Array(constants)
        for i in numbers.indices {
            for j in numbers.indices where j > i && numbers[i].sort == numbers[j].sort {
                let disequality = Expr.not(.eq(numbers[i],numbers[j]))
                if deducedEqualities.insert(disequality).inserted,
                   case .conflict = euf.assertLiteral(disequality) {
                    return .conflict(explanation: assertedLiterals)
                }
            }
        }
        for start in vertices {
            var visited = Set<Expr>()
            var queue = Array(graph[start] ?? [])
            var cursor = 0
            while cursor < queue.count {
                let end = queue[cursor]; cursor += 1
                guard visited.insert(end).inserted else { continue }
                if start == end { return .conflict(explanation: assertedLiterals) }
                let disequality = Expr.not(.eq(start,end))
                if deducedEqualities.insert(disequality).inserted {
                    if case .conflict = euf.assertLiteral(disequality) {
                        return .conflict(explanation: assertedLiterals)
                    }
                }
                queue.append(contentsOf: graph[end] ?? [])
            }
        }
        // Each component has an arbitrary origin. Exact path potentials
        // establish only forced pairwise equalities or disequalities.
        var potential: [Expr: Rational] = [:]
        for root in offsets.keys {
            if potential[root] != nil { continue }
            potential[root] = .zero
            var queue = [root]
            var cursor = 0
            while cursor < queue.count {
                let from = queue[cursor]; cursor += 1
                let origin = potential[from]!
                for (to, delta) in offsets[from] ?? [] {
                    let target = origin + delta
                    if let existing = potential[to] {
                        if existing != target { return .conflict(explanation: assertedLiterals) }
                    } else {
                        potential[to] = target
                        queue.append(to)
                    }
                }
            }
            for i in queue.indices {
                for j in queue.indices where j > i {
                    let equality = Expr.eq(queue[i], queue[j])
                    let consequence = potential[queue[i]] == potential[queue[j]] ? equality : Expr.not(equality)
                    if deducedEqualities.insert(consequence).inserted,
                       case .conflict = euf.assertLiteral(consequence) {
                        return .conflict(explanation: assertedLiterals)
                    }
                }
            }
        }
        if case .conflict = euf.checkConsistency() {
            return .conflict(explanation: assertedLiterals)
        }
        // EUF's bounded local Boolean witness and arithmetic's witness
        // have not been shown to agree. A joint witness is future work.
        return .unknown
    }

    private func updateSharedVariables() {
        var varToTheories: [Expr: Set<TheoryId>] = [:]
        for (tid, solver) in solvers {
            for term in solver.collectSharedTerms() {
                if case .variable = term {
                    varToTheories[term, default: []].insert(tid)
                }
            }
        }

        sharedVariables.removeAll(keepingCapacity: true)
        for (variable, tids) in varToTheories {
            if tids.count >= 2 {
                sharedVariables.insert(variable)
            }
        }
    }
}
