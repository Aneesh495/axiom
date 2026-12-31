import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT

/// Bounded branch-and-bound over a Simplex relaxation for linear integer arithmetic.
/// Search exhaustion is inconclusive, not a satisfiability certificate.
public final class LIASolver: TheorySolver, @unchecked Sendable {
    public let theoryId: TheoryId = .lia

    private let simplex: LRASolver
    private var integerVars: Set<Expr> = []
    private var integerVarScopes: [Set<Expr>] = []
    private var integerWitness: [Expr: BigInt]?
    private var constraints: [Expr] = []
    private var disequalities: [(lhs: Expr, rhs: Expr, reason: Expr)] = []
    private var scopeLimits: [Int] = []
    private var disequalityScopeLimits: [Int] = []

    private var isConflicted: Bool = false
    private var conflictExplanation: [Expr] = []
    private var conflictScopeLevel: Int? = nil

    public init() {
        self.simplex = LRASolver()
    }

    // MARK: - Variable & Constraint Registration

    /// Register an integer-typed variable.
    public func registerIntegerVariable(_ expr: Expr) {
        integerWitness = nil
        integerVars.insert(expr)
        _ = simplex.registerVariable(expr)
    }

    public func assertLiteral(_ literal: Expr) -> TheoryResult {
        integerWitness = nil
        constraints.append(literal)

        // Check for integer variables in the expression
        let vars = extractVariables(literal)
        for v in vars {
            if case let .variable(_, sort) = v, sort == .int {
                registerIntegerVariable(v)
            }
        }

        // Check for Diophantine GCD infeasibility: e.g. 2x + 4y == 5
        if case let .eq(lhs, rhs) = literal {
            if let conflict = checkGCDInfeasibility(lhs: lhs, rhs: rhs, original: literal) {
                isConflicted = true
                conflictExplanation = [literal]
                conflictScopeLevel = scopeLimits.count
                return conflict
            }
        }

        if case let .not(inner) = literal, case let .eq(lhs, rhs) = inner {
            disequalities.append((lhs: lhs, rhs: rhs, reason: literal))
            guard let form = integerExclusion(lhs, rhs) else { return .unknown }
            for term in form.terms.keys { registerIntegerVariable(term) }
            if form.terms.isEmpty && form.constant.isZero {
                isConflicted = true
                conflictExplanation = [literal]
                conflictScopeLevel = scopeLimits.count
                return .conflict(explanation: [literal])
            }
            // An exclusion is a disjunction, not a convex simplex constraint.
            return .consistent
        }

        let canon: Expr
        switch literal {
        // Integer-valued differences must be at least one for a strict bound.
        case let .lt(lhs, rhs):
            canon = .le(lhs, .sub(rhs, .intConst(1)))
        case let .gt(lhs, rhs):
            canon = .ge(lhs, .add([rhs, .intConst(1)]))
        case let .not(inner):
            switch inner {
            case let .le(lhs, rhs):
                canon = .ge(lhs, .add([rhs, .intConst(1)]))
            case let .ge(lhs, rhs):
                canon = .le(lhs, .sub(rhs, .intConst(1)))
            case let .lt(lhs, rhs):
                canon = .ge(lhs, rhs)
            case let .gt(lhs, rhs):
                canon = .le(lhs, rhs)
            default:
                canon = literal
            }
        default:
            canon = literal
        }

        let res = simplex.assertLiteral(canon, originalExpr: literal)
        if case let .conflict(explanation) = res {
            isConflicted = true
            conflictExplanation = explanation
            conflictScopeLevel = scopeLimits.count
        }
        return res
    }

    // MARK: - Diophantine Equation GCD Test

    /// Check if sum(a_i * x_i) == c has integer solutions by verifying gcd(a_1..a_n) divides c.
    private func checkGCDInfeasibility(lhs: Expr, rhs: Expr, original: Expr) -> TheoryResult? {
        guard let form = AffineForm.difference(lhs, rhs),
              !form.terms.isEmpty, !form.constant.isZero,
              form.terms.keys.allSatisfy({ $0.sort == .int }) else { return nil }
        let c = form.constant
        let coeffs = form.terms.values

        var g = BigInt.zero
        for coeff in coeffs {
            guard coeff.denominator == 1 else { return nil } // Only pure integer coefficients
            let intA = coeff.numerator
            let absA = intA < 0 ? -intA : intA
            g = BigInt.gcd(g, absA)
        }

        guard g > 1 else { return nil }
        guard c.denominator == 1 else { return nil }
        let intC = c.numerator

        if intC % g != 0 {
            // No integer solution exists by Bezout's identity / Diophantine theorem
            return .conflict(explanation: [original])
        }
        return nil
    }

    // MARK: - Bounded Branch-and-Bound

    /// A successful leaf captures an integer witness before every speculative
    /// relaxation scope is unwound. A cutoff does not establish SAT or UNSAT.
    public func checkConsistency() -> TheoryResult {
        integerWitness = nil
        return search(depth: 0)
    }

    private func search(depth: Int) -> TheoryResult {
        if isConflicted {
            return .conflict(explanation: conflictExplanation)
        }
        let relaxed = simplex.checkConsistency()
        guard case .consistent = relaxed else { return relaxed }

        guard let variable = findFractionalIntegerVariable() else {
            for exclusion in disequalities {
                guard let form = integerExclusion(exclusion.lhs, exclusion.rhs) else { return .unknown }
                var value = form.constant
                for (term, coefficient) in form.terms {
                    guard let termValue = simplex.variableValue(term) else { return .unknown }
                    value = value + coefficient * termValue
                }
                if value.isZero {
                    // For integer-valued affine terms, lhs != rhs iff lhs <= rhs - 1
                    // or lhs >= rhs + 1. Explore both convex halves at the same budget.
                    guard depth < 6 else { return .unknown }
                    return searchBranches([
                        .le(exclusion.lhs, .sub(exclusion.rhs, .intConst(1))),
                        .ge(exclusion.lhs, .add([exclusion.rhs, .intConst(1)]))
                    ], depth: depth)
                }
            }
            var witness: [Expr: BigInt] = [:]
            for variable in integerVars {
                guard let value = simplex.variableValue(variable), value.isInteger else {
                    return .unknown
                }
                witness[variable] = value.numerator
            }
            integerWitness = witness
            return .consistent
        }
        guard depth < 6, let value = simplex.variableValue(variable) else {
            return .unknown
        }

        let floor = value.floor
        let bounds: [Expr] = [
            .le(variable, .intConst(floor)),
            .ge(variable, .intConst(floor + BigInt(1)))
        ]
        return searchBranches(bounds, depth: depth)
    }

    private func searchBranches(_ bounds: [Expr], depth: Int) -> TheoryResult {
        var sawUnknown = false
        for bound in bounds {
            // These are internal relaxation constraints, not caller assertions.
            simplex.pushScope()
            let asserted = simplex.assertLiteral(bound)
            let result: TheoryResult
            if case .consistent = asserted {
                result = search(depth: depth + 1)
            } else {
                result = asserted
            }
            simplex.popScope()
            switch result {
            case .consistent: return .consistent
            case .unknown: sawUnknown = true
            case .conflict: break
            }
        }

        // Only two proved conflicts cover the integer domain. The explanation
        // contains caller literals, never synthetic branch assumptions.
        return sawUnknown ? .unknown : .conflict(explanation: constraints)
    }

    private func integerExclusion(_ lhs: Expr, _ rhs: Expr) -> AffineForm? {
        guard let form = AffineForm.difference(lhs, rhs),
              form.constant.isInteger,
              form.terms.allSatisfy({ $0.key.sort == .int && $0.value.isInteger }) else {
            return nil
        }
        return form
    }

    /// Find an integer variable with a fractional value in the continuous Simplex tableau.
    private func findFractionalIntegerVariable() -> Expr? {
        for vExpr in integerVars.sorted(by: { $0.description < $1.description }) {
            if let val = simplex.variableValue(vExpr) {
                if !val.isInteger {
                    return vExpr
                }
            }
        }
        return nil
    }

    // MARK: - TheorySolver Conformance

    public func pushScope() {
        integerWitness = nil
        integerVarScopes.append(integerVars)
        scopeLimits.append(constraints.count)
        disequalityScopeLimits.append(disequalities.count)
        simplex.pushScope()
    }

    public func popScope() {
        guard let limit = scopeLimits.popLast() else { return }
        integerWitness = nil
        if let variables = integerVarScopes.popLast() { integerVars = variables }
        while constraints.count > limit {
            _ = constraints.popLast()
        }
        if let dLimit = disequalityScopeLimits.popLast() {
            while disequalities.count > dLimit {
                _ = disequalities.popLast()
            }
        }
        if let cLevel = conflictScopeLevel, cLevel > scopeLimits.count {
            isConflicted = false
            conflictExplanation = []
            conflictScopeLevel = nil
        }
        simplex.popScope()
    }

    public func reset() {
        integerVars.removeAll(keepingCapacity: true)
        integerVarScopes.removeAll(keepingCapacity: true)
        integerWitness = nil
        constraints.removeAll(keepingCapacity: true)
        disequalities.removeAll(keepingCapacity: true)
        scopeLimits.removeAll(keepingCapacity: true)
        disequalityScopeLimits.removeAll(keepingCapacity: true)
        isConflicted = false
        conflictExplanation = []
        conflictScopeLevel = nil
        simplex.reset()
    }

    public func propagateDeductions() -> [TheoryDeduction] {
        return simplex.propagateDeductions()
    }

    public func collectSharedTerms() -> [Expr] {
        return simplex.collectSharedTerms()
    }

    public func integerVariableValue(_ expr: Expr) -> BigInt? {
        return integerWitness?[expr]
    }

    // MARK: - Variable Extraction Helper

    private func extractVariables(_ expr: Expr) -> Set<Expr> {
        var result = Set<Expr>()
        func walk(_ e: Expr) {
            if case .variable = e {
                result.insert(e)
            }
            switch e {
            case let .not(inner), let .neg(inner):
                walk(inner)
            case let .and(args), let .or(args), let .add(args), let .mul(args), let .distinct(args):
                for a in args { walk(a) }
            case let .implies(a, b), let .xor(a, b), let .iff(a, b), let .eq(a, b),
                 let .sub(a, b), let .div(a, b), let .mod(a, b),
                 let .lt(a, b), let .le(a, b), let .gt(a, b), let .ge(a, b):
                walk(a); walk(b)
            case let .ite(c, t, el):
                walk(c); walk(t); walk(el)
            case let .apply(_, args, _):
                for a in args { walk(a) }
            default:
                break
            }
        }
        walk(expr)
        return result
    }
}
