import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT
import AxiomTheories

/// Unsatisfiable Core result containing the minimal set of contradictory assertions.
public struct UnsatCore: CustomStringConvertible, Sendable {
    /// The subset of asserted expressions responsible for the unsatisfiability
    public let expressions: [Expr]
    /// Whether this core has been proven minimal (no proper subset is unsatisfiable)
    public let isMinimal: Bool

    public init(expressions: [Expr], isMinimal: Bool) {
        self.expressions = expressions
        self.isMinimal = isMinimal
    }

    public var description: String {
        return "(unsat-core \n" + expressions.map { "  " + $0.description }.joined(separator: "\n") + "\n)"
    }
}

/// Replays original input premises through the full SMT solver. Theory
/// explanations are useful internally, but are not necessarily original
/// assertions and cannot themselves certify a user-facing subset.
public final class UnsatCoreExtractor: @unchecked Sendable {
    public init() {}

    public func extractUnsatCore(from assertions: [Expr], minimize: Bool = true) -> UnsatCore? {
        // A returned core is always independently replayed as UNSAT by the
        // same full decision procedure, including Boolean abstraction.
        guard check(assertions) == .unsat else { return nil }
        guard minimize else {
            return UnsatCore(expressions: assertions, isMinimal: assertions.count == 1)
        }

        var core = assertions
        var i = 0
        var certifiedMinimal = true
        while i < core.count {
            var subset = core
            subset.remove(at: i)
            switch check(subset) {
            case .unsat:
                core = subset
            case .sat:
                // By monotonicity, later removals cannot invalidate this SAT
                // witness for the corresponding single-deletion subset.
                i += 1
            case .unknown:
                // Retain a sound UNSAT core but do not certify minimality.
                certifiedMinimal = false
                i += 1
            }
        }
        return UnsatCore(expressions: core, isMinimal: certifiedMinimal)
    }

    private func check(_ premises: [Expr]) -> SMTResult {
        let solver = SMTSolver()
        for premise in premises { _ = solver.assert(premise) }
        return solver.check()
    }
}
