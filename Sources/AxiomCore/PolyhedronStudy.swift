import Foundation

/// A closed rational halfspace a·x <= b in an abstract finite-dimensional space.
public struct RationalHalfspace: Equatable, Sendable {
    public let coefficients: [Rational]
    public let bound: Rational
    public init(_ coefficients: [Rational], _ bound: Rational) {
        self.coefficients = coefficients
        self.bound = bound
    }
}

/// Exact mathematical feasibility outcomes. A bounded computation may decline
/// to decide; it never substitutes a heuristic answer.
public enum PolyhedralOutcome: Equatable, Sendable {
    case feasible([Rational])
    case infeasible([Rational]) // nonnegative combination of original rows
    case unknown
    case invalid
}

public struct PolyhedralReport: Equatable, Sendable {
    public let outcome: PolyhedralOutcome
    public let generatedRows: Int
    public let stageSizes: [Int]
}

public struct PolyhedralProjectionRow: Equatable, Sendable {
    public let halfspace: RationalHalfspace
    public let weights: [Rational]
    public init(halfspace: RationalHalfspace, weights: [Rational]) {
        self.halfspace = halfspace; self.weights = weights
    }
}

public struct PolyhedralProjectionCertificate: Equatable, Sendable {
    public let dimension: Int
    public let retained: Int
    public let stages: [[PolyhedralProjectionRow]]
    public let generatedRows: Int
    public init(dimension: Int, retained: Int, stages: [[PolyhedralProjectionRow]], generatedRows: Int) {
        self.dimension = dimension; self.retained = retained
        self.stages = stages; self.generatedRows = generatedRows
    }
    public var projected: [RationalHalfspace] { stages.last?.map { $0.halfspace } ?? [] }
}

public enum PolyhedralProjectionOutcome: Equatable, Sendable {
    case projected(PolyhedralProjectionCertificate)
    case infeasible([Rational])
    case unknown
    case invalid
}

/// Standalone finite rational elimination study. It has no connection to the
/// program verifier, compiler, actual SMT runtime or external inputs.
public enum PolyhedronStudy {
    private struct Row {
        var a: [Rational]
        var b: Rational
        var witness: [Rational]
    }

    private static func dot(_ a: [Rational], _ b: [Rational]) -> Rational {
        zip(a, b).reduce(Rational.zero) { $0 + $1.0 * $1.1 }
    }

    public static func verifyModel(_ rows: [RationalHalfspace], dimension: Int,
                                   model: [Rational]) -> Bool {
        dimension >= 0 && model.count == dimension &&
            rows.allSatisfy { $0.coefficients.count == dimension &&
                dot($0.coefficients, model) <= $0.bound }
    }

    /// Farkas witness: a nonnegative combination with zero coefficients and
    /// a strictly negative bound. This verification does not call elimination.
    public static func verifyContradiction(_ rows: [RationalHalfspace],
                                           dimension: Int, weights: [Rational]) -> Bool {
        guard dimension >= 0, weights.count == rows.count,
              weights.allSatisfy({ $0 >= .zero }),
              rows.allSatisfy({ $0.coefficients.count == dimension }) else { return false }
        let totalBound = dot(rows.map { $0.bound }, weights)
        guard totalBound < .zero else { return false }
        for j in 0..<dimension {
            if !dot(rows.map { $0.coefficients[j] }, weights).isZero { return false }
        }
        return true
    }

    // Positive rescaling keeps inequalities and their witnesses equivalent.
    // For identical normalized left sides, only the tightest bound matters.
    private static func normalized(_ input: [Row]) -> ([Row], [Rational]?) {
        var tight: [[Rational]: Row] = [:]
        for var row in input {
            guard let pivot = row.a.first(where: { !$0.isZero }) else {
                if row.b < .zero { return ([], row.witness) }
                continue
            }
            let scale = pivot.absoluteValue
            row.a = row.a.map { $0 / scale }
            row.b = row.b / scale
            row.witness = row.witness.map { $0 / scale }
            if let previous = tight[row.a], previous.b <= row.b { continue }
            tight[row.a] = row
        }
        return (tight.values.sorted { $0.a.lexicographicallyPrecedes($1.a) }, nil)
    }

    private static func initialRows(_ rows: [RationalHalfspace]) -> [Row] {
        var initial: [Row] = []
        for (i, row) in rows.enumerated() {
            var weights = Array(repeating: Rational.zero, count: rows.count)
            weights[i] = .one
            initial.append(Row(a: row.coefficients, b: row.bound, witness: weights))
        }
        return initial
    }

    private static func eliminate(_ current: [Row], count: Int, work: inout Int,
                                  workLimit: Int, rowLimit: Int) -> [Row]? {
            let positive = current.filter { $0.a[count - 1] > .zero }
            let negative = current.filter { $0.a[count - 1] < .zero }
            var generated: [Row] = []
            for row in current where row.a[count - 1].isZero {
                guard work < workLimit, generated.count < rowLimit else {
                    return nil
                }
                generated.append(Row(a: Array(row.a.dropLast()), b: row.b, witness: row.witness))
                work += 1
            }
            for upper in positive {
                for lower in negative {
                    guard work < workLimit, generated.count < rowLimit else {
                        return nil
                    }
                    let u = -lower.a[count - 1]
                    let l = upper.a[count - 1]
                    let coefficients = zip(upper.a.dropLast(), lower.a.dropLast()).map {
                        $0.0 * u + $0.1 * l
                    }
                    let witness = zip(upper.witness, lower.witness).map {
                        $0.0 * u + $0.1 * l
                    }
                    generated.append(Row(a: coefficients, b: upper.b * u + lower.b * l,
                                         witness: witness))
                    work += 1
                }
            }
            return generated
    }

    public static func solve(_ rows: [RationalHalfspace], dimension: Int,
                             workLimit: Int = 100_000, rowLimit: Int = 4096) -> PolyhedralReport {
        func result(_ outcome: PolyhedralOutcome, _ work: Int, _ stages: [Int]) -> PolyhedralReport {
            PolyhedralReport(outcome: outcome, generatedRows: work, stageSizes: stages)
        }
        guard (0...12).contains(dimension), rows.count <= 128,
              (0...1_000_000).contains(workLimit), (1...4096).contains(rowLimit),
              rows.allSatisfy({ $0.coefficients.count == dimension }) else {
            return result(.invalid, 0, [])
        }
        let initial = initialRows(rows)
        var (current, conflict) = normalized(initial)
        if let conflict {
            return result(verifyContradiction(rows, dimension: dimension, weights: conflict)
                          ? .infeasible(conflict) : .unknown, 0, [])
        }
        var stages: [[Row]] = []
        var sizes = [current.count]
        var work = 0
        if current.count > rowLimit { return result(.unknown, work, sizes) }
        var count = dimension
        while count > 0 {
            stages.append(current)
            guard let generated = eliminate(current, count: count, work: &work,
                                            workLimit: workLimit, rowLimit: rowLimit) else {
                return result(.unknown, work, sizes)
            }
            (current, conflict) = normalized(generated)
            sizes.append(current.count)
            if let conflict {
                return result(verifyContradiction(rows, dimension: dimension, weights: conflict)
                              ? .infeasible(conflict) : .unknown, work, sizes)
            }
            count -= 1
        }

        // Construct a point by lifting the projected space one coordinate at
        // a time. Closed rational intervals have an exact rational choice.
        var model: [Rational] = []
        for stage in stages.reversed() {
            var lower: Rational? = nil
            var upper: Rational? = nil
            for row in stage {
                guard let coefficient = row.a.last else { return result(.unknown, work, sizes) }
                let residual = row.b - dot(Array(row.a.dropLast()), model)
                if coefficient.isZero {
                    if residual < .zero { return result(.unknown, work, sizes) }
                } else {
                    let bound = residual / coefficient
                    if coefficient > .zero {
                        upper = upper.map { min($0, bound) } ?? bound
                    } else {
                        lower = lower.map { max($0, bound) } ?? bound
                    }
                }
            }
            if let lower, let upper {
                guard lower <= upper else { return result(.unknown, work, sizes) }
                model.append((lower + upper) / Rational(2))
            } else {
                model.append(lower ?? upper ?? .zero)
            }
        }
        guard verifyModel(rows, dimension: dimension, model: model) else {
            return result(.unknown, work, sizes)
        }
        return result(.feasible(model), work, sizes)
    }

    /// Retain the leading coordinates and eliminate the trailing ones. A
    /// projected certificate asserts exact projection, not necessarily nonempty
    /// feasibility of the retained system.
    public static func project(_ rows: [RationalHalfspace], dimension: Int,
                               retained: Int, workLimit: Int = 100_000,
                               rowLimit: Int = 4096) -> PolyhedralProjectionOutcome {
        guard (0...12).contains(dimension), (0...dimension).contains(retained),
              rows.count <= 128, (0...1_000_000).contains(workLimit),
              (1...4096).contains(rowLimit),
              rows.allSatisfy({ $0.coefficients.count == dimension }) else { return .invalid }
        var (current, conflict) = normalized(initialRows(rows))
        var allStages: [[PolyhedralProjectionRow]] = []
        var work = 0
        var count = dimension
        while true {
            if let conflict {
                return verifyContradiction(rows, dimension: dimension, weights: conflict)
                    ? .infeasible(conflict) : .unknown
            }
            if current.count > rowLimit { return .unknown }
            allStages.append(current.map {
                PolyhedralProjectionRow(halfspace: RationalHalfspace($0.a, $0.b), weights: $0.witness)
            })
            if count == retained { break }
            guard let generated = eliminate(current, count: count, work: &work,
                                            workLimit: workLimit, rowLimit: rowLimit) else { return .unknown }
            (current, conflict) = normalized(generated)
            count -= 1
        }
        let certificate = PolyhedralProjectionCertificate(dimension: dimension, retained: retained,
                                                          stages: allStages, generatedRows: work)
        return .projected(certificate)
    }

    /// Independent canonical halfspace reduction. It does not use Row,
    /// provenance, the generator's normalization or elimination routine.
    private static func canonicalHalfspaces(_ input: [RationalHalfspace]) -> [RationalHalfspace]? {
        var byLeft: [[Rational]: Rational] = [:]
        for row in input {
            let nonzero = row.coefficients.filter { !$0.isZero }
            if nonzero.isEmpty {
                if row.bound < .zero { return nil }
                continue
            }
            let positiveScale = nonzero[0] < .zero ? -nonzero[0] : nonzero[0]
            let a = row.coefficients.map { $0 / positiveScale }
            let b = row.bound / positiveScale
            byLeft[a] = min(byLeft[a] ?? b, b)
        }
        return byLeft.keys.sorted { $0.lexicographicallyPrecedes($1) }.map {
            RationalHalfspace($0, byLeft[$0]!)
        }
    }

    /// Replay full finite elimination completeness and every nonnegative
    /// original-row witness. A supported projection must enumerate the entire
    /// pair set at every stage, not merely exhibit some implied inequalities.
    public static func verifyProjection(_ rows: [RationalHalfspace],
                                        certificate: PolyhedralProjectionCertificate) -> Bool {
        let dimension = certificate.dimension, retained = certificate.retained
        guard (0...12).contains(dimension), (0...dimension).contains(retained),
              rows.count <= 128, rows.allSatisfy({ $0.coefficients.count == dimension }),
              certificate.stages.count == dimension - retained + 1,
              (0...1_000_000).contains(certificate.generatedRows),
              let initial = canonicalHalfspaces(rows) else { return false }
        var expected = initial
        var work = 0
        for (index, stage) in certificate.stages.enumerated() {
            let dim = dimension - index
            guard stage.count <= 4096, stage.map({ $0.halfspace }) == expected else { return false }
            for row in stage {
                let a = row.halfspace.coefficients, weights = row.weights
                guard a.count == dim, weights.count == rows.count,
                      weights.allSatisfy({ $0 >= .zero }),
                      dot(rows.map { $0.bound }, weights) == row.halfspace.bound else { return false }
                for j in 0..<dimension {
                    let value = dot(rows.map { $0.coefficients[j] }, weights)
                    if value != (j < dim ? a[j] : .zero) { return false }
                }
            }
            if dim == retained { break }
            var raw: [RationalHalfspace] = []
            for p in expected {
                let a = p.coefficients[dim - 1]
                if a.isZero {
                    if raw.count == 4096 { return false }
                    raw.append(RationalHalfspace(Array(p.coefficients.dropLast()), p.bound))
                } else if a > .zero {
                    for q in expected {
                        let b = q.coefficients[dim - 1]
                        guard b < .zero else { continue }
                        if raw.count == 4096 { return false }
                        let left = (0..<(dim - 1)).map { j in
                            p.coefficients[j] / a - q.coefficients[j] / b
                        }
                        raw.append(RationalHalfspace(left, p.bound / a - q.bound / b))
                    }
                }
            }
            work += raw.count
            if work > 1_000_000 { return false }
            guard let canonical = canonicalHalfspaces(raw) else { return false }
            expected = canonical
        }
        return work == certificate.generatedRows
    }

}
