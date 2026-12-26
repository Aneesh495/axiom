import Foundation

public struct ReplayedPolyhedronProjection: Equatable, Sendable {
    public let rows: [RationalHalfspace]
    public let certificate: PolyhedralProjectionCertificate
}

/// Canonical detached encoding of a finite synthetic rational projection.
/// No runtime or external solver state participates in the evidence.
public enum PolyhedronEnvelope {
    private static let maximumBytes = 16 * 1024 * 1024

    private struct WireHalfspace: Codable {
        let coefficients: [String]
        let bound: String
        init(_ row: RationalHalfspace) {
            coefficients = row.coefficients.map { $0.description }
            bound = row.bound.description
        }
        func decoded() -> RationalHalfspace? {
            guard let a = PolyhedronEnvelope.rationals(coefficients),
                  let b = PolyhedronEnvelope.rational(bound) else { return nil }
            return RationalHalfspace(a,b)
        }
    }

    private struct WireRow: Codable {
        let halfspace: WireHalfspace
        let weights: [String]
        init(_ row: PolyhedralProjectionRow) {
            halfspace = WireHalfspace(row.halfspace)
            weights = row.weights.map { $0.description }
        }
        func decoded() -> PolyhedralProjectionRow? {
            guard let h = halfspace.decoded(), let w = PolyhedronEnvelope.rationals(weights) else { return nil }
            return PolyhedralProjectionRow(halfspace: h, weights: w)
        }
    }

    private struct WireCertificate: Codable {
        let dimension: Int
        let retained: Int
        let generatedRows: Int
        let stages: [[WireRow]]
        init(_ certificate: PolyhedralProjectionCertificate) {
            dimension = certificate.dimension
            retained = certificate.retained
            generatedRows = certificate.generatedRows
            stages = certificate.stages.map { $0.map(WireRow.init) }
        }
        func decoded() -> PolyhedralProjectionCertificate? {
            guard (0...12).contains(dimension), (0...dimension).contains(retained),
                  stages.count == dimension - retained + 1,
                  (0...1_000_000).contains(generatedRows) else { return nil }
            var result: [[PolyhedralProjectionRow]] = []
            for stage in stages {
                guard stage.count <= 4096 else { return nil }
                var rows: [PolyhedralProjectionRow] = []
                for row in stage {
                    guard let decoded = row.decoded() else { return nil }
                    rows.append(decoded)
                }
                result.append(rows)
            }
            return PolyhedralProjectionCertificate(dimension: dimension, retained: retained,
                                                    stages: result, generatedRows: generatedRows)
        }
    }

    private struct WireEnvelope: Codable {
        let version: Int
        let rows: [WireHalfspace]
        let certificate: WireCertificate
    }

    private static func rational(_ text: String) -> Rational? {
        guard let value = Rational(text), value.description == text else { return nil }
        return value
    }

    private static func rationals(_ strings: [String]) -> [Rational]? {
        var result: [Rational] = []
        for string in strings {
            guard let value = rational(string) else { return nil }
            result.append(value)
        }
        return result
    }

    private static func canonical(_ value: WireEnvelope) -> Data? {
        let encoder = JSONEncoder()
        encoder.outputFormatting = [.sortedKeys, .withoutEscapingSlashes]
        guard let data = try? encoder.encode(value), data.count <= maximumBytes else { return nil }
        return data
    }

    public static func encode(_ rows: [RationalHalfspace],
                              certificate: PolyhedralProjectionCertificate) -> Data? {
        guard PolyhedronStudy.verifyProjection(rows, certificate: certificate) else { return nil }
        return canonical(WireEnvelope(version: 1, rows: rows.map(WireHalfspace.init),
                                      certificate: WireCertificate(certificate)))
    }

    public static func replay(_ data: Data) -> ReplayedPolyhedronProjection? {
        guard data.count <= maximumBytes,
              let document = try? JSONDecoder().decode(WireEnvelope.self, from: data),
              document.version == 1, document.rows.count <= 128,
              canonical(document) == data,
              let certificate = document.certificate.decoded() else { return nil }
        var rows: [RationalHalfspace] = []
        for row in document.rows {
            guard let decoded = row.decoded() else { return nil }
            rows.append(decoded)
        }
        guard PolyhedronStudy.verifyProjection(rows, certificate: certificate) else { return nil }
        return ReplayedPolyhedronProjection(rows: rows, certificate: certificate)
    }
}
