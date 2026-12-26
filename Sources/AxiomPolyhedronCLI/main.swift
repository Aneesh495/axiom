import Foundation
import AxiomCore

func write(_ text: String) {
    FileHandle.standardOutput.write(Data((text + "\n").utf8))
}
func fail(_ reason: String, code: Int32 = 2) -> Never {
    FileHandle.standardError.write(Data((reason + "\n").utf8))
    exit(code)
}
func readInput() -> Data {
    let data = FileHandle.standardInput.readDataToEndOfFile()
    guard data.count <= 16 * 1024 * 1024 else { fail("Input exceeds mathematical study limit") }
    return data
}
func rows(_ data: Data, dimension: Int) -> [RationalHalfspace] {
    guard (0...12).contains(dimension),
          let contents = String(data: data, encoding: .utf8) else { fail("Invalid dimension or text") }
    var result: [RationalHalfspace] = []
    for line in contents.split(whereSeparator: { $0.isNewline }) {
        let parts = line.split(whereSeparator: { $0.isWhitespace })
        if parts.isEmpty { continue }
        guard parts.count == dimension + 1, result.count < 128 else { fail("Invalid halfspace row") }
        let values = parts.compactMap { Rational(String($0)) }
        guard values.count == parts.count else { fail("Expected exact rational coefficients") }
        result.append(RationalHalfspace(Array(values.dropLast()), values.last!))
    }
    return result
}
func format(_ values: [Rational]) -> String { values.map { $0.description }.joined(separator: " ") }
let args = Array(CommandLine.arguments.dropFirst())
guard let mode = args.first else { fail("Usage: axiom-polyhedron solve N | project N K | replay") }
switch mode {
case "solve":
    guard args.count == 2, let dimension = Int(args[1]) else { fail("Expected solve N") }
    let input = rows(readInput(), dimension: dimension)
    let report = PolyhedronStudy.solve(input, dimension: dimension)
    switch report.outcome {
    case .feasible(let model): write("FEASIBLE " + format(model))
    case .infeasible(let weights): write("INFEASIBLE " + format(weights))
    case .unknown: fail("UNKNOWN: finite mathematical bound", code: 3)
    case .invalid: fail("Invalid mathematical domain")
    }
case "project":
    guard args.count == 3, let dimension = Int(args[1]), let retained = Int(args[2]) else {
        fail("Expected project N K")
    }
    let input = rows(readInput(), dimension: dimension)
    switch PolyhedronStudy.project(input, dimension: dimension, retained: retained) {
    case .projected(let proof):
        guard let data = PolyhedronEnvelope.encode(input, certificate: proof) else {
            fail("Projection certificate exceeds mathematical envelope", code: 3)
        }
        FileHandle.standardOutput.write(data)
    case .infeasible(let weights): write("INFEASIBLE " + format(weights))
    case .unknown: fail("UNKNOWN: finite mathematical bound", code: 3)
    case .invalid: fail("Invalid mathematical domain")
    }
case "replay":
    guard args.count == 1 else { fail("Expected replay") }
    guard let result = PolyhedronEnvelope.replay(readInput()) else { fail("Invalid mathematical certificate") }
    write("PROJECTED \(result.certificate.retained) \(result.certificate.projected.count)")
    for row in result.certificate.projected {
        write(format(row.coefficients + [row.bound]))
    }
default:
    fail("Unknown mathematical command")
}
