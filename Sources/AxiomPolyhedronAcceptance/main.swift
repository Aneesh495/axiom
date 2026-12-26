import Foundation
import AxiomCore

let box = [RationalHalfspace([-1,0],0), RationalHalfspace([1,0],2),
           RationalHalfspace([0,-1],0), RationalHalfspace([0,1],2)]
var checked = 0
for a in -2...2 {
    for b in -2...2 {
        for c in -2...2 {
            let rows = box + [RationalHalfspace([Rational(a),Rational(b)],Rational(c))]
            switch PolyhedronStudy.project(rows, dimension: 2, retained: 1) {
            case .projected(let proof):
                precondition(PolyhedronStudy.verifyProjection(rows, certificate: proof))
                guard let data = PolyhedronEnvelope.encode(rows, certificate: proof),
                      let replay = PolyhedronEnvelope.replay(data) else { fatalError("Missing exact projection") }
                precondition(replay.certificate == proof)
                for i in 0...8 {
                    let x = Rational(i) / Rational(4)
                    let expected = Rational(a)*x + Rational(min(0,2*b)) <= Rational(c)
                    precondition(PolyhedronStudy.verifyModel(proof.projected, dimension: 1, model: [x]) == expected)
                    checked += 1
                }
                precondition(PolyhedronEnvelope.replay(data + Data([32])) == nil)
            case .infeasible(let weights):
                precondition(PolyhedronStudy.verifyContradiction(rows, dimension: 2, weights: weights))
                checked += 1
            default: fatalError("Unexpected unknown")
            }
        }
    }
}
var input: [RationalHalfspace] = []
for i in 1...24 {
    input.append(RationalHalfspace([Rational(i),0,1],Rational(i+100)))
    input.append(RationalHalfspace([0,Rational(i),-1],Rational(i+100)))
}
guard case .projected(let proof) = PolyhedronStudy.project(input, dimension: 3, retained: 2,
                                                          workLimit: 576, rowLimit: 576) else {
    fatalError("Expected 576 generated pairs")
}
precondition(proof.generatedRows == 576)
precondition(PolyhedronStudy.verifyProjection(input, certificate: proof))
precondition(PolyhedronStudy.project(input, dimension: 3, retained: 2,
                                     workLimit: 575, rowLimit: 576) == .unknown)
precondition(PolyhedronStudy.project(input, dimension: 3, retained: 2,
                                     workLimit: 576, rowLimit: 575) == .unknown)
print("Native isolated polyhedral acceptance: \(checked) exact membership/contradiction controls, 576-pair boundary")
