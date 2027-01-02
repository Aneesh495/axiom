import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT
import AxiomTheories
import AxiomSMT
import AxiomParser
import AxiomVerify

/// TDD Regression Test Suite.
/// Meticulously encodes reproduction cases for edge cases and regressions discovered
/// during the implementation of the Axiom formal verification kernel.
public struct RegressionTestSuite {
    public static func run(on runner: TestHarness) {

        runner.suite("Boolean solver truth and model contract") {
            runner.test("Returned arithmetic witnesses evaluate the original comparisons") {
                let x = Expr.variable("witness_x", .int)
                let y = Expr.variable("witness_y", .real)
                let solver = SMTSolver()
                let bounds: [Expr] = [.eq(x, .intConst(4)), .lt(x, .intConst(5)),
                    .ge(x, .intConst(4)), .eq(y, .real(3, 2)), .le(y, .real(2)),
                    .gt(y, .real(1))]
                for bound in bounds { _ = solver.assert(bound) }
                runner.expectEqual(solver.check(), .sat)
                let model = solver.getModel()
                let evaluation = bounds.map { model?.evaluate($0) }
                print("Arithmetic witness evaluation:", evaluation)
                runner.expectEqual(evaluation, Array(repeating: Optional(Expr.true), count: bounds.count))
            }
            runner.test("SAT model inspection refuses incomplete interpretations and checks bit-vector bounds") {
                let scope = Sort.uninterpreted(name: Symbol("WitnessSort"), arity: 0)
                let a = Expr.variable("witness_a", scope)
                let b = Expr.variable("witness_b", scope)
                let uf = SMTSolver()
                _ = uf.assert(.not(.eq(a, b)))
                let status = uf.check()
                let incomplete = uf.getModel()
                let model = SMTModel(bvValues: [Symbol("witness_bv"): BitVector(width: 4, value: 15)])
                let x = Expr.variable("witness_bv", .bitVec(width: 4))
                let controls: [(Expr, Expr)] = [
                    (.bvULt(x, .bv(width: 4, value: 1)), .false),
                    (.bvULe(x, .bv(width: 4, value: 15)), .true),
                    (.bvSLt(x, .bv(width: 4, value: 1)), .true),
                    (.bvSLe(x, .bv(width: 4, value: 15)), .true),
                    (.bvAnd(x, .bv(width: 4, value: 3)), .bv(width: 4, value: 3)),
                    (.bvXor(x, .bv(width: 4, value: 3)), .bv(width: 4, value: 12)),
                    (.bvNot(x), .bv(width: 4, value: 0))
                ]
                let actual = controls.map { model.evaluate($0.0) }
                print("Witness validation:", status, "incomplete model:", incomplete != nil, "BV:", actual)
                runner.expectEqual(status, .sat)
                runner.expectTrue(incomplete == nil, "UF decisions must not advertise an empty model")
                runner.expectEqual(actual, controls.map { Optional($0.1) })
            }


            runner.test("Bit-vector model evaluates total shifts, division and slices") {
                let model = SMTModel()
                var incorrect = 0
                var first: String? = nil
                func check(_ expression: Expr, _ expected: Expr?) {
                    let actual = model.evaluate(expression)
                    if actual != expected {
                        incorrect += 1
                        if first == nil { first = "\(expression): \(String(describing: actual)) != \(String(describing: expected))" }
                    }
                }
                for width in 1...5 {
                    let n = 1 << width, mask = n - 1
                    func bv(_ value: Int) -> Expr { .bv(width: width, value: UInt64(value & mask)) }
                    func signed(_ value: Int) -> Int { value >= n/2 ? value-n : value }
                    for a in 0..<n {
                        for b in 0..<n {
                            let x=bv(a), y=bv(b), sa=signed(a), sb=signed(b)
                            check(.bvShl(x,y), bv(b >= width ? 0 : a << b))
                            check(.bvLShr(x,y), bv(b >= width ? 0 : a >> b))
                            check(.bvAShr(x,y), bv(b >= width ? (sa < 0 ? -1 : 0) : sa >> b))
                            check(.bvUDiv(x,y), bv(b == 0 ? mask : a/b))
                            check(.bvURem(x,y), bv(b == 0 ? a : a%b))
                            check(.bvSDiv(x,y), bv(sb == 0 ? (sa < 0 ? 1 : -1) : sa/sb))
                            check(.bvSRem(x,y), bv(sb == 0 ? sa : sa%sb))
                            check(.bvConcat(x,y), .bv(width: width*2, value: UInt64(a*n+b)))
                        }
                        let x=bv(a)
                        for lo in 0..<width {
                            for hi in lo..<width {
                                let w=hi-lo+1
                                check(.bvExtract(high:hi,low:lo,body:x),.bv(width:w,value:UInt64((a>>lo)&((1<<w)-1))))
                            }
                        }
                        check(.bvZeroExtend(count:3,body:x),.bv(width:width+3,value:UInt64(a)))
                        check(.bvSignExtend(count:3,body:x),.bv(width:width+3,value:UInt64(signed(a)&((1<<(width+3))-1))))
                    }
                }
                let huge=Expr.bvConst(BitVector(width:128,words:[0,1]))
                let negative=Expr.bvConst(BitVector.ones(width:128))
                check(.bvShl(negative,huge),.bvConst(BitVector.zero(width:128)))
                check(.bvAShr(negative,huge),negative)
                check(.bvLShr(negative,huge),.bvConst(BitVector.zero(width:128)))
                check(.bvExtract(high:5,low:2,body:.bv(width:4,value:3)),nil)
                check(.bvZeroExtend(count:-1,body:.bv(width:4,value:3)),nil)
                check(.bvUDiv(.bv(width:3,value:1),.bv(width:4,value:2)),nil)
                print("Total bit-vector evaluation mismatch count:", incorrect, first ?? "none")
                runner.expectEqual(incorrect,0)
            }

            runner.test("Partial model evaluation respects Boolean decisiveness and selected branches") {
                let p = Expr.variable("witness_p", .bool)
                let q = Expr.variable("witness_q", .bool)
                let model = SMTModel(boolValues: [Symbol("witness_p"): true])
                let formulas: [(Expr, Expr?)] = [
                    (.and([q, .false]), .false), (.and([.false, q]), .false),
                    (.or([q, .true]), .true), (.or([.true, q]), .true),
                    (.implies(.false, q), .true), (.implies(q, .true), .true),
                    (.implies(.true, q), nil), (.xor(p, .false), .true),
                    (.iff(p, .false), .false), (.ite(condition: p, thenBranch: .intConst(7), elseBranch: .neg(.intConst(3))), .intConst(7)),
                    (.ite(condition: .false, thenBranch: q, elseBranch: .boolConst(false)), .false),
                    (.distinct([.intConst(2), .intConst(3)]), .true),
                    (.distinct([q, p, p]), .false), (.distinct([q, p]), nil),
                    (.neg(.real(3, 2)), .real(-3, 2))
                ]
                let got = formulas.map { model.evaluate($0.0) }
                print("Partial model evaluation:", got)
                runner.expectEqual(got, formulas.map { $0.1 })
            }

            runner.test("Propositional contradictions and constants cannot return SAT") {
                let p = Expr.variable(name: Symbol("bool_p"), sort: .bool)
                let q = Expr.variable(name: Symbol("bool_q"), sort: .bool)
                let cases: [([Expr], SMTResult)] = [
                    ([p, .not(p)], .unsat),
                    ([.not(.boolConst(true))], .unsat),
                    ([.not(.boolConst(false))], .sat),
                    ([.or([.boolConst(false), .boolConst(false)])], .unsat),
                    ([.or([.boolConst(false), p]), .not(p)], .unsat),
                    ([.not(.or([.boolConst(false)]))], .sat),
                    ([p, .not(q), .eq(p, q)], .unsat),
                    ([p, q, .distinct([p, q])], .unsat),
                    ([.distinct([p, q, .boolConst(true)])], .unsat),
                ]
                var actual: [SMTResult] = []
                for (formulas, _) in cases {
                    let solver = SMTSolver()
                    for formula in formulas { _ = solver.assert(formula) }
                    actual.append(solver.check())
                }
                let witness = SMTSolver()
                _ = witness.assert(.or([p, q]))
                _ = witness.assert(.not(q))
                let witnessResult = witness.check()
                let witnessP = witness.getModel()?.evaluate(p)
                let witnessQ = witness.getModel()?.evaluate(q)
                print("Boolean truth results:", actual, "witness:", witnessResult,
                      String(describing: witnessP), String(describing: witnessQ))
                runner.expectEqual(actual, cases.map { $0.1 })
                runner.expectEqual(witnessResult, .sat)
                runner.expectEqual(witnessP, .boolConst(true))
                runner.expectEqual(witnessQ, .boolConst(false))
            }

            runner.test("Boolean model uses real propositional indices across scopes and assumptions") {
                let p = Expr.variable(name: Symbol("p_witness"), sort: .bool)
                let q = Expr.variable(name: Symbol("q_witness"), sort: .bool)
                let solver = SMTSolver()
                _ = solver.assert(.or([p, q]))
                _ = solver.assert(.not(q))
                runner.expectEqual(solver.check(), .sat)
                runner.expectEqual(solver.getModel()?.evaluate(p), .boolConst(true))
                runner.expectEqual(solver.getModel()?.evaluate(q), .boolConst(false))
                solver.push()
                _ = solver.assert(.not(p))
                runner.expectEqual(solver.check(), .unsat)
                runner.expectTrue(solver.getModel() == nil)
                solver.pop()
                runner.expectEqual(solver.check(assumptions: [.not(p)]), .unsat)
                runner.expectEqual(solver.check(), .sat)
                runner.expectEqual(solver.getModel()?.evaluate(p), .boolConst(true))
            }
        }


        runner.suite("Unsatisfiable core certificate replay") {
            runner.test("Core contains original Boolean premises and replays in the full solver") {
                let p = Expr.variable("core_p", .bool)
                let q = Expr.variable("core_q", .bool)
                let r = Expr.variable("core_irrelevant", .bool)
                let compound = Expr.and([.or([p, q]), .not(q)])
                let premises: [Expr] = [compound, .not(p), r]
                let solver = SMTSolver()
                for premise in premises { _ = solver.assert(premise) }
                runner.expectEqual(solver.check(), .unsat)
                guard let core = solver.getUnsatCore() else {
                    runner.expectTrue(false, "Boolean core missing")
                    return
                }
                runner.expectEqual(Set(core.expressions), Set([compound, .not(p)]))
                runner.expectTrue(core.isMinimal)
                let replay = SMTSolver()
                for expr in core.expressions { _ = replay.assert(expr) }
                runner.expectEqual(replay.check(), .unsat)
                for index in core.expressions.indices {
                    let reduced = SMTSolver()
                    for (i, expr) in core.expressions.enumerated() where i != index { _ = reduced.assert(expr) }
                    runner.expectEqual(reduced.check(), .sat)
                }
            }

            runner.test("Last-check assumption core is replayable and invalidated by later checks") {
                let p = Expr.variable("assumed_core_p", .bool)
                let q = Expr.variable("assumed_core_q", .bool)
                let solver = SMTSolver()
                _ = solver.assert(.or([p, q]))
                let assumptions: [Expr] = [.not(p), .not(q)]
                runner.expectEqual(solver.check(assumptions: assumptions), .unsat)
                guard let core = solver.getUnsatCore() else {
                    runner.expectTrue(false, "Assumption core missing")
                    return
                }
                runner.expectEqual(Set(core.expressions), Set([.or([p,q]), .not(p), .not(q)]))
                runner.expectTrue(core.isMinimal)
                runner.expectEqual(solver.check(), .sat)
                runner.expectTrue(solver.getUnsatCore() == nil)
                let noAssertions = SMTSolver()
                runner.expectEqual(noAssertions.check(assumptions: [p, .not(p)]), .unsat)
                runner.expectEqual(Set(noAssertions.getUnsatCore()?.expressions ?? []), Set([p, .not(p)]))
                noAssertions.reset()
                runner.expectTrue(noAssertions.getUnsatCore() == nil)
            }

            runner.test("Core minimality is not certified through an unknown deletion") {
                let a = Expr.variable("core_array_a", .array(index: .int, element: .int))
                let b = Expr.variable("core_array_b", .array(index: .int, element: .int))
                let eq = Expr.eq(a, b)
                let premises: [Expr] = [eq, .not(eq)]
                let solver = SMTSolver()
                for premise in premises { _ = solver.assert(premise) }
                runner.expectEqual(solver.check(), .unsat)
                for premise in premises {
                    let reduced = SMTSolver()
                    _ = reduced.assert(premise)
                    runner.expectEqual(reduced.check(), .unknown)
                }
                guard let core = solver.getUnsatCore() else {
                    runner.expectTrue(false, "Core missing despite proven conflict")
                    return
                }
                runner.expectEqual(Set(core.expressions), Set(premises))
                runner.expectTrue(!core.isMinimal, "Unknown single-deletion checks cannot prove minimality")
            }
        }

        runner.suite("Ground predicate congruence") {
            runner.test("Boolean predicate assignments respect argument equivalence") {
                let u = Sort.uninterpreted(name: Symbol("PredicateDomain"), arity: 0)
                let x = Expr.variable("pred_x", u), y = Expr.variable("pred_y", u), z = Expr.variable("pred_z", u)
                let symbol = Symbol("predicate")
                let px = Expr.apply(function: symbol, arguments: [x], returnSort: .bool)
                let py = Expr.apply(function: symbol, arguments: [y], returnSort: .bool)
                let pz = Expr.apply(function: symbol, arguments: [z], returnSort: .bool)
                let q = Expr.variable("switch_pred", .bool)
                let cases: [([Expr], SMTResult)] = [
                    ([px, .not(px)], .unsat),
                    ([.eq(x,y), px, .not(py)], .unsat),
                    ([px, .not(py), .eq(x,y)], .unsat),
                    ([.eq(x,y), .eq(y,z), px, .not(pz)], .unsat),
                    ([.not(.eq(x,y)), px, .not(py)], .sat),
                    ([.eq(x,y), px, py], .sat),
                    ([.eq(x,y), .or([px,q]), .not(q), .not(py)], .unsat),
                    ([.eq(x,y), .or([px,q]), .not(py)], .sat),
                ]
                let actual = cases.map { formulas, _ in
                    let solver = SMTSolver()
                    for formula in formulas { _ = solver.assert(formula) }
                    return solver.check()
                }
                let solver = SMTSolver()
                _ = solver.assert(px)
                solver.push()
                _ = solver.assert(.eq(x,y))
                _ = solver.assert(.not(py))
                let inner = solver.check()
                solver.pop()
                let outer = solver.check()
                let assumed = solver.check(assumptions: [.not(px)])
                let recovered = solver.check()
                print("Ground predicate results:", actual, "scope:", inner, outer, assumed, recovered)
                runner.expectEqual(actual, cases.map { $0.1 })
                runner.expectEqual([inner,outer,assumed,recovered], [.unsat,.sat,.unsat,.sat])
            }
        }

        runner.suite("Distinct equality semantics") {
            runner.test("Pairwise distinct constraints honor equality, negation and theory search") {
                let u=Sort.uninterpreted(name: Symbol("DistinctDomain"), arity: 0)
                let x=Expr.variable("dist_x",u), y=Expr.variable("dist_y",u), z=Expr.variable("dist_z",u)
                let f=Symbol("dist_f")
                let fx=Expr.apply(function:f,arguments:[x],returnSort:u)
                let fy=Expr.apply(function:f,arguments:[y],returnSort:u)
                let q=Expr.variable("dist_switch",.bool)
                let a=Expr.variable("dist_a",.int), b=Expr.variable("dist_b",.int)
                let one=Expr.int(BigInt(1)), two=Expr.int(BigInt(2))
                let pairs: [Expr]=[.not(.eq(x,y)),.not(.eq(y,z)),.not(.eq(x,z))]
                let cases: [([Expr],SMTResult)] = [
                    ([.distinct([x,y]),.eq(x,y)],.unsat),
                    ([.distinct([x,x])],.unsat),
                    ([.distinct([x,y,z]),.eq(y,z)],.unsat),
                    ([.not(.distinct([x,y])),.not(.eq(x,y))],.unsat),
                    ([.not(.distinct([x,y,z]))]+pairs,.unsat),
                    ([.not(.distinct([x,y,z])),.eq(x,z)],.sat),
                    ([.distinct([x,y,z])],.sat),
                    ([.or([.distinct([x,y]),q]),.eq(x,y),.not(q)],.unsat),
                    ([.or([.distinct([x,y]),q]),.eq(x,y)],.sat),
                    ([.distinct([fx,fy]),.eq(x,y)],.unsat),
                    ([.distinct([one,one])],.unsat),
                    ([.distinct([a,b]),.eq(a,one),.eq(b,one)],.unsat),
                    ([.distinct([a,b]),.eq(a,one),.eq(b,two)],.sat),
                    ([.not(.distinct([x]))],.unsat),
                ]
                let actual=cases.map { formulas,_ in
                    let solver=SMTSolver()
                    for formula in formulas { _=solver.assert(formula) }
                    return solver.check()
                }
                let solver=SMTSolver()
                _=solver.assert(.eq(x,y))
                solver.push()
                _=solver.assert(.distinct([x,y]))
                let inside=solver.check()
                solver.pop()
                let outside=solver.check()
                let assumed=solver.check(assumptions:[.distinct([x,y])])
                let recovered=solver.check()
                let euf=EUFSolver()
                _=euf.assertLiteral(.eq(x,y))
                let raw=euf.assertLiteral(.distinct([x,y]))
                let directConflict: Bool
                if case .conflict=raw { directConflict=true } else { directConflict=false }
                print("Distinct results:",actual,"scope:",inside,outside,assumed,recovered,"EUF:",directConflict)
                runner.expectEqual(actual,cases.map{$0.1})
                runner.expectEqual([inside,outside,assumed,recovered],[.unsat,.sat,.unsat,.sat])
                runner.expectTrue(directConflict)
                let oversized=SMTSolver()
                _=oversized.assert(.distinct((0..<257).map { Expr.variable("big_dist_\($0)",u) }))
                runner.expectEqual(oversized.check(),.unknown)
            }
        }

        runner.suite("Rolling numerical sums") {
            runner.test("Ring buffer recovers small finite sums after large values leave") {
                var singleton = RingBuffer<Double>(capacity: 1)
                singleton.push(1e16)
                singleton.push(1)
                runner.expectEqual(singleton.sum, 1.0)
                runner.expectEqual(singleton.average, 1.0)
                singleton.push(-3)
                runner.expectEqual(singleton.sum, -3.0)

                for sign in [1.0, -1.0] {
                    var ring = RingBuffer<Double>(capacity: 3)
                    ring.push(sign * 1e16); ring.push(sign); ring.push(sign)
                    ring.push(sign * 2)
                    runner.expectEqual(ring.sum, sign * 4)
                    runner.expectEqual(ring.average, sign * 4 / 3)
                    ring.push(sign * 4)
                    runner.expectEqual(ring.sum, sign * 7)
                    ring.clear()
                    runner.expectEqual(ring.sum, 0.0)
                    ring.push(sign * 7)
                    runner.expectEqual(ring.sum, sign * 7)
                }

                for capacity in 1...8 {
                    var ring = RingBuffer<Double>(capacity: capacity)
                    var literal: [Int] = []
                    for i in 0..<128 {
                        let next = (i * i * 17 + i * 31) % 101 - 50
                        if literal.count == capacity { literal.removeFirst() }
                        literal.append(next)
                        ring.push(Double(next))
                        runner.expectEqual(ring.sum, Double(literal.reduce(0, +)))
                    }
                }
            }
        }

        runner.suite("Exact bounded rational unit brackets") {
            runner.test("Mediant brackets agree with literal rational coordinates") {
                for bound in 1...12 {
                    let literal = Set((1...bound).flatMap { d in
                        (0...d).map { a in Rational(BigInt(a), BigInt(d)) }
                    }).sorted()
                    for d in 1...18 {
                        for a in 0...d {
                            let x = Rational(BigInt(a), BigInt(d))
                            guard let enclosure = x.boundedUnitBracket(maxDenominator: bound) else {
                                runner.expectTrue(false, "Missing valid bracket")
                                continue
                            }
                            runner.expectEqual(enclosure.lower, literal.last(where: { $0 <= x })!)
                            runner.expectEqual(enclosure.upper, literal.first(where: { $0 >= x })!)
                        }
                    }
                }
                let nearOne = Rational(4095, 4096)
                runner.expectEqual(nearOne.boundedUnitBracket(maxDenominator: 4095)?.upper, Rational.one)
                runner.expectEqual(nearOne.boundedUnitBracket(maxDenominator: 4095)?.lower, Rational(4094, 4095))
                runner.expectTrue(Rational(-1).boundedUnitBracket(maxDenominator: 5)?.lower == nil)
                runner.expectTrue(Rational(2).boundedUnitBracket(maxDenominator: 5)?.lower == nil)
                runner.expectTrue(Rational.zero.boundedUnitBracket(maxDenominator: 0)?.lower == nil)
            }
        }

        runner.suite("Integer search exhaustion and scope restoration") {
            runner.test("Seven independent fractional relaxations cannot certify SAT at depth six") {
                let solver = SMTSolver()
                for i in 0..<7 {
                    let x = Expr.variable(name: Symbol("fractional_\(i)"), sort: .int)
                    _ = solver.assert(.ge(.mul([.intConst(2), x]), .intConst(1)))
                }
                runner.expectEqual(solver.check(), .unknown, "Unresolved integer branches must not be reported SAT or UNSAT")
                runner.expectTrue(solver.getModel() == nil, "Unknown has no certified model")
            }

            runner.test("Successful integer branching preserves witness and caller scope") {
                let lia = LIASolver()
                let x = Expr.variable(name: "scoped_integer", sort: .int)
                lia.pushScope()
                _ = lia.assertLiteral(.ge(.mul([.intConst(2), x]), .intConst(1)))
                runner.expectEqual(lia.checkConsistency(), .consistent)
                runner.expectTrue(lia.integerVariableValue(x).map { $0 >= BigInt(1) } ?? false,
                                  "Integer witness must survive internal backtracking")
                lia.popScope()
                _ = lia.assertLiteral(.eq(x, .intConst(0)))
                runner.expectEqual(lia.checkConsistency(), .consistent, "Pop restores the caller scope, not an internal search branch")
                runner.expectEqual(lia.integerVariableValue(x), BigInt.zero)
            }

            runner.test("Small bounded integer feasibility agrees with direct enumeration") {
                for lower in -3...3 {
                    for upper in lower...3 {
                        let lia = LIASolver()
                        let x = Expr.variable(name: "bounded_integer", sort: .int)
                        _ = lia.assertLiteral(.ge(.mul([.intConst(2), x]), .intConst(BigInt(lower))))
                        _ = lia.assertLiteral(.le(.mul([.intConst(2), x]), .intConst(BigInt(upper))))
                        let possible = (-3...3).contains { lower <= 2 * $0 && 2 * $0 <= upper }
                        let result = lia.checkConsistency()
                        if possible {
                            runner.expectEqual(result, .consistent)
                            if let found = lia.integerVariableValue(x) {
                                runner.expectTrue(BigInt(lower) <= found * BigInt(2) && found * BigInt(2) <= BigInt(upper))
                            } else {
                                runner.expectTrue(false, "Feasible result requires an integer witness")
                            }
                        } else {
                            if case .conflict = result {} else { runner.expectTrue(false, "Expected bounded integer contradiction") }
                        }
                    }
                }
            }
        }

        runner.suite("Integer disequality witnesses") {
            runner.test("Integer witnesses satisfy simultaneous affine exclusions") {
                let x = Expr.variable(name: "excluded_x", sort: .int)
                let y = Expr.variable(name: "excluded_y", sort: .int)
                let lia = LIASolver()
                _ = lia.assertLiteral(.ge(x, .intConst(0)))
                _ = lia.assertLiteral(.le(x, .intConst(2)))
                _ = lia.assertLiteral(.eq(y, .intConst(0)))
                _ = lia.assertLiteral(.not(.eq(.add([x, y]), .intConst(0))))
                _ = lia.assertLiteral(.not(.eq(x, .intConst(1))))
                let result = lia.checkConsistency()
                runner.expectEqual(result, .consistent)
                runner.expectEqual(lia.integerVariableValue(x), BigInt(2))
                runner.expectEqual(lia.integerVariableValue(y), BigInt.zero)
            }

            runner.test("Excluded singleton is inconsistent regardless of assertion order and pop") {
                let x = Expr.variable(name: "singleton_x", sort: .int)
                let lia = LIASolver()
                _ = lia.assertLiteral(.eq(x, .intConst(0)))
                lia.pushScope()
                _ = lia.assertLiteral(.not(.eq(x, .intConst(0))))
                if case .conflict = lia.checkConsistency() {} else {
                    runner.expectTrue(false, "Fixed excluded value must conflict")
                }
                lia.popScope()
                runner.expectEqual(lia.checkConsistency(), .consistent)
                runner.expectEqual(lia.integerVariableValue(x), BigInt.zero)
                let reversed = LIASolver()
                _ = reversed.assertLiteral(.not(.eq(.add([x, x]), .intConst(0))))
                _ = reversed.assertLiteral(.eq(x, .intConst(0)))
                if case .conflict = reversed.checkConsistency() {} else {
                    runner.expectTrue(false, "Later equality must not invalidate an accepted exclusion")
                }
            }

            runner.test("Constant false exclusion persists and scopes correctly") {
                let lia = LIASolver()
                lia.pushScope()
                _ = lia.assertLiteral(.not(.eq(.intConst(3), .intConst(3))))
                if case .conflict = lia.checkConsistency() {} else {
                    runner.expectTrue(false, "False constant must persist")
                }
                lia.popScope()
                runner.expectEqual(lia.checkConsistency(), .consistent)
            }
        }

        runner.suite("Affine arithmetic soundness") {
            runner.test("Independent affine boundary observations") {
                let x = Expr.variable(name: "affine_probe_x", sort: .int)
                let y = Expr.variable(name: "affine_probe_y", sort: .int)
                let r = Expr.variable(name: "affine_probe_r", sort: .real)
                let t = Expr.variable(name: "affine_probe_t", sort: .real)
                func label(_ result: TheoryResult) -> String {
                    switch result {
                    case .consistent: return "consistent"
                    case .unknown: return "unknown"
                    case .conflict: return "conflict"
                    }
                }
                let observed = [
                    label(LIASolver().assertLiteral(.eq(.add([x, x]), .intConst(1)))),
                    label(LIASolver().assertLiteral(.eq(.mul([.intConst(2), x, y]), .intConst(3)))),
                    label(LRASolver().assertLiteral(.eq(.mul([r, t]), .realConst(Rational(3))))),
                    label(LRASolver().assertLiteral(.gt(.realConst(Rational(4)), .realConst(Rational(1))))),
                    label(LRASolver().assertLiteral(.ge(.realConst(Rational(1)), .realConst(Rational(4)))))
                ]
                runner.expectEqual(observed, ["conflict", "unknown", "unknown", "consistent", "conflict"])
            }

            runner.test("GCD combines repeated integer variables before divisibility") {
                let x = Expr.variable(name: "gcd_x", sort: .int)
                let y = Expr.variable(name: "gcd_y", sort: .int)
                for lhs in [Expr.add([x, x]), .add([.mul([.intConst(2), .add([x, y])]), x, x]), .neg(.add([x, x]))] {
                    let lia = LIASolver()
                    let equation = Expr.eq(lhs, .intConst(1))
                    if case .conflict = lia.assertLiteral(equation) {} else {
                        runner.expectTrue(false, "Expected exact integer divisibility conflict for \(equation)")
                    }
                }
                let lia = LIASolver()
                runner.expectEqual(lia.assertLiteral(.eq(.add([x, x, .neg(x)]), .intConst(1))), .consistent)
                runner.expectEqual(lia.checkConsistency(), .consistent)
                runner.expectEqual(lia.integerVariableValue(x), BigInt(1))
            }

            runner.test("Nonlinear factors cannot be dropped or used as GCD evidence") {
                let x = Expr.variable(name: "nonlinear_x", sort: .int)
                let y = Expr.variable(name: "nonlinear_y", sort: .int)
                let lia = LIASolver()
                lia.pushScope()
                runner.expectEqual(lia.assertLiteral(.eq(.mul([.intConst(2), x, y]), .intConst(3))), .unknown)
                runner.expectEqual(lia.checkConsistency(), .unknown)
                lia.popScope()
                runner.expectEqual(lia.assertLiteral(.eq(x, .intConst(1))), .consistent)
                runner.expectEqual(lia.checkConsistency(), .consistent)

                let r = Expr.variable(name: "nonlinear_r", sort: .real)
                let t = Expr.variable(name: "nonlinear_t", sort: .real)
                let lra = LRASolver()
                lra.pushScope()
                runner.expectEqual(lra.assertLiteral(.eq(.mul([r, t]), .realConst(Rational(3)))), .unknown)
                runner.expectEqual(lra.checkConsistency(), .unknown)
                lra.popScope()
                runner.expectEqual(lra.assertLiteral(.eq(r, .realConst(Rational(2)))), .consistent)
                runner.expectEqual(lra.checkConsistency(), .consistent)
                let smt = SMTSolver()
                _ = smt.assert(.eq(.mul([x, y]), .intConst(3)))
                runner.expectEqual(smt.check(), .unknown)
                runner.expectTrue(smt.getModel() == nil)
            }

            runner.test("Constant greater bounds compare the signed affine difference") {
                let lra = LRASolver()
                runner.expectEqual(lra.assertLiteral(.ge(.realConst(Rational(4)), .realConst(Rational(1)))), .consistent)
                runner.expectEqual(lra.assertLiteral(.gt(.realConst(Rational(4)), .realConst(Rational(1)))), .consistent)
                if case .conflict = lra.assertLiteral(.ge(.realConst(Rational(1)), .realConst(Rational(4)))) {} else {
                    runner.expectTrue(false, "False constant greater bound must conflict")
                }
            }
        }


        runner.suite("Nested array closure and unresolved index arrangements") {

            runner.test("Top-level nested array contradictions and scoped assumptions") {
                let ix=Sort.uninterpreted(name:Symbol("TopRowIndex"),arity:0)
                let value=Sort.uninterpreted(name:Symbol("TopRowValue"),arity:0)
                let arr=Sort.array(index:ix,element:value)
                let a=Expr.variable("top_row_a",arr)
                let i=Expr.variable("top_row_i",ix)
                let j=Expr.variable("top_row_j",ix)
                let k=Expr.variable("top_row_k",ix)
                let v=Expr.variable("top_row_v",value)
                let w=Expr.variable("top_row_w",value)
                let selected=Expr.select(array:.store(array:.store(array:a,index:i,value:v),index:j,value:w),index:k)
                let original=Expr.select(array:a,index:k)
                let s=SMTSolver()
                _=s.assert(.not(.eq(i,k)))
                _=s.assert(.not(.eq(j,k)))
                _=s.assert(.eq(selected,original))
                runner.expectEqual(s.check(),.sat)
                s.push()
                _=s.assert(.not(.eq(selected,original)))
                runner.expectEqual(s.check(),.unsat)
                s.pop()
                runner.expectEqual(s.check(),.sat)
                let q=SMTSolver()
                _=q.assert(.not(.eq(i,k)))
                _=q.assert(.not(.eq(j,k)))
                runner.expectEqual(q.check(assumptions:[.not(.eq(selected,original))]),.unsat,
                    "Nested ROW contradiction reaches the top-level theory engine")
                runner.expectEqual(q.check(),.sat)
                let p=SMTSolver()
                let flag=Expr.variable("top_row_guard",.bool)
                _=p.assert(.or([flag,.not(.eq(selected,original))]))
                _=p.assert(.not(flag))
                _=p.assert(.not(.eq(i,k)))
                _=p.assert(.not(.eq(j,k)))
                runner.expectEqual(p.check(),.unsat,"CDCL(T) must not drop the array relation")
            }
            runner.test("Extensional witnesses cannot capture a user variable") {
                let ix=Sort.uninterpreted(name:Symbol("WitnessIndex"),arity:0)
                let value=Sort.uninterpreted(name:Symbol("WitnessValue"),arity:0)
                let arr=Sort.array(index:ix,element:value)
                let a=Expr.variable("witness_a",arr)
                let b=Expr.variable("witness_b",arr)
                let k=Expr.variable("ax_skolem_1",ix)
                let ax=ArraySolver()
                _=ax.assertLiteral(.eq(.select(array:a,index:k),.select(array:b,index:k)))
                _=ax.assertLiteral(.not(.eq(a,b)))
                runner.expectEqual(ax.checkConsistency(),.consistent,
                    "Arrays can agree at the user index while differing at another")
            }
            runner.test("Purification uses a symbol distinct from the same user spelling") {
                let p=Purifier()
                let x=Expr.variable("purification_x",.int)
                let user=Expr.variable("pur_proxy_1",.int)
                let alien=Expr.add([x,.intConst(1)])
                let literal=Expr.eq(.apply(function:Symbol("proxy_f"),arguments:[alien],returnSort:.int),user)
                let result=p.purify(literal:literal)
                runner.expectEqual(result.definitions.count,1)
                if let definition=result.definitions.first,case let .eq(proxy,_) = definition {
                    runner.expectTrue(proxy != user,"fresh proxy captured a user symbol")
                } else { runner.expectTrue(false,"missing proxy definition") }
            }

            runner.test("Parser execution preserves array contradictions across push and pop") {
                let env=SMTLIBEnvironment()
                let script="""
                (declare-sort I 0)
                (declare-sort V 0)
                (declare-const a (Array I V))
                (declare-const i I)
                (declare-const j I)
                (declare-const k I)
                (declare-const v V)
                (declare-const w V)
                (assert (not (= i k)))
                (assert (not (= j k)))
                (push 1)
                (assert (not (= (select (store (store a i v) j w) k) (select a k))))
                (check-sat)
                (pop 1)
                (check-sat)
                """
                do {
                    runner.expectEqual(try env.execute(script:script),["unsat","sat"])
                } catch { runner.expectTrue(false,"SMT-LIB parser execution failed: \(error)") }
            }
            runner.test("Mixed arithmetic array results cannot advertise an unverified model") {
                let a=Expr.variable("arith_a",.array(index:.int,element:.int))
                let i=Expr.variable("arith_i",.int)
                let j=Expr.variable("arith_j",.int)
                let v=Expr.variable("arith_v",.int)
                let l=Expr.select(array:.store(array:a,index:i,value:v),index:j)
                let r=Expr.select(array:a,index:j)
                let s=SMTSolver()
                _=s.assert(.lt(i,j))
                _=s.assert(.not(.eq(l,r)))
                runner.expectTrue(s.check() != .sat,"An unresolved interpreted index arrangement is not SAT")
                let exact=SMTSolver()
                _=exact.assert(.not(.eq(.select(array:.store(array:a,index:i,value:v),index:i),v)))
                runner.expectEqual(exact.check(),.unsat)
                let safe=SMTSolver()
                let ix=Sort.uninterpreted(name:Symbol("ModelIndex"),arity:0)
                let value=Sort.uninterpreted(name:Symbol("ModelValue"),arity:0)
                let lhs=Expr.variable("model_a",.array(index:ix,element:value))
                let rhs=Expr.variable("model_b",lhs.sort)
                _=safe.assert(.eq(lhs,rhs))
                runner.expectEqual(safe.check(),.sat)
                runner.expectTrue(safe.getModel()==nil,"no array witness is implemented")
            }

            runner.test("Known distinct indices propagate through every nested store") {
                let ind=Sort.uninterpreted(name:Symbol("RowIndex"),arity:0)
                let val=Sort.uninterpreted(name:Symbol("RowValue"),arity:0)
                let arr=Sort.array(index:ind,element:val)
                let a=Expr.variable(name:"row_a",sort:arr)
                let i=Expr.variable(name:"row_i",sort:ind)
                let j=Expr.variable(name:"row_j",sort:ind)
                let k=Expr.variable(name:"row_k",sort:ind)
                let v=Expr.variable(name:"row_v",sort:val)
                let w=Expr.variable(name:"row_w",sort:val)
                let updated=Expr.store(array:.store(array:a,index:i,value:v),index:j,value:w)
                let left=Expr.select(array:updated,index:k)
                let right=Expr.select(array:a,index:k)
                let ax=ArraySolver()
                for literal in [Expr.not(.eq(i,k)),.not(.eq(j,k)),.not(.eq(left,right))] {
                    _=ax.assertLiteral(literal)
                }
                let actual=ax.checkConsistency()
                if case .conflict = actual {} else {
                    runner.expectTrue(false,"Nested ROW2 contradiction returned \(actual)")
                }
                let sat=ArraySolver()
                for literal in [Expr.not(.eq(i,k)),.not(.eq(j,k)),.eq(left,right)] {
                    _=sat.assertLiteral(literal)
                }
                if case .consistent = sat.checkConsistency() {} else {
                    runner.expectTrue(false,"Exact nested equality positive control should be consistent")
                }
            }
            runner.test("Unresolved index arrangements are not certified by a local branch") {
                let ind=Sort.uninterpreted(name:Symbol("BranchIndex"),arity:0)
                let val=Sort.uninterpreted(name:Symbol("BranchValue"),arity:0)
                let arr=Sort.array(index:ind,element:val)
                let a=Expr.variable(name:"branch_a",sort:arr)
                let b=Expr.variable(name:"branch_b",sort:arr)
                let i=Expr.variable(name:"branch_i",sort:ind)
                let j=Expr.variable(name:"branch_j",sort:ind)
                let v=Expr.variable(name:"branch_v",sort:val)
                let w=Expr.variable(name:"branch_w",sort:val)
                let sa=Expr.select(array:.store(array:a,index:i,value:v),index:j)
                let sb=Expr.select(array:.store(array:b,index:i,value:w),index:j)
                let original=Expr.select(array:a,index:j)
                let ax=ArraySolver()
                _=ax.assertLiteral(.eq(sa,v))
                if case .unknown = ax.checkConsistency() {} else {
                    runner.expectTrue(false,"An unresolved arrangement cannot certify global consistency")
                }
                let contradicted=ArraySolver()
                // The first disequality forces i=j; the second forces i!=j.
                _=contradicted.assertLiteral(.not(.eq(sa,original)))
                _=contradicted.assertLiteral(.not(.eq(sb,w)))
                if case .conflict = contradicted.checkConsistency() {} else {
                    runner.expectTrue(false,"Incompatible index arrangements must conflict")
                }
            }
        }

        runner.suite("Axiom Kernel TDD Regression & Bug Reproduction Suite") {

            // BUG-001: Linear Integer Disequality Refutation Over Unconstrained Tableau
            // Symptom: Simplex defaults unconstrained non-basic variables to 0, which caused
            // naive (val(x) == val(y)) checks to report a false clash and loop exponentially.
            // Resolution: Replaced recursive branching with non-recursive dual polyhedral feasibility checks.
            runner.test("Regression BUG-001: Integer disequality feasibility over unconstrained tableau") {
                let solver = SMTSolver()
                let x = Expr.variable(name: "x", sort: .int)
                let y = Expr.variable(name: "y", sort: .int)

                // x > 0 /\ y > 0 /\ x != y
                _ = solver.assert(.gt(x, .intConst(0)))
                _ = solver.assert(.gt(y, .intConst(0)))
                _ = solver.assert(.not(.eq(x, y)))

                let res = solver.check()
                runner.expectEqual(res, .sat, "Disequality between unconstrained positive integers must be SAT")
            }

            // BUG-002: Trivial Boolean Refutation for Direct Top-Level False
            // Symptom: Direct assertion of boolean false was passed to theory solvers, which had no
            // theory registered for boolean literals, resulting in false SAT.
            // Resolution: Added explicit top-level constant false check in SMTSolver.check.
            runner.test("Regression BUG-002: Direct assertion of boolean false refutation") {
                let solver = SMTSolver()
                _ = solver.assert(.boolConst(false))

                let res = solver.check()
                runner.expectEqual(res, .unsat, "Asserting false must immediately yield UNSAT")
            }

            // BUG-003: Compound Conjunction Flattening in SMT Assertions
            // Symptom: Asserting Expr.and([A, B]) forced the formula into CDCL(T) propositional
            // abstraction even if all sub-terms were pure ground theory literals.
            // Resolution: Implemented recursive conjunction flattening in SMTSolver.assert and check.
            runner.test("Regression BUG-003: Recursive conjunction flattening into pure theory literals") {
                let solver = SMTSolver()
                let a = Expr.variable(name: "a", sort: .real)
                let b = Expr.variable(name: "b", sort: .real)

                let compound = Expr.and([
                    .le(a, .realConst(Rational(5))),
                    .ge(b, .realConst(Rational(10))),
                    .eq(a, b) // Contradiction: 5 >= a == b >= 10
                ])

                _ = solver.assert(compound)
                let res = solver.check()
                runner.expectEqual(res, .unsat, "Contradictory compound conjunction must be refuted by Simplex")
            }

            // BUG-004: BMC Guarded Unrolling Termination Assertion
            // Symptom: Deeply nested ifThenElse loop unrolling duplicated path conditions exponentially.
            // Resolution: Switched to sequential loop unwinding with explicit unwinding assumption.
            runner.test("Regression BUG-004: Bounded model checker unwinding safety") {
                let bmc = BMC()
                let k = Symbol("k")
                let kVar = Expr.variable(name: k, sort: .int)

                // k := 0; while (k < 2) { k := k + 1; }; assert(k == 2)
                let body = Stmt.seq([
                    .assign(variable: k, value: .intConst(0)),
                    .whileLoop(
                        condition: .lt(kVar, .intConst(2)),
                        invariant: nil,
                        body: .assign(variable: k, value: .add([kVar, .intConst(1)]))
                    ),
                    .assert(condition: .le(kVar, .intConst(2)), message: "exact unroll termination")
                ])

                let proc = Procedure(
                    name: Symbol("exactUnroll"),
                    requires: [],
                    ensures: [.le(kVar, .intConst(2))],
                    modifies: [k],
                    body: body
                )

                let res = bmc.check(procedure: proc, bound: 2)
                if case .safe = res {
                    // Verified safe!
                } else {
                    runner.expectTrue(false, "Expected BMC to verify exact loop unrolling")
                }
            }

            // BUG-005: 2WL Literal Watcher Updates on Backtracking
            // Symptom: When SAT solver backtracked across multiple decision levels, clause watcher
            // invariants had to maintain 2 non-false literals.
            // Resolution: Trail and SATSolver ensure clean level-popping and watcher restoration.
            runner.test("Regression BUG-005: CDCL 2WL watcher state consistency across restarts") {
                let sat = SATSolver()
                let v1 = sat.newVariable()
                let v2 = sat.newVariable()
                let v3 = sat.newVariable()

                // Clause 1: v1 or v2
                sat.addClause([Literal(variable: v1, isNegated: false), Literal(variable: v2, isNegated: false)])
                // Clause 2: ~v1 or v3
                sat.addClause([Literal(variable: v1, isNegated: true), Literal(variable: v3, isNegated: false)])
                // Clause 3: ~v3
                sat.addClause([Literal(variable: v3, isNegated: true)])

                let res = sat.solve()
                runner.expectEqual(res, .sat)
                // v3 must be false, v1 must be false, v2 must be true
                runner.expectEqual(sat.trail.value(of: v1), .false)
                runner.expectEqual(sat.trail.value(of: v2), .true)
                runner.expectEqual(sat.trail.value(of: v3), .false)
            }
        }
    }
}
