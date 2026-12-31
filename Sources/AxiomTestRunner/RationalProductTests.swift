import Foundation
import AxiomCore

enum RationalProductTests {
    static func literalProduct(_ lhs: Rational, _ rhs: Rational) -> Rational {
        Rational(lhs.numerator * rhs.numerator, lhs.denominator * rhs.denominator)
    }

    static func literalQuotient(_ lhs: Rational, _ rhs: Rational) -> Rational {
        Rational(lhs.numerator * rhs.denominator, lhs.denominator * rhs.numerator)
    }

    static func run(on runner: TestHarness) {
        runner.suite("Canonical cross-cancelled exact products") {
            runner.test("Reduced products and quotients match direct exact normalization") {
                var values: [Rational] = []
                for a in -5...5 {
                    for b in 1...5 { values.append(Rational(BigInt(a),BigInt(b))) }
                }
                let g = (BigInt.one << 384) + .one
                let h = (BigInt.one << 257) + BigInt(3)
                values += [Rational(g * BigInt(5), BigInt(7)),
                           Rational(BigInt(11), g * BigInt(13)),
                           Rational(-g, h), Rational(h, g),
                           Rational(g, -h), Rational(h * BigInt(3), g * BigInt(5)),
                           Rational(BigInt.one << 130), Rational(-(BigInt.one << 130)),
                           Rational(BigInt(1), BigInt.one << 130)]
                var checked = 0
                for a in values {
                    for b in values {
                        let product = a * b
                        runner.expectEqual(product, literalProduct(a,b))
                        runner.expectTrue(product.denominator > .zero)
                        runner.expectEqual(BigInt.gcd(product.numerator, product.denominator), .one)
                        checked += 1
                        if !b.isZero {
                            let quotient = a / b
                            runner.expectEqual(quotient, literalQuotient(a,b))
                            runner.expectTrue(quotient.denominator > .zero)
                            runner.expectEqual(BigInt.gcd(quotient.numerator, quotient.denominator), .one)
                            checked += 1
                        }
                    }
                }
                runner.expectEqual(checked, 7872)
                print("RATIONAL-ORACLE checked=\(checked)")
            }
            runner.test("Paired operation timings include high cancellation and adverse controls") {
                let g = (BigInt.one << 768) + .one
                let cancellation: [(Rational,Rational)] = [
                    (Rational(g * BigInt(5), BigInt(7)), Rational(BigInt(11), g * BigInt(13))),
                    (Rational(g * BigInt(5), BigInt(7)), Rational(g * BigInt(11), BigInt(13)))
                ]
                runner.expectEqual(cancellation[0].0 * cancellation[0].1, Rational(55,91))
                runner.expectEqual(cancellation[1].0 / cancellation[1].1, Rational(65,77))
                let coprime: [(Rational,Rational)] = [
                    (Rational(BigInt(2).power(521), BigInt(3).power(337)),
                     Rational(BigInt(5).power(211), BigInt(7).power(191)))
                ]
                let small = (1...144).map { (Rational(BigInt($0), BigInt($0 + 1)), Rational(BigInt($0 + 3), BigInt($0 + 4))) }
                for (label, pairs, rounds, division) in [
                    ("cancel-mul", [cancellation[0]], 16, false),
                    ("cancel-div", [cancellation[1]], 16, true),
                    ("coprime-mul", coprime, 4, false),
                    ("coprime-div", coprime, 4, true),
                    ("small-mul", small, 16, false),
                    ("small-div", small, 16, true)
                ] {
                    func sample(_ literal: Bool) -> (UInt64, [Rational]) {
                        let start = DispatchTime.now().uptimeNanoseconds
                        var results: [Rational] = []
                        results.reserveCapacity(rounds * pairs.count)
                        for _ in 0..<rounds {
                            for (a,b) in pairs {
                                if division {
                                    results.append(literal ? literalQuotient(a,b) : a/b)
                                } else {
                                    results.append(literal ? literalProduct(a,b) : a*b)
                                }
                            }
                        }
                        return (DispatchTime.now().uptimeNanoseconds - start, results)
                    }
                    runner.expectEqual(sample(true).1, sample(false).1)
                    var direct: [UInt64] = []
                    var reduced: [UInt64] = []
                    for trial in 0..<5 {
                        let first = sample(trial % 2 == 0)
                        let second = sample(trial % 2 != 0)
                        runner.expectEqual(first.1, second.1)
                        direct.append(trial % 2 == 0 ? first.0 : second.0)
                        reduced.append(trial % 2 == 0 ? second.0 : first.0)
                    }
                    print("RATIONAL-MEASURE \(label) operations=\(rounds*pairs.count) direct_ns=\(direct.sorted()[2]) reduced_ns=\(reduced.sorted()[2])")
                }
            }
        }
    }
}
