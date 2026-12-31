import Foundation

/// Exact rational number arithmetic over the field of fractions Q = { p / q | p, q in Z, q > 0, gcd(p, q) = 1 }.
/// Prevents numerical drift and precision issues in Simplex tableau computations.
public struct Rational: Comparable, Hashable, CustomStringConvertible, ExpressibleByIntegerLiteral, ExpressibleByFloatLiteral, Sendable {
    /// Canonical numerator
    public let numerator: BigInt

    /// Canonical denominator (strictly positive)
    public let denominator: BigInt

    // MARK: - Initializers

    public init() {
        self.numerator = BigInt.zero
        self.denominator = BigInt.one
    }

    public init(_ num: BigInt, _ den: BigInt = BigInt.one) {
        precondition(!den.isZero, "Denominator of Rational cannot be zero")
        if num.isZero {
            self.numerator = BigInt.zero
            self.denominator = BigInt.one
            return
        }

        var p = num
        var q = den
        if q.isNegative {
            p = -p
            q = -q
        }

        let g = BigInt.gcd(p, q)
        if g > BigInt.one {
            self.numerator = p / g
            self.denominator = q / g
        } else {
            self.numerator = p
            self.denominator = q
        }
    }

    public init(_ value: Int64) {
        self.init(BigInt(value), BigInt.one)
    }

    public init(_ value: Int) {
        self.init(BigInt(value), BigInt.one)
    }

    public init(integerLiteral value: Int64) {
        self.init(value)
    }

    public init(floatLiteral value: Double) {
        self.init(value)
    }

    public init(_ doubleVal: Double) {
        if doubleVal.isNaN || doubleVal.isInfinite {
            self.init(BigInt.zero, BigInt.one)
            return
        }
        if doubleVal == 0.0 {
            self.init(BigInt.zero, BigInt.one)
            return
        }

        let isNeg = doubleVal < 0
        let absVal = Swift.abs(doubleVal)

        // Exact rational conversion from IEEE-754 bit pattern
        let bits = absVal.bitPattern
        let exponent = Int((bits >> 52) & 0x7FF) - 1023
        let fraction = bits & 0x000FFFFFFFFFFFFF

        let mantissa: UInt64
        let exp: Int
        if exponent == -1023 {
            // Subnormal
            mantissa = fraction
            exp = -1022 - 52
        } else {
            // Normal
            mantissa = fraction | (1 << 52)
            exp = exponent - 52
        }

        var num = BigInt(mantissa)
        var den = BigInt.one

        if exp >= 0 {
            num = num << exp
        } else {
            den = den << (-exp)
        }

        if isNeg {
            num = -num
        }
        self.init(num, den)
    }

    public init?(_ string: String) {
        let str = string.trimmingCharacters(in: .whitespacesAndNewlines)
        if str.isEmpty { return nil }

        // Check for fraction format "p/q"
        if let slashIdx = str.firstIndex(of: "/") {
            let numStr = String(str[..<slashIdx])
            let denStr = String(str[str.index(after: slashIdx)...])
            guard let n = BigInt(numStr), let d = BigInt(denStr), !d.isZero else {
                return nil
            }
            self.init(n, d)
            return
        }

        // Check for decimal format "123.456"
        if let dotIdx = str.firstIndex(of: ".") {
            let wholeStr = String(str[..<dotIdx])
            let fracStr = String(str[str.index(after: dotIdx)...])

            var signMultiplier: Int64 = 1
            var wholePart = wholeStr
            if wholePart.hasPrefix("-") {
                signMultiplier = -1
                wholePart.removeFirst()
            } else if wholePart.hasPrefix("+") {
                wholePart.removeFirst()
            }

            // Only an optional leading sign, one dot, and ASCII digits are
            // meaningful. BigInt independently accepts signs and trims spaces.
            let isDigits: (String) -> Bool = { part in
                part.unicodeScalars.allSatisfy { (48...57).contains(Int($0.value)) }
            }
            guard (!wholePart.isEmpty || !fracStr.isEmpty),
                  isDigits(wholePart), isDigits(fracStr) else { return nil }

            guard let wholeBig = BigInt(wholePart.isEmpty ? "0" : wholePart),
                  let fracBig = BigInt(fracStr.isEmpty ? "0" : fracStr) else {
                return nil
            }

            let numDecimals = fracStr.count
            let ten = BigInt(10)
            let den = ten.power(numDecimals)
            let num = wholeBig * den + fracBig
            let finalNum = signMultiplier == -1 ? -num : num
            self.init(finalNum, den)
            return
        }

        // Standard integer string
        guard let n = BigInt(str) else { return nil }
        self.init(n, BigInt.one)
    }

    // The operands of cross cancellation are already reduced. The only
    // remaining normalization is the sign (and canonical zero).
    private init(reducedNumerator p: BigInt, reducedDenominator q: BigInt) {
        if p.isZero {
            numerator = .zero
            denominator = .one
        } else if q.isNegative {
            numerator = -p
            denominator = -q
        } else {
            numerator = p
            denominator = q
        }
    }

    private static func cancel(_ a: BigInt, _ b: BigInt) -> (BigInt, BigInt) {
        if a == .one || a == .minusOne || b == .one || b == .minusOne {
            return (a, b)
        }
        let g = BigInt.gcd(a, b)
        if g == .one { return (a, b) }
        return (a / g, b / g)
    }

    private static func wide(_ lhs: Rational, _ rhs: Rational) -> Bool {
        return lhs.numerator.magnitude.count > 1 || lhs.denominator.magnitude.count > 1
            || rhs.numerator.magnitude.count > 1 || rhs.denominator.magnitude.count > 1
    }

    // MARK: - Constants

    public static let zero = Rational(BigInt.zero, BigInt.one)
    public static let one = Rational(BigInt.one, BigInt.one)
    public static let minusOne = Rational(BigInt.minusOne, BigInt.one)

    public var isZero: Bool {
        return numerator.isZero
    }

    public var isPositive: Bool {
        return numerator.isPositive
    }

    public var isNegative: Bool {
        return numerator.isNegative
    }

    public var isInteger: Bool {
        return denominator == BigInt.one
    }

    // MARK: - Comparison

    public static func < (lhs: Rational, rhs: Rational) -> Bool {
        // a / b < c / d <=> a * d < c * b (since b, d > 0)
        return (lhs.numerator * rhs.denominator) < (rhs.numerator * lhs.denominator)
    }

    public static func == (lhs: Rational, rhs: Rational) -> Bool {
        return lhs.numerator == rhs.numerator && lhs.denominator == rhs.denominator
    }

    // MARK: - Arithmetic

    public static prefix func - (x: Rational) -> Rational {
        return Rational(-x.numerator, x.denominator)
    }

    public static func + (lhs: Rational, rhs: Rational) -> Rational {
        if lhs.isZero { return rhs }
        if rhs.isZero { return lhs }
        let num = lhs.numerator * rhs.denominator + rhs.numerator * lhs.denominator
        let den = lhs.denominator * rhs.denominator
        return Rational(num, den)
    }

    public static func - (lhs: Rational, rhs: Rational) -> Rational {
        return lhs + (-rhs)
    }

    public static func * (lhs: Rational, rhs: Rational) -> Rational {
        if lhs.isZero || rhs.isZero { return Rational.zero }
        if !wide(lhs, rhs) {
            return Rational(lhs.numerator * rhs.numerator, lhs.denominator * rhs.denominator)
        }
        let (p, s) = cancel(lhs.numerator, rhs.denominator)
        let (r, q) = cancel(rhs.numerator, lhs.denominator)
        return Rational(reducedNumerator: p * r, reducedDenominator: q * s)
    }

    public static func / (lhs: Rational, rhs: Rational) -> Rational {
        precondition(!rhs.isZero, "Division by zero in Rational")
        if lhs.isZero { return .zero }
        if !wide(lhs, rhs) {
            return Rational(lhs.numerator * rhs.denominator, lhs.denominator * rhs.numerator)
        }
        let (p, r) = cancel(lhs.numerator, rhs.numerator)
        let (s, q) = cancel(rhs.denominator, lhs.denominator)
        return Rational(reducedNumerator: p * s, reducedDenominator: q * r)
    }

    public var reciprocal: Rational {
        precondition(!isZero, "Reciprocal of zero Rational is undefined")
        return Rational(denominator, numerator)
    }

    public var absoluteValue: Rational {
        return isNegative ? -self : self
    }

    // MARK: - Rounding and Conversion

    public var floor: BigInt {
        if denominator == BigInt.one { return numerator }
        if numerator.isPositive {
            return numerator / denominator
        } else {
            return (numerator - denominator + BigInt.one) / denominator
        }
    }

    public var ceil: BigInt {
        if denominator == BigInt.one { return numerator }
        if numerator.isPositive {
            return (numerator + denominator - BigInt.one) / denominator
        } else {
            return numerator / denominator
        }
    }

    public var asDouble: Double {
        if numerator.isZero { return 0.0 }
        let sign: UInt64 = numerator.isNegative ? (UInt64(1) << 63) : 0
        let n = numerator.isNegative ? -numerator : numerator
        let d = denominator
        let infinity = Double(bitPattern: sign | (UInt64(0x7ff) << 52))
        let zero = Double(bitPattern: sign)

        // The bit-width difference is either the exact floor of log2(n/d)
        // or one greater. Avoid huge shifts outside binary64's relevant range.
        var exponent = n.bitWidth - d.bitWidth
        if exponent > 1024 { return infinity }
        if exponent < -1075 { return zero }
        let below = exponent >= 0 ? n < (d << exponent) : (n << (-exponent)) < d
        if below { exponent -= 1 }
        if exponent > 1023 { return infinity }
        if exponent < -1075 { return zero }

        // Round the exact quotient to the representable quantum, including
        // subnormal values. No separately rounded numerator or denominator.
        let quantum = max(exponent - 52, -1074)
        let scaledN = quantum < 0 ? n << (-quantum) : n
        let scaledD = quantum > 0 ? d << quantum : d
        let qr = scaledN.quotientAndRemainder(dividingBy: scaledD)
        var rounded = qr.quotient
        let doubledRemainder = qr.remainder << 1
        if doubledRemainder > scaledD || (doubledRemainder == scaledD && rounded.isOdd) {
            rounded = rounded + .one
        }
        var significand = rounded.magnitude.first ?? 0
        if significand == 0 { return zero }
        if quantum == -1074 && significand < (UInt64(1) << 52) {
            return Double(bitPattern: sign | significand)
        }
        var outputExponent = quantum + 52
        if significand == (UInt64(1) << 53) {
            significand >>= 1
            outputExponent += 1
        }
        if outputExponent > 1023 { return infinity }
        let fraction = significand & ((UInt64(1) << 52) - 1)
        return Double(bitPattern: sign | (UInt64(outputExponent + 1023) << 52) | fraction)
    }

    public var description: String {
        if denominator == BigInt.one {
            return numerator.description
        }
        return "\(numerator)/\(denominator)"
    }
}


extension Rational {
    /// Tight enclosing reduced coordinates in [0,1] with denominators at
    /// most the given bound. The mediant search preserves determinant one;
    /// when the mediant denominator exceeds the bound, no interior reduced
    /// coordinate can qualify. This is an isolated exact arithmetic query.
    public func boundedUnitBracket(maxDenominator bound: Int) -> (lower: Rational, upper: Rational)? {
        guard (1...4096).contains(bound), self >= .zero, self <= .one else { return nil }
        var lower = Rational.zero
        var upper = Rational.one
        if self == lower || self == upper { return (self, self) }
        let limit = BigInt(bound)
        while lower.denominator + upper.denominator <= limit {
            let middle = Rational(lower.numerator + upper.numerator,
                                  lower.denominator + upper.denominator)
            if self == middle { return (self, self) }
            if self < middle { upper = middle } else { lower = middle }
        }
        return (lower, upper)
    }
}
