import AxiomCore
import AxiomAST

/// Exact affine form. Unsupported arithmetic is not an unconstrained variable.
struct AffineForm {
    var terms: [Expr: Rational] = [:]
    var constant: Rational = .zero

    mutating func accumulate(_ other: AffineForm, scale: Rational = .one) {
        constant = constant + scale * other.constant
        for (term, coefficient) in other.terms {
            let combined = (terms[term] ?? .zero) + scale * coefficient
            if combined.isZero { terms.removeValue(forKey: term) }
            else { terms[term] = combined }
        }
    }

    func scaled(_ scale: Rational) -> AffineForm {
        var result = AffineForm()
        result.accumulate(self, scale: scale)
        return result
    }

    static func difference(_ lhs: Expr, _ rhs: Expr) -> AffineForm? {
        guard var result = parse(lhs), let right = parse(rhs) else { return nil }
        result.accumulate(right, scale: Rational(-1))
        return result
    }

    static func parse(_ expr: Expr) -> AffineForm? {
        switch expr {
        case let .intConst(value): return AffineForm(constant: Rational(value))
        case let .realConst(value): return AffineForm(constant: value)
        case .variable, .apply, .select:
            // Numeric shared terms are represented as atomic linear variables.
            guard expr.sort == .int || expr.sort == .real else { return nil }
            return AffineForm(terms: [expr: .one])
        case let .add(args):
            var result = AffineForm()
            for arg in args {
                guard let form = parse(arg) else { return nil }
                result.accumulate(form)
            }
            return result
        case let .sub(lhs, rhs):
            return difference(lhs, rhs)
        case let .neg(inner):
            return parse(inner)?.scaled(Rational(-1))
        case let .mul(args):
            var factor = Rational.one
            var varying: AffineForm?
            for arg in args {
                guard let form = parse(arg) else { return nil }
                if form.terms.isEmpty { factor = factor * form.constant }
                else {
                    // Multiplication of two varying affine operands is nonlinear.
                    guard varying == nil else { return nil }
                    varying = form
                }
            }
            return varying?.scaled(factor) ?? AffineForm(constant: factor)
        case let .div(lhs, rhs):
            // Only real division by a proven nonzero constant is affine.
            guard expr.sort == .real, let left = parse(lhs), let right = parse(rhs),
                  right.terms.isEmpty, !right.constant.isZero else { return nil }
            return left.scaled(.one / right.constant)
        default:
            return nil
        }
    }
}
