import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT
import AxiomTheories

/// Complete First-Order Logic SMT Model representing a satisfying assignment across all theories.
public struct SMTModel: CustomStringConvertible, Sendable {
    public var boolValues: [Symbol: Bool]
    public var intValues: [Symbol: BigInt]
    public var realValues: [Symbol: Rational]
    public var bvValues: [Symbol: BitVector]
    public var arrayValues: [Symbol: (defaultValue: Expr?, storeMap: [Expr: Expr])]
    public var functionValues: [Symbol: [([Expr], Expr)]]

    public init(
        boolValues: [Symbol: Bool] = [:],
        intValues: [Symbol: BigInt] = [:],
        realValues: [Symbol: Rational] = [:],
        bvValues: [Symbol: BitVector] = [:],
        arrayValues: [Symbol: (defaultValue: Expr?, storeMap: [Expr: Expr])] = [:],
        functionValues: [Symbol: [([Expr], Expr)]] = [:]
    ) {
        self.boolValues = boolValues
        self.intValues = intValues
        self.realValues = realValues
        self.bvValues = bvValues
        self.arrayValues = arrayValues
        self.functionValues = functionValues
    }

    // MARK: - Term Evaluation

    /// Evaluate an AST expression under this model, returning the concrete value term.
    public func evaluate(_ expr: Expr) -> Expr? {
        switch expr {
        case .boolConst, .intConst, .realConst, .bvConst, .stringConst:
            return expr

        case let .variable(name, sort):
            switch sort {
            case .bool:
                return boolValues[name].map { .boolConst($0) }
            case .int:
                return intValues[name].map { .intConst($0) }
            case .real:
                return realValues[name].map { .realConst($0) }
            case .bitVec:
                return bvValues[name].map { .bvConst($0) }
            default:
                return nil
            }

        case let .not(child):
            guard let v = evaluate(child), case let .boolConst(b) = v else { return nil }
            return .boolConst(!b)

        case let .and(children):
            var unknown = false
            for c in children {
                guard let v = evaluate(c), case let .boolConst(b) = v else {
                    unknown = true
                    continue
                }
                if !b { return .boolConst(false) }
            }
            return unknown ? nil : .boolConst(true)

        case let .or(children):
            var unknown = false
            for c in children {
                guard let v = evaluate(c), case let .boolConst(b) = v else {
                    unknown = true
                    continue
                }
                if b { return .boolConst(true) }
            }
            return unknown ? nil : .boolConst(false)

        case let .implies(lhs, rhs):
            let l = evaluate(lhs)
            if l == .boolConst(false) { return .boolConst(true) }
            let r = evaluate(rhs)
            if r == .boolConst(true) { return .boolConst(true) }
            guard let l, let r, case let .boolConst(a) = l,
                  case let .boolConst(b) = r else { return nil }
            return .boolConst(!a || b)

        case let .xor(lhs, rhs), let .iff(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .boolConst(a) = l, case let .boolConst(b) = r else { return nil }
            if case .xor = expr { return .boolConst(a != b) }
            return .boolConst(a == b)

        case let .ite(condition, thenBranch, elseBranch):
            guard let value = evaluate(condition), case let .boolConst(b) = value else { return nil }
            return evaluate(b ? thenBranch : elseBranch)

        case let .distinct(args):
            var seen = Set<Expr>()
            var unknown = false
            for arg in args {
                guard let value = evaluate(arg) else {
                    unknown = true
                    continue
                }
                if !seen.insert(value).inserted { return .boolConst(false) }
            }
            return unknown ? nil : .boolConst(true)

        case let .lt(lhs, rhs), let .le(lhs, rhs), let .gt(lhs, rhs), let .ge(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs) else { return nil }
            let less: Bool
            let equal: Bool
            switch (l, r) {
            case let (.intConst(a), .intConst(b)):
                less = a < b
                equal = a == b
            case let (.realConst(a), .realConst(b)):
                less = a < b
                equal = a == b
            default: return nil
            }
            switch expr {
            case .lt: return .boolConst(less)
            case .le: return .boolConst(less || equal)
            case .gt: return .boolConst(!less && !equal)
            case .ge: return .boolConst(!less)
            default: return nil
            }

        case let .neg(arg):
            guard let value = evaluate(arg) else { return nil }
            switch value {
            case let .intConst(i): return .intConst(-i)
            case let .realConst(r): return .realConst(-r)
            default: return nil
            }

        case let .eq(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs) else { return nil }
            return .boolConst(l == r)

        case let .add(args):
            if expr.sort.isReal {
                var sum = Rational.zero
                for a in args {
                    guard let v = evaluate(a), case let .realConst(r) = v else { return nil }
                    sum = sum + r
                }
                return .realConst(sum)
            } else {
                var sum = BigInt.zero
                for a in args {
                    guard let v = evaluate(a), case let .intConst(i) = v else { return nil }
                    sum = sum + i
                }
                return .intConst(sum)
            }

        case let .sub(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs) else { return nil }
            if expr.sort.isReal, case let .realConst(r1) = l, case let .realConst(r2) = r {
                return .realConst(r1 - r2)
            } else if case let .intConst(i1) = l, case let .intConst(i2) = r {
                return .intConst(i1 - i2)
            }
            return nil

        case let .mul(args):
            if expr.sort.isReal {
                var prod = Rational.one
                for a in args {
                    guard let v = evaluate(a), case let .realConst(r) = v else { return nil }
                    prod = prod * r
                }
                return .realConst(prod)
            } else {
                var prod = BigInt.one
                for a in args {
                    guard let v = evaluate(a), case let .intConst(i) = v else { return nil }
                    prod = prod * i
                }
                return .intConst(prod)
            }

        case let .bvULt(lhs, rhs), let .bvULe(lhs, rhs),
             let .bvSLt(lhs, rhs), let .bvSLe(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(a) = l, case let .bvConst(b) = r,
                  a.width == b.width else { return nil }
            switch expr {
            case .bvULt: return .boolConst(a.unsignedLessThan(b))
            case .bvULe: return .boolConst(a == b || a.unsignedLessThan(b))
            case .bvSLt: return .boolConst(a.signedLessThan(b))
            case .bvSLe: return .boolConst(a == b || a.signedLessThan(b))
            default: return nil
            }

        case let .bvAnd(lhs, rhs), let .bvOr(lhs, rhs), let .bvXor(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(a) = l, case let .bvConst(b) = r,
                  a.width == b.width else { return nil }
            switch expr {
            case .bvAnd: return .bvConst(a & b)
            case .bvOr: return .bvConst(a | b)
            case .bvXor: return .bvConst(a ^ b)
            default: return nil
            }

        case let .bvNot(arg):
            guard let v = evaluate(arg), case let .bvConst(a) = v else { return nil }
            return .bvConst(~a)

        case let .bvAdd(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(bv1) = l, case let .bvConst(bv2) = r,
                  bv1.width == bv2.width else { return nil }
            return .bvConst(bv1 + bv2)

        case let .bvSub(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(bv1) = l, case let .bvConst(bv2) = r,
                  bv1.width == bv2.width else { return nil }
            return .bvConst(bv1 - bv2)

        case let .bvMul(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(bv1) = l, case let .bvConst(bv2) = r,
                  bv1.width == bv2.width else { return nil }
            return .bvConst(bv1 * bv2)


        case let .bvShl(lhs, rhs), let .bvLShr(lhs, rhs), let .bvAShr(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(a) = l, case let .bvConst(b) = r,
                  a.width == b.width else { return nil }
            // SMT shifts interpret the whole right operand as unsigned. Do
            // not narrow a wide operand to Int or wrap an oversized amount.
            let low = b.words.first ?? 0
            let amount = b.words.dropFirst().contains(where: { $0 != 0 }) ||
                low >= UInt64(a.width) ? a.width : Int(low)
            switch expr {
            case .bvShl: return .bvConst(a.shiftLeft(by: amount))
            case .bvLShr: return .bvConst(a.logicalShiftRight(by: amount))
            case .bvAShr: return .bvConst(a.arithmeticShiftRight(by: amount))
            default: return nil
            }

        case let .bvUDiv(lhs, rhs), let .bvURem(lhs, rhs),
             let .bvSDiv(lhs, rhs), let .bvSRem(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(a) = l, case let .bvConst(b) = r,
                  a.width == b.width else { return nil }
            // The SMT operations are total even though the underlying
            // nonzero-divisor arithmetic deliberately has a precondition.
            if b.isZero {
                switch expr {
                case .bvUDiv: return .bvConst(.ones(width: a.width))
                case .bvSDiv: return .bvConst(a.msb ? BitVector(width: a.width, value: 1) : .ones(width: a.width))
                case .bvURem, .bvSRem: return .bvConst(a)
                default: return nil
                }
            }
            switch expr {
            case .bvUDiv: return .bvConst(a.unsignedDividingBy(b).quotient)
            case .bvURem: return .bvConst(a.unsignedDividingBy(b).remainder)
            case .bvSDiv: return .bvConst(a.signedDividingBy(b).quotient)
            case .bvSRem: return .bvConst(a.signedDividingBy(b).remainder)
            default: return nil
            }

        case let .bvConcat(lhs, rhs):
            guard let l = evaluate(lhs), let r = evaluate(rhs),
                  case let .bvConst(a) = l, case let .bvConst(b) = r,
                  a.width <= Int.max - 63 - b.width else { return nil }
            return .bvConst(BitVector.concat(a,b))

        case let .bvExtract(high, low, body):
            guard let value = evaluate(body), case let .bvConst(a) = value,
                  low >= 0, high >= low, high < a.width else { return nil }
            return .bvConst(a.extract(high: high,low: low))

        case let .bvSignExtend(count, body), let .bvZeroExtend(count, body):
            guard let value = evaluate(body), case let .bvConst(a) = value,
                  count >= 0, count <= Int.max - 63 - a.width else { return nil }
            if case .bvSignExtend = expr { return .bvConst(a.signExtend(by: count)) }
            return .bvConst(a.zeroExtend(by: count))

        case let .select(array, index):
            guard case let .variable(arrName, _) = array,
                  let arrModel = arrayValues[arrName],
                  let evalIdx = evaluate(index) else { return nil }
            if let storedVal = arrModel.storeMap[evalIdx] {
                return storedVal
            }
            return arrModel.defaultValue

        default:
            return nil
        }
    }

    // MARK: - Pretty Printing

    public var description: String {
        return formatSMTLIB()
    }

    public func formatSMTLIB() -> String {
        var lines: [String] = ["(model"]

        for (sym, b) in boolValues.sorted(by: { $0.key.name < $1.key.name }) {
            lines.append("  (define-fun \(sym.name) () Bool \(b))")
        }

        for (sym, i) in intValues.sorted(by: { $0.key.name < $1.key.name }) {
            lines.append("  (define-fun \(sym.name) () Int \(i))")
        }

        for (sym, r) in realValues.sorted(by: { $0.key.name < $1.key.name }) {
            lines.append("  (define-fun \(sym.name) () Real \(r))")
        }

        for (sym, bv) in bvValues.sorted(by: { $0.key.name < $1.key.name }) {
            lines.append("  (define-fun \(sym.name) () (_ BitVec \(bv.width)) \(bv))")
        }

        lines.append(")")
        return lines.joined(separator: "\n")
    }
}

/// SMT Model Generator synthesizing joint valuations across multiple theory solvers.
public final class ModelGenerator: @unchecked Sendable {
    public init() {}

    /// Extract a unified SMTModel from the current state of theory solvers and SAT engine.
    public func generateModel(
        variables: Set<Expr>,
        satSolver: SATSolver?,
        propositionIndices: [Expr: Int32] = [:],
        lraSolver: LRASolver?,
        liaSolver: LIASolver?,
        bvSolver: BVSolver?,
        arraySolver: ArraySolver?
    ) -> SMTModel {
        var model = SMTModel()

        for v in variables {
            guard case let .variable(sym, sort) = v else { continue }

            switch sort {
            case .bool:
                if let sat = satSolver, let index = propositionIndices[v] {
                    model.boolValues[sym] = sat.modelValue(for: index)
                } else {
                    // No assigned propositional variable: choose a stable default.
                    model.boolValues[sym] = false
                }

            case .real:
                if let lra = lraSolver, let val = lra.variableValue(v) {
                    model.realValues[sym] = val
                } else {
                    model.realValues[sym] = Rational.zero
                }

            case .int:
                if let lia = liaSolver, let val = lia.integerVariableValue(v) {
                    model.intValues[sym] = val
                } else if let lra = lraSolver, let val = lra.variableValue(v) {
                    model.intValues[sym] = val.floor
                } else {
                    model.intValues[sym] = BigInt.zero
                }

            case .bitVec(let width):
                if let bv = bvSolver, let val = bv.getValue(of: v) {
                    model.bvValues[sym] = val
                } else {
                    model.bvValues[sym] = BitVector.zero(width: width)
                }

            case .array:
                model.arrayValues[sym] = (defaultValue: nil, storeMap: [:])

            default:
                break
            }
        }

        return model
    }
}
