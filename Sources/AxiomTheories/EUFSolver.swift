import Foundation
import AxiomCore
import AxiomAST
import AxiomSAT

/// E-node signature identifying an uninterpreted function application by function symbol and argument E-class IDs.
public struct ENodeSignature: Hashable, Sendable {
    public let symbol: Symbol
    public let argClasses: [Int]

    public init(symbol: Symbol, argClasses: [Int]) {
        self.symbol = symbol
        self.argClasses = argClasses
    }
}

/// A node in the EUF E-graph representing a term or subterm.
public final class ENode: @unchecked Sendable {
    public let id: Int
    public let term: Expr
    public var classId: Int
    public var parents: [Int] // IDs of ENodes that have this node's class as an argument

    public init(id: Int, term: Expr) {
        self.id = id
        self.term = term
        self.classId = id
        self.parents = []
    }
}

/// Proof step representing an edge in the congruence closure explanation forest.
public struct EUFProofEdge: Sendable {
    public let source: Int
    public let target: Int
    public let reason: Expr // The asserted equality or congruence step

    public init(source: Int, target: Int, reason: Expr) {
        self.source = source
        self.target = target
        self.reason = reason
    }
}

/// Dedicated EUF (Equality with Uninterpreted Functions) decision procedure with congruence closure,
/// backtrackable union-find, and proof forest conflict generation.
public final class EUFSolver: TheorySolver, @unchecked Sendable {
    public let theoryId: TheoryId = .euf

    private var nodes: [ENode] = []
    private var termToNodeId: [Expr: Int] = [:]
    private var sigTable: [ENodeSignature: Int] = [:]

    // Union-find forest
    private var parent: [Int] = []
    private var rank: [Int] = []

    // Undirected proof graph for conflict explanations
    private var proofAdj: [Int: [(target: Int, premises: [Expr])]] = [:]

    // Asserted disequalities: (nodeA, nodeB, originalExpr)
    private var disequalities: [(Int, Int, Expr)] = []

    // Scope undo trail for backtracking
    private struct UndoStep: Sendable {
        enum Kind {
            case union(rootPushed: Int, oldParent: Int, newRoot: Int, oldRank: Int)
            case addNode(nodeId: Int, term: Expr)
            case addSig(sig: ENodeSignature)
            case addParent(childNodeId: Int, parentNodeId: Int)
            case addDisequality
            case addProofEdge(a: Int, b: Int)
        }
        let kind: Kind
    }

    private var undoTrail: [UndoStep] = []
    private var scopeLimits: [Int] = []

    // Deductions discovered during congruence closure
    private var pendingDeductions: [TheoryDeduction] = []

    public init() {}

    // MARK: - Term Registration

    /// Register an expression and its subterms into the E-graph, returning its E-node ID.
    @discardableResult
    public func intern(term: Expr) -> Int {
        if let existing = termToNodeId[term] {
            return existing
        }

        let newId = nodes.count
        let node = ENode(id: newId, term: term)
        nodes.append(node)
        parent.append(newId)
        rank.append(0)
        termToNodeId[term] = newId
        undoTrail.append(UndoStep(kind: .addNode(nodeId: newId, term: term)))

        // Register subterms for function applications
        switch term {
        case let .apply(symbol, args, _):
            var argClassIds: [Int] = []
            for arg in args {
                let argId = intern(term: arg)
                let cId = find(argId)
                argClassIds.append(cId)
                nodes[cId].parents.append(newId)
                undoTrail.append(UndoStep(kind: .addParent(childNodeId: cId, parentNodeId: newId)))
            }
            let sig = ENodeSignature(symbol: symbol, argClasses: argClassIds)
            sigTable[sig] = newId
            undoTrail.append(UndoStep(kind: .addSig(sig: sig)))

        default:
            break
        }

        return newId
    }

    // MARK: - Union-Find with Proof Forest

    public func find(_ id: Int) -> Int {
        var curr = id
        while parent[curr] != curr {
            curr = parent[curr]
        }
        return curr
    }

    /// Merge two equivalence classes with an explicit justification expression.
    private func merge(nodeA: Int, nodeB: Int, reason: Expr, premises: [Expr]? = nil) -> TheoryResult {
        let rootA = find(nodeA)
        let rootB = find(nodeB)
        if rootA == rootB {
            return .consistent
        }

        // Link smaller rank tree to larger rank tree
        let (newRoot, subRoot) = rank[rootA] < rank[rootB] ? (rootB, rootA) : (rootA, rootB)
        let oldRank = rank[newRoot]

        parent[subRoot] = newRoot
        if rank[rootA] == rank[rootB] {
            rank[newRoot] += 1
        }

        // Record proof edge for conflict explanations
        let justification = premises ?? [reason]
        proofAdj[nodeA, default: []].append((nodeB, justification))
        proofAdj[nodeB, default: []].append((nodeA, justification))
        undoTrail.append(UndoStep(kind: .union(rootPushed: subRoot, oldParent: subRoot, newRoot: newRoot, oldRank: oldRank)))
        undoTrail.append(UndoStep(kind: .addProofEdge(a: nodeA, b: nodeB)))

        // Check if any asserted disequality is violated
        for (da, db, deqExpr) in disequalities {
            if find(da) == find(db) {
                let expl = explainEquivalence(da, db) + [deqExpr]
                return .conflict(explanation: expl)
            }
        }

        return .consistent
    }

    /// Rebuild signatures from current representatives until a fixed point.
    /// This also catches applications registered after their arguments were merged,
    /// and parents of classes merged earlier in a longer equivalence chain.
    private func closeCongruences() -> TheoryResult {
        var changed = true
        while changed {
            changed = false
            var signatures: [ENodeSignature: [Sort: Int]] = [:]
            for node in nodes {
                guard let sig = signature(of: node.id) else { continue }
                let sort = node.term.sort
                if let other = signatures[sig]?[sort] {
                    if find(other) == find(node.id) { continue }
                    let reason = Expr.eq(nodes[other].term, node.term)
                    // A congruence edge is justified by its argument equalities,
                    // not by the very conclusion it is supposed to prove.
                    var premises: [Expr] = []
                    if case let .apply(_, left, _) = nodes[other].term,
                       case let .apply(_, right, _) = node.term {
                        for (a,b) in zip(left,right) {
                            if let x=termToNodeId[a], let y=termToNodeId[b] {
                                premises.append(contentsOf: explainEquivalence(x,y))
                            }
                        }
                    }
                    let result = merge(nodeA: other, nodeB: node.id, reason: reason, premises: premises)
                    if case .conflict = result { return result }
                    pendingDeductions.append(TheoryDeduction(literal: reason, explanation: explainEquivalence(other, node.id)))
                    changed = true
                    break  // representatives may have changed; rebuild the table
                }
                signatures[sig, default: [:]][sort] = node.id
            }
            if !changed {
                let (result, parityChanged) = closeBooleanParity()
                if case .conflict = result {return result}
                if case .unknown = result {return result}
                changed=parityChanged
            }
        }
        return .consistent
    }

    private func closeBooleanParity() -> (TheoryResult, Bool) {
        if let t = termToNodeId[.boolConst(true)], let f = termToNodeId[.boolConst(false)],
           find(t) == find(f) {
            return (.conflict(explanation: explainEquivalence(t, f)),false)
        }
        for (da, db, literal) in disequalities where find(da) == find(db) {
            return (.conflict(explanation: explainEquivalence(da, db) + [literal]),false)
        }
        // An edge between Boolean equivalence classes demands opposite
        // values. All nodes of the same parity in a connected component
        // are therefore equal; disconnected components are never chosen.
        var graph: [Int: [(neighbor: Int, premises: [Expr])]] = [:]
        func addOpposite(_ a: Int, _ b: Int, _ premises: [Expr]) {
            graph[a,default:[]].append((b,premises))
            graph[b,default:[]].append((a,premises))
        }
        for (a,b,literal) in disequalities where nodes[a].term.sort == .bool
                && nodes[b].term.sort == .bool {
            let ra=find(a), rb=find(b)
            addOpposite(ra,rb,[literal]+explainEquivalence(a,ra)+explainEquivalence(b,rb))
        }
        if graph.isEmpty {return (.consistent,false)}
        // Intern both literals so an edge to only true still entails false,
        // and vice versa. Their opposition is an unconditional theory axiom.
        let t=intern(term:.boolConst(true)), f=intern(term:.boolConst(false))
        let rt=find(t), rf=find(f)
        if rt==rf {return (.conflict(explanation:explainEquivalence(t,f)),false)}
        addOpposite(rt,rf,explainEquivalence(t,rt)+explainEquivalence(f,rf))
        var colors: [Int: Bool] = [:]
        var changed=false
        for start in graph.keys.sorted() where colors[start]==nil {
            colors[start]=false
            var queue=[start], next=0
            var premises:[Expr]=[]
            var seenPremises=Set<Expr>()
            while next<queue.count {
                let here=queue[next]
                next+=1
                let opposite = !colors[here]!
                for edge in graph[here] ?? [] {
                    for p in edge.premises where seenPremises.insert(p).inserted {premises.append(p)}
                    if let color=colors[edge.neighbor] {
                        if color != opposite {return (.conflict(explanation:premises),false)}
                    }else{
                        colors[edge.neighbor]=opposite
                        queue.append(edge.neighbor)
                    }
                }
            }
            var representatives:[Bool:Int]=[:]
            for node in queue {
                let color=colors[node]!
                if let representative=representatives[color] {
                    if find(representative)==find(node) {continue}
                    let literal=Expr.eq(nodes[representative].term,nodes[node].term)
                    let result=merge(nodeA:representative,nodeB:node,reason:literal,premises:premises)
                    if case .conflict=result {return (result,false)}
                    if case .unknown=result {return (result,false)}
                    pendingDeductions.append(TheoryDeduction(literal:literal,explanation:premises))
                    changed=true
                }else{representatives[color]=node}
            }
        }
        return (.consistent,changed)
    }

    private func signature(of nodeId: Int) -> ENodeSignature? {
        guard case let .apply(symbol, args, _) = nodes[nodeId].term else { return nil }
        var argClasses: [Int] = []
        for arg in args {
            guard let id = termToNodeId[arg] else { return nil }
            argClasses.append(find(id))
        }
        return ENodeSignature(symbol: symbol, argClasses: argClasses)
    }

    // MARK: - Explanations

    /// Trace shortest path between two nodes in the proof graph using BFS to find justifying equalities.
    public func explainEquivalence(_ start: Int, _ end: Int) -> [Expr] {
        if start == end { return [] }
        var visited = Set<Int>([start])
        var queue = [start]
        var next = 0
        var parentEdge = [Int: (prev: Int, premises: [Expr])]()

        // Keep a monotone cursor; removing the first Array element shifts
        // the remaining frontier on every dequeue (quadratic for wide trees).
        while next < queue.count {
            let u = queue[next]
            next += 1
            if u == end { break }
            for edge in proofAdj[u] ?? [] {
                if !visited.contains(edge.target) {
                    visited.insert(edge.target)
                    parentEdge[edge.target] = (u, edge.premises)
                    queue.append(edge.target)
                }
            }
        }

        var result: [Expr] = []
        var curr = end
        while let edge = parentEdge[curr] {
            result.append(contentsOf: edge.premises)
            curr = edge.prev
        }
        return result
    }

    // MARK: - TheorySolver Conformance

    public func pushScope() {
        scopeLimits.append(undoTrail.count)
    }

    public func popScope() {
        guard let limit = scopeLimits.popLast() else { return }
        while undoTrail.count > limit {
            let step = undoTrail.removeLast()
            switch step.kind {
            case let .union(rootPushed, oldParent, newRoot, oldRank):
                parent[rootPushed] = oldParent
                rank[newRoot] = oldRank
            case let .addProofEdge(a, b):
                if var listA = proofAdj[a], !listA.isEmpty {
                    listA.removeLast()
                    proofAdj[a] = listA
                }
                if var listB = proofAdj[b], !listB.isEmpty {
                    listB.removeLast()
                    proofAdj[b] = listB
                }
            case let .addNode(nodeId, term):
                termToNodeId.removeValue(forKey: term)
                if nodeId == nodes.count - 1 {
                    nodes.removeLast()
                    parent.removeLast()
                    rank.removeLast()
                }
            case let .addSig(sig):
                sigTable.removeValue(forKey: sig)
            case let .addParent(childId, parentId):
                if childId < nodes.count {
                    nodes[childId].parents.removeAll { $0 == parentId }
                }
            case .addDisequality:
                _ = disequalities.popLast()
            }
        }
        pendingDeductions.removeAll(keepingCapacity: true)
    }

    public func reset() {
        nodes.removeAll(keepingCapacity: true)
        termToNodeId.removeAll(keepingCapacity: true)
        sigTable.removeAll(keepingCapacity: true)
        parent.removeAll(keepingCapacity: true)
        rank.removeAll(keepingCapacity: true)
        proofAdj.removeAll(keepingCapacity: true)
        disequalities.removeAll(keepingCapacity: true)
        undoTrail.removeAll(keepingCapacity: true)
        scopeLimits.removeAll(keepingCapacity: true)
        pendingDeductions.removeAll(keepingCapacity: true)
    }

    public func assertLiteral(_ literal: Expr) -> TheoryResult {
        switch literal {
        case let .eq(lhs, rhs):
            let idA = intern(term: lhs)
            let idB = intern(term: rhs)
            let result = merge(nodeA: idA, nodeB: idB, reason: literal)
            if case .conflict = result { return result }

        case let .distinct(args):
            if args.count > 256 { return .unknown }
            if args.count > 2 && args.allSatisfy({$0.sort == .bool}) {
                return .conflict(explanation: [literal])
            }
            let ids = args.map { intern(term: $0) }
            for i in ids.indices {
                for j in ids.indices.dropFirst(i + 1) {
                    disequalities.append((ids[i], ids[j], literal))
                    undoTrail.append(UndoStep(kind: .addDisequality))
                }
            }

        case let .not(inner):
            if case let .distinct(args) = inner {
                if args.count <= 1 { return .conflict(explanation: [literal]) }
                // The raw EUF interface cannot encode an arbitrary
                // disjunction. SMTSolver lowers it through SAT instead.
                guard args.count == 2 else { return .unknown }
                let idA=intern(term:args[0])
                let idB=intern(term:args[1])
                let result=merge(nodeA:idA,nodeB:idB,reason:literal)
                if case .conflict = result { return result }
                return closeCongruences()
            }
            if case let .eq(lhs, rhs) = inner {
                let idA = intern(term: lhs)
                let idB = intern(term: rhs)
                disequalities.append((idA, idB, literal))
                undoTrail.append(UndoStep(kind: .addDisequality))
            } else if isBooleanTerm(inner) {
                let id = intern(term: inner)
                let truth = intern(term: .boolConst(false))
                let result = merge(nodeA: id, nodeB: truth, reason: literal)
                if case .conflict = result { return result }
            }

        default:
            if isBooleanTerm(literal) {
                let id = intern(term: literal)
                let truth = intern(term: .boolConst(true))
                let result = merge(nodeA: id, nodeB: truth, reason: literal)
                if case .conflict = result { return result }
            }
        }
        return closeCongruences()
    }

    private func isBooleanTerm(_ term: Expr) -> Bool {
        guard term.sort == .bool else { return false }
        switch term {
        case .apply, .variable, .boolConst: return true
        default: return false
        }
    }

    /// A Boolean argument is a two-element domain, not an infinite
    /// uninterpreted sort. Parity closure proves equalities common to all
    /// valuations, but a remaining disconnected component needs a witness.
    /// Search a bounded finite set without merging speculative classes in
    /// the persistent graph or adding speculative proof premises.
    private func checkFiniteBooleanArguments() -> TheoryResult {
        let usesBooleanArguments = nodes.contains { node in
            guard case let .apply(_, arguments, _) = node.term else { return false }
            return arguments.contains { $0.sort == .bool }
        }
        if !usesBooleanArguments { return .consistent }

        let count = nodes.count
        let trueRoot = termToNodeId[.boolConst(true)].map {find($0)} ?? count
        let falseRoot = termToNodeId[.boolConst(false)].map {find($0)} ?? count+1
        let representatives = nodes.map { find($0.id) }
        let free = Set(nodes.filter { $0.term.sort == .bool }.map { representatives[$0.id] })
            .filter { $0 != trueRoot && $0 != falseRoot }.sorted()
        // A cap is a deliberate incompleteness boundary; never interpret
        // an unexplored valuation as a satisfactory theory assignment.
        guard free.count <= 12 && count <= 2048 else { return .unknown }
        var budget = 500_000
        for valuation in 0..<(1 << free.count) {
            var local = representatives + [count,count+1]
            func root(_ id: Int) -> Int {
                var i=id
                while local[i] != i { i=local[i] }
                return i
            }
            @discardableResult
            func unite(_ a: Int,_ b: Int) -> Bool {
                let x=root(a), y=root(b)
                if x==y {return false}
                local[y]=x
                return true
            }
            for (bit, r) in free.enumerated() {
                unite(r, ((valuation >> bit) & 1)==0 ? falseRoot:trueRoot)
            }
            func contradiction() -> Bool {
                if root(trueRoot)==root(falseRoot) {return true}
                return disequalities.contains { root($0.0)==root($0.1) }
            }
            if contradiction(){continue}
            var changed=true
            while changed {
                budget -= count + disequalities.count + 1
                if budget < 0 {return .unknown}
                changed=false
                var signatures:[ENodeSignature:[Sort:Int]]=[:]
                for node in nodes {
                    guard case let .apply(symbol,args,_) = node.term else {continue}
                    let argIds=args.compactMap{termToNodeId[$0]}
                    if argIds.count != args.count {return .unknown}
                    let key=ENodeSignature(symbol:symbol,argClasses:argIds.map{root($0)})
                    let sort=node.term.sort
                    if let other=signatures[key]?[sort] {
                        if unite(other,node.id){changed=true}
                    }else{signatures[key,default:[:]][sort]=node.id}
                }
                if contradiction(){break}
            }
            if !contradiction() {return .consistent}
        }
        // Every complete valuation conflicts. The conjunction of all current
        // asserted proof premises suffices; branch choices are not premises.
        var seen=Set<Expr>(), premises:[Expr]=[]
        for (_,_,literal) in disequalities where seen.insert(literal).inserted {
            premises.append(literal)
        }
        for id in proofAdj.keys.sorted() {
            for edge in proofAdj[id] ?? [] {
                for premise in edge.premises where seen.insert(premise).inserted {
                    premises.append(premise)
                }
            }
        }
        return .conflict(explanation:premises)
    }

    public func checkConsistency() -> TheoryResult {
        let result=closeCongruences()
        if case .consistent=result {return checkFiniteBooleanArguments()}
        return result
    }

    public func propagateDeductions() -> [TheoryDeduction] {
        let deductions = pendingDeductions
        pendingDeductions.removeAll(keepingCapacity: true)
        return deductions
    }

    public func collectSharedTerms() -> [Expr] {
        return nodes.map { $0.term }
    }

    /// Check if two expressions are proven equivalent in the current E-graph.
    public func areEquivalent(_ a: Expr, _ b: Expr) -> Bool {
        guard let idA = termToNodeId[a], let idB = termToNodeId[b] else {
            return false
        }
        return find(idA) == find(idB)
    }

    /// Check if two expressions are proven disequal in the current E-graph.
    public func areDisequal(_ a: Expr, _ b: Expr) -> Bool {
        guard let idA = termToNodeId[a], let idB = termToNodeId[b] else {
            return false
        }
        let rootA = find(idA)
        let rootB = find(idB)
        if let t=termToNodeId[.boolConst(true)], let f=termToNodeId[.boolConst(false)] {
            let rt=find(t), rf=find(f)
            if rt != rf && ((rootA==rt && rootB==rf)||(rootA==rf && rootB==rt)) {return true}
        }
        for (da, db, _) in disequalities {
            let rA = find(da)
            let rB = find(db)
            if (rA == rootA && rB == rootB) || (rA == rootB && rB == rootA) {
                return true
            }
        }
        return false
    }
}
