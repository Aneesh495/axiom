# Finite Boolean domains and strict arithmetic ordering

The EUF solver cannot assign a third distinct result to a unary function whose
only argument has sort Bool. Congruence ensures that equal arguments imply equal
results; Bool has only two possible values. Independent arithmetic and EUF
feasibility checks are insufficient to establish a joint model.

## Sound exchange

For each asserted strict comparison \(x<y\), retain an edge from \(x\) to \(y\)
between the original terms. Reverse greater-than comparisons and complement
negated non-strict comparisons. A nonempty path implies x<y by transitivity and
therefore x != y. A path from a vertex to itself contradicts irreflexivity.
Pass each implied disequality to EUF, which can then reject impossible finite
domains or congruent unequal terms. A conflict is justified conservatively by
the complete set of asserted original literals for the current arrangement.

For three Boolean inputs a, b, c and a unary integer-valued function f, the
constraints f(a)<f(b)<f(c) imply three pairwise distinct function results. At
least two inputs must coincide, so the constraints are unsatisfiable. No
arithmetic model value is used to infer equality.

The check uses bounded graph traversal on at most 128 original endpoints.
Reachability costs O(V(V+E)); at most V² disequalities enter the scoped EUF
solver. EUF's internal finite-domain witness search has separate work limits.
A larger graph or a locally consistent but unjoined arithmetic and Boolean
arrangement produces UNKNOWN, not SAT. This is intentionally incomplete:
non-strict comparisons, arbitrary affine consequences, and merging local
arithmetic and Boolean assignments require a complete arrangement witness.
Ordinary arithmetic without these finite-domain applications is unaffected.

## Regression controls

The native Swift test runner covers a three-output strict chain, a reversed
real-valued comparison with a negated bound, a congruent pair under strict order,
incremental pop/reset, an unresolved feasible arrangement, and ordinary real
arithmetic. The test guarantees cover these constraints, not arbitrary SMT
theory combinations.
