# Boolean parity in scoped congruence closure

Every disequality between Boolean-valued equivalence classes imposes an
opposite-value edge. Two-coloring a connected component is necessary:
an odd cycle is contradictory. Moreover, nodes in the same color class
are equal in *every* Boolean assignment satisfying those edges. Thus any
even-length path entails equality of its endpoints, without choosing a
truth value for either disconnected component. The true/false literals
are joined by their unconditional opposite edge, so anchored parity
entails specific constants (interning both literals even when only one
was mentioned).

After a successful coloring pass, merge each connected color class,
then rerun ordinary function congruence and parity to a fixed point.
The number of successful unions is bounded by the number of registered
nodes. Each parity scan walks the quotient graph and gathers actual
asserted disequalities and equivalence path premises. The proof forest
stores premise arrays. Function congruence uses the premise paths for
corresponding equal arguments rather than assuming its own conclusion.
Parity reasons may include a whole component: sound, not minimal.
Scope rollback removes derived merges and associated proof edges exactly
through the same existing undo trail. No arbitrary Boolean assignment is
created or retained. The result is a necessary propagation/refutation
mechanism, not completeness for arbitrary Boolean-valued uninterpreted
functions mixed across independently unanchored components or general
finite sorts.

Native tests assert even-path-derived function equality and contradiction
with only actual asserted premises; anchored constants with disconnected
controls; equivalent Boolean array positions; and scope rollback.


## Finite Boolean arguments beyond parity

The parity graph derives equalities common to all colorings of a component. It does not choose orientations of disconnected components. When Boolean terms appear as arguments of an uninterpreted function, however, treating those components as arbitrarily many distinct objects is unsound: a unary Boolean function can have at most two distinct outputs.

After ordinary congruence/parity closure, a bounded finite check snapshots the existing equivalence representatives, enumerates at most 12 unanchored Boolean classes, identifies each with true or false in a **local** union-find, and repeats function congruence until stable. A valuation is admissible only if every asserted disequality and the unconditional true/false opposition remain satisfied. Boolean-valued applications are assigned as well, so nested applications participate in the same fixed point. Return consistent on an actual finite witness for this EUF fragment; return conflict only when every valuation is rejected. The conflict explanation uses the conjunction of current asserted equality/disequality proof premises, not any branch choice. A witness never mutates persistent classes or deduction state.

Term count and operation budgets bound the check; exhaustion yields UNKNOWN, never a fabricated satisfying assignment. Pure Boolean parity without Boolean arguments does not need enumeration. This is an EUF finite-Boolean-domain extension, not completeness for all SMT combinations. Native controls cover impossible three outputs, a realizable four-output Boolean tuple function, nested Boolean results, scope pop, and budget exhaustion.
