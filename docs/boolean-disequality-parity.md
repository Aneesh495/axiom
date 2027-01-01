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
