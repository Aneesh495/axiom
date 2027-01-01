# Exact arithmetic pins in finite Boolean arrangements

The equality solver treats ordinary ground terms as classes, but distinct
canonical integer or real literal constants have fixed, unequal numerical
values. If f : Bool → Int is uninterpreted, asserting f(a)=0, f(b)=1,
f(c)=2 forces three distinct outputs, impossible over two Boolean input
values. The original combination routine returned SAT for this conjunction.

The bounded combined check now registers implied pairwise disequalities
between distinct canonical numeric literals of the same sort into EUF.
A finite-domain conflict is then checked against the original asserted
literals. Rational constants are canonicalized by the existing exact
Rational representation, so 1/2 and 2/4 are one value rather than a
fabricated conflict. No disequality is inferred from arbitrary chosen
arithmetic model values.

The same bound of 128 distinct endpoints applies separately to the literal
set. The pairwise exchange is O(C²) in the number of constants. An unresolved
interpreted equality arrangement still returns UNKNOWN until a joint witness
for the local theories can be established. Strict-order path exchange remains
in place. The native regressions cover pinned integer and rational values,
equivalent rational spellings, and an affine chain that already must not
return SAT. These controls do not establish complete arbitrary affine
consequences or full SMT theory combination.
