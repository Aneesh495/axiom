# Read-over-write closure and index arrangements

For a store term (s=store(a,i,v)) and an observed select (select(s,j)),
the deterministic McCarthy rules are (i=j\Rightarrow select(s,j)=v)
and (i\ne j\Rightarrow select(s,j)=select(a,j)). The second rule
introduces a select on the base array. With nested stores, a single sweep
over the initial selects misses the next read-over-write implication.
Derived equalities may also enable rules whose premises were not known
earlier.

The solver saturates observed store/select pairs, recording asserted
consequences and revisiting newly introduced selects and equality facts
until no deterministic progress remains. For an undecided index pair it
probes both conditional consequences in isolated EUF scopes. A proved
conflict in both cases refutes the current conjunction; a proved conflict
in just one forces the opposite relation, after which saturation resumes.
A locally consistent trial alone is not a proof of a global arrangement:
if neither direction can be forced the solver returns UNKNOWN rather
than discard a branch and claim consistency. Unknown theory results
are never treated as proof of conflict. A 100,000-pair/probe and
256-round budget returns UNKNOWN on exhaustion. This conservative
fragment does not claim complete extensional-array or combined
Nelson-Oppen decision coverage.

The native regression uses two nested stores whose indices are explicitly
distinct from the read index, requiring the read to equal the base-array
read. Contradiction and equality controls exercise the actual ArraySolver.
Further controls distinguish compatible unresolved arrangements from two
constraints forcing opposite index relations.
