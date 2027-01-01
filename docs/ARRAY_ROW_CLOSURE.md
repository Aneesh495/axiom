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

## Theory routing and internal identity

Purification uses proxy variables for alien subterms. An equality between
two array reads may have a scalar result sort, so assigning theory
membership only from that result loses the original select/store terms.
Likewise a disequality between symbolic index variables need not itself
have array sort. The array solver now receives the original equality
literals (including index relations), while the other theories retain
the purified representation. The array solver's EUF view is a relaxation
of interpreted arithmetic, not a replacement for arithmetic semantics.
The top-level solver reports UNKNOWN for an otherwise consistent
arrangement containing interpreted array index or element sorts,
unsupported array constructors, user-function applications or other
unverified combinations; a proved contradiction still returns UNSAT.

Generated extensional indices, array operator identities and purification
proxies are allocated from an internal symbol identity space separate from
text interning. A user variable with the same display spelling is not
the same symbol, even if declared later. On scope exit the purifier
restores its proxy map and definition frontier, and the coordinator
restores its active assertion and deduction frontier. The original
array terms, rather than stale proxies from a previous check, determine
the current result.

The native checks cover top-level literal and CDCL(T) paths, scoped
assumptions, parsed script execution, matching direct array witnesses,
and name collisions. An array SAT verdict in the supported observed
symbolic fragment does not provide a concrete array model; model output
is unavailable until such a witness is implemented. The closure budget
and unsupported combination behavior remain explicit.
