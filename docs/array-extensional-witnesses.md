# Scope-aware extensional witnesses

For an asserted array disequality a != b, extensionality permits a fresh
index k with select(a,k) != select(b,k). Rechecking an unchanged solver
does not require another fresh index: the same existential witness and
its assertion continue to establish the constraint. Use a map keyed by
the exact active disequality literal, including repeated assertions.
Generated symbols remain distinct from user symbols.

The EUF trail and witness map are snapshotted at the same push. Pop
restores the former map, then recollects original terms. On the next
consistency check, selects from retained witnesses are reinserted into the
ROW work set without reasserting an already retained fact. A witness
created only inside a popped scope is not retained. Reset clears both.
The count reports live distinct witnesses, not an estimate of all EUF
terms or a claim that general array solving is complete.

The standard native suite repeats checks on duplicate assertions, adds
and pops nested disequalities and a contradiction, reintroduces an
assertion and resets. The same permanent fixture exposes the old repeated
allocation and verifies bounded witness counts and consistency results.

## Finite index sorts

The fresh-witness construction assumes an unbounded or sufficiently
unconstrained index domain. Boolean indices have exactly two values;
small bit-vector indices have exactly 2^w values. Treating a fresh
uninterpreted index as an additional Boolean or bit-vector value is
unsound.

For Bool and bit-vector widths 1 through 4, enumerate the complete
domain and collect the pair of selects at each index. After ROW
saturation, any proved unequal pair satisfies the disequality. If all
pairs are proved equal, refute the disequality. If exactly one pair
remains possible, assert that pair's disequality, then repeat ROW
saturation. If multiple choices remain unresolved, return UNKNOWN
rather than selecting one without search. Larger finite or composite
index sorts and recursive array element extensionality remain
conservatively unsupported. The finite domain contributes at most
16 select pairs per literal per pass, with 16 saturation passes bounded
in addition to the existing ROW budget. Scope restoration retains
only in-scope asserted consequences.
