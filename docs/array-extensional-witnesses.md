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
