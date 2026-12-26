# Exact rational polyhedral mathematics

A standalone Swift study of finite closed rational inequalities, not an extension of the actual SMT runtime, source-code verifier or any physical or financial system. It operates on synthetic finite rational arrays and uses native arbitrary-precision Rational values throughout.

The first milestone applies Fourier–Motzkin elimination with nonnegative row-combination provenance. Combining an upper and a lower bound eliminates their common last coordinate; zero-coefficient rows pass through. One-sided constraints disappear in projection because the removed coordinate can always be selected on the unbounded side. Positive normalization preserves semantics and exact provenance; for equal left sides, the tightest bound is sufficient. At each stage a contradictory constant row supplies an exact Farkas witness. Otherwise reverse lifting constructs a feasible rational point using the surviving intervals.

Independent verification checks each original inequality on the candidate point or verifies that nonnegative multipliers cancel all coefficients and imply a strictly negative bound. Finite row and generation-work budgets yield unknown, not a guessed answer. Inputs support dimension 0–12, up to 128 initial inequalities, and explicit row/work bounds. Worst-case Fourier–Motzkin row counts can grow exponentially; no general speedup is claimed.

Native acceptance includes 625 pairs of one-dimensional halfspaces compared to an independent interval oracle, 225 boxed two-dimensional cuts compared to exact corner minima, a unique fractional lift, explicit false contradiction witnesses and exact budget cutoff.

Next milestones: explicit projection-chain certificate with independent completeness replay and per-stage row provenance; canonical detached serialization; native offline mathematical CLI and reproducible standalone source package; representative bounded elimination growth and independent projection membership controls. Completion requires native tests, replay and isolated package acceptance, not a narrow feasibility demo.
