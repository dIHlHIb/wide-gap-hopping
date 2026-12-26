# Review status

Research draft · 26 December 2026

Proofs, programs and text were produced with heavy use of AI systems. No human expert or journal has reviewed this work.

| Part | State |
| --- | --- |
| Paper, Sections 1 to 7 | Three AI readings, none by the author, followed every step and found no gap. |
| Paper, Section 8 | A second proof of the same theorem, written during the second reading together with the Lean files. A third AI reading, which wrote neither, followed every step and compared the text with the Lean files. |
| `lean/` | Accepted by Lean 4.19.0 with the axioms `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`. The third AI reading compared the definitions and statements with the paper and with Zhang and Cao, and rebuilt all files. |
| `check.py`, `walks.py` | Run successfully. They cover small cases, the numerical estimates and random walks, not the general theorem. |

## Proved in Lean

For all d ≥ 2, s = 2d + 1 and all k ≥ 3, with the definitions in [Defs.lean](lean/WideGap/Defs.lean):

* `extremal_bounds`: if an optimal uniform word has gap d − 1, then 2(k − 2)s ≤ 3k² − 2k and s < 262,144. This is Theorem 1 of the paper.
* `gap_bound`: if 2(k − 2)s > 3k² − 2k or s ≥ 262,144, then the gap is at most d − 2 = (s − 5)/2. This is Conjecture 4.1 of Zhang and Cao for odd s in that range.
* `gap_le`: the gap is at most d − 1. `peak_attained`: some shift has exactly k coincidences.
* Examples: the word with s = 11, k = 3 satisfies all hypotheses of `gap_bound` and attains its bound. A word with s = 5, k = 2 has gap d − 1, so the conjectured bound d − 2 needs k ≥ 3.

The Lean proof follows Section 8 of the paper, not Sections 3 to 7. From Section 2 it proves the insertion budget, by a different count, and the short bound.

## Not proved in Lean

* The first proof (Sections 3 to 7).
* The remaining cases of the conjecture, which are open here, and any statement about existence or sharp constants.
* The comparison with earlier work, and the finite search results of the programs.

The literature search was limited by access to citation indexes. Priority is unconfirmed.
