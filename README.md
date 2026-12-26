# A uniform alphabet threshold for optimal wide-gap frequency hopping

dIHlHIb · 26 December 2026 · Research draft

[Zhang and Cao, Conjecture 4.1, p. 11](https://arxiv.org/pdf/2611.11747#page=11) propose that an optimal uniform wide-gap hopping sequence with odd alphabet size s and multiplicity k ≥ 3 has minimum gap at most (s−5)/2. Their [Theorem 1.2](https://arxiv.org/pdf/2611.11747#page=2) proves the bound for k = 3 and for k ≥ 4 with s ≥ k(k−1)+1. They also report searches covering k = 4, 5 and odd 7 ≤ s ≤ k(k−1)−1.

**The bound holds for every odd s ≥ 262,144, independently of k.** It also holds whenever

    2(k−2)s > 3k² − 2k.

For k = 10, the second test gives every odd s from 19 onward, compared with 91 in Theorem 1.2. For k = s = 262,145, only the constant cutoff applies. The argument builds on Zhang and Cao's reversal bound. It counts matches near shifts s and 2s after converting all elapsed times back to the original period. A second, shorter proof in Section 8 of the paper works in the original period throughout. **This second proof is checked in Lean 4**, for all parameters in the stated range.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Review status](STATUS.md) · [Lean proof](lean/WideGap/Main.lean)

## Parameters

Take odd s ≥ 5. In one period of n = ks symbols, each integer from 0 through s−1 occurs exactly k times. For **every** cyclic shift from 1 through n−1, at most k positions match. The peak equals k by averaging. The gap is the minimum ordinary absolute difference of successive symbols, including the last-to-first transition, minus one. The term *wide-gap* requires positive gap. The proof also covers smaller gaps automatically.

## Reproduce the checks

Run one command here with Python 3.8 or newer. Only the standard library is used.

    python3 -B check.py

* Integer calculations verify the bounds P/n > 0.833 and P/n < 0.819 under the contradiction hypothesis. They check rational versions of the estimates as well.
* Direct enumeration at s = 5, k = 3 gives 728 uniform cyclic words starting at zero with every step at least 2. Their smallest peak correlation is 4. The checker also evaluates every shift of three examples, including the sharp s = 11 case from [Li et al., Theorem 1](https://arxiv.org/pdf/2506.00945#page=9).
* A second search enumerates transition multiplicities and closed walks, charging repeated neighbors against the shift-2 limit. It checks all odd s from 5 through the listed endpoints. A surviving word must have every step at least (s−1)/2 and peak at most k.

| k | Largest s tested | Surviving words starting at the middle symbol |
|---|---|---|
| 2 | 9 | 2s for each tested s |
| 3 | 11 | 0 |
| 4 | 13 | 0 |
| 5 | 21 | 0 |
| 6 | 13 | 0 |

The two searches agree where they overlap. As a control, raising the allowed peak by one at s = 5 gives 84 words for k = 3 and 128 for k = 4 with either search. [Walk tests](walks.py) check signed progress, windows, cuts, inserted vertices and pair counts. The synthetic walks need not be optimal or uniform.

## Check the formal proof

With Lean 4.19.0 on the path and no other library, run

    sh lean/build.sh

It compiles twelve files in a few minutes, refuses `sorry`, `native_decide` and added axioms, and prints the axioms used. [Defs.lean](lean/WideGap/Defs.lean) has the definitions on one page and [Main.lean](lean/WideGap/Main.lean) the statements: `extremal_bounds` is Theorem 1, `gap_bound` the resulting case of the conjecture.

| File | Content |
|---|---|
| Defs, Main, Extras, Audit | Definitions, theorems, examples, axioms |
| Link, Insert, Short | From words to walks, the insertion budget, the linear bound |
| Sums, Walk, Repeat, Budget, Final | Counting, cost of a change of direction, the constant cutoff |

## Limits

The result is partial. Infinitely many pairs with small odd s and growing k lie outside both tests. No sharp threshold, construction for the remaining cases, or resolution of the separate existence conjecture is claimed. The proof uses full periodic autocorrelation and ordinary frequency spacing. The finite tests do not prove the general theorem.

## Review and reuse

Proofs, programs and text were produced with heavy use of AI systems. Three AI reviews re-derived the first proof. The second review also wrote the second proof and the Lean files. The third review read both. No human expert or journal has reviewed this work. The first proof and the comparison with earlier work are on paper only. See [STATUS.md](STATUS.md).

Code is under MIT. Text is under CC BY 4.0. See [LICENSE](LICENSE) and [citation metadata](CITATION.cff).
