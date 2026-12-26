import WideGap.Final
import WideGap.Short

/-!
# The theorem of the paper

`s = 2 d + 1` with `d ≥ 2`, multiplicity `k ≥ 3`, period `n = k s`. The definitions of
`OptimalUniform` and `gap` are in `WideGap/Defs.lean`.
-/

namespace WideGap

/-- **Theorem 1 of the paper.** If the gap of an optimal uniform word over `2 d + 1` symbols is
`d - 1`, then `2 (k - 2) s ≤ 3 k ^ 2 - 2 k` and `s < 262144`, where `s = 2 d + 1`. -/
theorem extremal_bounds (d k : Nat) (hd : 2 ≤ d) (hk : 3 ≤ k) (x : Nat → Nat)
    (hx : OptimalUniform k (2 * d + 1) x) (he : gap x (k * (2 * d + 1)) = (d : Int) - 1) :
    2 * ((k : Int) - 2) * (2 * d + 1) ≤ 3 * (k : Int) ^ 2 - 2 * k ∧ 2 * d + 1 < 262144 := by
  have W := wide_of hd hk hx (by unfold gap at he; omega)
  exact ⟨W.linear, Nat.lt_of_not_le (fun hs => W.toPer.large_impossible hk W.size hs)⟩

/-- The gap never exceeds `d - 1`: look at a step next to the middle symbol. -/
theorem gap_le (d k : Nat) (hk : 1 ≤ k) (x : Nat → Nat)
    (hx : OptimalUniform k (2 * d + 1) x) : gap x (k * (2 * d + 1)) ≤ (d : Int) - 1 := by
  have hn : 0 < k * (2 * d + 1) := Nat.mul_pos (by omega) (by omega)
  have h1 := hx.uniform d (by omega)
  have h2 : ∃ i, i < k * (2 * d + 1) ∧ x i = d := by
    refine Classical.byContradiction (fun hc => ?_)
    have : occ x (k * (2 * d + 1)) d = 0 := by
      unfold occ
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i hi h
      exact hc ⟨i, List.mem_range.1 hi, by simpa using h⟩
    omega
  obtain ⟨i, hi, h⟩ := h2
  have h3 := (minStep_spec x hn).1 i hi
  have h4 := hx.range _ (Nat.mod_lt (i + 1) hn)
  unfold step dist at h3
  rw [h] at h3
  unfold gap; omega

/-- **The odd branch of Conjecture 4.1 of arXiv:2611.11747 in the range of the paper.** The gap is
at most `d - 2 = (s - 5) / 2` whenever `2 (k - 2) s > 3 k ^ 2 - 2 k` or `s ≥ 262144`. -/
theorem gap_bound (d k : Nat) (hd : 2 ≤ d) (hk : 3 ≤ k) (x : Nat → Nat)
    (hx : OptimalUniform k (2 * d + 1) x)
    (hr : 3 * (k : Int) ^ 2 - 2 * k < 2 * ((k : Int) - 2) * (2 * d + 1) ∨ 262144 ≤ 2 * d + 1) :
    gap x (k * (2 * d + 1)) ≤ (d : Int) - 2 := by
  have h1 := gap_le d k (by omega) x hx
  by_cases he : gap x (k * (2 * d + 1)) = (d : Int) - 1
  · have := extremal_bounds d k hd hk x hx he
    omega
  · omega

end WideGap
