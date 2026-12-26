import WideGap.Main

/-! Remarks of the paper's first section, and examples showing that the hypotheses can be met. -/

namespace WideGap

/-- The peak of an optimal uniform word is exactly `k`: some shift has `k` coincidences. -/
theorem peak_attained (k s : Nat) (hk : 2 ≤ k) (hs : 1 ≤ s) (x : Nat → Nat)
    (hx : OptimalUniform k s x) : ∃ u, 0 < u ∧ u < k * s ∧ hits x (k * s) u = k := by
  refine Classical.byContradiction (fun hc => ?_)
  have hn : 0 < k * s := Nat.mul_pos (by omega) (by omega)
  have hh : ∀ u, (hits x (k * s) u : Int)
      = sm (fun i => ind (pw x (k * s) (i + u) = pw x (k * s) i)) (k * s) := by
    intro u
    unfold hits
    rw [length_filter_range]
    apply sm_congr; intro i hi
    apply ind_congr
    unfold pw; rw [Nat.mod_eq_of_lt hi]; simp
  have h1 : sm (fun u => (hits x (k * s) u : Int)) (k * s) = ((k * s : Nat) : Int) * k := by
    rw [sm_congr (fun u _ => hh u), sm_swap, ← sm_const]
    apply sm_congr; intro i hi
    have h2 := sm_period (f := fun v => ind (pw x (k * s) v = pw x (k * s) i)) (n := k * s) (lo := 0)
      (fun v _ => by (try simp only []); rw [pw_per]) i (by omega)
    rw [h2]
    have h3 := hx.uniform (pw x (k * s) i) (hx.range _ (Nat.mod_lt i hn))
    unfold occ at h3
    have h4 := length_filter_range (fun j => x j == pw x (k * s) i) (k * s)
    rw [h3] at h4
    rw [h4]; apply sm_congr; intro j hj
    apply ind_congr
    simp only [Nat.zero_add, beq_iff_eq]
    unfold pw; rw [Nat.mod_eq_of_lt hj]
  obtain ⟨m, hm⟩ : ∃ m, k * s = m + 1 := ⟨k * s - 1, by omega⟩
  have h5 := sm_split (fun u => (hits x (k * s) u : Int)) 1 m
  rw [show 1 + m = k * s by omega, h1] at h5
  have h6 : sm (fun u => (hits x (k * s) u : Int)) 1 ≤ ((k * s : Nat) : Int) := by
    rw [sm_succ, sm_zero]
    have : hits x (k * s) 0 ≤ k * s := by
      have := List.length_filter_le (fun i => x ((i + 0) % (k * s)) == x i) (List.range (k * s))
      rw [List.length_range] at this; exact this
    omega
  have h7 : sm (fun i => (hits x (k * s) (1 + i) : Int)) m ≤ sm (fun _ => (k : Int) - 1) m := by
    apply sm_mono; intro i hi
    have h8 := hx.peak (1 + i) (by omega) (by omega)
    have h9 : hits x (k * s) (1 + i) ≠ k := fun h => hc ⟨1 + i, by omega, by omega, h⟩
    omega
  rw [sm_const, Int.mul_sub, Int.mul_one] at h7
  rw [show ((k * s : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul] at h5
  omega

/-- A word of Li, Li, Zeng and Li with `s = 11`, `k = 3`: the lists `a i mod 11`, `0 ≤ i < 11`,
for `a = 4, 5, 6`. -/
def word33 (i : Nat) : Nat := ((4 + i / 11) * (i % 11)) % 11

set_option maxRecDepth 20000 in
theorem word33_optimal : OptimalUniform 3 (2 * 5 + 1) word33 where
  range := by decide
  uniform := by decide
  peak := by
    have h : ∀ u, u < 3 * (2 * 5 + 1) → 0 < u → hits word33 (3 * (2 * 5 + 1)) u ≤ 3 := by decide
    exact fun u h0 hu => h u hu h0

/-- Its gap is `d - 2 = 3`, so `gap_bound` cannot be improved at these parameters. -/
theorem word33_gap : gap word33 (3 * (2 * 5 + 1)) = ((5 : Nat) : Int) - 2 := by decide

/-- These parameters satisfy the first condition of `gap_bound`. -/
theorem word33_range : 3 * ((3 : Nat) : Int) ^ 2 - 2 * (3 : Nat)
    < 2 * (((3 : Nat) : Int) - 2) * (2 * (5 : Nat) + 1) := by decide

/-- A word with `k = 2`, `s = 5` and gap `d - 1 = 1`: for `k = 2` the bound `d - 2` of the
conjecture fails, and `gap_le` is attained. -/
def word10 (i : Nat) : Nat := [0, 2, 0, 3, 1, 4, 2, 4, 1, 3].getD i 0

theorem word10_optimal : OptimalUniform 2 (2 * 2 + 1) word10 where
  range := by decide
  uniform := by decide
  peak := by
    have h : ∀ u, u < 2 * (2 * 2 + 1) → 0 < u → hits word10 (2 * (2 * 2 + 1)) u ≤ 2 := by decide
    exact fun u h0 hu => h u hu h0

theorem word10_gap : gap word10 (2 * (2 * 2 + 1)) = ((2 : Nat) : Int) - 1 := by decide

end WideGap
