import WideGap.Defs
import WideGap.Budget

/-! From a word with all steps at least `d` to the walk. -/

namespace WideGap

theorem length_filter_range (p : Nat → Bool) (n : Nat) :
    (((List.range n).filter p).length : Int) = sm (fun i => ind (p i = true)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, sm_succ, ← ih]
    by_cases h : p n = true
    · simp [h, ind]
    · simp [h, ind]

theorem foldl_min_le (f : Nat → Nat) (l : List Nat) (a : Nat) :
    l.foldl (fun m i => min m (f i)) a ≤ a ∧
    (∀ i, i ∈ l → l.foldl (fun m i => min m (f i)) a ≤ f i) ∧
    (l.foldl (fun m i => min m (f i)) a = a ∨
      ∃ i, i ∈ l ∧ l.foldl (fun m i => min m (f i)) a = f i) := by
  induction l generalizing a with
  | nil => exact ⟨Nat.le_refl _, fun i h => (by cases h), Or.inl rfl⟩
  | cons b l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (min a (f b))
    simp only [List.foldl_cons]
    refine ⟨by omega, fun i hi => ?_, ?_⟩
    · rcases List.mem_cons.1 hi with h | h
      · rw [h]; omega
      · exact h2 i h
    · rcases h3 with h | ⟨i, hi, h⟩
      · by_cases c : a ≤ f b
        · exact Or.inl (by omega)
        · exact Or.inr ⟨b, List.mem_cons.2 (Or.inl rfl), by omega⟩
      · exact Or.inr ⟨i, List.mem_cons.2 (Or.inr hi), h⟩

/-- `minStep` is a lower bound of all steps and is attained. -/
theorem minStep_spec (x : Nat → Nat) {n : Nat} (hn : 0 < n) :
    (∀ i, i < n → minStep x n ≤ step x n i) ∧ ∃ i, i < n ∧ minStep x n = step x n i := by
  obtain ⟨_, h2, h3⟩ := foldl_min_le (step x n) (List.range n) (step x n 0)
  refine ⟨fun i hi => h2 i (List.mem_range.2 hi), ?_⟩
  rcases h3 with h | ⟨i, hi, h⟩
  · exact ⟨0, hn, h⟩
  · exact ⟨i, List.mem_range.1 hi, h⟩

/-- The word read periodically. -/
def pw (x : Nat → Nat) (n v : Nat) : Nat := x (v % n)

/-- Signed step of the doubled labels. -/
def dl (x : Nat → Nat) (n s v : Nat) : Int :=
  if pw x n v < pw x n (v + 1) then 2 * ((pw x n (v + 1) : Int) - pw x n v) - s
  else 2 * ((pw x n (v + 1) : Int) - pw x n v) + s

/-- The walk. -/
def wk (x : Nat → Nat) (n s : Nat) : Nat → Int := sm (dl x n s)

/-- A word with all steps at least `d`, over `2 d + 1` symbols. -/
structure Wide (x : Nat → Nat) (n k d : Nat) : Prop where
  two : 2 ≤ d
  size : n = k * (2 * d + 1)
  three : 3 ≤ k
  range : ∀ v, pw x n v ≤ 2 * d
  far : ∀ v, pw x n v + d ≤ pw x n (v + 1) ∨ pw x n (v + 1) + d ≤ pw x n v
  uniform : ∀ a, a < 2 * d + 1 → sm (fun i => ind (pw x n i = a)) n = k
  peak : ∀ u, 0 < u → u < n → sm (fun i => ind (pw x n i = pw x n (i + u))) n ≤ k

theorem pw_per (x : Nat → Nat) (n v : Nat) : pw x n (v + n) = pw x n v := by
  unfold pw; rw [Nat.add_mod_right]

theorem wide_of {k d : Nat} {x : Nat → Nat} (hd : 2 ≤ d) (hk : 3 ≤ k)
    (h : OptimalUniform k (2 * d + 1) x) (hm : d ≤ minStep x (k * (2 * d + 1))) :
    Wide x (k * (2 * d + 1)) k d := by
  have hn : 0 < k * (2 * d + 1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨hd, rfl, hk, fun v => ?_, fun v => ?_, fun a ha => ?_, fun u h0 hu => ?_⟩
  · have := h.range _ (Nat.mod_lt v hn); unfold pw; omega
  · have h1 := (minStep_spec x hn).1 _ (Nat.mod_lt v hn)
    unfold step dist at h1
    rw [Nat.mod_add_mod] at h1
    unfold pw; omega
  · have h1 := h.uniform a ha
    unfold occ at h1
    have h2 := length_filter_range (fun i => x i == a) (k * (2 * d + 1))
    rw [h1] at h2
    rw [h2]; apply sm_congr; intro i hi
    apply ind_congr
    unfold pw; rw [Nat.mod_eq_of_lt hi]; simp
  · have h1 := h.peak u h0 hu
    unfold hits at h1
    have h2 := length_filter_range (fun i => x ((i + u) % (k * (2 * d + 1))) == x i)
      (k * (2 * d + 1))
    have h3 : sm (fun i => ind (pw x (k * (2 * d + 1)) i = pw x (k * (2 * d + 1)) (i + u)))
        (k * (2 * d + 1)) = sm (fun i => ind ((fun i => x ((i + u) % (k * (2 * d + 1))) == x i) i = true))
        (k * (2 * d + 1)) := by
      apply sm_congr; intro i hi
      apply ind_congr
      unfold pw; rw [Nat.mod_eq_of_lt hi]; simp only [beq_iff_eq]; exact eq_comm
    rw [h3, ← h2]; omega

variable {x : Nat → Nat} {n k d : Nat}

theorem wk_succ (x : Nat → Nat) (n s v : Nat) : wk x n s (v + 1) = wk x n s v + dl x n s v := rfl

/-- The three possible forms of a step. -/
theorem Wide.dl_cases (W : Wide x n k d) (v : Nat) :
    (pw x n v + d ≤ pw x n (v + 1) ∧
      dl x n (2 * d + 1) v = 2 * ((pw x n (v + 1) : Int) - pw x n v) - (2 * d + 1)) ∨
    (pw x n (v + 1) + d ≤ pw x n v ∧
      dl x n (2 * d + 1) v = 2 * ((pw x n (v + 1) : Int) - pw x n v) + (2 * d + 1)) := by
  have h2 := W.two
  rcases W.far v with h | h
  · left; refine ⟨h, ?_⟩; unfold dl; rw [if_pos (by omega)]; omega
  · right; refine ⟨h, ?_⟩; unfold dl; rw [if_neg (by omega)]; omega

/-- Heights and symbols: the height is twice the symbol modulo the alphabet size. -/
theorem wk_cong (x : Nat → Nat) (n s v : Nat) :
    ∃ m : Int, wk x n s v = 2 * ((pw x n v : Int) - pw x n 0) + s * m := by
  induction v with
  | zero => exact ⟨0, by simp [wk]⟩
  | succ v ih =>
    obtain ⟨m, hm⟩ := ih
    rw [wk_succ, hm]
    unfold dl
    by_cases h : pw x n v < pw x n (v + 1)
    · rw [if_pos h]; exact ⟨m - 1, by rw [Int.mul_sub (s : Int)]; omega⟩
    · rw [if_neg h]; exact ⟨m + 1, by rw [Int.mul_add (s : Int)]; omega⟩

/-- Two symbols whose doubled difference is a multiple of `2 d + 1` agree. -/
theorem odd_cancel {d a b : Nat} (ha : a ≤ 2 * d) (hb : b ≤ 2 * d) {t : Int}
    (h : 2 * ((a : Int) - b) = ((2 * d + 1 : Nat) : Int) * t) : a = b := by
  have hs : (0 : Int) ≤ ((2 * d + 1 : Nat) : Int) := by omega
  have h1 : t < 2 := by
    refine Int.lt_of_not_ge (fun hc => ?_)
    have := Int.mul_le_mul_of_nonneg_left hc hs
    omega
  have h2 : -2 < t := by
    refine Int.lt_of_not_ge (fun hc => ?_)
    have := Int.mul_le_mul_of_nonneg_left hc hs
    omega
  have h3 : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases h3 with h3 | h3 | h3 <;> subst h3 <;> omega

theorem Wide.same (W : Wide x n k d) (j : Int) (u v : Nat)
    (h : wk x n (2 * d + 1) u = wk x n (2 * d + 1) v + ((2 * d + 1 : Nat) : Int) * j) :
    pw x n u = pw x n v := by
  obtain ⟨m1, h1⟩ := wk_cong x n (2 * d + 1) u
  obtain ⟨m2, h2⟩ := wk_cong x n (2 * d + 1) v
  apply odd_cancel (W.range u) (W.range v) (t := m2 + j - m1)
  rw [Int.mul_sub ((2 * d + 1 : Nat) : Int), Int.mul_add ((2 * d + 1 : Nat) : Int)]; omega

theorem dl_per (x : Nat → Nat) (n s v : Nat) : dl x n s (v + n) = dl x n s v := by
  unfold dl
  rw [show v + n + 1 = v + 1 + n by omega, pw_per, pw_per]

theorem wk_shift (x : Nat → Nat) (n s v : Nat) : wk x n s (v + n) = wk x n s v + wk x n s n := by
  unfold wk
  rw [Nat.add_comm v n, sm_split, Int.add_comm]
  congr 1
  apply sm_congr; intro i _
  rw [Nat.add_comm n i, dl_per]

/-- Everything but the bound on the excess. -/
theorem Wide.per (W : Wide x n k d) (he : sm (ex (wk x n (2 * d + 1))) n ≤ k) :
    Per (fun v => (pw x n v : Int)) (wk x n (2 * d + 1)) n k (2 * d + 1) := by
  have hdl := W.dl_cases
  refine ⟨fun v => ?_, fun v => ?_, wk_shift _ _ _, fun v => ?_, fun u v h => ?_, fun u v h => ?_,
    fun u v h => ?_, fun u h0 hu => ?_, he⟩
  · rw [wk_succ]; rcases hdl v with h | h <;> omega
  · rw [wk_succ]; rcases hdl v with h | h <;> omega
  · rw [pw_per]
  · have := W.same 0 u v (by omega); omega
  · have := W.same 1 u v (by omega); omega
  · have := W.same (-1) u v (by omega); omega
  · refine Int.le_trans (ile_of_eq (sm_congr (fun i _ => ind_congr ?_))) (W.peak u h0 hu)
    omega

end WideGap
