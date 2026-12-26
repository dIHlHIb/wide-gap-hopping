import WideGap.Insert

/-! The linear bound: windows of `k` steps without long steps and returns are straight, and a
straight window is determined by its first symbol and its direction. -/

namespace WideGap

variable {x : Nat → Nat} {n k d : Nat}

/-- The window of `k` steps from `t` rises by one, or falls by one, at each step. -/
def Straight (x : Nat → Nat) (n d k : Nat) (e : Int) (t : Nat) : Prop :=
  ∀ i, i ≤ k → wk x n (2 * d + 1) (t + i) = wk x n (2 * d + 1) t + e * i

theorem straight_of (W : Wide x n k d) {t : Nat}
    (h1 : ∀ i, i < k → ¬ 1 ≤ ex (wk x n (2 * d + 1)) (t + i))
    (h2 : ∀ i, i < k - 1 → ¬ pw x n (t + i) = pw x n (t + i + 2)) :
    Straight x n d k 1 t ∨ Straight x n d k (-1) t := by
  have H := W.toPer
  have hu : ∀ i, i < k → wk x n (2 * d + 1) (t + i + 1) = wk x n (2 * d + 1) (t + i) + 1 ∨
      wk x n (2 * d + 1) (t + i + 1) = wk x n (2 * d + 1) (t + i) - 1 := by
    intro i hi
    have a := h1 i hi
    have b := H.steps (t + i)
    unfold ex at a; omega
  have hk := W.three
  have key : ∀ e : Int, (e = 1 ∨ e = -1) → wk x n (2 * d + 1) (t + 1) = wk x n (2 * d + 1) t + e →
      Straight x n d k e t := by
    intro e he h0
    have : ∀ i, i + 1 ≤ k → wk x n (2 * d + 1) (t + i) = wk x n (2 * d + 1) t + e * i ∧
        wk x n (2 * d + 1) (t + i + 1) = wk x n (2 * d + 1) (t + i) + e := by
      intro i
      induction i with
      | zero => intro _; exact ⟨by simp, h0⟩
      | succ i ih =>
        intro hi
        obtain ⟨c1, c2⟩ := ih (by omega)
        have c3 := hu (i + 1) (by omega)
        rw [← Nat.add_assoc] at c3 ⊢
        refine ⟨?_, ?_⟩
        · rw [c2, c1, Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
        · have c4 : wk x n (2 * d + 1) (t + i + 1 + 1) ≠ wk x n (2 * d + 1) (t + i) := by
            intro hc
            have := W.same 0 (t + i) (t + i + 2) (by
              rw [show t + i + 2 = t + i + 1 + 1 from rfl]; omega)
            exact h2 i (by omega) this
          omega
    intro i hi
    by_cases c : i + 1 ≤ k
    · exact (this i c).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨c1, c2⟩ := this j (by omega)
      rw [← Nat.add_assoc, c2, c1, Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
  rcases hu 0 (by omega) with h | h
  · exact Or.inl (key 1 (Or.inl rfl) h)
  · exact Or.inr (key (-1) (Or.inr rfl) h)

/-- Equal starts and equal directions give equal windows. -/
theorem straight_same (W : Wide x n k d) {e : Int} {t u : Nat} (h1 : Straight x n d k e t)
    (h2 : Straight x n d k e u) (h : pw x n t = pw x n u) :
    ∀ i, i ≤ k → pw x n (t + i) = pw x n (u + i) := by
  intro i hi
  have a1 := h1 i hi
  have a2 := h2 i hi
  obtain ⟨m1, e1⟩ := wk_cong x n (2 * d + 1) t
  obtain ⟨m2, e2⟩ := wk_cong x n (2 * d + 1) u
  apply W.same (m1 - m2)
  rw [a1, a2, e1, e2, h, Int.mul_sub ((2 * d + 1 : Nat) : Int)]; omega

/-- Windows with the same start and direction coincide, so there are at most `s` per direction. -/
theorem straight_count (W : Wide x n k d) (e : Int) :
    sm (fun t => ind (Straight x n d k e t)) n ≤ 2 * (d : Int) + 1 := by
  have hk := W.three
  have hkn : k < n := by
    have := W.two
    have := Nat.mul_le_mul_left k (show 2 ≤ 2 * d + 1 by omega)
    rw [W.size]; omega
  have key : ∀ t u, t < u → u < n → Straight x n d k e t → Straight x n d k e u →
      pw x n t ≠ pw x n u := by
    intro t u htu hu h1 h2 h
    have hs := straight_same W h1 h2 h
    have hp := W.toPer.hits_from t (u := u - t) (by omega) (by omega)
    have hl : sm (fun i => ind (0 ≤ i ∧ i < k + 1)) n
        ≤ sm (fun i => ind ((pw x n (t + i) : Int) = pw x n (t + i + (u - t)))) n := by
      apply sm_mono; intro i _
      apply ind_mono; intro hi
      rw [show t + i + (u - t) = u + i by omega, hs i (by omega)]
    rw [sm_interval _ _ _ (by omega) (by omega)] at hl
    omega
  apply sm_pigeon (f := fun t => (pw x n t : Int)) (a := 0) (by omega)
  · intro t _ _
    have := W.range t
    omega
  · intro t u ht hu h1 h2 h
    rcases Nat.lt_trichotomy t u with c | c | c
    · exact absurd (by omega) (key t u c hu h1 h2)
    · exact c
    · exact absurd (by omega) (key u t c ht h2 h1)

/-- The first bound of the paper. -/
theorem Wide.linear (W : Wide x n k d) :
    2 * ((k : Int) - 2) * (2 * d + 1) ≤ 3 * (k : Int) ^ 2 - 2 * k := by
  have H := W.toPer
  have hk := W.three
  have h1 : sm (fun _ => (1 : Int)) n
      ≤ sm (fun t => ind (Straight x n d k 1 t)) n + sm (fun t => ind (Straight x n d k (-1) t)) n
      + sm (fun t => sm (fun i => ind (1 ≤ ex (wk x n (2 * d + 1)) (t + i))) k) n
      + sm (fun t => sm (fun i => ind (pw x n (t + i) = pw x n (t + i + 2))) (k - 1)) n := by
    rw [← sm_add, ← sm_add, ← sm_add]
    apply sm_mono; intro t _
    have n1 := ind_nonneg (Straight x n d k 1 t)
    have n2 := ind_nonneg (Straight x n d k (-1) t)
    have n3 := sm_nonneg (f := fun i => ind (1 ≤ ex (wk x n (2 * d + 1)) (t + i))) (m := k)
      (fun j _ => ind_nonneg _)
    have n4 := sm_nonneg (f := fun i => ind (pw x n (t + i) = pw x n (t + i + 2))) (m := k - 1)
      (fun j _ => ind_nonneg _)
    (try simp only [])
    by_cases c1 : ∃ i, i < k ∧ 1 ≤ ex (wk x n (2 * d + 1)) (t + i)
    · have := ind_exists_le (q := True) (P := fun i => 1 ≤ ex (wk x n (2 * d + 1)) (t + i)) (m := k)
        (fun _ => c1)
      rw [ind_true trivial] at this
      replace this : 1 ≤ sm (fun i => ind (1 ≤ ex (wk x n (2 * d + 1)) (t + i))) k := this
      omega
    · by_cases c2 : ∃ i, i < k - 1 ∧ pw x n (t + i) = pw x n (t + i + 2)
      · have := ind_exists_le (q := True) (P := fun i => pw x n (t + i) = pw x n (t + i + 2))
          (m := k - 1) (fun _ => c2)
        rw [ind_true trivial] at this
        replace this : 1 ≤ sm (fun i => ind (pw x n (t + i) = pw x n (t + i + 2))) (k - 1) := this
        omega
      · rcases straight_of W (t := t) (fun i hi h => c1 ⟨i, hi, h⟩) (fun i hi h => c2 ⟨i, hi, h⟩)
          with h | h
        · rw [ind_true h]; omega
        · rw [ind_true h]; omega
  have h2 := straight_count W 1
  have h3 := straight_count W (-1)
  rw [sm_swap, sm_swap (fun t i => ind (pw x n (t + i) = pw x n (t + i + 2)))] at h1
  have h4 : 2 * sm (fun i => sm (fun t => ind (1 ≤ ex (wk x n (2 * d + 1)) (t + i))) n) k
      ≤ sm (fun _ => (k : Int)) k := by
    rw [← sm_mul]; apply sm_mono; intro i _
    refine Int.le_trans (ile_of_eq ?_) (H.long i)
    congr 1; apply sm_congr; intro t _; rw [Nat.add_comm t i]
  have h5 : sm (fun i => sm (fun t => ind (pw x n (t + i) = pw x n (t + i + 2))) n) (k - 1)
      ≤ sm (fun _ => (k : Int)) (k - 1) := by
    apply sm_mono; intro i _
    refine Int.le_trans (ile_of_eq ?_) (H.hits_from i (u := 2) (by omega) (by have := W.big; omega))
    apply sm_congr; intro t _; apply ind_congr
    rw [Nat.add_comm t i]; omega
  rw [sm_const] at h1 h4 h5
  have e1 : (n : Int) = 2 * ((k : Int) * d) + k := by
    rw [W.size, Int.natCast_mul, show ((2 * d + 1 : Nat) : Int) = 2 * (d : Int) + 1 by omega,
      Int.mul_add, Int.mul_left_comm]
    omega
  have e2 : ((k - 1 : Nat) : Int) * k = (k : Int) * k - k := by
    rw [show ((k - 1 : Nat) : Int) = (k : Int) - 1 by omega, Int.sub_mul, Int.one_mul]
  have e3 : 2 * ((k : Int) - 2) * (2 * d + 1) = 4 * ((k : Int) * d) + 2 * k - 8 * d - 4 := by
    rw [Int.mul_assoc, Int.sub_mul, Int.mul_add, Int.mul_left_comm]; omega
  have e4 : (k : Int) ^ 2 = (k : Int) * k := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [e3, e4]
  rw [e2] at h5
  omega

end WideGap
