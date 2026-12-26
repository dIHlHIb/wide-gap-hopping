import WideGap.Link

/-! The insertion bound of Zhang and Cao, Lemma 2.1, by comparing incidences across cuts:
the total excess of a period is at most the number of coincidences at shift two. -/

namespace WideGap

variable {x : Nat → Nat} {n k d : Nat}

theorem ind_spec (p : Prop) : (p ∧ ind p = 1) ∨ (¬ p ∧ ind p = 0) := by
  by_cases h : p
  · exact Or.inl ⟨h, ind_true h⟩
  · exact Or.inr ⟨h, ind_false h⟩

/-- Occurrences of the symbols of an interval. -/
theorem Wide.interval (W : Wide x n k d) (a b : Nat) (hab : a ≤ b) (hb : b ≤ 2 * d + 1) :
    sm (fun i => ind (a ≤ pw x n i ∧ pw x n i < b)) n = ((b : Int) - a) * k := by
  have h1 : sm (fun i => ind (a ≤ pw x n i ∧ pw x n i < b)) n
      = sm (fun i => sm (fun c => ind (pw x n i = a + c)) (b - a)) n := by
    apply sm_congr; intro i _
    by_cases h : a ≤ pw x n i ∧ pw x n i < b
    · rw [ind_true h]
      have h2 := sm_single (f := fun c => ind (pw x n i = a + c)) (m := b - a) (i := pw x n i - a)
        (fun j _ => ind_nonneg _) (by omega)
      have h3 := sm_unique (P := fun c => pw x n i = a + c) (m := b - a)
        (fun i j _ _ p q => by (try simp only [] at p q); omega)
      (try simp only [] at h2 h3)
      rw [ind_true (by omega)] at h2
      omega
    · rw [ind_false h]
      have : sm (fun c => ind (pw x n i = a + c)) (b - a) = sm (fun _ => 0) (b - a) :=
        sm_congr (fun c hc => ind_false (by omega))
      rw [this, sm_const]; simp
  rw [h1, sm_swap]
  have h2 : sm (fun c => sm (fun i => ind (pw x n i = a + c)) n) (b - a)
      = sm (fun _ => (k : Int)) (b - a) :=
    sm_congr (fun c hc => W.uniform (a + c) (by omega))
  rw [h2, sm_const]
  congr 1; omega

/-- A sum over the period of a function of the next symbol. -/
theorem next_sum (x : Nat → Nat) (n : Nat) (F : Nat → Int) (c : Nat) :
    sm (fun i => F (pw x n (i + c))) n = sm (fun i => F (pw x n i)) n := by
  have := sm_period (f := fun v => F (pw x n v)) (n := n) (lo := 0)
    (fun v _ => by (try simp only []); rw [pw_per]) c (by omega)
  simp only [Nat.zero_add] at this
  rw [← this]; apply sm_congr; intro i _; rw [Nat.add_comm]

/-- The step joins the symbols `a` and `b`, in either order. -/
def Joins (x : Nat → Nat) (n a b v : Nat) : Prop :=
  (pw x n v = a ∧ pw x n (v + 1) = b) ∨ (pw x n v = b ∧ pw x n (v + 1) = a)

/-- The step passes from below `j` to above `d + j`, in either order. -/
def Strad (x : Nat → Nat) (n d j v : Nat) : Prop :=
  (pw x n v < j ∧ d + j < pw x n (v + 1)) ∨ (pw x n (v + 1) < j ∧ d + j < pw x n v)

theorem middle_point {a b d : Nat} (hd : 2 ≤ d) (ha : a ≤ 2 * d) (hb : b ≤ 2 * d)
    (h : a + d ≤ b ∨ b + d ≤ a) :
    ind (0 ≤ a ∧ a < d) + ind (0 ≤ b ∧ b < d) + ind (d ≤ a ∧ a < d + 1) + ind (d ≤ b ∧ b < d + 1)
      = ind (d + 1 ≤ a ∧ a < 2 * d + 1) + ind (d + 1 ≤ b ∧ b < 2 * d + 1)
        + 2 * ind ((a = 0 ∧ b = d) ∨ (a = d ∧ b = 0)) := by
  rcases ind_spec (0 ≤ a ∧ a < d) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
  rcases ind_spec (0 ≤ b ∧ b < d) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
  rcases ind_spec (d ≤ a ∧ a < d + 1) with ⟨p3, e3⟩ | ⟨p3, e3⟩ <;>
  rcases ind_spec (d ≤ b ∧ b < d + 1) with ⟨p4, e4⟩ | ⟨p4, e4⟩ <;>
  first
  | omega
  | (rcases ind_spec (d + 1 ≤ a ∧ a < 2 * d + 1) with ⟨p5, e5⟩ | ⟨p5, e5⟩ <;>
     rcases ind_spec (d + 1 ≤ b ∧ b < 2 * d + 1) with ⟨p6, e6⟩ | ⟨p6, e6⟩ <;>
     rcases ind_spec ((a = 0 ∧ b = d) ∨ (a = d ∧ b = 0)) with ⟨p7, e7⟩ | ⟨p7, e7⟩ <;>
     rw [e1, e2, e3, e4, e5, e6, e7] <;> omega)

theorem cut_point {a b d j : Nat} (h0 : 0 < j) (hj : j < d) (ha : a ≤ 2 * d) (hb : b ≤ 2 * d)
    (h : a + d ≤ b ∨ b + d ≤ a) :
    ind (0 ≤ a ∧ a < j) + ind (0 ≤ b ∧ b < j) + ind ((a = j ∧ b = j + d) ∨ (a = j + d ∧ b = j))
      = ind (d + 1 ≤ a ∧ a < d + 1 + j) + ind (d + 1 ≤ b ∧ b < d + 1 + j)
        + ind ((a = 0 ∧ b = d) ∨ (a = d ∧ b = 0))
        + ind ((a < j ∧ d + j < b) ∨ (b < j ∧ d + j < a)) := by
  rcases ind_spec (0 ≤ a ∧ a < j) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
  rcases ind_spec (0 ≤ b ∧ b < j) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
  rcases ind_spec (d + 1 ≤ a ∧ a < d + 1 + j) with ⟨p3, e3⟩ | ⟨p3, e3⟩ <;>
  rcases ind_spec (d + 1 ≤ b ∧ b < d + 1 + j) with ⟨p4, e4⟩ | ⟨p4, e4⟩ <;>
  first
  | omega
  | (rcases ind_spec ((a = j ∧ b = j + d) ∨ (a = j + d ∧ b = j)) with ⟨p5, e5⟩ | ⟨p5, e5⟩ <;>
     rcases ind_spec ((a = 0 ∧ b = d) ∨ (a = d ∧ b = 0)) with ⟨p6, e6⟩ | ⟨p6, e6⟩ <;>
     rcases ind_spec ((a < j ∧ d + j < b) ∨ (b < j ∧ d + j < a)) with ⟨p7, e7⟩ | ⟨p7, e7⟩ <;>
     rw [e1, e2, e3, e4, e5, e6, e7] <;> omega)

/-- The middle symbol is joined to `0` exactly `k` times. -/
theorem Wide.middle (W : Wide x n k d) : sm (fun v => ind (Joins x n 0 d v)) n = k := by
  have hd := W.two
  have h := sm_congr (m := n) (fun v _ =>
    middle_point hd (W.range v) (W.range (v + 1)) (W.far v))
  simp only [sm_add, sm_mul] at h
  rw [next_sum x n (fun c => ind (0 ≤ c ∧ c < d)) 1,
    next_sum x n (fun c => ind (d ≤ c ∧ c < d + 1)) 1,
    next_sum x n (fun c => ind (d + 1 ≤ c ∧ c < 2 * d + 1)) 1,
    W.interval 0 d (by omega) (by omega), W.interval d (d + 1) (by omega) (by omega),
    W.interval (d + 1) (2 * d + 1) (by omega) (by omega)] at h
  rw [show ((d : Int) - (0 : Nat)) = d by omega, show (((d + 1 : Nat) : Int) - d) = 1 by omega,
    show (((2 * d + 1 : Nat) : Int) - (d + 1 : Nat)) = d by omega, Int.one_mul] at h
  have e : sm (fun v => ind (Joins x n 0 d v)) n
    = sm (fun v => ind ((pw x n v = 0 ∧ pw x n (v + 1) = d) ∨ (pw x n v = d ∧ pw x n (v + 1) = 0))) n
    := rfl
  rw [e]; omega

/-- Straddling steps are paid by the multiplicity of the pair `j, j + d`. -/
theorem Wide.cut (W : Wide x n k d) {j : Nat} (h0 : 0 < j) (hj : j < d) :
    sm (fun v => ind (Joins x n j (j + d) v)) n = k + sm (fun v => ind (Strad x n d j v)) n := by
  have h := sm_congr (m := n) (fun v _ =>
    cut_point h0 hj (W.range v) (W.range (v + 1)) (W.far v))
  have hm := W.middle
  simp only [sm_add] at h
  rw [next_sum x n (fun c => ind (0 ≤ c ∧ c < j)) 1,
    next_sum x n (fun c => ind (d + 1 ≤ c ∧ c < d + 1 + j)) 1,
    W.interval 0 j (by omega) (by omega),
    W.interval (d + 1) (d + 1 + j) (by omega) (by omega)] at h
  rw [show ((j : Int) - (0 : Nat)) = j by omega,
    show (((d + 1 + j : Nat) : Int) - (d + 1 : Nat)) = j by omega] at h
  have e1 : sm (fun v => ind (Joins x n 0 d v)) n
    = sm (fun v => ind ((pw x n v = 0 ∧ pw x n (v + 1) = d) ∨ (pw x n v = d ∧ pw x n (v + 1) = 0))) n
    := rfl
  have e2 : sm (fun v => ind (Joins x n j (j + d) v)) n
    = sm (fun v => ind ((pw x n v = j ∧ pw x n (v + 1) = j + d) ∨
        (pw x n v = j + d ∧ pw x n (v + 1) = j))) n := rfl
  have e3 : sm (fun v => ind (Strad x n d j v)) n
    = sm (fun v => ind ((pw x n v < j ∧ d + j < pw x n (v + 1)) ∨
        (pw x n (v + 1) < j ∧ d + j < pw x n v))) n := rfl
  rw [e2, e3]; rw [e1] at hm
  omega

/-- The vertex `v+1` carries `a` and both its neighbours carry `b`. -/
def Flank (x : Nat → Nat) (n a b v : Nat) : Prop :=
  pw x n (v + 1) = a ∧ pw x n v = b ∧ pw x n (v + 2) = b

/-- A pair joined more than `k` times forces returns at `a`. -/
theorem Wide.flank (W : Wide x n k d) {a b : Nat} (ha : a < 2 * d + 1) (hab : a ≠ b) :
    sm (fun v => ind (Joins x n a b v)) n ≤ k + sm (fun v => ind (Flank x n a b v)) n := by
  have h1 : sm (fun v => ind (Joins x n a b v)) n
      = sm (fun v => ind (pw x n v = b ∧ pw x n (v + 1) = a)) n
      + sm (fun v => ind (pw x n (v + 1) = a ∧ pw x n (v + 2) = b)) n := by
    have h2 := sm_period (f := fun v => ind (pw x n v = a ∧ pw x n (v + 1) = b)) (n := n) (lo := 0)
      (fun v _ => by (try simp only []); rw [show v + n + 1 = v + 1 + n by omega, pw_per, pw_per]) 1
      (by omega)
    have h3 : sm (fun v => ind (pw x n (v + 1) = a ∧ pw x n (v + 2) = b)) n
        = sm (fun i => ind (pw x n (1 + i) = a ∧ pw x n (1 + i + 1) = b)) n := by
      apply sm_congr; intro i _
      rw [show 1 + i = i + 1 by omega]
    rw [h3, h2, ← sm_add]; apply sm_congr; intro v _
    simp only [Nat.zero_add]
    rcases ind_spec (Joins x n a b v) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
    rcases ind_spec (pw x n v = b ∧ pw x n (v + 1) = a) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
    rcases ind_spec (pw x n v = a ∧ pw x n (v + 1) = b) with ⟨p3, e3⟩ | ⟨p3, e3⟩ <;>
    rw [e1, e2, e3] <;> unfold Joins at p1 <;> omega
  have h4 := next_sum x n (fun c => ind (c = a)) 1
  rw [W.uniform a ha] at h4
  rw [h1, ← h4, ← sm_add, ← sm_add]
  apply sm_mono; intro v _
  rcases ind_spec (Flank x n a b v) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
  rcases ind_spec (pw x n v = b ∧ pw x n (v + 1) = a) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
  rcases ind_spec (pw x n (v + 1) = a ∧ pw x n (v + 2) = b) with ⟨p3, e3⟩ | ⟨p3, e3⟩ <;>
  rcases ind_spec (pw x n (v + 1) = a) with ⟨p4, e4⟩ | ⟨p4, e4⟩ <;>
  (try simp only []) <;> rw [e1, e2, e3, e4] <;> unfold Flank at p1 <;> omega

/-- The excess of one step, as a sum over cuts. -/
theorem Wide.ex_le (W : Wide x n k d) (v : Nat) :
    ex (wk x n (2 * d + 1)) v ≤ 2 * sm (fun i => ind (Strad x n d (1 + i) v)) (d - 1) := by
  have hdef : ex (wk x n (2 * d + 1)) v = max (dl x n (2 * d + 1) v) (- dl x n (2 * d + 1) v) - 1 := by
    unfold ex; rw [wk_succ]; omega
  have h0 := sm_nonneg (f := fun i => ind (Strad x n d (1 + i) v)) (m := d - 1)
    (fun j _ => ind_nonneg _)
  have r1 := W.range v
  have r2 := W.range (v + 1)
  rw [hdef]
  rcases W.dl_cases v with ⟨h, e⟩ | ⟨h, e⟩
  · by_cases c : pw x n (v + 1) ≤ pw x n v + d + 1
    · omega
    · have h1 : sm (fun i => ind (pw x n v ≤ i ∧ i < pw x n (v + 1) - d - 1)) (d - 1)
          ≤ sm (fun i => ind (Strad x n d (1 + i) v)) (d - 1) :=
        sm_mono (fun i _ => ind_mono (fun hp => Or.inl (by omega)))
      rw [sm_interval _ _ _ (by omega) (by omega)] at h1
      omega
  · by_cases c : pw x n v ≤ pw x n (v + 1) + d + 1
    · omega
    · have h1 : sm (fun i => ind (pw x n (v + 1) ≤ i ∧ i < pw x n v - d - 1)) (d - 1)
          ≤ sm (fun i => ind (Strad x n d (1 + i) v)) (d - 1) :=
        sm_mono (fun i _ => ind_mono (fun hp => Or.inr (by omega)))
      rw [sm_interval _ _ _ (by omega) (by omega)] at h1
      omega

/-- One vertex is flanked for at most one pair. -/
theorem flank_unique (x : Nat → Nat) (n d v : Nat) :
    sm (fun i => ind (Flank x n (1 + i) (1 + i + d) v) + ind (Flank x n (1 + i + d) (1 + i) v)) (d - 1)
      ≤ ind (pw x n v = pw x n (v + 2)) := by
  have h1 : sm (fun i => ind (Flank x n (1 + i) (1 + i + d) v)
        + ind (Flank x n (1 + i + d) (1 + i) v)) (d - 1)
      = sm (fun i => ind (Flank x n (1 + i) (1 + i + d) v ∨ Flank x n (1 + i + d) (1 + i) v)) (d - 1) := by
    apply sm_congr; intro i hi
    rcases ind_spec (Flank x n (1 + i) (1 + i + d) v) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
    rcases ind_spec (Flank x n (1 + i + d) (1 + i) v) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
    rcases ind_spec (Flank x n (1 + i) (1 + i + d) v ∨ Flank x n (1 + i + d) (1 + i) v)
      with ⟨p3, e3⟩ | ⟨p3, e3⟩ <;>
    (try simp only []) <;> rw [e1, e2, e3] <;> unfold Flank at p1 p2 p3 <;> omega
  rw [h1]
  by_cases h : pw x n v = pw x n (v + 2)
  · rw [ind_true h]
    apply sm_unique
    intro i j hi hj p q
    unfold Flank at p q; omega
  · rw [ind_false h]
    have : sm (fun i => ind (Flank x n (1 + i) (1 + i + d) v ∨ Flank x n (1 + i + d) (1 + i) v)) (d - 1)
        = sm (fun _ => 0) (d - 1) :=
      sm_congr (fun i _ => ind_false (by unfold Flank; omega))
    rw [this, sm_const]; simp

theorem Wide.big (W : Wide x n k d) : 15 ≤ n := by
  have h1 := W.two
  have h2 := W.three
  have := Nat.mul_le_mul h2 (show 5 ≤ 2 * d + 1 by omega)
  rw [W.size]; omega

/-- The total excess is at most the number of coincidences at shift two, hence at most `k`. -/
theorem Wide.excess (W : Wide x n k d) : sm (ex (wk x n (2 * d + 1))) n ≤ k := by
  have h1 := sm_mono (m := n) (fun v _ => W.ex_le v)
  rw [sm_mul, sm_swap] at h1
  have h2 : 2 * sm (fun i => sm (fun v => ind (Strad x n d (1 + i) v)) n) (d - 1)
      ≤ sm (fun i => sm (fun v => ind (Flank x n (1 + i) (1 + i + d) v)
        + ind (Flank x n (1 + i + d) (1 + i) v)) n) (d - 1) := by
    rw [← sm_mul]; apply sm_mono; intro i hi
    have a1 := W.cut (j := 1 + i) (by omega) (by omega)
    have a2 := W.flank (a := 1 + i) (b := 1 + i + d) (by omega) (by omega)
    have a3 := W.flank (a := 1 + i + d) (b := 1 + i) (by omega) (by omega)
    have a4 : sm (fun v => ind (Joins x n (1 + i + d) (1 + i) v)) n
        = sm (fun v => ind (Joins x n (1 + i) (1 + i + d) v)) n :=
      sm_congr (fun v _ => ind_congr (by unfold Joins; exact or_comm))
    rw [sm_add]; omega
  rw [sm_swap (fun i v => ind (Flank x n (1 + i) (1 + i + d) v)
        + ind (Flank x n (1 + i + d) (1 + i) v))] at h2
  have h3 := sm_mono (m := n) (fun v _ => flank_unique x n d v)
  have h4 := W.peak 2 (by omega) (by have := W.big; omega)
  omega

theorem Wide.toPer (W : Wide x n k d) :
    Per (fun v => (pw x n v : Int)) (wk x n (2 * d + 1)) n k (2 * d + 1) := W.per W.excess

end WideGap
