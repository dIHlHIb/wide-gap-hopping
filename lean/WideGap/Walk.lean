import WideGap.Sums

/-! A walk `y` on the integers with nonzero steps, at the fixed scale 256: fresh vertices, their
direction, and the cost of a change of direction. -/

namespace WideGap

/-- Excess of the step from `v` to `v+1` over a unit step. -/
def ex (y : Nat → Int) (v : Nat) : Int := max (y (v + 1) - y v) (y v - y (v + 1)) - 1

/-- `v` is higher than the 256 vertices before it. -/
def Up (y : Nat → Int) (v : Nat) : Prop := ∀ u, u < v → v ≤ u + 256 → y u < y v
/-- `v` is lower than the 256 vertices before it. -/
def Dn (y : Nat → Int) (v : Nat) : Prop := ∀ u, u < v → v ≤ u + 256 → y v < y u

/-- Indicator of the vertices that are neither. -/
noncomputable def bt (y : Nat → Int) (v : Nat) : Int := ind (¬ Up y v ∧ ¬ Dn y v)

/-- The cost charged to the vertex `v`. -/
noncomputable def co (y : Nat → Int) (v : Nat) : Int := bt y v + ex y (v - 1)

open Classical in
/-- The current direction: that of the last vertex that was `Up` or `Dn`. -/
noncomputable def sg (y : Nat → Int) : Nat → Int
  | 0 => 1
  | v + 1 => if Up y (v + 1) then 1 else if Dn y (v + 1) then -1 else sg y v

/-- All steps are nonzero. -/
def Steps (y : Nat → Int) : Prop := ∀ v, y (v + 1) ≠ y v

theorem ex_nonneg {y : Nat → Int} (hy : Steps y) (v : Nat) : 0 ≤ ex y v := by
  have := hy v; unfold ex; omega

theorem bt_nonneg (y : Nat → Int) (v : Nat) : 0 ≤ bt y v := ind_nonneg _

theorem co_nonneg {y : Nat → Int} (hy : Steps y) (v : Nat) : 0 ≤ co y v := by
  have h1 := ex_nonneg hy (v - 1)
  have h2 := bt_nonneg y v
  unfold co; omega

theorem up_neg (y : Nat → Int) (v : Nat) : Up (fun t => - y t) v ↔ Dn y v := by
  constructor
  · intro h u h1 h2; have := h u h1 h2; simp only [] at this; omega
  · intro h u h1 h2; have := h u h1 h2; simp only []; omega

theorem dn_neg (y : Nat → Int) (v : Nat) : Dn (fun t => - y t) v ↔ Up y v := by
  constructor
  · intro h u h1 h2; have := h u h1 h2; simp only [] at this; omega
  · intro h u h1 h2; have := h u h1 h2; simp only []; omega

theorem ex_neg (y : Nat → Int) (v : Nat) : ex (fun t => - y t) v = ex y v := by
  unfold ex; simp only []; omega

theorem bt_neg (y : Nat → Int) (v : Nat) : bt (fun t => - y t) v = bt y v := by
  unfold bt; apply ind_congr; rw [up_neg, dn_neg]; exact And.comm

theorem co_neg (y : Nat → Int) (v : Nat) : co (fun t => - y t) v = co y v := by
  unfold co; rw [bt_neg, ex_neg]

theorem steps_neg {y : Nat → Int} (hy : Steps y) : Steps (fun t => - y t) := by
  intro v h; simp only [] at h; exact hy v (by omega)

/-- Total variation. -/
theorem vary (y : Nat → Int) (u m : Nat) :
    y (u + m) - y u ≤ m + sm (fun i => ex y (u + i)) m ∧
    y u - y (u + m) ≤ m + sm (fun i => ex y (u + i)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sm_succ]
    have : ex y (u + m) = max (y (u + m + 1) - y (u + m)) (y (u + m) - y (u + m + 1)) - 1 := rfl
    rw [← Nat.add_assoc u m 1]
    omega

theorem sm_interval (a b m : Nat) (hab : a ≤ b) (hbm : b ≤ m) :
    sm (fun i => ind (a ≤ i ∧ i < b)) m = (b : Int) - a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbm
  rw [sm_split, sm_split]
  have h1 : sm (fun i => ind (a ≤ i ∧ i < a + c)) a = sm (fun _ => 0) a :=
    sm_congr (fun i hi => ind_false (by omega))
  have h2 : sm (fun i => ind (a ≤ a + i ∧ a + i < a + c)) c = sm (fun _ => 1) c :=
    sm_congr (fun i hi => ind_true (by omega))
  have h3 : sm (fun i => ind (a ≤ a + c + i ∧ a + c + i < a + c)) d = sm (fun _ => 0) d :=
    sm_congr (fun i hi => ind_false (by omega))
  rw [h1, h2, h3, sm_const, sm_const, sm_const]
  omega

/-- A fresh high followed by a fresh low, with nothing fresh between, costs 128 in the last
257 vertices. -/
theorem turn_cost {y : Nat → Int} (hy : Steps y) {t v : Nat} (htv : t < v) (hv : 256 ≤ v)
    (ht : Up y t) (hd : Dn y v) (hb : ∀ w, t < w → w < v → ¬ Up y w ∧ ¬ Dn y w) :
    128 ≤ sm (fun i => co y (v - 256 + i)) 257 := by
  by_cases hc : v ≤ t + 128
  · -- short: the fresh vertices have different heights in a small range
    have hsplit : sm (fun i => co y (v - 256 + i)) 257
        = sm (fun i => bt y (v - 256 + i)) 257 + sm (fun i => ex y (v - 256 + i - 1)) 257 := by
      simp only [co]; rw [sm_add]
    have hvar := (vary y t (v - t)).2
    rw [show t + (v - t) = v by omega] at hvar
    have hex : sm (fun i => ex y (t + i)) (v - t) ≤ sm (fun i => ex y (v - 256 + i - 1)) 257 := by
      have := sm_segment (f := fun i => ex y (v - 256 + i - 1)) (a := t + 257 - v) (b := v - t)
        (m := 257) (fun j _ => ex_nonneg hy _) (by omega)
      rw [sm_congr (g := fun i => ex y (v - 256 + (t + 257 - v + i) - 1))]
      · exact this
      · intro i hi; exact congrArg (ex y) (by omega)
    have hlow : ∀ w, v ≤ w + 256 → w ≤ v → y v ≤ y w := by
      intro w h1 h2
      by_cases e : w = v
      · rw [e]; exact Int.le_refl _
      · have := hd w (by omega) h1; omega
    have hfresh : sm (fun i => ind (Up y (v - 256 + i) ∨ Dn y (v - 256 + i))) 257
        ≤ y t - y v + 1 := by
      apply sm_pigeon (f := fun i => y (v - 256 + i)) (a := y v)
      · have := hlow t (by omega) (by omega); omega
      · intro i hi hp
        refine ⟨hlow _ (by omega) (by omega), ?_⟩
        have hle : y (v - 256 + i) ≤ y t := by
          by_cases h1 : v - 256 + i < t
          · have := ht _ h1 (by omega); omega
          · by_cases h2 : v - 256 + i = t
            · rw [h2]; exact Int.le_refl _
            · by_cases h3 : v - 256 + i = v
              · rw [h3]; exact hlow t (by omega) (by omega)
              · have := hb (v - 256 + i) (by omega) (by omega)
                exact absurd hp (by intro h; rcases h with h | h; exact this.1 h; exact this.2 h)
        omega
      · intro i j hi hj hpi hpj he
        rcases Nat.lt_trichotomy i j with h | h | h
        · rcases hpj with hp | hp
          · have := hp (v - 256 + i) (by omega) (by omega); omega
          · have := hp (v - 256 + i) (by omega) (by omega); omega
        · exact h
        · rcases hpi with hp | hp
          · have := hp (v - 256 + j) (by omega) (by omega); omega
          · have := hp (v - 256 + j) (by omega) (by omega); omega
    have htot : sm (fun i => bt y (v - 256 + i)) 257
        + sm (fun i => ind (Up y (v - 256 + i) ∨ Dn y (v - 256 + i))) 257 = 257 := by
      rw [← sm_add, sm_congr (g := fun _ => 1), sm_const]
      · rfl
      · intro i _
        by_cases h : Up y (v - 256 + i) ∨ Dn y (v - 256 + i)
        · rw [ind_true h, bt, ind_false]
          · rfl
          · intro h'; rcases h with h | h; exact h'.1 h; exact h'.2 h
        · rw [ind_false h, bt, ind_true]
          · rfl
          · exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
    omega
  · have h1 : sm (fun i => ind (128 ≤ i ∧ i < 256)) 257
        ≤ sm (fun i => co y (v - 256 + i)) 257 := by
      apply sm_mono
      intro i hi
      by_cases h : 128 ≤ i ∧ i < 256
      · have hw := hb (v - 256 + i) (by omega) (by omega)
        have h2 := ex_nonneg hy (v - 256 + i - 1)
        rw [ind_true h, co, bt, ind_true hw]; omega
      · rw [ind_false h]; exact co_nonneg hy _
    rw [sm_interval _ _ _ (by omega) (by omega)] at h1
    exact h1

/-- The direction comes from a last fresh vertex. -/
theorem sg_inv (y : Nat → Int) (v : Nat) : ∃ t, t ≤ v ∧
    ((sg y v = 1 ∧ Up y t) ∨ (sg y v = -1 ∧ Dn y t)) ∧
    ∀ w, t < w → w ≤ v → ¬ Up y w ∧ ¬ Dn y w := by
  induction v with
  | zero =>
    exact ⟨0, Nat.le_refl _, Or.inl ⟨rfl, fun u h => absurd h (by omega)⟩, fun w h1 h2 => by omega⟩
  | succ v ih =>
    by_cases hu : Up y (v + 1)
    · exact ⟨v + 1, Nat.le_refl _, Or.inl ⟨by simp [sg, hu], hu⟩, fun w h1 h2 => by omega⟩
    · by_cases hd : Dn y (v + 1)
      · exact ⟨v + 1, Nat.le_refl _, Or.inr ⟨by simp [sg, hu, hd], hd⟩, fun w h1 h2 => by omega⟩
      · obtain ⟨t, h1, h2, h3⟩ := ih
        refine ⟨t, by omega, ?_, ?_⟩
        · have : sg y (v + 1) = sg y v := by simp [sg, hu, hd]
          rw [this]; exact h2
        · intro w hw1 hw2
          by_cases e : w = v + 1
          · subst e; exact ⟨hu, hd⟩
          · exact h3 w hw1 (by omega)

theorem sg_cases (y : Nat → Int) (v : Nat) : sg y v = 1 ∨ sg y v = -1 := by
  obtain ⟨t, _, h, _⟩ := sg_inv y v
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Just after a change of direction the vertex is fresh. -/
theorem sg_fresh {y : Nat → Int} {v : Nat} (h : sg y (v + 1) ≠ sg y v) :
    (sg y (v + 1) = 1 ∧ Up y (v + 1)) ∨ (sg y (v + 1) = -1 ∧ Dn y (v + 1)) := by
  by_cases hu : Up y (v + 1)
  · exact Or.inl ⟨by simp [sg, hu], hu⟩
  · by_cases hd : Dn y (v + 1)
    · exact Or.inr ⟨by simp [sg, hu, hd], hd⟩
    · exact absurd (by simp [sg, hu, hd]) h

/-- Every change of direction costs 128 in the last 257 vertices. -/
theorem switch_cost {y : Nat → Int} (hy : Steps y) {v : Nat} (hv : 256 ≤ v + 1)
    (h : sg y (v + 1) ≠ sg y v) : 128 ≤ sm (fun i => co y (v + 1 - 256 + i)) 257 := by
  obtain ⟨t, h1, h2, h3⟩ := sg_inv y v
  have h4 := sg_fresh h
  rcases h2 with h2 | h2
  · rcases h4 with h4 | h4
    · exact absurd (h4.1.trans h2.1.symm) h
    · exact turn_cost hy (by omega) hv h2.2 h4.2 (fun w a b => h3 w a (by omega))
  · rcases h4 with h4 | h4
    · have := turn_cost (steps_neg hy) (t := t) (v := v + 1) (by omega) hv
        ((up_neg y t).2 h2.2) ((dn_neg y _).2 h4.2)
        (fun w a b => by rw [up_neg, dn_neg]; exact And.comm.1 (h3 w a (by omega)))
      simpa only [co_neg] using this
    · exact absurd (h4.1.trans h2.1.symm) h

/-- Each step agrees with the current direction up to twice the cost. -/
theorem sg_step {y : Nat → Int} (hy : Steps y) (v : Nat) :
    y (v + 1) - y v - sg y (v + 1) ≤ 2 * co y (v + 1) ∧
    sg y (v + 1) - (y (v + 1) - y v) ≤ 2 * co y (v + 1) := by
  have he : ex y v = max (y (v + 1) - y v) (y v - y (v + 1)) - 1 := rfl
  have h0 := hy v
  have hc : co y (v + 1) = bt y (v + 1) + ex y v := rfl
  have hb := bt_nonneg y (v + 1)
  by_cases hu : Up y (v + 1)
  · have h1 : sg y (v + 1) = 1 := by simp [sg, hu]
    have := hu v (by omega) (by omega)
    omega
  · by_cases hd : Dn y (v + 1)
    · have h1 : sg y (v + 1) = -1 := by simp [sg, hu, hd]
      have := hd v (by omega) (by omega)
      omega
    · have h1 : bt y (v + 1) = 1 := ind_true ⟨hu, hd⟩
      have := sg_cases y (v + 1)
      omega

theorem sg_sum {y : Nat → Int} (hy : Steps y) (u m : Nat) :
    y (u + m) - y u - sm (fun i => sg y (u + 1 + i)) m ≤ 2 * sm (fun i => co y (u + 1 + i)) m ∧
    sm (fun i => sg y (u + 1 + i)) m - (y (u + m) - y u) ≤ 2 * sm (fun i => co y (u + 1 + i)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sm_succ, sm_succ]
    have := sg_step hy (u + m)
    rw [show u + 1 + m = u + m + 1 by omega, ← Nat.add_assoc u m 1]
    omega

end WideGap
