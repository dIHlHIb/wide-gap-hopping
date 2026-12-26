import WideGap.Walk

/-! If the direction is the same at the two ends of an interval of length `s + 768` with small
cost, then the walk meets a level at distance `s` from its start, at a time close to `s`. -/

namespace WideGap

/-- The step from `c` to `c+1` meets the level `l`. -/
def Meets (y : Nat → Int) (c : Nat) (l : Int) : Prop :=
  (y c ≤ l ∧ l ≤ y (c + 1)) ∨ (y (c + 1) ≤ l ∧ l ≤ y c)

theorem meets_neg {y : Nat → Int} {c : Nat} {l : Int} (h : Meets (fun t => - y t) c (-l)) :
    Meets y c l := by
  unfold Meets at *; simp only [] at h; omega

/-- Intermediate values. -/
theorem meets_up {y : Nat → Int} {l : Int} (a m : Nat) (hm : 0 < m) (h1 : y a ≤ l)
    (h2 : l ≤ y (a + m)) : ∃ i, i < m ∧ Meets y (a + i) l := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : l ≤ y (a + m)
    · by_cases h0 : m = 0
      · subst h0
        exact ⟨0, by omega, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨i, hi, hm⟩ := ih (by omega) h
        exact ⟨i, by omega, hm⟩
    · exact ⟨m, by omega, Or.inl ⟨by omega, h2⟩⟩

/-- A window sum as a difference of prefix sums. -/
theorem sm_seg (f : Nat → Int) (a m : Nat) :
    sm (fun i => f (a + i)) m = sm f (a + m) - sm f a := by
  rw [sm_split]; omega

theorem sm_le {f : Nat → Int} (h : ∀ v, 0 ≤ f v) {a b : Nat} (hab : a ≤ b) : sm f a ≤ sm f b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have := sm_nonneg (f := fun i => f (a + i)) (m := c) (fun j _ => h _)
  rw [sm_seg] at this; omega

theorem first_change (P : Nat → Prop) (u m : Nat) (hu : P u) :
    (∀ w, u ≤ w → w ≤ u + m → P w) ∨
    ∃ t, u ≤ t ∧ t < u + m ∧ (∀ w, u ≤ w → w ≤ t → P w) ∧ ¬ P (t + 1) := by
  induction m with
  | zero => exact Or.inl (fun w h1 h2 => by rw [show w = u by omega]; exact hu)
  | succ m ih =>
    rcases ih with h | ⟨t, h1, h2, h3, h4⟩
    · by_cases hp : P (u + m + 1)
      · refine Or.inl (fun w h1 h2 => ?_)
        by_cases e : w = u + m + 1
        · rw [e]; exact hp
        · exact h w h1 (by omega)
      · exact Or.inr ⟨u + m, by omega, by omega, h, hp⟩
    · exact Or.inr ⟨t, h1, by omega, h3, h4⟩

theorem last_change (P : Nat → Prop) (u m : Nat) (hu : P (u + m)) :
    (∀ w, u ≤ w → w ≤ u + m → P w) ∨
    ∃ t, u ≤ t ∧ t < u + m ∧ ¬ P t ∧ (∀ w, t < w → w ≤ u + m → P w) := by
  induction m generalizing u with
  | zero => exact Or.inl (fun w h1 h2 => by rw [show w = u by omega]; exact hu)
  | succ m ih =>
    rcases ih (u + 1) (by rw [show u + 1 + m = u + (m + 1) by omega]; exact hu) with
      h | ⟨t, h1, h2, h3, h4⟩
    · by_cases hp : P u
      · refine Or.inl (fun w h1 h2 => ?_)
        by_cases e : w = u
        · rw [e]; exact hp
        · exact h w (by omega) (by omega)
      · exact Or.inr ⟨u, by omega, by omega, hp, fun w h1 h2 => h w (by omega) (by omega)⟩
    · exact Or.inr ⟨t, by omega, by omega, h3, fun w h5 h6 => h4 w h5 (by omega)⟩

/-- `P` holds along an interval: the walk rises, up to twice the cost. -/
theorem rise {y : Nat → Int} {P : Nat → Prop}
    (h1 : ∀ v, P (v + 1) → 1 - 2 * co y (v + 1) ≤ y (v + 1) - y v)
    {a b : Nat} (hab : a ≤ b) (hP : ∀ w, a < w → w ≤ b → P w) :
    (b : Int) - a - 2 * (sm (co y) (b + 1) - sm (co y) (a + 1)) ≤ y b - y a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction c with
  | zero => simp
  | succ c ih =>
    have := ih (fun w p q => hP w p (by omega))
    have h2 := h1 (a + c) (hP _ (by omega) (by omega))
    rw [show a + (c + 1) = a + c + 1 by omega, sm_succ _ (a + c + 1)]
    omega

theorem gain {y : Nat → Int} (hy : Steps y) {P : Nat → Prop}
    (h1 : ∀ v, P (v + 1) → 1 - 2 * co y (v + 1) ≤ y (v + 1) - y v)
    (h2 : ∀ v, 256 ≤ v + 1 → ((P v ∧ ¬ P (v + 1)) ∨ (¬ P v ∧ P (v + 1))) →
      128 ≤ sm (fun i => co y (v + 1 - 256 + i)) 257)
    (h3 : ∀ v, ¬ P v → P (v + 1) → Up y (v + 1))
    {u L : Nat} (hu : 256 ≤ u) (hPu : P u) (hPL : P (u + L))
    (hS : sm (co y) (u + L + 1) - sm (co y) (u - 256) < 256) :
    (L : Int) - 767 ≤ y (u + L) - y u := by
  have hm : ∀ {a b : Nat}, a ≤ b → sm (co y) a ≤ sm (co y) b := fun h => sm_le (co_nonneg hy) h
  rcases first_change P u L hPu with h | ⟨t, a1, a2, a3, a4⟩
  · have := rise h1 (a := u) (b := u + L) (by omega) (fun w p q => h w (by omega) q)
    have := hm (a := u - 256) (b := u + 1) (by omega)
    omega
  rcases last_change P u L hPL with h | ⟨r, b1, b2, b3, b4⟩
  · exact absurd (h (t + 1) (by omega) (by omega)) a4
  have htr : t < r := by
    refine Nat.lt_of_not_le (fun h => b3 (a3 r b1 h))
  have c1 := h2 t (by omega) (Or.inl ⟨a3 t a1 (Nat.le_refl _), a4⟩)
  have c2 := h2 r (by omega) (Or.inr ⟨b3, b4 (r + 1) (by omega) (by omega)⟩)
  rw [sm_seg] at c1 c2
  rw [show t + 1 - 256 + 257 = t + 2 by omega] at c1
  rw [show r + 1 - 256 + 257 = r + 2 by omega] at c2
  have m1 := hm (a := u - 256) (b := t + 1 - 256) (by omega)
  have m2 := hm (a := r + 2) (b := u + L + 1) (by omega)
  have hclose : r ≤ t + 256 := by
    refine Nat.le_of_not_lt (fun h => ?_)
    have := hm (a := t + 2) (b := r + 1 - 256) (by omega)
    omega
  have hup := h3 r b3 (b4 (r + 1) (by omega) (by omega)) (t + 1) (by omega) (by omega)
  have r1 := rise h1 (a := u) (b := t) a1 (fun w p q => a3 w (by omega) q)
  have r2 := rise h1 (a := r + 1) (b := u + L) (by omega) (fun w p q => b4 w (by omega) q)
  have r3 := (vary y t 1).2
  have e1 : sm (fun i => ex y (t + i)) 1 = ex y t := by simp [sm]
  rw [e1] at r3
  have e2 : co y (t + 1) = bt y (t + 1) + ex y t := rfl
  have e3 := bt_nonneg y (t + 1)
  have e7 := ex_nonneg hy t
  have e4 := sm_succ (co y) (t + 1)
  have m3 := hm (a := t + 2) (b := r + 2) (by omega)
  have m4 := hm (a := u - 256) (b := u + 1) (by omega)
  have e5 : t + 1 + 1 = t + 2 := rfl
  have e6 : r + 1 + 1 = r + 2 := rfl
  rw [e5] at e4
  rw [e6] at r2
  omega

theorem repeat_aux {y : Nat → Int} (hy : Steps y) {P : Nat → Prop}
    (h1 : ∀ v, P (v + 1) → 1 - 2 * co y (v + 1) ≤ y (v + 1) - y v)
    (h2 : ∀ v, 256 ≤ v + 1 → ((P v ∧ ¬ P (v + 1)) ∨ (¬ P v ∧ P (v + 1))) →
      128 ≤ sm (fun i => co y (v + 1 - 256 + i)) 257)
    (h3 : ∀ v, ¬ P v → P (v + 1) → Up y (v + 1))
    {u s : Nat} (hs : 256 ≤ s) (hu : 256 ≤ u) (hPu : P u) (hPL : P (u + (s + 768)))
    (hS : sm (co y) (u + (s + 768) + 1) - sm (co y) (u - 256) < 256) :
    ∃ i, i < 1024 ∧ Meets y (u + (s - 256) + i) (y u + s) := by
  have hg := gain hy h1 h2 h3 hu hPu hPL hS
  apply meets_up _ _ (by omega)
  · have hv := (vary y u (s - 256)).1
    have h4 : sm (fun i => ex y (u + i)) (s - 256) ≤ sm (fun i => co y (u + 1 + i)) (s - 256) := by
      apply sm_mono
      intro i _
      have e2 : co y (u + i + 1) = bt y (u + i + 1) + ex y (u + i) := rfl
      have e3 := bt_nonneg y (u + i + 1)
      rw [show u + 1 + i = u + i + 1 by omega]; omega
    rw [sm_seg (co y)] at h4
    have m1 := sm_le (co_nonneg hy) (a := u - 256) (b := u + 1) (by omega)
    have m2 := sm_le (co_nonneg hy) (a := u + 1 + (s - 256)) (b := u + (s + 768) + 1) (by omega)
    omega
  · rw [show u + (s - 256) + 1024 = u + (s + 768) by omega]
    omega

/-- Equal directions at distance `s + 768` and cost below 256 force a meeting with a level at
distance `s`. -/
theorem repeat_meets {y : Nat → Int} (hy : Steps y) {u s : Nat} (hs : 256 ≤ s) (hu : 256 ≤ u)
    (he : sg y u = sg y (u + (s + 768)))
    (hS : sm (fun i => co y (u - 256 + i)) (s + 1025) < 256) :
    ∃ i, i < 1024 ∧ (Meets y (u + (s - 256) + i) (y u + s) ∨
      Meets y (u + (s - 256) + i) (y u - s)) := by
  rw [sm_seg, show u - 256 + (s + 1025) = u + (s + 768) + 1 by omega] at hS
  rcases sg_cases y u with h | h
  · obtain ⟨i, hi, hm⟩ := repeat_aux hy (P := fun v => sg y v = 1)
      (fun v hv => by have := (sg_step hy v).2; simp only [] at hv; omega)
      (fun v hv hc => switch_cost hy hv (by simp only [] at hc; omega))
      (fun v p q => by
        simp only [] at p q
        rcases sg_fresh (y := y) (v := v) (by omega) with h | h
        · exact h.2
        · omega)
      hs hu h (by simp only []; omega) hS
    exact ⟨i, hi, Or.inl hm⟩
  · have hc : co (fun t => - y t) = co y := funext (co_neg y)
    obtain ⟨i, hi, hm⟩ := repeat_aux (steps_neg hy) (P := fun v => sg y v = -1)
      (fun v hv => by have := (sg_step hy v).1; simp only [] at hv; rw [hc]; omega)
      (fun v hv hc' => by rw [hc]; exact switch_cost hy hv (by simp only [] at hc'; omega))
      (fun v p q => by
        simp only [] at p q
        rcases sg_fresh (y := y) (v := v) (by omega) with h | h
        · omega
        · exact (up_neg y _).2 h.2)
      hs hu h (by simp only []; omega) (by rw [hc]; exact hS)
    exact ⟨i, hi, Or.inr (meets_neg (by rw [show -(y u - s) = - y u + s by omega]; exact hm))⟩

/-- Small cost forces the direction to be constant. -/
theorem sg_const {y : Nat → Int} (hy : Steps y) {u m : Nat} (hu : 256 ≤ u)
    (hS : sm (fun i => co y (u - 256 + i)) (m + 257) < 128) :
    ∀ w, u ≤ w → w ≤ u + m → sg y w = sg y u := by
  rcases first_change (fun w => sg y w = sg y u) u m rfl with h | ⟨t, a1, a2, a3, a4⟩
  · exact h
  · exfalso
    have hc := switch_cost hy (v := t) (by omega) (by
      have := a3 t a1 (Nat.le_refl _)
      simp only [] at this a4
      rw [this]; exact a4)
    rw [sm_seg] at hS hc
    have m1 := sm_le (co_nonneg hy) (a := u - 256) (b := t + 1 - 256) (by omega)
    have m2 := sm_le (co_nonneg hy) (a := t + 1 - 256 + 257) (b := u - 256 + (m + 257)) (by omega)
    omega

/-- Around a time `t` with no change of direction within `g`, the walk meets every level within
`g - 256` of its height at `t`. -/
theorem near_meets {y : Nat → Int} (hy : Steps y) {t g : Nat} (hg : 0 < g) (ht : 256 + g ≤ t)
    (hS : sm (fun i => co y (t - g - 256 + i)) (2 * g + 257) < 128) {l : Int}
    (h1 : l - y t ≤ g - 256) (h2 : y t - l ≤ g - 256) :
    ∃ i, i < 2 * g ∧ Meets y (t - g + i) l := by
  have hc := sg_const hy (u := t - g) (m := 2 * g) (by omega) hS
  have hS' := hS
  rw [sm_seg] at hS'
  have m1 := sm_le (co_nonneg hy) (a := t - g - 256) (b := t - g + 1) (by omega)
  have m2 := sm_le (co_nonneg hy) (a := t - g + 1) (b := t + 1) (by omega)
  have m3 := sm_le (co_nonneg hy) (a := t + 1) (b := t + g + 1) (by omega)
  rw [show t - g - 256 + (2 * g + 257) = t + g + 1 by omega] at hS'
  rcases sg_cases y (t - g) with h | h
  · have r1 := rise (y := y) (P := fun v => sg y v = 1)
      (fun v hv => by have := (sg_step hy v).2; simp only [] at hv; omega)
      (a := t - g) (b := t) (by omega) (fun w p q => by have := hc w (by omega) (by omega); simp only []; omega)
    have r2 := rise (y := y) (P := fun v => sg y v = 1)
      (fun v hv => by have := (sg_step hy v).2; simp only [] at hv; omega)
      (a := t) (b := t + g) (by omega) (fun w p q => by have := hc w (by omega) (by omega); simp only []; omega)
    apply meets_up _ _ (by omega)
    · omega
    · rw [show t - g + 2 * g = t + g by omega]; omega
  · have hco : co (fun t => - y t) = co y := funext (co_neg y)
    have r1 := rise (y := fun t => - y t) (P := fun v => sg y v = -1)
      (fun v hv => by have := (sg_step hy v).1; simp only [] at hv; show 1 - 2 * co (fun t => - y t) (v + 1) ≤ - y (v + 1) - - y v; rw [hco]; omega)
      (a := t - g) (b := t) (by omega) (fun w p q => by have := hc w (by omega) (by omega); simp only []; omega)
    have r2 := rise (y := fun t => - y t) (P := fun v => sg y v = -1)
      (fun v hv => by have := (sg_step hy v).1; simp only [] at hv; show 1 - 2 * co (fun t => - y t) (v + 1) ≤ - y (v + 1) - - y v; rw [hco]; omega)
      (a := t) (b := t + g) (by omega) (fun w p q => by have := hc w (by omega) (by omega); simp only []; omega)
    rw [hco] at r1 r2
    simp only [] at r1 r2
    obtain ⟨i, hi, hm⟩ := meets_up (y := fun t => - y t) (l := -l) (t - g) (2 * g) (by omega)
      (by simp only []; omega) (by simp only []; rw [show t - g + 2 * g = t + g by omega]; omega)
    exact ⟨i, hi, meets_neg hm⟩

end WideGap
