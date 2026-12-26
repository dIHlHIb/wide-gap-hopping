import Std

/-! Finite sums of integers over initial segments of the naturals, indicators, and counting. -/

namespace WideGap

theorem ile_of_eq {a b : Int} (h : a = b) : a ≤ b := by omega

/-- `sm f m = f 0 + f 1 + ... + f (m-1)`. -/
def sm (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sm f m + f m

@[simp] theorem sm_zero (f : Nat → Int) : sm f 0 = 0 := rfl
theorem sm_succ (f : Nat → Int) (m : Nat) : sm f (m + 1) = sm f m + f m := rfl

theorem sm_congr {f g : Nat → Int} {m : Nat} (h : ∀ i, i < m → f i = g i) : sm f m = sm g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sm_succ, sm_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sm_mono {f g : Nat → Int} {m : Nat} (h : ∀ i, i < m → f i ≤ g i) : sm f m ≤ sm g m := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [sm_succ, sm_succ]; omega

theorem sm_add (f g : Nat → Int) (m : Nat) : sm (fun i => f i + g i) m = sm f m + sm g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sm_succ, sm_succ, sm_succ, ih]; omega

theorem sm_mul (c : Int) (f : Nat → Int) (m : Nat) : sm (fun i => c * f i) m = c * sm f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sm_succ, sm_succ, ih, Int.mul_add]

theorem sm_const (c : Int) (m : Nat) : sm (fun _ => c) m = (m : Int) * c := by
  induction m with
  | zero => simp
  | succ m ih => rw [sm_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sm_nonneg {f : Nat → Int} {m : Nat} (h : ∀ i, i < m → 0 ≤ f i) : 0 ≤ sm f m := by
  have := sm_mono (f := fun _ => 0) (g := f) h
  rw [sm_const] at this; simpa using this

theorem sm_split (f : Nat → Int) (a b : Nat) :
    sm f (a + b) = sm f a + sm (fun i => f (a + i)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, sm_succ, ih, sm_succ]; omega

theorem sm_swap (f : Nat → Nat → Int) (a b : Nat) :
    sm (fun i => sm (fun j => f i j) b) a = sm (fun j => sm (fun i => f i j) a) b := by
  induction a with
  | zero => simp [sm_const]
  | succ a ih =>
    rw [sm_succ, ih]
    have : (fun j => sm (fun i => f i j) (a + 1)) = fun j => sm (fun i => f i j) a + f a j := by
      funext j; rw [sm_succ]
    rw [this, sm_add]

/-- One term is at most the whole sum. -/
theorem sm_single {f : Nat → Int} {m i : Nat} (h : ∀ j, j < m → 0 ≤ f j) (hi : i < m) :
    f i ≤ sm f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sm_succ]
    have hm := h m (by omega)
    by_cases e : i = m
    · subst e
      have := sm_nonneg (f := f) (m := i) (fun j hj => h j (by omega))
      omega
    · have := ih (fun j hj => h j (by omega)) (by omega)
      omega

/-- A segment of a nonnegative sum. -/
theorem sm_segment {f : Nat → Int} {a b m : Nat} (h : ∀ j, j < m → 0 ≤ f j) (hab : a + b ≤ m) :
    sm (fun i => f (a + i)) b ≤ sm f m := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sm_split, sm_split]
  have h1 := sm_nonneg (f := f) (m := a) (fun j hj => h j (by omega))
  have h2 := sm_nonneg (f := fun i => f (a + b + i)) (m := c) (fun j hj => h _ (by omega))
  omega

/-- Sums over a full period do not depend on the start. -/
theorem sm_period {f : Nat → Int} {n lo : Nat} (h : ∀ v, lo ≤ v → f (v + n) = f v) :
    ∀ a, lo ≤ a → sm (fun i => f (a + i)) n = sm (fun i => f (lo + i)) n := by
  intro a ha
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← ih]
    have e1 := sm_split (fun i => f (lo + c + i)) 1 n
    have e2 := sm_succ (fun i => f (lo + c + i)) n
    have e3 : 1 + n = n + 1 := by omega
    rw [e3, e2] at e1
    have e4 := h (lo + c) (by omega)
    have e5 : sm (fun i => f (lo + c + (1 + i))) n = sm (fun i => f (lo + (c + 1) + i)) n :=
      sm_congr (fun i _ => by congr 1; omega)
    have e6 : sm (fun i => f (lo + c + i)) 1 = f (lo + c) := by simp [sm]
    rw [e5, e6] at e1
    omega

open Classical in
/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : Int := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_true h]; decide
  · rw [ind_false h]; decide
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_true h]; decide
  · rw [ind_false h]; decide
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]; decide
  · rw [ind_false hp]; exact ind_nonneg q

/-- At most one index satisfies `P`. -/
theorem sm_unique {P : Nat → Prop} {m : Nat}
    (h : ∀ i j, i < m → j < m → P i → P j → i = j) : sm (fun i => ind (P i)) m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sm_succ]
    by_cases hp : P m
    · have : sm (fun i => ind (P i)) m = sm (fun _ => 0) m := by
        apply sm_congr
        intro i hi
        apply ind_false
        intro hi'
        have := h i m (by omega) (by omega) hi' hp
        omega
      rw [this, sm_const, ind_true hp]; simp
    · rw [ind_false hp]
      have := ih (fun i j hi hj => h i j (by omega) (by omega))
      omega

/-- Pigeonhole: values in an interval of `w` integers, taken injectively, are at most `w` many. -/
theorem sm_pigeon {P : Nat → Prop} {f : Nat → Int} {a w : Int} {m : Nat} (hw : 0 ≤ w)
    (hr : ∀ i, i < m → P i → a ≤ f i ∧ f i < a + w)
    (hi : ∀ i j, i < m → j < m → P i → P j → f i = f j → i = j) :
    sm (fun i => ind (P i)) m ≤ w := by
  have h1 : sm (fun i => ind (P i)) m
      ≤ sm (fun i => sm (fun l => ind (P i ∧ f i = a + (l : Nat))) w.toNat) m := by
    apply sm_mono
    intro i him
    by_cases hp : P i
    · have hb := hr i him hp
      have hs := sm_single (f := fun l => ind (P i ∧ f i = a + (l : Nat))) (m := w.toNat)
        (i := (f i - a).toNat) (fun j _ => ind_nonneg _) (by omega)
      rw [ind_true hp]
      simp only [] at hs
      rw [ind_true ⟨hp, by omega⟩] at hs
      exact hs
    · rw [ind_false hp]
      exact sm_nonneg (fun j _ => ind_nonneg _)
  rw [sm_swap] at h1
  have h2 : sm (fun l => sm (fun i => ind (P i ∧ f i = a + (l : Nat))) m) w.toNat
      ≤ sm (fun _ => 1) w.toNat := by
    apply sm_mono
    intro l _
    apply sm_unique
    intro i j hi' hj' hP hQ
    exact hi i j hi' hj' hP.1 hQ.1 (by rw [hP.2, hQ.2])
  rw [sm_const] at h2
  omega

/-- An existential is bounded by the sum of its instances. -/
theorem ind_exists_le {P : Nat → Prop} {m : Nat} {q : Prop}
    (h : q → ∃ i, i < m ∧ P i) : ind q ≤ sm (fun i => ind (P i)) m := by
  by_cases hq : q
  · obtain ⟨i, hi, hp⟩ := h hq
    have hs := sm_single (f := fun i => ind (P i)) (m := m) (i := i) (fun j _ => ind_nonneg _) hi
    simp only [] at hs
    rw [ind_true hp] at hs
    rw [ind_true hq]; exact hs
  · rw [ind_false hq]; exact sm_nonneg (fun j _ => ind_nonneg _)

/-- Summing a window of length `m` over a full period. -/
theorem sm_window {f : Nat → Int} {n lo : Nat} (h : ∀ v, lo ≤ v → f (v + n) = f v)
    (g : Nat → Nat) (m base : Nat) (hbase : lo ≤ base)
    (hg : ∀ j, j < n → g j = base + j) (T : Int)
    (hT : sm (fun i => f (lo + i)) n = T) :
    sm (fun j => sm (fun i => f (g j + i)) m) n = (m : Int) * T := by
  rw [sm_swap]
  have : sm (fun i => sm (fun j => f (g j + i)) n) m = sm (fun _ => T) m := by
    apply sm_congr
    intro i _
    rw [← hT, ← sm_period h (base + i) (by omega)]
    apply sm_congr
    intro j hj
    rw [hg j hj]; congr 1; omega
  rw [this, sm_const]

/-- Layer cake: the number of thresholds below a nonnegative integer. -/
theorem sm_layer (e : Int) (he : 0 ≤ e) (M : Nat) :
    sm (fun m => ind ((m : Int) < e)) M ≤ e := by
  have h : ∀ M : Nat, sm (fun m => ind ((m : Int) < e)) M ≤ e ∧
      sm (fun m => ind ((m : Int) < e)) M ≤ M := by
    intro M
    induction M with
    | zero => exact ⟨by simpa using he, by simp⟩
    | succ M ih =>
      rw [sm_succ]
      by_cases hl : (M : Int) < e
      · rw [ind_true hl]; omega
      · rw [ind_false hl]; omega
  exact (h M).1

end WideGap
