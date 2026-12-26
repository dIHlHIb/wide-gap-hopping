import WideGap.Repeat

/-! Counting over a period. The hypotheses on the walk are collected in the structure `Per`. -/

namespace WideGap

/-- A walk `y` covering a cyclic word `X` of period `n`: equal levels, also up to the alphabet
size `s`, give equal symbols, and each shift below `n` has at most `k` coincidences. -/
structure Per (X : Nat → Int) (y : Nat → Int) (n k s : Nat) : Prop where
  steps : Steps y
  odd : ∀ v, (y (v + 1) - y v) % 2 = 1
  shift : ∀ v, y (v + n) = y v + y n
  xper : ∀ v, X (v + n) = X v
  same : ∀ u v, y u = y v → X u = X v
  same_up : ∀ u v, y u = y v + s → X u = X v
  same_dn : ∀ u v, y u = y v - s → X u = X v
  hits : ∀ u, 0 < u → u < n → sm (fun i => ind (X i = X (i + u))) n ≤ k
  excess : sm (ex y) n ≤ k

variable {X y : Nat → Int} {n k s : Nat}

theorem Per.exper (H : Per X y n k s) (v : Nat) : ex y (v + n) = ex y v := by
  have h1 := H.shift v
  have h2 := H.shift (v + 1)
  rw [show v + 1 + n = v + n + 1 by omega] at h2
  unfold ex; omega

theorem Per.uper (H : Per X y n k s) {v : Nat} (hv : 256 ≤ v) : Up y (v + n) ↔ Up y v := by
  constructor
  · intro h u h1 h2
    have := h (u + n) (by omega) (by omega)
    rw [H.shift, H.shift] at this; omega
  · intro h u h1 h2
    have := h (u - n) (by omega) (by omega)
    have e := H.shift (u - n)
    rw [show u - n + n = u by omega] at e
    rw [H.shift]; omega

theorem Per.dper (H : Per X y n k s) {v : Nat} (hv : 256 ≤ v) : Dn y (v + n) ↔ Dn y v := by
  constructor
  · intro h u h1 h2
    have := h (u + n) (by omega) (by omega)
    rw [H.shift, H.shift] at this; omega
  · intro h u h1 h2
    have := h (u - n) (by omega) (by omega)
    have e := H.shift (u - n)
    rw [show u - n + n = u by omega] at e
    rw [H.shift]; omega

theorem Per.btper (H : Per X y n k s) (v : Nat) (hv : 256 ≤ v) : bt y (v + n) = bt y v := by
  unfold bt; rw [H.uper hv, H.dper hv]

theorem Per.coper (H : Per X y n k s) (v : Nat) (hv : 256 ≤ v) : co y (v + n) = co y v := by
  unfold co; rw [H.btper v hv, show v + n - 1 = v - 1 + n by omega, H.exper]

/-- Coincidences at one shift, counted over any period. -/
theorem Per.hits_from (H : Per X y n k s) (a : Nat) {u : Nat} (h0 : 0 < u) (hu : u < n) :
    sm (fun i => ind (X (a + i) = X (a + i + u))) n ≤ k := by
  have h := sm_period (f := fun i => ind (X i = X (i + u))) (n := n) (lo := 0)
    (fun v _ => by simp only []; rw [H.xper, show v + n + u = v + u + n by omega, H.xper]) a
    (by omega)
  have h2 := H.hits u h0 hu
  simp only [Nat.zero_add] at h
  rw [h]; exact h2

theorem Per.excess_from (H : Per X y n k s) (a : Nat) : sm (fun i => ex y (a + i)) n ≤ k := by
  have h := sm_period (f := ex y) (n := n) (lo := 0) (fun v _ => H.exper v) a (by omega)
  have h2 := H.excess
  simp only [Nat.zero_add] at h
  rw [h]; exact h2

theorem Per.parity (H : Per X y n k s) (u m : Nat) : (y (u + m) - y u - m) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := H.odd (u + m)
    rw [← Nat.add_assoc]; omega

/-- The step from `c` jumps over the height of the later vertex `v`, new since 256 steps. -/
def Over (y : Nat → Int) (c v : Nat) : Prop :=
  (∀ u, u < v → v ≤ u + 256 → y u ≠ y v) ∧
  ((y c < y v ∧ y v < y (c + 1)) ∨ (y (c + 1) < y v ∧ y v < y c))

/-- A walk that avoids the level `l` and passes from below to above jumps over it in one step. -/
theorem crossing {y : Nat → Int} {l : Int} (a m : Nat) (h1 : y a < l) (h2 : l < y (a + m))
    (hne : ∀ u, a ≤ u → u ≤ a + m → y u ≠ l) :
    ∃ i, i < m ∧ y (a + i) < l ∧ l < y (a + i + 1) := by
  induction m with
  | zero => simp only [Nat.add_zero] at h2; omega
  | succ m ih =>
    by_cases h : l < y (a + m)
    · obtain ⟨i, hi, hm⟩ := ih h (fun u p q => hne u p (by omega))
      exact ⟨i, by omega, hm⟩
    · have := hne (a + m) (by omega) (by omega)
      exact ⟨m, by omega, by omega, h2⟩

/-- A vertex that is not fresh repeats a level at an even shift, or lies under a long step. -/
theorem Per.bt_le (H : Per X y n k s) {v : Nat} (hv : 256 ≤ v) :
    bt y v ≤ sm (fun j => ind (X (v - 2 * (j + 1)) = X v)) 128
      + sm (fun i => ind (Over y (v - 2 - i) v)) 255 := by
  have n1 := sm_nonneg (f := fun j => ind (X (v - 2 * (j + 1)) = X v)) (m := 128)
    (fun j _ => ind_nonneg _)
  have n2 := sm_nonneg (f := fun i => ind (Over y (v - 2 - i) v)) (m := 255)
    (fun j _ => ind_nonneg _)
  by_cases hb : ¬ Up y v ∧ ¬ Dn y v
  · rw [bt, ind_true hb]
    by_cases hf : ∀ u, u < v → v ≤ u + 256 → y u ≠ y v
    · -- fresh: the level is jumped over
      have hex : ∃ c, c + 2 ≤ v ∧ v ≤ c + 256 ∧ Over y c v := by
        have hup : ∃ u, u < v ∧ v ≤ u + 256 ∧ y v < y u := by
          refine Classical.byContradiction (fun hn => hb.1 (fun u h1 h2 => ?_))
          have h3 := hf u h1 h2
          refine Int.lt_of_not_ge (fun h4 => hn ⟨u, h1, h2, by omega⟩)
        have hdn : ∃ u, u < v ∧ v ≤ u + 256 ∧ y u < y v := by
          refine Classical.byContradiction (fun hn => hb.2 (fun u h1 h2 => ?_))
          have h3 := hf u h1 h2
          refine Int.lt_of_not_ge (fun h4 => hn ⟨u, h1, h2, by omega⟩)
        obtain ⟨p, p1, p2, p3⟩ := hup
        obtain ⟨q, q1, q2, q3⟩ := hdn
        rcases Nat.lt_trichotomy p q with h | h | h
        · obtain ⟨i, i1, i2, i3⟩ := crossing (y := fun t => - y t) (l := - y v) p (q - p)
            (by simp only []; omega) (by rw [show p + (q - p) = q by omega]; simp only []; omega)
            (fun u a b => by have := hf u (by omega) (by omega); simp only []; omega)
          exact ⟨p + i, by omega, by omega, hf, Or.inr ⟨by omega, by omega⟩⟩
        · subst h; omega
        · obtain ⟨i, i1, i2, i3⟩ := crossing (y := y) (l := y v) q (p - q)
            q3 (by rw [show q + (p - q) = p by omega]; exact p3)
            (fun u a b => hf u (by omega) (by omega))
          exact ⟨q + i, by omega, by omega, hf, Or.inl ⟨i2, i3⟩⟩
      obtain ⟨c, c1, c2, c3⟩ := hex
      have hs := sm_single (f := fun i => ind (Over y (v - 2 - i) v)) (m := 255) (i := v - 2 - c)
        (fun j _ => ind_nonneg _) (by omega)
      simp only [] at hs
      rw [show v - 2 - (v - 2 - c) = c by omega, ind_true c3] at hs
      omega
    · have hex : ∃ u, u < v ∧ v ≤ u + 256 ∧ y u = y v := by
        refine Classical.byContradiction (fun hn => hf (fun u h1 h2 h3 => hn ⟨u, h1, h2, h3⟩))
      obtain ⟨u, u1, u2, u3⟩ := hex
      have hp := H.parity u (v - u)
      rw [show u + (v - u) = v by omega] at hp
      have hs := sm_single (f := fun j => ind (X (v - 2 * (j + 1)) = X v)) (m := 128)
        (i := (v - u) / 2 - 1) (fun j _ => ind_nonneg _) (by omega)
      simp only [] at hs
      rw [show v - 2 * ((v - u) / 2 - 1 + 1) = u by omega, ind_true (H.same u v u3)] at hs
      omega
  · rw [bt, ind_false hb]; omega

/-- Heights new since 256 steps under one long step number at most its excess. -/
theorem over_le (hy : Steps y) (c : Nat) : sm (fun i => ind (Over y c (c + 2 + i))) 255 ≤ ex y c := by
  have h0 := ex_nonneg hy c
  have hdef : ex y c = max (y (c + 1) - y c) (y c - y (c + 1)) - 1 := rfl
  apply sm_pigeon (f := fun i => y (c + 2 + i)) (a := min (y c) (y (c + 1)) + 1) h0
  · intro i _ h
    have := h.2
    omega
  · intro i j hi hj hp hq he
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd he (hq.1 (c + 2 + i) (by omega) (by omega))
    · exact h
    · exact absurd he.symm (hp.1 (c + 2 + j) (by omega) (by omega))

theorem Per.over_per (H : Per X y n k s) (i c : Nat) (hc : 256 ≤ c) :
    ind (Over y (c + n) (c + n + 2 + i)) = ind (Over y c (c + 2 + i)) := by
  apply ind_congr
  have e1 := H.shift c
  have e2 := H.shift (c + 1)
  have e3 := H.shift (c + 2 + i)
  rw [show c + 1 + n = c + n + 1 by omega] at e2
  rw [show c + 2 + i + n = c + n + 2 + i by omega] at e3
  unfold Over
  rw [e1, e2, e3]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u a b => ?_, by omega⟩
    have := h1 (u + n) (by omega) (by omega)
    rw [H.shift] at this; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun u a b => ?_, by omega⟩
    have := h1 (u - n) (by omega) (by omega)
    have e := H.shift (u - n)
    rw [show u - n + n = u by omega] at e
    omega

/-- The total cost of a period. -/
theorem Per.cost (H : Per X y n k s) (hn : 1024 ≤ n) :
    sm (fun i => co y (256 + i)) n ≤ 130 * (k : Int) := by
  rw [← sm_period (H.coper) n (by omega)]
  have e1 : sm (fun i => co y (n + i)) n
      = sm (fun i => bt y (n + i)) n + sm (fun i => ex y (n - 1 + i)) n := by
    rw [← sm_add]; apply sm_congr; intro i _
    simp only [co]; rw [show n + i - 1 = n - 1 + i by omega]
  have e2 := H.excess_from (n - 1)
  have e3 : sm (fun i => bt y (n + i)) n
      ≤ sm (fun i => sm (fun j => ind (X (n + i - 2 * (j + 1)) = X (n + i))) 128) n
      + sm (fun i => sm (fun j => ind (Over y (n + i - 2 - j) (n + i))) 255) n := by
    rw [← sm_add]; exact sm_mono (fun i _ => H.bt_le (by omega))
  rw [sm_swap, sm_swap (fun i j => ind (Over y (n + i - 2 - j) (n + i)))] at e3
  have e4 : sm (fun j => sm (fun i => ind (X (n + i - 2 * (j + 1)) = X (n + i))) n) 128
      ≤ sm (fun _ => (k : Int)) 128 := by
    apply sm_mono; intro j hj
    have := H.hits_from (n - 2 * (j + 1)) (u := 2 * (j + 1)) (by omega) (by omega)
    refine Int.le_trans (ile_of_eq (sm_congr (fun i _ => ?_))) this
    rw [show n - 2 * (j + 1) + i = n + i - 2 * (j + 1) by omega,
      show n + i - 2 * (j + 1) + 2 * (j + 1) = n + i by omega]
  have e5 : sm (fun j => sm (fun i => ind (Over y (n + i - 2 - j) (n + i))) n) 255
      = sm (fun j => sm (fun i => ind (Over y (256 + i) (256 + i + 2 + j))) n) 255 := by
    apply sm_congr; intro j hj
    have := sm_period (f := fun c => ind (Over y c (c + 2 + j))) (n := n) (lo := 256)
      (fun c hc => H.over_per j c hc) (n - 2 - j) (by omega)
    refine Eq.trans (sm_congr (fun i _ => ?_)) this
    simp only []
    rw [show n - 2 - j + i = n + i - 2 - j by omega,
      show n + i - 2 - j + 2 + j = n + i by omega]
  rw [e5, ← sm_swap (fun i j => ind (Over y (256 + i) (256 + i + 2 + j)))] at e3
  have e6 : sm (fun i => sm (fun j => ind (Over y (256 + i) (256 + i + 2 + j))) 255) n
      ≤ sm (fun i => ex y (256 + i)) n := sm_mono (fun i _ => over_le H.steps _)
  have e7 := H.excess_from 256
  rw [sm_const] at e4
  omega

/-- The number of long steps, twice. -/
theorem Per.long (H : Per X y n k s) (a : Nat) :
    2 * sm (fun i => ind (1 ≤ ex y (a + i))) n ≤ k := by
  rw [← sm_mul]
  refine Int.le_trans (sm_mono (fun i _ => ?_)) (H.excess_from a)
  have h0 := ex_nonneg H.steps (a + i)
  by_cases h : 1 ≤ ex y (a + i)
  · have hdef : ex y (a + i) = max (y (a + i + 1) - y (a + i)) (y (a + i) - y (a + i + 1)) - 1 := rfl
    have := H.odd (a + i)
    rw [ind_true h]; omega
  · rw [ind_false h]; omega

/-- `u` meets a level equal to its own symbol at a shift in `[A, A+m)`. -/
def Hit (X y : Nat → Int) (A m u : Nat) : Prop :=
  ∃ i, i < m ∧ ∃ l, (∀ w, y w = l → X u = X w) ∧ Meets y (u + A + i) l

theorem hit_le (A m u : Nat) :
    ind (Hit X y A m u) ≤ sm (fun i => ind (X u = X (u + A + i))) (m + 1)
      + sm (fun i => ind (1 ≤ ex y (u + A + i))) m := by
  have n1 := sm_nonneg (f := fun i => ind (X u = X (u + A + i))) (m := m + 1)
    (fun j _ => ind_nonneg _)
  have n2 := sm_nonneg (f := fun i => ind (1 ≤ ex y (u + A + i))) (m := m)
    (fun j _ => ind_nonneg _)
  by_cases h : Hit X y A m u
  · rw [ind_true h]
    obtain ⟨i, hi, l, hl, hm⟩ := h
    by_cases c1 : y (u + A + i) = l
    · have := sm_single (f := fun i => ind (X u = X (u + A + i))) (m := m + 1) (i := i)
        (fun j _ => ind_nonneg _) (by omega)
      simp only [] at this
      rw [ind_true (hl _ c1)] at this; omega
    · by_cases c2 : y (u + A + i + 1) = l
      · have := sm_single (f := fun i => ind (X u = X (u + A + i))) (m := m + 1) (i := i + 1)
          (fun j _ => ind_nonneg _) (by omega)
        simp only [] at this
        rw [ind_true (hl _ (by rw [← Nat.add_assoc]; exact c2))] at this; omega
      · have hdef : ex y (u + A + i)
          = max (y (u + A + i + 1) - y (u + A + i)) (y (u + A + i) - y (u + A + i + 1)) - 1 := rfl
        have := sm_single (f := fun i => ind (1 ≤ ex y (u + A + i))) (m := m) (i := i)
          (fun j _ => ind_nonneg _) hi
        simp only [] at this
        unfold Meets at hm
        rw [ind_true (by omega)] at this; omega
  · rw [ind_false h]; omega

/-- Hits over a period: at most `k` per shift, and half as many again for long steps. -/
theorem Per.hit_count (H : Per X y n k s) (a A m : Nat) (hA : 0 < A) (hm : A + m < n) :
    2 * sm (fun j => ind (Hit X y A m (a + j))) n ≤ (3 * (m : Int) + 2) * k := by
  have h1 : sm (fun j => ind (Hit X y A m (a + j))) n
      ≤ sm (fun j => sm (fun i => ind (X (a + j) = X (a + j + A + i))) (m + 1)) n
      + sm (fun j => sm (fun i => ind (1 ≤ ex y (a + j + A + i))) m) n := by
    rw [← sm_add]; exact sm_mono (fun j _ => hit_le A m _)
  rw [sm_swap, sm_swap (fun j i => ind (1 ≤ ex y (a + j + A + i)))] at h1
  have h2 : sm (fun i => sm (fun j => ind (X (a + j) = X (a + j + A + i))) n) (m + 1)
      ≤ sm (fun _ => (k : Int)) (m + 1) := by
    apply sm_mono; intro i hi
    have := H.hits_from a (u := A + i) (by omega) (by omega)
    simpa only [Nat.add_assoc] using this
  have h3 : 2 * sm (fun i => sm (fun j => ind (1 ≤ ex y (a + j + A + i))) n) m
      ≤ sm (fun _ => (k : Int)) m := by
    rw [← sm_mul]
    apply sm_mono; intro i hi
    have := H.long (a + A + i)
    refine Int.le_trans (ile_of_eq ?_) this
    congr 1; apply sm_congr; intro j _
    rw [show a + j + A + i = a + A + i + j by omega]
  rw [sm_const] at h2 h3
  have e : (3 * (m : Int) + 2) * k = 3 * ((m : Int) * k) + 2 * k := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [Int.natCast_succ, Int.add_mul, Int.one_mul] at h2
  rw [e]
  generalize (m : Int) * k = t at *
  omega

end WideGap
