import WideGap.Budget

/-! The contradiction for `s ≥ 262144`: the direction is almost antiperiodic with shift `s + 768`,
so the walk almost returns after twice that time, and most vertices are repeated at too few
shifts. -/

namespace WideGap

variable {X y : Nat → Int} {n k s : Nat}

/-- Meetings at a shift close to `s`. -/
def HitS (X y : Nat → Int) (s u : Nat) : Prop := Hit X y (s - 256) 1024 u

/-- Cost of the 257 vertices up to `u` and the `s + 768` after it. -/
noncomputable def cw (y : Nat → Int) (s u : Nat) : Int :=
  sm (fun i => co y (u - 256 + i)) (s + 1025)

/-- Exceptional vertices: a meeting near `s`, or a cost of two turns. -/
noncomputable def ax (X y : Nat → Int) (s u : Nat) : Int :=
  ind (HitS X y s u) + ind (256 ≤ cw y s u)

theorem ax_nonneg (X y : Nat → Int) (s u : Nat) : 0 ≤ ax X y s u := by
  have h1 := ind_nonneg (HitS X y s u)
  have h2 := ind_nonneg (256 ≤ cw y s u)
  unfold ax; omega

theorem Per.repeat_hit (H : Per X y n k s) (hs : 256 ≤ s) {u : Nat} (hu : 256 ≤ u)
    (he : sg y u = sg y (u + (s + 768))) (hc : cw y s u < 256) : HitS X y s u := by
  obtain ⟨i, hi, h | h⟩ := repeat_meets H.steps hs hu he hc
  · exact ⟨i, hi, _, fun w hw => (H.same_up w u hw).symm, h⟩
  · exact ⟨i, hi, _, fun w hw => (H.same_dn w u hw).symm, h⟩

/-- Off the exceptional vertices the direction is reversed after `s + 768` steps. -/
theorem Per.reversal (H : Per X y n k s) (hs : 256 ≤ s) {u : Nat} (hu : 256 ≤ u) :
    sg y u + sg y (u + (s + 768)) ≤ 2 * ax X y s u ∧
    -(sg y u + sg y (u + (s + 768))) ≤ 2 * ax X y s u := by
  have h0 := ax_nonneg X y s u
  have c1 := sg_cases y u
  have c2 := sg_cases y (u + (s + 768))
  by_cases he : sg y u = sg y (u + (s + 768))
  · have h1 : 1 ≤ ax X y s u := by
      unfold ax
      by_cases hc : cw y s u < 256
      · have := ind_nonneg (256 ≤ cw y s u)
        rw [ind_true (H.repeat_hit hs hu he hc)]; omega
      · have := ind_nonneg (HitS X y s u)
        rw [ind_true (show 256 ≤ cw y s u by omega)]; omega
    omega
  · omega

theorem Per.ax_le (H : Per X y n k s) (hs : 256 ≤ s) {u : Nat} (hu : 256 ≤ u) :
    128 * ax X y s u ≤ cw y s u - 128 + 256 * ind (HitS X y s u) := by
  have hp : 0 ≤ cw y s u := sm_nonneg (fun j _ => co_nonneg H.steps _)
  have h1 := ind_nonneg (HitS X y s u)
  unfold ax
  by_cases h : 256 ≤ cw y s u
  · rw [ind_true h]; omega
  · rw [ind_false h]
    by_cases h2 : cw y s u < 128
    · have hc := sg_const H.steps (m := s + 768) hu h2 (u + (s + 768)) (by omega) (by omega)
      rw [ind_true (H.repeat_hit hs hu hc.symm (by omega))]; omega
    · omega

/-- The number of exceptional vertices in a period. -/
theorem Per.ax_count (H : Per X y n k s) (hs : 1024 ≤ s) (hn : (n : Int) = k * s)
    (hsn : 3 * s ≤ n) {a : Nat} (ha : 512 ≤ a) :
    128 * sm (fun j => ax X y s (a + j)) n ≤ 2 * ((k : Int) * s) + 526722 * k := by
  have h1 : 128 * sm (fun j => ax X y s (a + j)) n
      ≤ sm (fun j => cw y s (a + j)) n + sm (fun _ => -128) n
        + 256 * sm (fun j => ind (HitS X y s (a + j))) n := by
    rw [← sm_mul, ← sm_mul, ← sm_add, ← sm_add]
    apply sm_mono; intro j _
    have := H.ax_le (by omega) (u := a + j) (by omega)
    omega
  have h2 := H.hit_count a (s - 256) 1024 (by omega) (by omega)
  have h3 := sm_window H.coper (fun j => a + j - 256) (s + 1025) (a - 256) (by omega)
    (fun j _ => by show a + j - 256 = a - 256 + j; omega) _ rfl
  have h4 := H.cost (by omega)
  have h5 := Int.mul_le_mul_of_nonneg_left h4 (show (0 : Int) ≤ ((s + 1025 : Nat) : Int) by omega)
  have h6 : ((s + 1025 : Nat) : Int) * (130 * (k : Int)) = 130 * ((k : Int) * s) + 133250 * k := by
    rw [show ((s + 1025 : Nat) : Int) = (s : Int) + 1025 by omega, Int.add_mul,
      Int.mul_left_comm, Int.mul_comm (s : Int) k]
    omega
  have h7 : sm (fun j => cw y s (a + j)) n
      = sm (fun j => sm (fun i => co y (a + j - 256 + i)) (s + 1025)) n := rfl
  have h8 : sm (fun j => ind (HitS X y s (a + j))) n
      = sm (fun j => ind (Hit X y (s - 256) 1024 (a + j))) n := rfl
  rw [sm_const] at h1
  rw [h6, ← h3, ← h7] at h5
  rw [← h8] at h2
  generalize sm (fun j => ind (HitS X y s (a + j))) n = p at *
  omega

/-- Bound for the displacement over `2 (s + 768)` steps. -/
noncomputable def er (X y : Nat → Int) (s u : Nat) : Int :=
  2 * sm (fun i => ax X y s (u + 1 + i)) (s + 768)
    + 2 * sm (fun i => co y (u + 1 + i)) (2 * (s + 768))

theorem Per.returns (H : Per X y n k s) (hs : 256 ≤ s) {u : Nat} (hu : 256 ≤ u) :
    y (u + 2 * (s + 768)) - y u ≤ er X y s u ∧ y u - y (u + 2 * (s + 768)) ≤ er X y s u := by
  have h1 := sg_sum H.steps u (2 * (s + 768))
  have h2 : sm (fun i => sg y (u + 1 + i)) (2 * (s + 768))
      = sm (fun i => sg y (u + 1 + i) + sg y (u + 1 + i + (s + 768))) (s + 768) := by
    rw [show 2 * (s + 768) = (s + 768) + (s + 768) by omega, sm_split, sm_add]
    exact congrArg (sm (fun i => sg y (u + 1 + i)) (s + 768) + ·)
      (sm_congr (fun i _ => congrArg (sg y) (by omega)))
  have h3 : sm (fun i => sg y (u + 1 + i) + sg y (u + 1 + i + (s + 768))) (s + 768)
      ≤ sm (fun i => 2 * ax X y s (u + 1 + i)) (s + 768) :=
    sm_mono (fun i _ => (H.reversal hs (by omega)).1)
  have h4 : sm (fun i => (-1) * (sg y (u + 1 + i) + sg y (u + 1 + i + (s + 768)))) (s + 768)
      ≤ sm (fun i => 2 * ax X y s (u + 1 + i)) (s + 768) :=
    sm_mono (fun i _ => by have := (H.reversal hs (u := u + 1 + i) (by omega)).2; omega)
  rw [sm_mul] at h3
  rw [sm_mul, sm_mul] at h4
  unfold er
  omega

theorem er_nonneg (hy : Steps y) (u : Nat) : 0 ≤ er X y s u := by
  have h1 := sm_nonneg (f := fun i => ax X y s (u + 1 + i)) (m := s + 768)
    (fun j _ => ax_nonneg _ _ _ _)
  have h2 := sm_nonneg (f := fun i => co y (u + 1 + i)) (m := 2 * (s + 768))
    (fun j _ => co_nonneg hy _)
  unfold er; omega

/-- The displacements over a period. -/
theorem Per.er_sum (H : Per X y n k s) (hs : 1024 ≤ s) (hn : (n : Int) = k * s)
    (hsn : 3 * s ≤ n) :
    128 * sm (fun j => er X y s (n + j)) n
      ≤ ((s : Int) + 768) * (4 * ((k : Int) * s) + 1120004 * k) := by
  have h1 : sm (fun j => er X y s (n + j)) n
      = 2 * sm (fun j => sm (fun i => ax X y s (n + j + 1 + i)) (s + 768)) n
      + 2 * sm (fun j => sm (fun i => co y (n + j + 1 + i)) (2 * (s + 768))) n := by
    rw [← sm_mul, ← sm_mul, ← sm_add]; rfl
  have h2 := sm_window H.coper (fun j => n + j + 1) (2 * (s + 768)) (n + 1) (by omega)
    (fun j _ => by show n + j + 1 = n + 1 + j; omega) _ rfl
  rw [sm_swap] at h1
  have h3 : 128 * sm (fun i => sm (fun j => ax X y s (n + j + 1 + i)) n) (s + 768)
      ≤ sm (fun _ => 2 * ((k : Int) * s) + 526722 * k) (s + 768) := by
    rw [← sm_mul]; apply sm_mono; intro i _
    refine Int.le_trans (ile_of_eq ?_) (H.ax_count hs hn hsn (a := n + 1 + i) (by omega))
    exact congrArg (128 * ·) (sm_congr (fun j _ => congrArg (ax X y s) (by omega)))
  have h4 := Int.mul_le_mul_of_nonneg_left (H.cost (by omega))
    (show (0 : Int) ≤ ((2 * (s + 768) : Nat) : Int) by omega)
  simp only [] at h2
  rw [← h2] at h4
  rw [sm_const] at h3
  rw [show ((2 * (s + 768) : Nat) : Int) = 2 * ((s : Int) + 768) by omega] at h4
  rw [show ((s + 768 : Nat) : Int) = (s : Int) + 768 by omega] at h3
  have e1 : 2 * ((s : Int) + 768) * (130 * (k : Int)) = 260 * (((s : Int) + 768) * k) := by
    rw [Int.mul_assoc, Int.mul_left_comm ((s : Int) + 768)]; omega
  have e2 : ((s : Int) + 768) * (2 * ((k : Int) * s) + 526722 * k)
      = 2 * (((s : Int) + 768) * ((k : Int) * s)) + 526722 * (((s : Int) + 768) * k) := by
    rw [Int.mul_add, Int.mul_left_comm _ 2, Int.mul_left_comm _ 526722]
  have e3 : ((s : Int) + 768) * (4 * ((k : Int) * s) + 1120004 * k)
      = 4 * (((s : Int) + 768) * ((k : Int) * s)) + 1120004 * (((s : Int) + 768) * k) := by
    rw [Int.mul_add, Int.mul_left_comm _ 4, Int.mul_left_comm _ 1120004]
  rw [e1] at h4
  rw [e2] at h3
  rw [e3, h1]
  omega

/-- For each threshold `m`, most vertices have displacement above `m`. -/
theorem Per.threshold (H : Per X y n k s) (hs : 4096 ≤ s) (hsn : 3 * s ≤ n)
    {m : Nat} (hm : 8 * m ≤ s) :
    128 * (n : Int) ≤ 128 * sm (fun j => ind ((m : Int) < er X y s (n + j))) n
      + (644 * (m : Int) + 198402) * k := by
  have h1 : sm (fun _ => (128 : Int)) n
      ≤ 128 * sm (fun j => ind ((m : Int) < er X y s (n + j))) n
      + 128 * sm (fun j => ind (Hit X y (2 * (s + 768) - (m + 256)) (2 * (m + 256)) (n + j))) n
      + sm (fun j => sm (fun i => co y (n + j + 2 * (s + 768) - (m + 256) - 256 + i))
          (2 * (m + 256) + 257)) n := by
    rw [← sm_mul, ← sm_mul, ← sm_add, ← sm_add]
    apply sm_mono; intro j _
    have p1 := ind_nonneg ((m : Int) < er X y s (n + j))
    have p2 := ind_nonneg (Hit X y (2 * (s + 768) - (m + 256)) (2 * (m + 256)) (n + j))
    have p3 := sm_nonneg (f := fun i => co y (n + j + 2 * (s + 768) - (m + 256) - 256 + i))
      (m := 2 * (m + 256) + 257) (fun j _ => co_nonneg H.steps _)
    by_cases c1 : (m : Int) < er X y s (n + j)
    · rw [ind_true c1]; omega
    · by_cases c2 : sm (fun i => co y (n + j + 2 * (s + 768) - (m + 256) - 256 + i))
          (2 * (m + 256) + 257) < 128
      · have hr := H.returns (by omega) (u := n + j) (by omega)
        obtain ⟨i, hi, hmt⟩ := near_meets H.steps (t := n + j + 2 * (s + 768)) (g := m + 256)
          (by omega) (by omega) c2 (l := y (n + j)) (by omega) (by omega)
        have hh : Hit X y (2 * (s + 768) - (m + 256)) (2 * (m + 256)) (n + j) := by
          refine ⟨i, hi, y (n + j), fun w hw => (H.same w _ hw).symm, ?_⟩
          rw [show n + j + (2 * (s + 768) - (m + 256)) + i
            = n + j + 2 * (s + 768) - (m + 256) + i by omega]
          exact hmt
        rw [ind_true hh]; omega
      · omega
  have h2 := H.hit_count n (2 * (s + 768) - (m + 256)) (2 * (m + 256)) (by omega) (by omega)
  have h3 := sm_window H.coper (fun j => n + j + 2 * (s + 768) - (m + 256) - 256)
    (2 * (m + 256) + 257) (n + 2 * (s + 768) - (m + 256) - 256) (by omega)
    (fun j _ => by
      show n + j + 2 * (s + 768) - (m + 256) - 256 = n + 2 * (s + 768) - (m + 256) - 256 + j
      omega) _ rfl
  have h4 := Int.mul_le_mul_of_nonneg_left (H.cost (by omega))
    (show (0 : Int) ≤ ((2 * (m + 256) + 257 : Nat) : Int) by omega)
  simp only [] at h3
  rw [← h3] at h4
  rw [sm_const] at h1
  have e1 : ((2 * (m + 256) + 257 : Nat) : Int) * (130 * (k : Int))
      = 260 * ((m : Int) * k) + 99970 * k := by
    rw [show ((2 * (m + 256) + 257 : Nat) : Int) = 2 * (m : Int) + 769 by omega, Int.add_mul,
      Int.mul_assoc, Int.mul_left_comm (m : Int)]
    omega
  have e2 : (3 * ((2 * (m + 256) : Nat) : Int) + 2) * k = 6 * ((m : Int) * k) + 1538 * k := by
    rw [show 3 * ((2 * (m + 256) : Nat) : Int) + 2 = 6 * (m : Int) + 1538 by omega, Int.add_mul,
      Int.mul_assoc]
  have e3 : (644 * (m : Int) + 198402) * k = 644 * ((m : Int) * k) + 198402 * k := by
    rw [Int.add_mul, Int.mul_assoc]
  rw [e1] at h4
  rw [e2] at h2
  rw [e3]
  omega

theorem sm_linear (a b : Int) (M : Nat) :
    2 * sm (fun m => a * (m : Int) + b) M = a * ((M : Int) * M) - a * M + 2 * (b * M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sm_succ, Int.mul_add, ih]
    simp only [Int.natCast_succ, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega

theorem numbers (M r : Int) (hM : 32768 ≤ M) (h0 : 0 ≤ r) (h8 : r < 8) :
    ((8 * M + r) + 768) * (4 * (8 * M + r) + 1120004) + (322 * (M * M) + 198080 * M)
      < 128 * (M * (8 * M + r)) := by
  obtain ⟨t, rfl⟩ : ∃ t, M = 32768 + t := ⟨M - 32768, by omega⟩
  have ht : 0 ≤ t := by omega
  have h1 := Int.mul_nonneg ht ht
  have h2 := Int.mul_nonneg h0 ht
  have h3 := Int.mul_le_mul_of_nonneg_right (show r ≤ 7 by omega) ht
  have h4 := Int.mul_le_mul_of_nonneg_right (show r ≤ 7 by omega) h0
  have h5 := Int.mul_comm t r
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm t, Int.mul_left_comm r]
  omega

/-- There is no such walk with `s ≥ 262144`. -/
theorem Per.large_impossible (H : Per X y n k s) (hk : 3 ≤ k) (hn : n = k * s)
    (hs : 262144 ≤ s) : False := by
  have hni : (n : Int) = k * s := by rw [hn, Int.natCast_mul]
  have hsn : 3 * s ≤ n := by rw [hn]; exact Nat.mul_le_mul_right s hk
  have h1 := H.er_sum (by omega) hni hsn
  have h2 : sm (fun _ => 128 * (n : Int)) (s / 8)
      ≤ 128 * sm (fun m => sm (fun j => ind ((m : Int) < er X y s (n + j))) n) (s / 8)
      + (k : Int) * sm (fun m => 644 * (m : Int) + 198402) (s / 8) := by
    rw [← sm_mul, ← sm_mul, ← sm_add]
    apply sm_mono; intro m hm
    have := H.threshold (by omega) hsn (m := m) (by omega)
    rw [Int.mul_comm (k : Int)]; exact this
  rw [sm_swap (fun m j => ind ((m : Int) < er X y s (n + j)))] at h2
  have h3 : sm (fun j => sm (fun m => ind ((m : Int) < er X y s (n + j))) (s / 8)) n
      ≤ sm (fun j => er X y s (n + j)) n :=
    sm_mono (fun j _ => sm_layer _ (er_nonneg H.steps _) _)
  have h4 := sm_linear 644 198402 (s / 8)
  rw [sm_const] at h2
  generalize sm (fun m => 644 * (m : Int) + 198402) (s / 8) = Q at *
  generalize hM : ((s / 8 : Nat) : Int) = M at *
  obtain ⟨r, hr⟩ : ∃ r : Int, (s : Int) = 8 * M + r := ⟨s - 8 * M, by omega⟩
  have h5 := numbers M r (by omega) (by omega) (by omega)
  rw [← hr] at h5
  have hQ : Q = 322 * (M * M) + 198080 * M := by omega
  have h6 := Int.mul_lt_mul_of_pos_left h5 (show (0 : Int) < k by omega)
  have e1 : (k : Int) * (((s : Int) + 768) * (4 * s + 1120004) + (322 * (M * M) + 198080 * M))
      = ((s : Int) + 768) * (4 * ((k : Int) * s) + 1120004 * k) + k * Q := by
    rw [hQ, Int.mul_add, Int.mul_left_comm (k : Int) ((s : Int) + 768), Int.mul_add (k : Int) (4 * _),
      Int.mul_left_comm (k : Int) 4, Int.mul_comm (k : Int) 1120004]
  have e2 : (k : Int) * (128 * (M * s)) = M * (128 * n) := by
    rw [hni, Int.mul_left_comm (k : Int) 128, Int.mul_left_comm (k : Int) M,
      Int.mul_left_comm M 128]
  rw [e1, e2] at h6
  omega

end WideGap
