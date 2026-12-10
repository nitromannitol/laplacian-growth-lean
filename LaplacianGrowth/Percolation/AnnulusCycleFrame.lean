import LaplacianGrowth.Percolation.RSW
import LaplacianGrowth.Percolation.HalfDualMap
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The colouring by a cycle and the frame of four crossings

Moved unchanged from `LaplacianGrowth.Percolation.AnnulusCycle`, which imports this file. Sections: The upward ray from
`z`; The colouring of the squares by a cycle; The frame of four crossings; The shell; The probability of the frame; (P)
for a crossing and a chain of squares.
-/

open MeasureTheory Finset

namespace LaplacianGrowth.Percolation

/-! ### The upward ray from `z` -/

/-- The edges of the vertical ray above the origin `(u, v) = (0, 0)`, the midpoint of the edge `{(0,0), (1,0)}`: the horizontal edges `{(0, w), (1, w)}` with `w ≥ 1`. -/
def rayEdge (e : Edge) : Prop := e.2 = true ∧ e.1.1 = 0 ∧ 0 < e.1.2

instance : DecidablePred rayEdge := fun e => by unfold rayEdge; infer_instance

/-- `1` on a step along the ray, `0` elsewhere. -/
def rr (u v : Vtx) : ZMod 2 := if rayEdge (edgeOf u v) then 1 else 0

theorem rr_eq {u v : Vtx} (h : VAdj u v) :
    rr u v = if (u.2 = v.2 ∧ ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) ∧ 0 < u.2) then 1 else 0 := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  unfold rr rayEdge edgeOf
  by_cases h1 : y = y'
  · subst h1
    have h2 : x' = x + 1 ∨ x = x' + 1 := by omega
    rcases h2 with h2 | h2
    · subst h2
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
        intro h3
        omega
    · subst h2
      by_cases hx : x' = 0
      · subst hx; simp
      · simp [hx]
        intro h3
        omega
  · simp [h1]

/-! ### The colouring of the squares by a cycle -/

namespace LatCycle

variable (C : LatCycle)

/-- The edge traversed by the `i`th step of the cycle. -/
def se (i : Fin C.len) : Edge := edgeOf (C.vtx i) (C.vtx (finRotate C.len i))

/-- The number (mod 2) of steps of the cycle along the edge `e`. -/
def mcnt (e : Edge) : ZMod 2 := ∑ i : Fin C.len, if C.se i = e then 1 else 0

/-- The parity of the horizontal steps of the cycle in the column of vertices `a`, strictly above the row `w`: the colour of the unit square with lower left vertex
`(a, w)` (the number of crossings of the upward vertical ray from its center, `chapter-solutions.tex` line 5273). -/
def inn (a w : ℤ) : ZMod 2 := ∑ i : Fin C.len, if ((C.se i).2 = true ∧ (C.se i).1.1 = a ∧ w < (C.se i).1.2) then 1 else 0

theorem cyc_even (g : Vtx → ZMod 2) : ∑ i : Fin C.len, (g (C.vtx i) + g (C.vtx (finRotate C.len i))) = 0 := by
  rw [Finset.sum_add_distrib]
  have : ∑ i : Fin C.len, g (C.vtx (finRotate C.len i)) = ∑ i : Fin C.len, g (C.vtx i) :=
    Equiv.sum_comp (finRotate C.len) (fun j => g (C.vtx j))
  rw [this]
  exact CharTwo.add_self_eq_zero _

/-- Pointwise, for an edge `e`: the colour change across the horizontal side `((a, w + 1), true)`. -/
theorem ind_h (a w : ℤ) (e : Edge) :
    (if (e.2 = true ∧ e.1.1 = a ∧ w < e.1.2) then (1 : ZMod 2) else 0) =
      (if (e.2 = true ∧ e.1.1 = a ∧ w + 1 < e.1.2) then 1 else 0) + (if e = ((a, w + 1), true) then 1 else 0) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b
  · simp
  · by_cases h1 : x = a
    · by_cases h2 : y = w + 1
      · subst h1 h2; simp
      · by_cases h3 : w + 1 < y
        · have : w < y := by omega
          simp [h1, h3, this]
          omega
        · have : ¬ w < y := by omega
          simp [h1, h2, h3, this]
    · simp [h1, Prod.ext_iff]

theorem inn_succ (a w : ℤ) : C.inn a w = C.inn a (w + 1) + C.mcnt ((a, w + 1), true) := by
  unfold inn mcnt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ind_h a w _

/-- The boundary of the set `{x = a + 1, y > w}`, pointwise. -/
theorem bd_B (a w : ℤ) {u v : Vtx} (h : VAdj u v) :
    (if (u.1 = a + 1 ∧ w < u.2) then (1 : ZMod 2) else 0) + (if (v.1 = a + 1 ∧ w < v.2) then 1 else 0) =
      (if ((edgeOf u v).2 = true ∧ (edgeOf u v).1.1 = a ∧ w < (edgeOf u v).1.2) then 1 else 0) +
      (if ((edgeOf u v).2 = true ∧ (edgeOf u v).1.1 = a + 1 ∧ w < (edgeOf u v).1.2) then 1 else 0) +
      (if edgeOf u v = ((a + 1, w), false) then 1 else 0) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h ⊢
  unfold edgeOf
  by_cases h1 : y = y'
  · subst h1
    simp only [if_true]
    rcases (show x' = x + 1 ∨ x = x' + 1 by omega) with h2 | h2
    · subst h2
      rw [min_eq_left (by omega)]
      simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, if_false, true_and]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    · subst h2
      rw [min_eq_right (by omega)]
      simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, if_false, true_and]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have h2 : x = x' := by omega
    subst h2
    simp only [h1, if_false]
    rcases (show y' = y + 1 ∨ y = y' + 1 by omega) with h3 | h3
    · subst h3
      rw [min_eq_left (by omega)]
      simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, if_false, and_true]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    · subst h3
      rw [min_eq_right (by omega)]
      simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, if_false, and_true]
      split_ifs <;> first | rfl | decide | (exfalso; omega)

/-- The boundary of the set `{x ≤ a}`, pointwise. -/
theorem bd_A (a : ℤ) {u v : Vtx} (h : VAdj u v) :
    (if u.1 ≤ a then (1 : ZMod 2) else 0) + (if v.1 ≤ a then 1 else 0) =
      (if ((edgeOf u v).2 = true ∧ (edgeOf u v).1.1 = a) then 1 else 0) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h ⊢
  unfold edgeOf
  by_cases h1 : y = y'
  · subst h1
    simp only [if_true]
    rcases (show x' = x + 1 ∨ x = x' + 1 by omega) with h2 | h2
    · subst h2
      rw [min_eq_left (by omega)]
      simp only [true_and]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
    · subst h2
      rw [min_eq_right (by omega)]
      simp only [true_and]
      split_ifs <;> first | rfl | decide | (exfalso; omega)
  · have h2 : x = x' := by omega
    subst h2
    simp only [h1, if_false, Bool.false_eq_true, false_and]
    split_ifs <;> rfl

theorem inn_adj (a w : ℤ) : C.inn a w + C.inn (a + 1) w = C.mcnt ((a + 1, w), false) := by
  have key : ∀ A B D E : ZMod 2, A = B + D + E → B + D = A + E := by decide
  have h := C.cyc_even (fun v => if (v.1 = a + 1 ∧ w < v.2) then (1 : ZMod 2) else 0)
  unfold inn mcnt
  rw [← Finset.sum_add_distrib]
  have : ∀ i : Fin C.len, (if ((C.se i).2 = true ∧ (C.se i).1.1 = a ∧ w < (C.se i).1.2) then (1 : ZMod 2) else 0) +
      (if ((C.se i).2 = true ∧ (C.se i).1.1 = a + 1 ∧ w < (C.se i).1.2) then 1 else 0) =
      ((if ((C.vtx i).1 = a + 1 ∧ w < (C.vtx i).2) then (1 : ZMod 2) else 0) +
        (if ((C.vtx (finRotate C.len i)).1 = a + 1 ∧ w < (C.vtx (finRotate C.len i)).2) then 1 else 0)) +
      (if C.se i = ((a + 1, w), false) then 1 else 0) := fun i =>
    key _ _ _ _ (bd_B a w (C.adj i))
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, h, zero_add]

/-- Far from the cycle, the colour is `0`. -/
theorem inn_bound : ∃ B : ℤ, ∀ a w : ℤ, C.inn a w ≠ 0 → -B ≤ a ∧ a ≤ B ∧ -B ≤ w ∧ w < B := by
  set B : ℤ := ∑ i : Fin C.len, (|(C.vtx i).1| + |(C.vtx i).2|) with hB
  have hbd : ∀ i : Fin C.len, |(C.vtx i).1| ≤ B ∧ |(C.vtx i).2| ≤ B := fun i => by
    have := Finset.single_le_sum (f := fun i : Fin C.len => |(C.vtx i).1| + |(C.vtx i).2|) (fun j _ => by positivity) (Finset.mem_univ i)
    constructor <;> (have := abs_nonneg (C.vtx i).1; have := abs_nonneg (C.vtx i).2; linarith)
  have hse : ∀ i : Fin C.len, -B ≤ (C.se i).1.1 ∧ (C.se i).1.1 ≤ B ∧ -B ≤ (C.se i).1.2 ∧ (C.se i).1.2 ≤ B := fun i => by
    obtain ⟨h1, h2⟩ := hbd i
    obtain ⟨h3, h4⟩ := hbd (finRotate C.len i)
    rw [abs_le] at h1 h2 h3 h4
    unfold se edgeOf
    split_ifs <;> simp only [min_def] <;> split_ifs <;> omega
  refine ⟨B, fun a w h => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc : ((C.se i).2 = true ∧ (C.se i).1.1 = a ∧ w < (C.se i).1.2) := by
    by_contra hh
    exact hi (if_neg hh)
  obtain ⟨-, hca, hcw⟩ := hc
  have := hse i
  refine ⟨by omega, by omega, ?_, by omega⟩
  -- the lower bound: for `w < -B` the colour is the parity of the crossings of the line `x = a`
  by_contra hlow
  have hw : w < -B := by omega
  apply h
  have e1 : C.inn a w = ∑ i : Fin C.len, (if ((C.se i).2 = true ∧ (C.se i).1.1 = a) then (1 : ZMod 2) else 0) := by
    unfold inn
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hse j
    by_cases hh : ((C.se j).2 = true ∧ (C.se j).1.1 = a)
    · rw [if_pos hh, if_pos ⟨hh.1, hh.2, by omega⟩]
    · rw [if_neg hh, if_neg (fun h' => hh ⟨h'.1, h'.2.1⟩)]
  rw [e1]
  have := C.cyc_even (fun v => if v.1 ≤ a then (1 : ZMod 2) else 0)
  exact (Finset.sum_congr rfl fun j _ => (bd_A a (C.adj j)).symm).trans this

theorem add_eq_zero_iff_eq {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y; decide

theorem isClosed_curve : IsClosed C.curve := by
  unfold curve
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

/-- A point of the curve is not on a side of a unit square that the cycle does not use. -/
theorem mcnt_eq_zero {p : ℝ × ℝ} (hp : p ∉ C.curve) (e : Edge) (hmem : p ∈ segment ℝ (pt e.ends.1) (pt e.ends.2)) : C.mcnt e = 0 := by
  unfold mcnt
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : C.se i = e
  · exfalso
    apply hp
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have hend : (C.se i).ends = (C.vtx i, C.vtx (finRotate C.len i)) ∨ (C.se i).ends = (C.vtx (finRotate C.len i), C.vtx i) :=
      edgeOf_ends (C.adj i)
    rw [h] at hend
    rcases hend with h1 | h1
    · rw [h1] at hmem; exact hmem
    · rw [h1] at hmem; rw [segment_symm]; exact hmem
  · rw [if_neg h]

theorem mem_vseg (A W : ℤ) {p : ℝ × ℝ} (h1 : p.1 = (A : ℝ) - 1 / 2) (h2 : (W : ℝ) ≤ p.2) (h3 : p.2 ≤ W + 1) :
    p ∈ segment ℝ (pt (A, W)) (pt (A, W + 1)) := by
  refine ⟨1 - (p.2 - W), p.2 - W, by linarith, by linarith, by ring, ?_⟩
  apply Prod.ext
  · simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [h1]; ring
  · simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    push_cast; ring

theorem mem_hseg (A W : ℤ) {p : ℝ × ℝ} (h1 : (A : ℝ) - 1 / 2 ≤ p.1) (h2 : p.1 ≤ A + 1 / 2) (h3 : p.2 = W) :
    p ∈ segment ℝ (pt (A, W)) (pt (A + 1, W)) := by
  refine ⟨1 - (p.1 - (A - 1 / 2)), p.1 - (A - 1 / 2), by linarith, by linarith, by ring, ?_⟩
  apply Prod.ext
  · simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    push_cast; ring
  · simp only [pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [h3]; ring

/-- The colour of the unit square containing the point `p` of the `(u, v)`-plane (the square with lower left vertex `(a, w)` is `[a - 1/2, a + 1/2) × [w, w + 1)`). -/
noncomputable def col (p : ℝ × ℝ) : ZMod 2 := C.inn ⌊p.1 + 1 / 2⌋ ⌊p.2⌋

end LatCycle

theorem floor_eq_of_near {x y ε : ℝ} {A : ℤ} (h1 : (A : ℝ) + ε ≤ x) (h2 : x + ε ≤ A + 1) (h : |y - x| < ε) : ⌊y⌋ = A :=
  Int.floor_eq_iff.2 ⟨by have := abs_lt.1 h; linarith, by have := abs_lt.1 h; linarith⟩

theorem floor_near_int {y : ℝ} {A : ℤ} (h : |y - A| < 1) : ⌊y⌋ = A ∨ ⌊y⌋ = A - 1 := by
  have := abs_lt.1 h
  have h1 : (A : ℤ) - 1 ≤ ⌊y⌋ := Int.le_floor.2 (by push_cast; linarith)
  have h2 : ⌊y⌋ < A + 1 := Int.floor_lt.2 (by push_cast; linarith)
  omega

/-- Near a point, the floor of a coordinate takes the value `A` and, when the point is on the line, possibly `A - 1`. -/
theorem floor_near (x : ℝ) : ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → ⌊y⌋ = ⌊x⌋ ∨ ((⌊x⌋ : ℝ) = x ∧ ⌊y⌋ = ⌊x⌋ - 1) := by
  by_cases hx : (⌊x⌋ : ℝ) = x
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    rw [← hx] at hy
    rcases floor_near_int hy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  · have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hx
    have h2 := Int.lt_floor_add_one x
    refine ⟨min (x - ⌊x⌋) (⌊x⌋ + 1 - x), lt_min (by linarith) (by linarith), fun y hy => Or.inl ?_⟩
    exact floor_eq_of_near (ε := min (x - ⌊x⌋) (⌊x⌋ + 1 - x)) (by linarith [min_le_left (x - ⌊x⌋) (⌊x⌋ + 1 - x)])
      (by linarith [min_le_right (x - ⌊x⌋) (⌊x⌋ + 1 - x)]) hy

namespace LatCycle

variable (C : LatCycle)

/-- The colour is locally constant off the curve (`chapter-solutions.tex` line 5273: a path off the curve does not change the parity of the crossings of the
ray; here by the colour change across each unit side, `inn_succ` and `inn_adj`). -/
theorem col_locally_const {p : ℝ × ℝ} (hp : p ∉ C.curve) : ∃ ε > 0, ∀ q : ℝ × ℝ, |q.1 - p.1| < ε → |q.2 - p.2| < ε → C.col q = C.col p := by
  obtain ⟨εx, hεx, hX⟩ := floor_near (p.1 + 1 / 2)
  obtain ⟨εy, hεy, hY⟩ := floor_near p.2
  refine ⟨min εx εy, lt_min hεx hεy, fun q hq1 hq2 => ?_⟩
  have hX' := hX (q.1 + 1 / 2) (by rw [show q.1 + 1 / 2 - (p.1 + 1 / 2) = q.1 - p.1 by ring]; exact lt_of_lt_of_le hq1 (min_le_left _ _))
  have hY' := hY q.2 (lt_of_lt_of_le hq2 (min_le_right _ _))
  unfold col
  set A := ⌊p.1 + 1 / 2⌋ with hA
  set W := ⌊p.2⌋ with hW
  have hA2 : (A : ℝ) ≤ p.1 + 1 / 2 := Int.floor_le _
  have hA3 : p.1 + 1 / 2 < A + 1 := Int.lt_floor_add_one _
  have hW2 : (W : ℝ) ≤ p.2 := Int.floor_le _
  have hW3 : p.2 < W + 1 := Int.lt_floor_add_one _
  -- the equalities of colours across the sides through `p`
  have E1 : (A : ℝ) = p.1 + 1 / 2 → C.inn (A - 1) W = C.inn A W := fun hs => by
    have h := C.inn_adj (A - 1) W
    rw [sub_add_cancel] at h
    have hm : C.mcnt ((A, W), false) = 0 :=
      C.mcnt_eq_zero hp _ (by show p ∈ segment ℝ (pt (A, W)) (pt (A, W + 1)); exact mem_vseg A W (by linarith) hW2 hW3.le)
    rw [hm] at h
    exact add_eq_zero_iff_eq h
  have E2 : (W : ℝ) = p.2 → C.inn A (W - 1) = C.inn A W := fun ht => by
    have h := C.inn_succ A (W - 1)
    rw [sub_add_cancel] at h
    have hm : C.mcnt ((A, W), true) = 0 :=
      C.mcnt_eq_zero hp _ (by show p ∈ segment ℝ (pt (A, W)) (pt (A + 1, W)); exact mem_hseg A W (by linarith) (by linarith) ht.symm)
    rw [hm, add_zero] at h
    exact h
  have E3 : (A : ℝ) = p.1 + 1 / 2 → (W : ℝ) = p.2 → C.inn (A - 1) (W - 1) = C.inn (A - 1) W := fun hs ht => by
    have h := C.inn_succ (A - 1) (W - 1)
    rw [sub_add_cancel] at h
    have hm : C.mcnt ((A - 1, W), true) = 0 :=
      C.mcnt_eq_zero hp _ (by
        show p ∈ segment ℝ (pt (A - 1, W)) (pt (A - 1 + 1, W))
        exact mem_hseg (A - 1) W (by push_cast; linarith) (by push_cast; linarith) ht.symm)
    rw [hm, add_zero] at h
    exact h
  rcases hX' with hx | ⟨hs, hx⟩ <;> rcases hY' with hy | ⟨ht, hy⟩
  · rw [hx, hy]
  · rw [hx, hy, E2 ht]
  · rw [hx, hy, E1 hs]
  · rw [hx, hy, E3 hs ht, E1 hs]

theorem isOpen_col (x : ZMod 2) : IsOpen {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = x} := by
  rw [Metric.isOpen_iff]
  rintro p ⟨hp, hx⟩
  obtain ⟨ε, hε, hc⟩ := C.col_locally_const hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 C.isClosed_curve.isOpen_compl p hp
  refine ⟨min ε δ, lt_min hε hδ, fun q hq => ?_⟩
  have hq' := Metric.mem_ball.1 hq
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq'
  have hl := lt_min_iff.1 hq'.1
  have hr := lt_min_iff.1 hq'.2
  refine ⟨hball (Metric.mem_ball.2 ?_), ?_⟩
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hl.2, hr.2⟩
  · rw [hc q hl.1 hr.1]; exact hx

/-- The ray parity of `exists_frame_cycle` is the colour `1` of the square at the origin. -/
theorem inn_zero_of_odd (hodd : ∑ i : Fin C.len, rr (C.vtx i) (C.vtx (finRotate C.len i)) = 1) : C.inn 0 0 = 1 := by
  rw [← hodd]
  unfold inn rr
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold se rayEdge
  rfl

/-- An odd number of steps of the cycle along the ray `{(0, w) → (1, w) : w ≥ 1}` and the origin off the curve gives a cycle surrounding the origin.

DIFFERENCE OF FORM (E-065): Jordan at line 5273: the half of the polygonal Jordan theorem needed here (odd ray parity gives a bounded component). -/
theorem surrounds_of_odd (h0 : ((0 : ℝ), (0 : ℝ)) ∉ C.curve)
    (hodd : ∑ i : Fin C.len, rr (C.vtx i) (C.vtx (finRotate C.len i)) = 1) : C.Surrounds := by
  refine ⟨h0, ?_⟩
  have hin : C.inn 0 0 = 1 := C.inn_zero_of_odd hodd
  obtain ⟨B, hB⟩ := C.inn_bound
  have hcol0 : C.col ((0 : ℝ), (0 : ℝ)) = 1 := by
    unfold col
    simp only [zero_add, Int.floor_zero]
    have : ⌊(1 / 2 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [this]; exact hin
  set K := connectedComponentIn C.curveᶜ ((0 : ℝ), (0 : ℝ)) with hK
  have hKsub : K ⊆ C.curveᶜ := connectedComponentIn_subset _ _
  have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := mem_connectedComponentIn h0
  have hcov : K ⊆ {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 1} ∪ {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 0} := by
    intro p hp
    have hp' := hKsub hp
    have : C.col p = 1 ∨ C.col p = 0 := by
      generalize C.col p = x; revert x; decide
    rcases this with h | h
    · exact Or.inl ⟨hp', h⟩
    · exact Or.inr ⟨hp', h⟩
  have hdis : Disjoint {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 1} {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 0} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hsub := hKc.subset_left_of_subset_union (C.isOpen_col 1) (C.isOpen_col 0) hdis hcov ⟨_, h0K, h0, hcol0⟩
  rw [Metric.isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ))]
  refine ⟨(B : ℝ) + 2, fun p hp => ?_⟩
  have hc : C.col p = 1 := (hsub hp).2
  have hne : C.inn ⌊p.1 + 1 / 2⌋ ⌊p.2⌋ ≠ 0 := by
    have : C.col p = C.inn ⌊p.1 + 1 / 2⌋ ⌊p.2⌋ := rfl
    rw [← this, hc]; decide
  obtain ⟨h1, h2, h3, h4⟩ := hB _ _ hne
  have f1 := Int.floor_le (p.1 + 1 / 2)
  have f2 := Int.lt_floor_add_one (p.1 + 1 / 2)
  have f3 := Int.floor_le p.2
  have f4 := Int.lt_floor_add_one p.2
  have g1 : (-(B : ℝ)) ≤ ⌊p.1 + 1 / 2⌋ := by exact_mod_cast h1
  have g2 : ((⌊p.1 + 1 / 2⌋ : ℤ) : ℝ) ≤ B := by exact_mod_cast h2
  have g3 : (-(B : ℝ)) ≤ ⌊p.2⌋ := by exact_mod_cast h3
  have g4 : ((⌊p.2⌋ : ℤ) : ℝ) ≤ B := by exact_mod_cast h4.le
  rw [mem_closedBall_iff_norm, Prod.sub_def, sub_zero, sub_zero, Prod.norm_def]
  refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

end LatCycle

theorem vcrossing_walk {ω : Config} {a b c d : ℤ} (h : VCrossing ω a b c d) :
    ∃ (k : ℕ) (ρ : ℕ → Vtx), (∀ i ≤ k, InRect a b c d (ρ i)) ∧ (∀ i < k, VAdj (ρ i) (ρ (i + 1)) ∧ ω (edgeOf (ρ i) (ρ (i + 1))) = true) ∧
      (ρ 0).2 = c ∧ (ρ k).2 = d := by
  obtain ⟨k, γ, hγ, hR, h0, hl, -, -⟩ := h
  refine ⟨k, toNat γ, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [toNat_of_le γ hi]; exact hR _
  · have := hγ ⟨i, hi⟩
    rw [toNat_of_le γ hi.le, toNat_of_le γ hi]
    exact this
  · rw [toNat_of_le γ (Nat.zero_le _)]; simpa using h0
  · rw [toNat_of_le γ le_rfl]; exact hl

theorem edgeInRect_edgeOf {a b c d : ℤ} {u v : Vtx} (h : VAdj u v) (hu : InRect a b c d u) (hv : InRect a b c d v) :
    EdgeInRect a b c d (edgeOf u v) := by
  unfold EdgeInRect
  rcases edgeOf_ends h with h' | h' <;> rw [h']
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

/-! ### The frame of four crossings -/

/-- The edge `e` is open and lies in one of the four rectangles `R₁, …, R₄` of `chapter-solutions.tex` line 5262, in the lattice coordinates `(u, v) = (a - 1/2, w)`:
`R₁ = [1 - N, N] × [ℓ + 2, N]`, `R₂ = [ℓ + 3, N] × [-N, N]`, `R₃` and `R₄` their reflections in the origin. -/
def Qfr (ω : Config) (N ℓ : ℤ) (e : Edge) : Prop :=
  ω e = true ∧ (EdgeInRect (1 - N) N (ℓ + 2) N e ∨ EdgeInRect (ℓ + 3) N (-N) N e ∨ EdgeInRect (1 - N) N (-N) (-(ℓ + 2)) e ∨
    EdgeInRect (1 - N) (-(ℓ + 2)) (-N) N e)

/-! ### The shell -/

theorem seg_box {a b c d : ℤ} {u v : Vtx} (hu : InRect a b c d u) (hv : InRect a b c d v) {z : ℝ × ℝ} (hz : z ∈ segment ℝ (LatCycle.pt u) (LatCycle.pt v)) :
    (a : ℝ) - 1 / 2 ≤ z.1 ∧ z.1 ≤ b - 1 / 2 ∧ (c : ℝ) ≤ z.2 ∧ z.2 ≤ d := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  obtain rfl : t = 1 - s := by linarith
  obtain ⟨u1, u2, u3, u4⟩ := hu
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have u1' : (a : ℝ) ≤ u.1 := by exact_mod_cast u1
  have u2' : (u.1 : ℝ) ≤ b := by exact_mod_cast u2
  have u3' : (c : ℝ) ≤ u.2 := by exact_mod_cast u3
  have u4' : (u.2 : ℝ) ≤ d := by exact_mod_cast u4
  have v1' : (a : ℝ) ≤ v.1 := by exact_mod_cast v1
  have v2' : (v.1 : ℝ) ≤ b := by exact_mod_cast v2
  have v3' : (c : ℝ) ≤ v.2 := by exact_mod_cast v3
  have v4' : (v.2 : ℝ) ≤ d := by exact_mod_cast v4
  simp only [LatCycle.pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hs (sub_nonneg.2 u1'), mul_nonneg ht (sub_nonneg.2 v1')]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 u2'), mul_nonneg ht (sub_nonneg.2 v2')]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 u3'), mul_nonneg ht (sub_nonneg.2 v3')]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 u4'), mul_nonneg ht (sub_nonneg.2 v4')]

theorem inRect_of_edge {a b c d : ℤ} {u v : Vtx} (h : VAdj u v) (he : EdgeInRect a b c d (edgeOf u v)) : InRect a b c d u ∧ InRect a b c d v := by
  unfold EdgeInRect at he
  rcases edgeOf_ends h with h' | h' <;> rw [h'] at he
  · exact he
  · exact ⟨he.2, he.1⟩

/-- The curve of a cycle made of edges of the frame lies in the shell `ℓ < |u| + |v| < 3 ℓ` (`chapter-solutions.tex` line 5271: `ℓ + 2 ≤ |u| + |v| ≤ b_u + b_v < 3ℓ`). -/
theorem curve_shell (C : LatCycle) {ω : Config} {N ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hN : ℓ + 3 ≤ N) (hN2 : 2 * N + 4 ≤ 3 * ℓ)
    (hQ : ∀ i, Qfr ω N ℓ (edgeOf (C.vtx i) (C.vtx (finRotate C.len i)))) :
    ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ := by
  intro z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  have hN' : (ℓ : ℝ) + 3 ≤ N := by exact_mod_cast hN
  have hN2' : 2 * (N : ℝ) + 4 ≤ 3 * ℓ := by exact_mod_cast hN2
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨-, hq⟩ := hQ i
  have hadj := C.adj i
  rcases hq with hq | hq | hq | hq <;> obtain ⟨hu, hv⟩ := inRect_of_edge hadj hq <;> obtain ⟨b1, b2, b3, b4⟩ := seg_box hu hv hi <;>
    push_cast at b1 b2 b3 b4 <;> rcases abs_cases z.1 with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;> rcases abs_cases z.2 with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rw [e1, e2] <;> constructor <;> linarith

/-- The origin is not on the curve. -/
theorem origin_not_mem {C : LatCycle} {ℓ : ℤ} (hℓ : 1 ≤ ℓ)
    (h : ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2|) : ((0 : ℝ), (0 : ℝ)) ∉ C.curve := by
  intro h0
  have := h _ h0
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  simp at this
  linarith

/-! ### The probability of the frame -/

theorem detBy_hcrossing_box {N a b c d : ℤ} (h1 : -N ≤ a) (h2 : b ≤ N) (h3 : -N ≤ c) (h4 : d ≤ N) :
    DetBy (boxSet (-N) N (-N) N) {ω | HCrossing ω a b c d} := by
  refine detBy_of_imp fun ω ω' hag => ?_
  rintro ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩
  refine ⟨k, γ, fun i => ⟨(hγ i).1, ?_⟩, hR, h0, hl, hb, ht⟩
  have := agree_edge (a := -N) (b := N) (c := -N) (d := N) hag (u := γ i.castSucc) (v := γ i.succ)
    (by have := hR i.castSucc; simp only [InRect] at this ⊢; omega) (by have := hR i.succ; simp only [InRect] at this ⊢; omega) (hγ i).1
  rw [← this]
  exact (hγ i).2

theorem detBy_vcrossing_box {N a b c d : ℤ} (h1 : -N ≤ a) (h2 : b ≤ N) (h3 : -N ≤ c) (h4 : d ≤ N) :
    DetBy (boxSet (-N) N (-N) N) {ω | VCrossing ω a b c d} := by
  refine detBy_of_imp fun ω ω' hag => ?_
  rintro ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩
  refine ⟨k, γ, fun i => ⟨(hγ i).1, ?_⟩, hR, h0, hl, hb, ht⟩
  have := agree_edge (a := -N) (b := N) (c := -N) (d := N) hag (u := γ i.castSucc) (v := γ i.succ)
    (by have := hR i.castSucc; simp only [InRect] at this ⊢; omega) (by have := hR i.succ; simp only [InRect] at this ⊢; omega) (hγ i).1
  rw [← this]
  exact (hγ i).2

theorem monoSet_vcrossing (a b c d : ℤ) : MonoSet {ω | VCrossing ω a b c d} := by
  rintro ω ω' hle ⟨k, γ, hγ, hrest⟩
  exact ⟨k, γ, fun i => ⟨(hγ i).1, open_mono hle (hγ i).2⟩, hrest⟩

/-- Harris for four events (`chapter-solutions.tex` line 5262, "by parts (c) and (a)"). -/
theorem harris_four {S : Finset Edge} {A B C D : Set Config} (hA : DetBy S A) (hB : DetBy S B) (hC : DetBy S C) (hD : DetBy S D)
    (hAm : MonoSet A) (hBm : MonoSet B) (hCm : MonoSet C) (hDm : MonoSet D) :
    percLaw (1 / 2) A * percLaw (1 / 2) B * percLaw (1 / 2) C * percLaw (1 / 2) D ≤ percLaw (1 / 2) (A ∩ B ∩ C ∩ D) := by
  have h1 := percLaw_harris hA hB hAm hBm
  have h2 := percLaw_harris (hA.inter hB) hC (hAm.inter hBm) hCm
  have h3 := percLaw_harris ((hA.inter hB).inter hC) hD ((hAm.inter hBm).inter hCm) hDm
  calc percLaw (1 / 2) A * percLaw (1 / 2) B * percLaw (1 / 2) C * percLaw (1 / 2) D
      ≤ percLaw (1 / 2) (A ∩ B) * percLaw (1 / 2) C * percLaw (1 / 2) D := by gcongr
    _ ≤ percLaw (1 / 2) (A ∩ B ∩ C) * percLaw (1 / 2) D := by gcongr
    _ ≤ percLaw (1 / 2) (A ∩ B ∩ C ∩ D) := h3

/-- The event that the four rectangles of the frame have their long crossings. -/
def Frame (N ℓ : ℤ) : Set Config :=
  {ω | HCrossing ω (1 - N) N (ℓ + 2) N} ∩ {ω | VCrossing ω (ℓ + 3) N (-N) N} ∩ {ω | HCrossing ω (1 - N) N (-N) (-(ℓ + 2))} ∩
    {ω | VCrossing ω (1 - N) (-(ℓ + 2)) (-N) N}

theorem frame_prob : ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, 32 ≤ ℓ → ENNReal.ofReal (c ^ 4) ≤ percLaw (1 / 2) (Frame (3 * (ℓ : ℤ) / 2 - 2) ℓ) := by
  obtain ⟨c, hc, hH, hV⟩ := crossing_probability_lower_bound
  refine ⟨c, hc, fun ℓ hℓ => ?_⟩
  set N : ℤ := 3 * (ℓ : ℤ) / 2 - 2 with hN
  have hℓ' : (32 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have p1 := hH (1 - N) N (ℓ + 2) N (by omega) (by omega) (by omega)
  have p2 := hV (ℓ + 3) N (-N) N (by omega) (by omega) (by omega)
  have p3 := hH (1 - N) N (-N) (-(ℓ + 2)) (by omega) (by omega) (by omega)
  have p4 := hV (1 - N) (-(ℓ + 2)) (-N) N (by omega) (by omega) (by omega)
  have hh := harris_four (detBy_hcrossing_box (N := N) (a := 1 - N) (b := N) (c := ℓ + 2) (d := N) (by omega) (by omega) (by omega) (by omega))
    (detBy_vcrossing_box (N := N) (a := ℓ + 3) (b := N) (c := -N) (d := N) (by omega) (by omega) (by omega) (by omega))
    (detBy_hcrossing_box (N := N) (a := 1 - N) (b := N) (c := -N) (d := -(ℓ + 2)) (by omega) (by omega) (by omega) (by omega))
    (detBy_vcrossing_box (N := N) (a := 1 - N) (b := -(ℓ + 2)) (c := -N) (d := N) (by omega) (by omega) (by omega) (by omega))
    (monoSet_hcrossing _ _ _ _) (monoSet_vcrossing _ _ _ _) (monoSet_hcrossing _ _ _ _) (monoSet_vcrossing _ _ _ _)
  have : ENNReal.ofReal (c ^ 4) = ENNReal.ofReal c * ENNReal.ofReal c * ENNReal.ofReal c * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_pow hc.le]; ring
  rw [this]
  exact (by gcongr : ENNReal.ofReal c * ENNReal.ofReal c * ENNReal.ofReal c * ENNReal.ofReal c ≤ _).trans hh

/-! ### (P) for a crossing and a chain of squares

`chapter-solutions.tex` line 5271: "the path `ξ` ... joins the bottom and the top of `R₁`, so by (P) it meets the crossing".  Here `ξ` is a chain of squares (dual vertices), the crossing is a
primal path, and (P) is the discrete `no_mixed_path` (`Reflection.lean`), after a translation and, for horizontal crossings, a reflection in the diagonal. -/

theorem edgeOf_translate_sub (t : ℤ × ℤ) {u v : Vtx} (h : VAdj u v) :
    Edge.translate t (edgeOf (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2)) = edgeOf u v := by
  have h' : VAdj (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2) := by
    simp only [VAdj] at h ⊢
    omega
  have e := edgeOf_translate t h'
  simp only [sub_add_cancel, Prod.mk.eta] at e
  exact e.symm

theorem dualCrossed_translate_sub (t : ℤ × ℤ) (u v : Vtx) :
    Edge.translate t (dualCrossed (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2)) = dualCrossed u v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  unfold dualCrossed Edge.translate
  simp only [Equiv.coe_fn_mk]
  by_cases h : b = b'
  · subst h
    simp only [if_true, Prod.mk.injEq]
    refine ⟨?_, by simp⟩
    rw [max_def, max_def]
    split_ifs <;> omega
  · have h2 : b - t.2 ≠ b' - t.2 := by omega
    simp only [h, h2, if_false, Prod.mk.injEq, and_true]
    refine ⟨by ring, ?_⟩
    rw [max_def, max_def]
    split_ifs <;> omega

theorem vadj_swap {u v : Vtx} (h : VAdj u v) : VAdj (u.2, u.1) (v.2, v.1) := by
  simp only [VAdj] at h ⊢
  omega

theorem dualCrossed_swap (u v : Vtx) (h : VAdj u v) : dualCrossed (u.2, u.1) (v.2, v.1) = Edge.swap (dualCrossed u v) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  simp only [VAdj] at h
  unfold dualCrossed Edge.swap
  simp only [Equiv.coe_fn_mk]
  by_cases hb : b = b'
  · have : a ≠ a' := by omega
    simp [hb, this]
  · have : a = a' := by omega
    simp [hb, this]

/-- (P), vertical crossing `π` of `[a, b] × [c, d]` and a chain `γ` of squares in the rows `c, …, d - 1` from a column `≤ a - 1` to a column `≥ b`: they cannot avoid each other.

DIFFERENCE OF FORM (E-064): (P) at line 5271, through `no_mixed_path`. -/
theorem chain_V {a b c d : ℤ} (hcd : c + 1 ≤ d) {k : ℕ} {π : ℕ → Vtx} (hπR : ∀ i ≤ k, InRect a b c d (π i))
    (hπs : ∀ i < k, VAdj (π i) (π (i + 1))) (hπ0 : (π 0).2 = c) (hπk : (π k).2 = d)
    {m : ℕ} {γ : ℕ → Vtx} (hγR : ∀ i ≤ m, c ≤ (γ i).2 ∧ (γ i).2 ≤ d - 1) (hγs : ∀ i < m, VAdj (γ i) (γ (i + 1)))
    (hγ0 : (γ 0).1 ≤ a - 1) (hγm : b ≤ (γ m).1)
    (hcross : ∀ i < m, ∀ j < k, edgeOf (π j) (π (j + 1)) ≠ dualCrossed (γ i) (γ (i + 1))) : False := by
  have hW : BarrierWalk k (fun i => ((π i).1 - a, (π i).2 - c)) (d - c) (b - a + 1) :=
    ⟨fun i hi => by obtain ⟨h1, h2, h3, h4⟩ := hπR i hi; simp only; omega,
     fun i hi => by have := hπs i hi; simp only [VAdj] at this ⊢; omega,
     by simp only [hπ0]; omega, by simp only [hπk]⟩
  refine no_mixed_path hW (by omega) (l := m) (fun i => (true, ((γ i).1 - a, (γ i).2 - c))) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · refine ⟨by have := hγs i hi; simp only [VAdj] at this ⊢; omega, fun j hj heq => hcross i hi j hj ?_⟩
    have h1 := congrArg (Edge.translate (a, c)) heq
    rw [edgeOf_translate_sub (a, c) (hπs j hj), dualCrossed_translate_sub (a, c)] at h1
    exact h1
  · obtain ⟨h1, h2⟩ := hγR i hi
    simp only [Node.ok]
    omega
  · simp only [Node.xc]; omega
  · simp only [Node.xc]; omega

/-- (P), horizontal crossing of `[a, b] × [c, d]` and a chain of squares in the columns `a, …, b - 1` from a row `≤ c - 1` to a row `≥ d`.

DIFFERENCE OF FORM (E-064): (P) at line 5271, through `no_mixed_path`. -/
theorem chain_H {a b c d : ℤ} (hab : a + 1 ≤ b) {k : ℕ} {π : ℕ → Vtx} (hπR : ∀ i ≤ k, InRect a b c d (π i))
    (hπs : ∀ i < k, VAdj (π i) (π (i + 1))) (hπ0 : (π 0).1 = a) (hπk : (π k).1 = b)
    {m : ℕ} {γ : ℕ → Vtx} (hγR : ∀ i ≤ m, a ≤ (γ i).1 ∧ (γ i).1 ≤ b - 1) (hγs : ∀ i < m, VAdj (γ i) (γ (i + 1)))
    (hγ0 : (γ 0).2 ≤ c - 1) (hγm : d ≤ (γ m).2)
    (hcross : ∀ i < m, ∀ j < k, edgeOf (π j) (π (j + 1)) ≠ dualCrossed (γ i) (γ (i + 1))) : False := by
  refine chain_V (a := c) (b := d) (c := a) (d := b) hab (k := k) (π := fun i => ((π i).2, (π i).1)) (fun i hi => ?_)
    (fun i hi => vadj_swap (hπs i hi)) hπ0 hπk (m := m) (γ := fun i => ((γ i).2, (γ i).1)) hγR (fun i hi => vadj_swap (hγs i hi)) hγ0 hγm
    (fun i hi j hj heq => hcross i hi j hj ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hπR i hi
    exact ⟨h3, h4, h1, h2⟩
  · rw [edgeOf_swap (hπs j hj), dualCrossed_swap _ _ (hγs i hi)] at heq
    exact Edge.swap.injective heq

end LaplacianGrowth.Percolation
