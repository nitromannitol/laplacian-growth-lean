import LaplacianGrowth.Continuum.ExercisesPolynomialBasic
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Potential.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# `x.vanishing-on-parabola`, part (a): the barrier `v_M` (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.vanishing-on-parabola` (chapter line 2448): `p(x) = x_d - ∑_{i<d} x_i²`, `W = {p > 0}`,
`W_M = W ∩ {x_d < M}`. Part (a): if `u` is harmonic in `W_M`, continuous on its closure, `u ≤ 0` on `∂W ∩ {x_d ≤ M}`
and `u ≤ 1` on `W ∩ {x_d = M}`, then `u(x) ≤ (1/cos 1) exp(-(M - x_d)/√M)` in `W_M`. The proof is the book's
(`chapter-solutions.tex`, lines 734-746; the lines cited below are lines of that file). The coordinate `x_d` is the
index `l`, the coordinate `x_1` an index `i0 ≠ l`.

* Lines 734-742 (the function `v_M`): `vM`.
* Line 743 ("the second derivatives in `x_1` and `x_d` cancel, so `v_M` is harmonic"): `iteratedDeriv_two_line`,
  `purePartial_vM`, `euclLaplacian_vM`, `isMVHarmonicOn_vM`. FILL: the second derivative of `v_M` along each
  coordinate line, and the passage from `Δ v_M = 0` to `d.harmonic` by the remark of line 375 of the chapter
  (`isMVHarmonicOn_iff_isHarmonicR`).
* Lines 744-745 ("since `|x_1| < √M` in `W_M`, we have `v_M > 0` on the paraboloid and `v_M ≥ 1` on
  `W ∩ {x_d = M}`"): `sq_le_of_sum_le`, `abs_div_sqrt_le_one`, `vM_pos`, `one_le_vM_top`, `le_vM_on_frontier`.
  FILL: the boundary of `W_M` consists of points of `∂W` with `x_d ≤ M` and points of `W` with `x_d = M`.
* Lines 745-746 ("the required bound follows by applying the minimum principle to `v_M - u`"): `le_of_boundary`, by
  the library's `minimumPrinciple_majorize` (`l.minimumprinciple` (b), whose proof applies (a) to the difference),
  for the superharmonic `v_M` and the harmonic `u` on the bounded open set `W_M` (FILL: `isBounded_inter`), and
  `cos ≤ 1` (`vM_le`).
-/

open MvPolynomial

namespace LaplacianGrowth.Continuum.Parabola

open LaplacianGrowth LaplacianGrowth.DiscretePolynomial LaplacianGrowth.Continuum

variable {d : ℕ}

/-! ### The polynomial `p` and the set `W` -/

/-- The polynomial `p(x) = x_d - ∑_{i ≠ d} x_i²` of the exercise, with `x_d` the variable `l`. -/
noncomputable def parabolaPoly (l : Fin d) : MvPolynomial (Fin d) ℝ :=
  X l - ∑ i ∈ Finset.univ.erase l, (X i : MvPolynomial (Fin d) ℝ) ^ 2

/-- The set `W = {x ∈ ℝ^d : p(x) > 0}` of the exercise. -/
def parabolaSet (l : Fin d) : Set (EucSpace d) := {x | 0 < polyEval d (parabolaPoly l) x}

theorem polyEval_parabolaPoly (l : Fin d) (x : EucSpace d) :
    polyEval d (parabolaPoly l) x = x l - ∑ i ∈ Finset.univ.erase l, x i ^ 2 := by
  simp [polyEval, parabolaPoly]

theorem mem_parabolaSet {l : Fin d} {x : EucSpace d} :
    x ∈ parabolaSet l ↔ ∑ i ∈ Finset.univ.erase l, x i ^ 2 < x l := by
  show 0 < polyEval d (parabolaPoly l) x ↔ _
  rw [polyEval_parabolaPoly, sub_pos]

theorem continuous_polyEval (q : MvPolynomial (Fin d) ℝ) : Continuous (polyEval d q) :=
  (contDiff_polyEval q 0).continuous

theorem isOpen_parabolaSet (l : Fin d) : IsOpen (parabolaSet l) :=
  isOpen_lt (continuous_const : Continuous fun _ : EucSpace d => (0 : ℝ)) (continuous_polyEval (parabolaPoly l))

/-- `p = 0` on `∂W` (`p` is continuous). -/
theorem polyEval_eq_zero_of_mem_frontier {l : Fin d} {x : EucSpace d} (hx : x ∈ frontier (parabolaSet l)) :
    polyEval d (parabolaPoly l) x = 0 := by
  have h : (0 : ℝ) = polyEval d (parabolaPoly l) x :=
    frontier_lt_subset_eq (continuous_const : Continuous fun _ : EucSpace d => (0 : ℝ))
      (continuous_polyEval (parabolaPoly l)) hx
  exact h.symm

/-- `∑_{i ≠ d} x_i² ≤ x_d` on the closure of `W`. -/
theorem sum_le_of_mem_closure {l : Fin d} {x : EucSpace d} (hx : x ∈ closure (parabolaSet l)) :
    ∑ i ∈ Finset.univ.erase l, x i ^ 2 ≤ x l := by
  have h : (0 : ℝ) ≤ polyEval d (parabolaPoly l) x :=
    closure_lt_subset_le (continuous_const : Continuous fun _ : EucSpace d => (0 : ℝ))
      (continuous_polyEval (parabolaPoly l)) hx
  rw [polyEval_parabolaPoly] at h
  linarith

theorem norm_sq_eq_add (l : Fin d) (x : EucSpace d) :
    ‖x‖ ^ 2 = x l ^ 2 + ∑ i ∈ Finset.univ.erase l, x i ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq x).trans
    (Finset.add_sum_erase Finset.univ (fun i => x i ^ 2) (Finset.mem_univ l)).symm

/-- FILL (line 746, the minimum principle on `W_M`): `W_M = W ∩ {x_d < M}` is bounded, since `0 < x_d < M` and
`∑_{i ≠ d} x_i² < x_d` there. -/
theorem isBounded_inter (l : Fin d) (M : ℝ) :
    Bornology.IsBounded (parabolaSet l ∩ {x : EucSpace d | x l < M}) := by
  refine (Metric.isBounded_closedBall (x := (0 : EucSpace d)) (r := M + 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h1 := mem_parabolaSet.1 hx.1
  have h2 : x l < M := hx.2
  have hs : 0 ≤ ∑ i ∈ Finset.univ.erase l, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hn := norm_sq_eq_add l x
  rcases le_or_gt ‖x‖ (M + 1) with h | h
  · exact h
  · exfalso
    have e1 := mul_pos (show (0 : ℝ) < ‖x‖ - (M + 1) by linarith) (show (0 : ℝ) < ‖x‖ + (M + 1) by linarith)
    have e2 := mul_pos (show (0 : ℝ) < M - x l by linarith) (show (0 : ℝ) < M + x l by linarith)
    nlinarith

/-- Line 744: `x_1² ≤ M` at the points with `∑_{i ≠ d} x_i² ≤ x_d ≤ M` (so `|x_1| ≤ √M` on the closure of `W_M`). -/
theorem sq_le_of_sum_le {i0 l : Fin d} (h0l : i0 ≠ l) {x : EucSpace d} {M : ℝ}
    (h1 : ∑ i ∈ Finset.univ.erase l, x i ^ 2 ≤ x l) (h2 : x l ≤ M) : x i0 ^ 2 ≤ M := by
  have h := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
    (Finset.mem_erase.2 ⟨h0l, Finset.mem_univ i0⟩)
  exact h.trans (h1.trans h2)

theorem abs_div_sqrt_le_one {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : t ^ 2 ≤ M) : |t / Real.sqrt M| ≤ 1 := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact Real.abs_le_sqrt ht

/-! ### The function `v_M` -/

/-- Lines 734-742: `v_M(x) = (1/cos 1) cos(x_1/√M) exp(-(M - x_d)/√M)`, with `x_1` the coordinate `i0` and `x_d` the
coordinate `l`. -/
noncomputable def vM (i0 l : Fin d) (M : ℝ) (x : EucSpace d) : ℝ :=
  1 / Real.cos 1 * Real.cos (x i0 / Real.sqrt M) * Real.exp (-((M - x l) / Real.sqrt M))

theorem contDiff_vM (i0 l : Fin d) (M : ℝ) : ContDiff ℝ 2 (vM i0 l M) := by
  have h0 : ContDiff ℝ 2 fun x : EucSpace d => x i0 := (EuclideanSpace.proj i0 : EucSpace d →L[ℝ] ℝ).contDiff
  have hl : ContDiff ℝ 2 fun x : EucSpace d => x l := (EuclideanSpace.proj l : EucSpace d →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (h0.div_const _).cos).mul ((contDiff_const.sub hl).div_const _).neg.exp

/-- The second derivative at `0` of a function with derivative `f1` everywhere. -/
theorem iteratedDeriv_two_of_hasDerivAt {f f1 : ℝ → ℝ} {f2 : ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : HasDerivAt f1 f2 0) : iteratedDeriv 2 f 0 = f2 := by
  have e : deriv f = f1 := funext fun t => (h1 t).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, e]
  exact h2.deriv

/-- FILL (line 743): the second derivative at `s = 0` of `s ↦ c cos((a + sα)/r) exp(-(M - (b + sβ))/r)` (the function
`v_M` along a line). -/
theorem iteratedDeriv_two_line (c a b M r α β : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => c * Real.cos ((a + s * α) / r) * Real.exp (-((M - (b + s * β)) / r))) 0 =
      c * Real.exp (-((M - b) / r)) *
        (Real.cos (a / r) * (β ^ 2 - α ^ 2) - 2 * Real.sin (a / r) * (α * β)) / r ^ 2 := by
  have hA : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (a + s * α) / r) (α / r) s := fun s =>
    ((((hasDerivAt_id' s).mul_const α).const_add a).div_const r).congr_deriv (by ring)
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -((M - (b + s * β)) / r)) (β / r) s := fun s =>
    ((((((hasDerivAt_id' s).mul_const β).const_add b).const_sub M).div_const r).neg).congr_deriv (by ring)
  have h1 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => c * Real.cos ((a + s * α) / r) * Real.exp (-((M - (b + s * β)) / r)))
      (c * (-Real.sin ((a + s * α) / r) * (α / r)) * Real.exp (-((M - (b + s * β)) / r)) +
        c * Real.cos ((a + s * α) / r) * (Real.exp (-((M - (b + s * β)) / r)) * (β / r))) s := fun s =>
    ((hA s).cos.const_mul c).mul (hB s).exp
  have h2 : HasDerivAt
      (fun s : ℝ => c * (-Real.sin ((a + s * α) / r) * (α / r)) * Real.exp (-((M - (b + s * β)) / r)) +
        c * Real.cos ((a + s * α) / r) * (Real.exp (-((M - (b + s * β)) / r)) * (β / r)))
      (c * (-(Real.cos ((a + 0 * α) / r) * (α / r)) * (α / r)) * Real.exp (-((M - (b + 0 * β)) / r)) +
          c * (-Real.sin ((a + 0 * α) / r) * (α / r)) * (Real.exp (-((M - (b + 0 * β)) / r)) * (β / r)) +
        (c * (-Real.sin ((a + 0 * α) / r) * (α / r)) * (Real.exp (-((M - (b + 0 * β)) / r)) * (β / r)) +
          c * Real.cos ((a + 0 * α) / r) * (Real.exp (-((M - (b + 0 * β)) / r)) * (β / r) * (β / r)))) 0 :=
    ((((hA 0).sin.neg.mul_const (α / r)).const_mul c).mul (hB 0).exp).add
      (((hA 0).cos.const_mul c).mul ((hB 0).exp.mul_const (β / r)))
  rw [iteratedDeriv_two_of_hasDerivAt h1 h2]
  simp only [zero_mul, add_zero]
  ring

/-- Line 743: the pure second partial derivatives of `v_M`. In the direction `𝐞_i` the coordinate `x_1` moves at speed
`δ_{i,1}` and `x_d` at speed `δ_{i,d}`. -/
theorem purePartial_vM (i0 l : Fin d) (M : ℝ) (z : EucSpace d) (i : Fin d) :
    purePartial d 2 (vM i0 l M) i z =
      1 / Real.cos 1 * Real.exp (-((M - z l) / Real.sqrt M)) *
        (Real.cos (z i0 / Real.sqrt M) *
            ((Pi.single i (1 : ℝ) : Fin d → ℝ) l ^ 2 - (Pi.single i (1 : ℝ) : Fin d → ℝ) i0 ^ 2) -
          2 * Real.sin (z i0 / Real.sqrt M) *
            ((Pi.single i (1 : ℝ) : Fin d → ℝ) i0 * (Pi.single i (1 : ℝ) : Fin d → ℝ) l)) / Real.sqrt M ^ 2 := by
  have hco : ∀ (j : Fin d) (s : ℝ),
      (z + s • eucBasis d i) j = z j + s * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
    intro j s
    simp [eucBasis, PiLp.single_apply, Pi.single_apply]
  have hl := Taylor.iteratedDeriv_line (f := vM i0 l M) (Ω := Set.univ) isOpen_univ (k := 2)
    (by exact_mod_cast (contDiff_vM i0 l M).contDiffOn) z (eucBasis d i) 2 le_rfl 0 (Set.mem_univ _)
  rw [zero_smul, add_zero] at hl
  unfold purePartial
  rw [← hl]
  have hfun : (fun s : ℝ => vM i0 l M (z + s • eucBasis d i)) = fun s : ℝ =>
      1 / Real.cos 1 * Real.cos ((z i0 + s * (Pi.single i (1 : ℝ) : Fin d → ℝ) i0) / Real.sqrt M) *
        Real.exp (-((M - (z l + s * (Pi.single i (1 : ℝ) : Fin d → ℝ) l)) / Real.sqrt M)) := by
    funext s
    simp only [vM, hco]
  rw [hfun, iteratedDeriv_two_line]

/-- Line 743: "the second derivatives in `x_1` and `x_d` cancel", so `Δ v_M = 0`. -/
theorem euclLaplacian_vM {i0 l : Fin d} (h0l : i0 ≠ l) (M : ℝ) (z : EucSpace d) :
    euclLaplacian d (vM i0 l M) z = 0 := by
  have hsq : ∀ j i : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) j ^ 2 = if i = j then 1 else 0 := by
    intro j i
    by_cases hij : i = j
    · rw [hij, Pi.single_eq_same, one_pow, if_pos rfl]
    · rw [Pi.single_eq_of_ne (Ne.symm hij), if_neg hij]
      norm_num
  have hcross : ∀ i : Fin d,
      (Pi.single i (1 : ℝ) : Fin d → ℝ) i0 * (Pi.single i (1 : ℝ) : Fin d → ℝ) l = 0 := by
    intro i
    by_cases hi : i0 = i
    · rw [← hi, Pi.single_eq_of_ne (Ne.symm h0l), mul_zero]
    · rw [Pi.single_eq_of_ne hi, zero_mul]
  have key : ∀ i : Fin d, purePartial d 2 (vM i0 l M) i z =
      1 / Real.cos 1 * Real.exp (-((M - z l) / Real.sqrt M)) * Real.cos (z i0 / Real.sqrt M) /
          Real.sqrt M ^ 2 * ((if i = l then 1 else 0) - (if i = i0 then 1 else 0)) := by
    intro i
    rw [purePartial_vM, hsq, hsq, hcross]
    ring
  rw [Taylor.euclLaplacian_eq]
  simp only [key]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Line 743: `v_M` is harmonic (`d.harmonic`) in every open set. FILL: from `Δ v_M = 0` by the remark of line 375 of
the chapter (`isMVHarmonicOn_iff_isHarmonicR`). -/
theorem isMVHarmonicOn_vM {i0 l : Fin d} (h0l : i0 ≠ l) (M : ℝ) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) :
    IsMVHarmonicOn Ω (vM i0 l M) :=
  (isMVHarmonicOn_iff_isHarmonicR (Fin.pos l) hΩ).2
    ⟨(contDiff_vM i0 l M).contDiffOn, fun x _ => euclLaplacian_vM h0l M x⟩

/-- Line 744: `v_M > 0` where `x_1² ≤ M` (then `|x_1/√M| ≤ 1 < π/2`); in particular on the paraboloid `∂W` below the
height `M`. -/
theorem vM_pos {i0 : Fin d} (l : Fin d) {M : ℝ} (hM : 0 < M) {x : EucSpace d} (h : x i0 ^ 2 ≤ M) :
    0 < vM i0 l M x :=
  mul_pos (mul_pos (one_div_pos.2 Real.cos_one_pos) (Real.cos_pos_of_le_one (abs_div_sqrt_le_one hM h)))
    (Real.exp_pos _)

/-- Lines 744-745: `v_M ≥ 1` at the points with `x_d = M` and `x_1² ≤ M` (then `cos(x_1/√M) ≥ cos 1`); in particular
on `W ∩ {x_d = M}`. -/
theorem one_le_vM_top {i0 l : Fin d} {M : ℝ} (hM : 0 < M) {x : EucSpace d} (h : x i0 ^ 2 ≤ M) (hl : x l = M) :
    1 ≤ vM i0 l M x := by
  have ht := abs_div_sqrt_le_one hM h
  have hcos : Real.cos 1 ≤ Real.cos (x i0 / Real.sqrt M) := by
    rw [← Real.cos_abs (x i0 / Real.sqrt M)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) ht
  unfold vM
  rw [hl, sub_self, zero_div, neg_zero, Real.exp_zero, mul_one, one_div, inv_mul_eq_div,
    le_div_iff₀ Real.cos_one_pos, one_mul]
  exact hcos

/-- `v_M(x) ≤ (1/cos 1) exp(-(M - x_d)/√M)`, since `cos ≤ 1`. -/
theorem vM_le (i0 l : Fin d) (M : ℝ) (x : EucSpace d) :
    vM i0 l M x ≤ 1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M)) := by
  unfold vM
  have h1 : 0 < 1 / Real.cos 1 := one_div_pos.2 Real.cos_one_pos
  have h4 : 1 / Real.cos 1 * Real.cos (x i0 / Real.sqrt M) ≤ 1 / Real.cos 1 * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one _) h1.le
  rw [mul_one] at h4
  exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-! ### Part (a) -/

/-- Lines 744-745: `u ≤ v_M` on `∂W_M`. FILL: a point of `∂W_M` has `∑_{i ≠ d} x_i² ≤ x_d ≤ M`; if it is in `W`, then
`x_d = M` (so `u ≤ 1 ≤ v_M`), and otherwise it is in `∂W` (so `u ≤ 0 < v_M`). -/
theorem le_vM_on_frontier {i0 l : Fin d} (h0l : i0 ≠ l) {M : ℝ} (hM : 0 < M) {u : EucSpace d → ℝ}
    (hpar : ∀ x ∈ frontier (parabolaSet l), x l ≤ M → u x ≤ 0)
    (htop : ∀ x ∈ parabolaSet l, x l = M → u x ≤ 1) :
    ∀ x ∈ frontier (parabolaSet l ∩ {x : EucSpace d | x l < M}), u x ≤ vM i0 l M x := by
  intro x hx
  have hopen : IsOpen (parabolaSet l ∩ {x : EucSpace d | x l < M}) :=
    (isOpen_parabolaSet l).inter (isOpen_lt (Continuum.MuHarmonic.continuous_coord l) continuous_const)
  have hcl : x ∈ closure (parabolaSet l) := closure_mono Set.inter_subset_left (frontier_subset_closure hx)
  have hxl : x l ≤ M :=
    closure_lt_subset_le (Continuum.MuHarmonic.continuous_coord l) (continuous_const : Continuous fun _ : EucSpace d => M)
      (closure_mono Set.inter_subset_right (frontier_subset_closure hx))
  have hsq : x i0 ^ 2 ≤ M := sq_le_of_sum_le h0l (sum_le_of_mem_closure hcl) hxl
  by_cases hW : x ∈ parabolaSet l
  · have hnot : ¬ x l < M := fun hlt => by
      rw [hopen.frontier_eq] at hx
      exact hx.2 ⟨hW, hlt⟩
    have hEq : x l = M := le_antisymm hxl (not_lt.1 hnot)
    exact (htop x hW hEq).trans (one_le_vM_top hM hsq hEq)
  · have hfr : x ∈ frontier (parabolaSet l) := by
      rw [(isOpen_parabolaSet l).frontier_eq]
      exact ⟨hcl, hW⟩
    exact (hpar x hfr hxl).trans (vM_pos l hM hsq).le

/-- `x.vanishing-on-parabola` (a) (lines 734-746): for `M > 0`, if `u` is harmonic in `W_M = W ∩ {x_d < M}`,
continuous on the closure of `W_M`, `u ≤ 0` on `∂W ∩ {x_d ≤ M}` and `u ≤ 1` on `W ∩ {x_d = M}`, then
`u(x) ≤ (1/cos 1) exp(-(M - x_d)/√M)` in `W_M`. The minimum principle (`l.minimumprinciple`, in the form
`minimumPrinciple_majorize`) for `v_M` and `u` on `W_M` gives `u ≤ v_M`, and `v_M` is at most the right side. -/
theorem le_of_boundary {i0 l : Fin d} (h0l : i0 ≠ l) {M : ℝ} (hM : 0 < M) {u : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (parabolaSet l ∩ {x : EucSpace d | x l < M}) u)
    (huc : ContinuousOn u (closure (parabolaSet l ∩ {x : EucSpace d | x l < M})))
    (hpar : ∀ x ∈ frontier (parabolaSet l), x l ≤ M → u x ≤ 0)
    (htop : ∀ x ∈ parabolaSet l, x l = M → u x ≤ 1) :
    ∀ x ∈ parabolaSet l ∩ {x : EucSpace d | x l < M},
      u x ≤ 1 / Real.cos 1 * Real.exp (-((M - x l) / Real.sqrt M)) := by
  have hopen : IsOpen (parabolaSet l ∩ {x : EucSpace d | x l < M}) :=
    (isOpen_parabolaSet l).inter (isOpen_lt (Continuum.MuHarmonic.continuous_coord l) continuous_const)
  have hbd := le_vM_on_frontier h0l hM hpar htop
  have hmaj := minimumPrinciple_majorize (Fin.pos l) (isBounded_inter l M) hopen
    (u := fun x => ((vM i0 l M x : ℝ) : EReal)) (fun _ _ => EReal.coe_ne_bot _)
    ((continuous_coe_real_ereal.comp (contDiff_vM i0 l M).continuous).continuousOn.lowerSemicontinuousOn)
    (isMVHarmonicOn_vM h0l M hopen).isSuperharmonicOn hu huc
    (fun x hx => EReal.coe_le_coe_iff.2 (hbd x hx))
  intro x hx
  exact (EReal.coe_le_coe_iff.1 (hmaj x (subset_closure hx))).trans (vM_le i0 l M x)

end LaplacianGrowth.Continuum.Parabola
