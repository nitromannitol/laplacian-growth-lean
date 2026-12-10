import LaplacianGrowth.Continuum.ExercisesConvexityDivergence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convexity of spherical averages, smooth case: the substitution `r(t)`

Exercise `x.convexity` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter lines 2505-2533;
solution in `chapter-solutions.tex`, lines 819-865), second half of the first paragraph of the solution (lines
843-853), and the convexity of `m(r(t))` for `u` of class `C²` with `Δu ≥ 0` on the annulus. In the order of the
solution:

* `hasDerivAt_radius` (lines 843-844): `r'(t) = c_d r(t)^{d-1}`, `c_1 = c_2 = 1`, `c_d = -1/(d - 2)` for `d ≥ 3`;
* `hasDerivAt_comp_radius` (lines 844-850): `d/dt m(r(t)) = c_d r(t)^{d-1} m'(r(t))`;
* `radiusConst_pos`, `deriv_radius_pos`, `radiusConst_neg`, `deriv_radius_neg`, `monotoneOn_radius`,
  `antitoneOn_radius`, `monotoneOn_deriv_comp_radius` (lines 851-853): for `d = 1, 2` both `c_d` and `r'(t)` are
  positive (so `r` is increasing, by the sign of its derivative), for `d ≥ 3` both are negative (so `r` is
  decreasing), so by the inequality of lines 833-842 (`monotoneOn_pow_mul_deriv`) this derivative is nondecreasing;
* `convexOn_comp_radius` (line 853): "and `m(r(t))` is convex" (Mathlib's `MonotoneOn.convexOn_of_deriv`);
* `convexOn_sphereAvg_of_smooth`: the smooth case, the whole first paragraph.

FILL: the set of parameters `t` (`paramSet`) is an interval (`convex_paramSet`), since `r` is monotone.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesConvexity

variable {d : ℕ}

/-- The change of variable `r(t)` of the exercise (chapter lines 2507-2516): `t` for `d = 1`, `e^t` for `d = 2`,
`t^{-1/(d-2)}` for `d ≥ 3`. -/
noncomputable def radius (d : ℕ) (t : ℝ) : ℝ :=
  if d = 1 then t else if d = 2 then Real.exp t else t ^ (-(1 : ℝ) / ((d : ℝ) - 2))

/-- The constant `c_d` of the solution (line 843): `1` for `d = 1, 2`, `-1/(d - 2)` for `d ≥ 3`. -/
noncomputable def radiusConst (d : ℕ) : ℝ := if d ≤ 2 then 1 else -(1 : ℝ) / ((d : ℝ) - 2)

/-- The interval of the parameters `t` (positive when `d ≠ 2`) with `R₀ < r(t) < R₁` (chapter lines 2518-2519 and
2523-2524). -/
def paramSet (d : ℕ) (R₀ R₁ : ℝ) : Set ℝ := {t | (d ≠ 2 → 0 < t) ∧ R₀ < radius d t ∧ radius d t < R₁}

theorem radius_one : radius 1 = fun t => t := funext fun t => by simp [radius]

theorem radius_two : radius 2 = Real.exp := funext fun t => by simp [radius]

theorem radius_of_three_le (hd : 3 ≤ d) : radius d = fun t => t ^ (-(1 : ℝ) / ((d : ℝ) - 2)) :=
  funext fun t => by rw [radius, if_neg (show d ≠ 1 by omega), if_neg (show d ≠ 2 by omega)]

theorem radius_pos (hd : 1 ≤ d) {t : ℝ} (ht : d ≠ 2 → 0 < t) : 0 < radius d t := by
  obtain rfl | rfl | h3 : d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  · rw [radius_one]
    exact ht (by norm_num)
  · rw [radius_two]
    exact Real.exp_pos t
  · rw [radius_of_three_le h3]
    exact Real.rpow_pos_of_pos (ht (by omega)) _

/-- Solution lines 843-844: `r'(t) = c_d r(t)^{d-1}` (for `d ≥ 3`,
`r(t)^{d-1} = t^{-(d-1)/(d-2)} = t^{-1/(d-2) - 1}`). -/
theorem hasDerivAt_radius (hd : 1 ≤ d) {t : ℝ} (ht : d ≠ 2 → 0 < t) :
    HasDerivAt (radius d) (radiusConst d * radius d t ^ (d - 1)) t := by
  obtain rfl | rfl | h3 : d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  · rw [radius_one]
    refine (hasDerivAt_id' (x := t)).congr_deriv ?_
    show (1 : ℝ) = radiusConst 1 * t ^ (1 - 1)
    rw [radiusConst, if_pos (by norm_num : (1 : ℕ) ≤ 2)]
    norm_num
  · rw [radius_two]
    refine (Real.hasDerivAt_exp t).congr_deriv ?_
    show Real.exp t = radiusConst 2 * Real.exp t ^ (2 - 1)
    rw [radiusConst, if_pos (le_refl 2)]
    norm_num
  · have ht0 : 0 < t := ht (by omega)
    rw [radius_of_three_le h3]
    convert Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / ((d : ℝ) - 2)) (Or.inl ht0.ne') using 1
    show radiusConst d * (t ^ (-(1 : ℝ) / ((d : ℝ) - 2))) ^ (d - 1) = _
    rw [radiusConst, if_neg (show ¬ d ≤ 2 by omega), ← Real.rpow_mul_natCast ht0.le]
    congr 2
    have hd2 : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast h3
      linarith
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    field_simp
    ring

/-- The parameters `t` of the exercise (chapter line 2507): all `t ∈ ℝ` for `d = 2`, `t > 0` otherwise. -/
def radiusDom (d : ℕ) : Set ℝ := {t | d ≠ 2 → 0 < t}

/-- FILL: the parameters form an open interval (`ℝ` for `d = 2`, `(0, ∞)` otherwise). -/
theorem convex_isOpen_radiusDom (d : ℕ) : Convex ℝ (radiusDom d) ∧ IsOpen (radiusDom d) := by
  by_cases h : d = 2
  · have e : radiusDom d = univ := Set.ext fun t => by simp [radiusDom, h]
    rw [e]
    exact ⟨convex_univ, isOpen_univ⟩
  · have e : radiusDom d = Ioi 0 := Set.ext fun t => by simp [radiusDom, h]
    rw [e]
    exact ⟨convex_Ioi 0, isOpen_Ioi⟩

theorem continuousOn_radius (hd : 1 ≤ d) : ContinuousOn (radius d) (radiusDom d) := fun _ ht =>
  (hasDerivAt_radius hd ht).continuousAt.continuousWithinAt

/-- Solution line 851: "For `d = 1, 2` ... `c_d` ... positive". -/
theorem radiusConst_pos (hd2 : d ≤ 2) : 0 < radiusConst d := by
  rw [radiusConst, if_pos hd2]
  exact one_pos

/-- Solution lines 851-852: "for `d ≥ 3` both are negative" (`c_d`). -/
theorem radiusConst_neg (hd : 3 ≤ d) : radiusConst d < 0 := by
  rw [radiusConst, if_neg (show ¬ d ≤ 2 by omega)]
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- Solution line 851: "For `d = 1, 2` both `c_d` and `r'(t)` are positive": `r'(t) = c_d r(t)^{d-1}` with `c_d > 0`
and `r(t) > 0`. -/
theorem deriv_radius_pos (hd : 1 ≤ d) (hd2 : d ≤ 2) {t : ℝ} (ht : t ∈ radiusDom d) : 0 < deriv (radius d) t := by
  rw [(hasDerivAt_radius hd ht).deriv]
  exact mul_pos (radiusConst_pos hd2) (pow_pos (radius_pos hd ht) _)

/-- Solution lines 851-852: "for `d ≥ 3` both are negative": `r'(t) = c_d r(t)^{d-1}` with `c_d < 0` and `r(t) > 0`. -/
theorem deriv_radius_neg (hd : 3 ≤ d) {t : ℝ} (ht : t ∈ radiusDom d) : deriv (radius d) t < 0 := by
  rw [(hasDerivAt_radius (by omega) ht).deriv]
  exact mul_neg_of_neg_of_pos (radiusConst_neg hd) (pow_pos (radius_pos (by omega) ht) _)

/-- Solution line 851, the sign of `r'(t)` used: for `d = 1, 2`, `r'(t) > 0`, so `r` is increasing on the interval of
parameters (Mathlib's `strictMonoOn_of_deriv_pos`). -/
theorem monotoneOn_radius (hd : 1 ≤ d) (hd2 : d ≤ 2) : MonotoneOn (radius d) (radiusDom d) :=
  (strictMonoOn_of_deriv_pos (convex_isOpen_radiusDom d).1 (continuousOn_radius hd) fun _ ht =>
    deriv_radius_pos hd hd2 (interior_subset ht)).monotoneOn

/-- Solution lines 851-852, the sign of `r'(t)` used: for `d ≥ 3`, `r'(t) < 0`, so `r` is decreasing on the interval of
parameters (Mathlib's `strictAntiOn_of_deriv_neg`). -/
theorem antitoneOn_radius (hd : 3 ≤ d) : AntitoneOn (radius d) (radiusDom d) :=
  (strictAntiOn_of_deriv_neg (convex_isOpen_radiusDom d).1 (continuousOn_radius (by omega)) fun _ ht =>
    deriv_radius_neg hd (interior_subset ht)).antitoneOn

/-- FILL: the parameters form an interval. -/
theorem convex_paramSet (hd : 1 ≤ d) (R₀ R₁ : ℝ) : Convex ℝ (paramSet d R₀ R₁) := by
  refine convex_iff_ordConnected.2 ⟨fun s hs t ht τ hτ => ?_⟩
  have hτ0 : d ≠ 2 → 0 < τ := fun h => (hs.1 h).trans_le hτ.1
  refine ⟨hτ0, ?_⟩
  rcases le_or_gt d 2 with h2 | h3
  · have h1 := monotoneOn_radius hd h2 hs.1 hτ0 hτ.1
    have h2' := monotoneOn_radius hd h2 hτ0 ht.1 hτ.2
    exact ⟨hs.2.1.trans_le h1, h2'.trans_lt ht.2.2⟩
  · have h1 := antitoneOn_radius h3 hs.1 hτ0 hτ.1
    have h2' := antitoneOn_radius h3 hτ0 ht.1 hτ.2
    exact ⟨ht.2.1.trans_le h2', h1.trans_lt hs.2.2⟩

/-- Solution lines 844-850: `d/dt m(r(t)) = c_d r(t)^{d-1} m'(r(t))`, for `m` with derivative `m'` on `(R₀, R₁)`. -/
theorem hasDerivAt_comp_radius (hd : 1 ≤ d) {R₀ R₁ : ℝ} {m m' : ℝ → ℝ}
    (hm : ∀ r ∈ Ioo R₀ R₁, HasDerivAt m (m' r) r) {t : ℝ} (ht : t ∈ paramSet d R₀ R₁) :
    HasDerivAt (fun t => m (radius d t)) (radiusConst d * (radius d t ^ (d - 1) * m' (radius d t))) t :=
  (HasDerivAt.comp (x := t) (hm _ ⟨ht.2.1, ht.2.2⟩) (hasDerivAt_radius hd ht.1)).congr_deriv (by ring)

/-- Solution lines 851-853: "For `d = 1, 2` both `c_d` and `r'(t)` are positive, and for `d ≥ 3` both are negative,
so by the preceding inequality this derivative is nondecreasing in `t`": if `r ↦ r^{d-1} m'(r)` is nondecreasing on
`(R₀, R₁)`, then `t ↦ c_d r(t)^{d-1} m'(r(t))` is nondecreasing on the interval of parameters: for `d = 1, 2`,
`c_d > 0` and `r` increases (`r'(t) > 0`, `monotoneOn_radius`); for `d ≥ 3`, `c_d < 0` and `r` decreases
(`r'(t) < 0`, `antitoneOn_radius`). -/
theorem monotoneOn_deriv_comp_radius (hd : 1 ≤ d) {R₀ R₁ : ℝ} {m' : ℝ → ℝ}
    (hφ : MonotoneOn (fun r => r ^ (d - 1) * m' r) (Ioo R₀ R₁)) :
    MonotoneOn (fun t => radiusConst d * (radius d t ^ (d - 1) * m' (radius d t))) (paramSet d R₀ R₁) := by
  intro s hs t ht hst
  have hsI : radius d s ∈ Ioo R₀ R₁ := ⟨hs.2.1, hs.2.2⟩
  have htI : radius d t ∈ Ioo R₀ R₁ := ⟨ht.2.1, ht.2.2⟩
  show radiusConst d * (radius d s ^ (d - 1) * m' (radius d s)) ≤
    radiusConst d * (radius d t ^ (d - 1) * m' (radius d t))
  rcases le_or_gt d 2 with h2 | h3
  · exact mul_le_mul_of_nonneg_left (hφ hsI htI (monotoneOn_radius hd h2 hs.1 ht.1 hst)) (radiusConst_pos h2).le
  · exact mul_le_mul_of_nonpos_left (hφ htI hsI (antitoneOn_radius h3 hs.1 ht.1 hst)) (radiusConst_neg h3).le

/-- Solution line 853: "and `m(r(t))` is convex" (Mathlib's `MonotoneOn.convexOn_of_deriv`), for `m` differentiable on
`(R₀, R₁)` with `r ↦ r^{d-1} m'(r)` nondecreasing there. -/
theorem convexOn_comp_radius (hd : 1 ≤ d) {R₀ R₁ : ℝ} {m : ℝ → ℝ}
    (hm : ∀ r ∈ Ioo R₀ R₁, HasDerivAt m (deriv m r) r)
    (hφ : MonotoneOn (fun r => r ^ (d - 1) * deriv m r) (Ioo R₀ R₁)) :
    ConvexOn ℝ (paramSet d R₀ R₁) (fun t => m (radius d t)) := by
  have hder := fun t (ht : t ∈ paramSet d R₀ R₁) => hasDerivAt_comp_radius hd hm ht
  have hcont : ContinuousOn (fun t => m (radius d t)) (paramSet d R₀ R₁) := fun t ht =>
    (hder t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => m (radius d t)) (paramSet d R₀ R₁) := fun t ht =>
    (hder t ht).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv fun t => m (radius d t)) (paramSet d R₀ R₁) := by
    intro s hs t ht hst
    rw [(hder s hs).deriv, (hder t ht).deriv]
    exact monotoneOn_deriv_comp_radius hd hφ hs ht hst
  exact MonotoneOn.convexOn_of_deriv (convex_paramSet hd R₀ R₁) hcont (hdiff.mono interior_subset)
    (hmono.mono interior_subset)

/-- The first paragraph of the solution (lines 822-853): for `u` of class `C²` with `Δu ≥ 0` on the annulus
`𝔹(0, R₁) ∖ 𝔹̄(0, R₀)`, `0 ≤ R₀`, the function `t ↦ avg_{r(t)} u(0)` is convex on the interval of parameters. -/
theorem convexOn_sphereAvg_of_smooth (hd : 1 ≤ d) {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u (annulus d R₀ R₁)) (hΔ : ∀ z ∈ annulus d R₀ R₁, 0 ≤ euclLaplacian d u z) :
    ConvexOn ℝ (paramSet d R₀ R₁) (fun t => sphereAvg u 0 (radius d t)) :=
  convexOn_comp_radius (m := fun s => sphereAvg u 0 s) hd
    (fun _ hr => (hasDerivAt_sphereAvg_annulus hR₀ hu hr.1 hr.2).differentiableAt.hasDerivAt)
    (monotoneOn_pow_mul_deriv hd hR₀ hu hΔ)

end LaplacianGrowth.Continuum.ExercisesConvexity
