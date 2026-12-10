import LaplacianGrowth.MultipleSources.ComparisonAway
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The comparison function against the continuum potential (`l.ms-comparison`)

Lemma `l.ms-comparison` of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 457-474, proof lines
476-514), in the setting of lines 419-440: `p ∈ ℂ`, sites `b_n` with `p_n = b_n/√n → p`, the cell areas
`μ_n(y) = |Q_y ∩ √n Ω(p_n)|` and the comparison function `F_n` (`comparisonFun`). Part (i) is `comparison_away`
(`ComparisonAway.lean`, from the cell comparison of `ComparisonCells.lean`); this file proves (ii) and (iii) and
assembles the lemma, `ms_comparison`, in the form of the frozen `Statement.l_ms_comparison`.

The facts of `t.ms-oval` used (being proved in parallel) are hypotheses stated with the library objects exactly as in
the conjuncts of `Statement.t_ms_oval`: the area `hvol : ∀ a ≥ 0, volume (oval a) = 2` and the sign
`hW : ∀ a ≥ 0, ∀ z ≠ ±a, 0 ≤ potentialW a z`; they are carried to `Ω(q)` and `U_q` by the rotation and translation of
the definition of `Ω(q)` (`volume_limitShape`, `potentialU_eq_potentialW`, `potentialU_nonneg`).

* Lines 495-500, `\dgreen(w) + κ + (log n)/(4π) ≥ (2π)⁻¹ log(√n/(1 + |w|)) - C` for every site `w`:
  `exists_zdGreen_add_lower` (from `eq:dggreen-asymp`, `exists_abs_zdGreen_add_kappa_sub_le`).
* Lines 501-506, part (ii): `comparison_near`. "Since `r ≤ √n`, the point `x/√n` stays bounded"; "after adding
  `κ + (log n)/(4π)` to every kernel in `F_n/n`" (`comparisonFun_eq` and `mul_cPotential_eq`); "the term of the other
  source is bounded below" (`log_sqrt_div_ge`); "the sum over `y`, divided by `n`, is bounded above by the cell
  comparison of part (i) (`exists_abs_sum_cellError_le`) and local integrability of the logarithm"
  (`cPotential_indicator_le`).
* Lines 508-513, part (iii): `comparison_lower`. "Choose `η > 0` small enough that the lower bound
  `eq:ms-source-bound` is positive whenever `r ≤ η√n`, for large `n`"; "elsewhere `eq:ms-comparison` and
  `U_{p_n} ≥ 0` give `F_n ≥ -C√n`"; "enlarging `C` covers the finitely many remaining `n`, since each `F_n` tends to
  zero at infinity by cancellation of its total mass" (`tendsto_comparisonFun`, from `tendsto_zdGreen_sub_sub`,
  FILL: `\dgreen(x - v) - \dgreen(x) → 0` as `|x| → ∞`, by `eq:dggreen-asymp` and `|∇𝒢(z)| = (2π|z|)⁻¹`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.MultipleSources.Comparison

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### `U_q` from `w_a`: the rotation and translation of `Ω(q)` -/

/-- `𝒢` is invariant under the rotations `z ↦ uz`, `|u| = 1`. -/
theorem cGreen_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) : cGreen (u * w) = cGreen w := by
  rw [cGreen_apply, cGreen_apply, norm_mul, hu, one_mul]

/-- `U_q(z) = w_a(ζ)` with `a = |q|/2` and `ζ = (q/|q|)⁻¹ (z - q/2)`, for `q ≠ 0` (line 325, "after rotation and
translation"): the sources `0, q` go to `∓a`, and `Ω(q)` to `𝒪_a` (lines 43-44). FILL (the book reduces to the real
case without computation). -/
theorem potentialU_eq_potentialW {q : ℂ} (hq : q ≠ 0) (z : ℂ) :
    potentialU q z = potentialW (‖q‖ / 2) ((q / (‖q‖ : ℂ))⁻¹ * (z - q / 2)) := by
  set u : ℂ := q / (‖q‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := norm_div_norm hq
  have hu1' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu1, inv_one]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu1]; exact one_ne_zero
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  set ζ := u⁻¹ * (z - q / 2) with hζ
  have h1 : ζ - ((‖q‖ / 2 : ℝ) : ℂ) = u⁻¹ * (z - q) := by
    rw [hζ, hu]
    push_cast
    field_simp
    ring
  have h2 : ζ + ((‖q‖ / 2 : ℝ) : ℂ) = u⁻¹ * z := by
    rw [hζ, hu]
    push_cast
    field_simp
    ring
  -- the potential of the shape, by the change of variables `w = q/2 + u w'`
  have hpot : cPotential ((limitShape q).indicator fun _ => (1 : ℝ)) z =
      cPotential ((oval (‖q‖ / 2)).indicator fun _ => (1 : ℝ)) ζ := by
    rw [cPotential_apply, cPotential_apply]
    have hm := measurePreserving_limitShapeMap hq
    have hemb : MeasurableEmbedding (fun w : ℂ => q / 2 + q / (‖q‖ : ℂ) * w) :=
      (limitShapeHomeomorph hq).measurableEmbedding
    have hinj : Function.Injective (fun w : ℂ => q / 2 + q / (‖q‖ : ℂ) * w) := hemb.injective
    rw [← hm.integral_comp hemb]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    have hz : z - (q / 2 + u * w) = u * (ζ - w) := by
      rw [hζ]
      field_simp
      ring
    rw [← hu, hz, cGreen_mul_of_norm_eq_one hu1]
    congr 1
    rw [limitShape, if_neg hq]
    by_cases hw : w ∈ oval (‖q‖ / 2)
    · rw [indicator_of_mem hw, indicator_of_mem (mem_image_of_mem _ hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem]
      rw [hinj.mem_set_image]
      exact hw
  rw [potentialU, potentialW, h1, h2, cGreen_mul_of_norm_eq_one hu1', cGreen_mul_of_norm_eq_one hu1', hpot]
  ring

/-- `U_q ≥ 0` away from the sources (line 510, "`U_{p_n} ≥ 0`"), from the sign of `w_a` (the conjunct of `t.ms-oval`,
hypothesis `hW`) by `potentialU_eq_potentialW`. -/
theorem potentialU_nonneg
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z)
    {q z : ℂ} (hz0 : z ≠ 0) (hzq : z ≠ q) : 0 ≤ potentialU q z := by
  by_cases hq : q = 0
  · subst hq
    rw [potentialU_zero]
    exact hW 0 le_rfl z (by simpa using hz0) (by simpa using hz0)
  · rw [potentialU_eq_potentialW hq]
    set u : ℂ := q / (‖q‖ : ℂ) with hu
    have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, norm_div_norm hq]; exact one_ne_zero
    have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
    refine hW _ (by positivity) _ (fun h => hzq ?_) (fun h => hz0 ?_)
    · have h1 : u⁻¹ * (z - q / 2) - ((‖q‖ / 2 : ℝ) : ℂ) = u⁻¹ * (z - q) := by
        rw [hu]
        push_cast
        field_simp
        ring
      rw [h, sub_self] at h1
      have := (mul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hu0)
      exact sub_eq_zero.1 this
    · have h2 : u⁻¹ * (z - q / 2) + ((‖q‖ / 2 : ℝ) : ℂ) = u⁻¹ * z := by
        rw [hu]
        push_cast
        field_simp
        ring
      rw [h, neg_add_cancel] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (inv_ne_zero hu0)

/-! ### Part (ii) (lines 495-506) -/

/-- The origin has norm `0`. -/
theorem zdNorm_zero_eq : zdNorm (0 : Fin 2 → ℤ) = 0 := by
  simp [zdNorm]

/-- A nonnegative real number whose square is at least `1` is at least `1`. -/
theorem one_le_of_one_le_sq {a : ℝ} (ha : 0 ≤ a) (h : 1 ≤ a ^ 2) : 1 ≤ a := by
  nlinarith

/-- Lines 495-500: `eq:dggreen-asymp` gives, for every site `w` and `n ≥ 1`,
`\dgreen(w) + κ + (log n)/(4π) ≥ (2π)⁻¹ log(√n/(1 + |w|)) - C`. -/
theorem exists_zdGreen_add_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : Fin 2 → ℤ,
      1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + zdNorm w)) - C ≤
        zdGreen 2 w + potentialKappa + Real.log n / (4 * Real.pi) := by
  obtain ⟨C₁, hC₁, hasym⟩ := exists_abs_zdGreen_add_kappa_sub_le
  refine ⟨C₁ + |potentialKappa|, by positivity, fun n hn w => ?_⟩
  have hπ := Real.pi_pos
  have hw0 := BallExit.zdNorm_nonneg w
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hk := neg_abs_le potentialKappa
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  have key : -(1 / (2 * Real.pi)) * Real.log (1 + zdNorm w) - (C₁ + |potentialKappa|) ≤
      zdGreen 2 w + potentialKappa := by
    by_cases hw : w = 0
    · subst hw
      rw [zdGreen_zero, zdNorm_zero_eq, add_zero, Real.log_one, mul_zero]
      linarith [abs_nonneg potentialKappa]
    · have h1 : 1 ≤ zdNorm w := BallGreens.one_le_zdNorm hw
      have ha := (abs_le.1 (hasym w hw)).1
      rw [cGreen_apply, norm_latticeToPlane] at ha
      have hC : C₁ / zdNorm w ^ 2 ≤ C₁ := div_le_self hC₁ (by nlinarith)
      have hlog : Real.log (zdNorm w) ≤ Real.log (1 + zdNorm w) := Real.log_le_log (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left hlog hc.le
      linarith [abs_nonneg potentialKappa]
  have e : 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + zdNorm w)) =
      Real.log n / (4 * Real.pi) - 1 / (2 * Real.pi) * Real.log (1 + zdNorm w) := by
    rw [Real.log_div hs.ne' (by positivity), Real.log_sqrt (Nat.cast_nonneg n)]
    field_simp
    ring
  rw [e]
  linarith

/-- Line 505, "local integrability of the logarithm": `𝒢1_Ω(ζ) ≤ ∫_{𝔹(0, R + 1 + |ζ|)} |𝒢|` for a Borel set `Ω` in the
disk of radius `R` (`PotentialC1.integral_norm_smul_comp_sub_le`). -/
theorem cPotential_indicator_le {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {R : ℝ} (hR : ∀ z ∈ Ω, ‖z‖ ≤ R) (ζ : ℂ) :
    cPotential (Ω.indicator fun _ => (1 : ℝ)) ζ ≤ ∫ w in ball (0 : ℂ) (R + 1 + ‖ζ‖), ‖cGreen w‖ := by
  have hM : ∀ y, |Ω.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, abs_one]
    · rw [indicator_of_notMem hy, abs_zero]
      exact zero_le_one
  have hL : ∀ y, y ∉ ball (0 : ℂ) (R + 1) → Ω.indicator (fun _ => (1 : ℝ)) y = 0 := by
    intro y hy
    refine indicator_of_notMem (fun h => hy ?_) _
    rw [mem_ball_zero_iff]
    linarith [hR y h]
  have h := PotentialC1.integral_norm_smul_comp_sub_le (g := cGreen)
    (fun ρ => PotentialC1.integrableOn_ball_cGreen ρ) PotentialC1.measurable_cGreen.aestronglyMeasurable
    (measurable_const.indicator hΩ) hM hL ζ
  rw [cPotential_apply]
  calc ∫ w, cGreen (ζ - w) * Ω.indicator (fun _ => (1 : ℝ)) w
      ≤ |∫ w, cGreen (ζ - w) * Ω.indicator (fun _ => (1 : ℝ)) w| := le_abs_self _
    _ ≤ ∫ w, |cGreen (ζ - w) * Ω.indicator (fun _ => (1 : ℝ)) w| := abs_integral_le_integral_abs
    _ = ∫ y, ‖Ω.indicator (fun _ => (1 : ℝ)) y • cGreen (ζ - y)‖ := by
        congr 1
        funext y
        rw [Real.norm_eq_abs, smul_eq_mul, mul_comm]
    _ ≤ 1 * ∫ w in ball (0 : ℂ) (R + 1 + ‖ζ‖), ‖cGreen w‖ := h
    _ = ∫ w in ball (0 : ℂ) (R + 1 + ‖ζ‖), ‖cGreen w‖ := one_mul _

/-- Lines 502-503, "the term of the other source is bounded below": for `|w| ≤ √n (1 + P)`, `n ≥ 1`,
`log(√n/(1 + |w|)) ≥ -log(2 + P)`. -/
theorem log_sqrt_div_ge {n : ℕ} (hn : 1 ≤ n) {P d : ℝ} (hP : 0 ≤ P) (hd0 : 0 ≤ d)
    (hd : d ≤ Real.sqrt n * (1 + P)) : -Real.log (2 + P) ≤ Real.log (Real.sqrt n / (1 + d)) := by
  have hs : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  rw [← Real.log_inv]
  apply Real.log_le_log (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have : (2 + P)⁻¹ * (2 + P) = 1 := inv_mul_cancel₀ (by positivity)
  have h2 : 0 < (2 + P)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd h2.le]

/-- `|b| = √n |p_n|`. -/
theorem zdNorm_eq_sqrt_mul_norm_pn {n : ℕ} (hn : 1 ≤ n) (b : Fin 2 → ℤ) :
    zdNorm b = Real.sqrt n * ‖pn n b‖ := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [pn, scaledSite_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, norm_latticeToPlane]
  field_simp

/-- `l.ms-comparison` (ii), `eq:ms-source-bound` (lines 466-471, proof lines 495-506): with `|p_n| ≤ P`, for `n ≥ 1`
and a site `x` at distance `r ≤ √n` from the nearer source, `F_n(x)/n ≥ (2π)⁻¹ log(√n/(1 + r)) - C`. -/
theorem comparison_near (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (P : ℝ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ b : Fin 2 → ℤ, ‖pn n b‖ ≤ P → ∀ x : Fin 2 → ℤ, ∀ r : ℝ,
      r = min (zdNorm x) (zdNorm (x - b)) → r ≤ Real.sqrt n →
        1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - C ≤ comparisonFun n b x / n := by
  obtain ⟨C₂, hC₂, hlow⟩ := exists_zdGreen_add_lower
  obtain ⟨C, hC, herr⟩ := exists_abs_sum_cellError_le
  have hQ0 : 0 ≤ |P| := abs_nonneg P
  have hR0 : 0 ≤ 2 * |P| + 2 * r₀ := by have := r₀_pos; positivity
  refine ⟨2 * C₂ + 1 / (2 * Real.pi) * Real.log (2 + |P|) +
      (∫ w in ball (0 : ℂ) (2 * |P| + 2 * r₀ + 1 + (1 + |P|)), ‖cGreen w‖) + C * (2 * |P| + 2 * r₀ + 2),
      fun n hn b hb x r hr hrn => ?_⟩
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hs : 0 < Real.sqrt n := by linarith
  have hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ 2 * |P| + 2 * r₀ := by
    intro z hz
    have := norm_le_of_mem_limitShape hz
    have := le_abs_self P
    linarith
  -- lines 501-502: `F_n/n` after adding `κ + (log n)/(4π)` to every kernel
  have hF := comparisonFun_eq hvol hR x
  have hc := mul_cPotential_eq hvol hn hR x
  have e2 : (∑ y ∈ cellSites n (2 * |P| + 2 * r₀), cellError n b x y) / n * n =
      ∑ y ∈ cellSites n (2 * |P| + 2 * r₀), cellError n b x y := div_mul_cancel₀ _ hn0.ne'
  have hFn : comparisonFun n b x / n = (zdGreen 2 x + potentialKappa + Real.log n / (4 * Real.pi)) +
      (zdGreen 2 (x - b) + potentialKappa + Real.log n / (4 * Real.pi)) -
      cPotential ((limitShape (pn n b)).indicator fun _ => (1 : ℝ)) (scaledSite n x) -
      (∑ y ∈ cellSites n (2 * |P| + 2 * r₀), cellError n b x y) / n := by
    rw [div_eq_iff hn0.ne', hF]
    linear_combination hc + e2
  -- lines 502-503, the sources: the nearer one at distance `r`, the other one at distance at most `√n (1 + |P|)`
  have hbn : zdNorm b ≤ Real.sqrt n * |P| :=
    (zdNorm_eq_sqrt_mul_norm_pn hn b).le.trans (mul_le_mul_of_nonneg_left (hb.trans (le_abs_self P)) hs.le)
  have hx1 : zdNorm x ≤ zdNorm (x - b) + zdNorm b := by
    have := KilledGreen.zdNorm_sub_le (x - b) (-b)
    rwa [sub_neg_eq_add, sub_add_cancel, KilledGreen.zdNorm_neg] at this
  have hx2 : zdNorm (x - b) ≤ zdNorm x + zdNorm b := KilledGreen.zdNorm_sub_le x b
  have hsQ : 0 ≤ Real.sqrt n * |P| := mul_nonneg hs.le hQ0
  have e1 : Real.sqrt n * (1 + |P|) = Real.sqrt n + Real.sqrt n * |P| := by ring
  have hnx : zdNorm x ≤ Real.sqrt n * (1 + |P|) := by
    rw [e1]
    rcases min_choice (zdNorm x) (zdNorm (x - b)) with h | h <;> rw [h] at hr <;> linarith
  have hnxb : zdNorm (x - b) ≤ Real.sqrt n * (1 + |P|) := by
    rw [e1]
    rcases min_choice (zdNorm x) (zdNorm (x - b)) with h | h <;> rw [h] at hr <;> linarith
  have hl1 := hlow n hn x
  have hl2 := hlow n hn (x - b)
  have hc2 : 0 < 1 / (2 * Real.pi) := by positivity
  have ho1 : -(1 / (2 * Real.pi) * Real.log (2 + |P|)) ≤
      1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + zdNorm x)) := by
    have := mul_le_mul_of_nonneg_left (log_sqrt_div_ge hn hQ0 (BallExit.zdNorm_nonneg x) hnx) hc2.le
    rwa [mul_neg] at this
  have ho2 : -(1 / (2 * Real.pi) * Real.log (2 + |P|)) ≤
      1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + zdNorm (x - b))) := by
    have := mul_le_mul_of_nonneg_left (log_sqrt_div_ge hn hQ0 (BallExit.zdNorm_nonneg _) hnxb) hc2.le
    rwa [mul_neg] at this
  have hsrc : 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - 1 / (2 * Real.pi) * Real.log (2 + |P|) -
      2 * C₂ ≤ (zdGreen 2 x + potentialKappa + Real.log n / (4 * Real.pi)) +
        (zdGreen 2 (x - b) + potentialKappa + Real.log n / (4 * Real.pi)) := by
    rcases min_choice (zdNorm x) (zdNorm (x - b)) with h | h <;> rw [h] at hr <;> rw [hr] <;> linarith
  -- line 501, "the point `x/√n` stays bounded", and line 505, "local integrability of the logarithm"
  have hζn : ‖scaledSite n x‖ ≤ 1 + |P| := by
    rw [scaledSite_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, norm_latticeToPlane,
      div_le_iff₀ hs]
    linarith
  have hpot : cPotential ((limitShape (pn n b)).indicator fun _ => (1 : ℝ)) (scaledSite n x) ≤
      ∫ w in ball (0 : ℂ) (2 * |P| + 2 * r₀ + 1 + (1 + |P|)), ‖cGreen w‖ := by
    refine (cPotential_indicator_le (measurableSet_limitShape _) hR (scaledSite n x)).trans ?_
    exact setIntegral_mono_set (PotentialC1.integrableOn_ball_cGreen _).norm
      (Eventually.of_forall fun _ => norm_nonneg _)
      (ball_subset_ball (by linarith)).eventuallyLE
  -- lines 503-504, the sum over `y` divided by `n`: the cell comparison of part (i)
  have hEn : (∑ y ∈ cellSites n (2 * |P| + 2 * r₀), cellError n b x y) / n ≤ C * (2 * |P| + 2 * r₀ + 2) := by
    have h1 := (le_abs_self _).trans (herr n hn b (2 * |P| + 2 * r₀) hR0 x)
    rw [div_le_iff₀ hn0]
    have h2 : Real.sqrt n ≤ n :=
      (le_mul_of_one_le_right hs.le hs1).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg n))
    have h3 : 0 ≤ C * (2 * |P| + 2 * r₀ + 2) := mul_nonneg hC (by linarith)
    calc ∑ y ∈ cellSites n (2 * |P| + 2 * r₀), cellError n b x y ≤ C * (2 * |P| + 2 * r₀ + 2) * Real.sqrt n := h1
      _ ≤ C * (2 * |P| + 2 * r₀ + 2) * n := mul_le_mul_of_nonneg_left h2 h3
  rw [hFn]
  linarith

/-! ### Part (iii) (lines 508-513) -/

/-- FILL (line 512, "each `F_n` tends to zero at infinity"): `\dgreen(x - v) - \dgreen(x) → 0` as `|x| → ∞`, by
`eq:dggreen-asymp` and `|∇𝒢(z)| = (2π|z|)⁻¹`: for `|x| ≥ 2|v| + 2` the difference is at most `(5C + |v|)/|x|`. -/
theorem tendsto_zdGreen_sub_sub (v : Fin 2 → ℤ) :
    Tendsto (fun x => zdGreen 2 (x - v) - zdGreen 2 x) cofinite (𝓝 0) := by
  obtain ⟨C₁, hC₁, hasym⟩ := exists_abs_zdGreen_add_kappa_sub_le
  have hv0 := BallExit.zdNorm_nonneg v
  have hπ := Real.pi_pos
  have hbound : ∀ x : Fin 2 → ℤ, 2 * zdNorm v + 2 ≤ zdNorm x →
      |zdGreen 2 (x - v) - zdGreen 2 x| ≤ (5 * C₁ + zdNorm v) / zdNorm x := by
    intro x hx
    have ht1 : 1 ≤ zdNorm x := by linarith
    have ht0 : 0 < zdNorm x := by linarith
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zdNorm_zero_eq] at ht1
      linarith
    have hxv1 : zdNorm x / 2 ≤ zdNorm (x - v) := by
      have := KilledGreen.zdNorm_sub_le (x - v) (-v)
      rw [sub_neg_eq_add, sub_add_cancel, KilledGreen.zdNorm_neg] at this
      linarith
    have hxv0 : x - v ≠ 0 := by
      intro h0
      rw [h0, zdNorm_zero_eq] at hxv1
      linarith
    have hA1 := hasym x hx0
    have hA2 := hasym (x - v) hxv0
    have hxv2 : 0 < zdNorm (x - v) ^ 2 := pow_pos (by linarith) 2
    have hA2' : C₁ / zdNorm (x - v) ^ 2 ≤ 4 * C₁ / zdNorm x ^ 2 := by
      rw [div_le_div_iff₀ hxv2 (pow_pos ht0 2)]
      have h5 : zdNorm x ^ 2 ≤ 4 * zdNorm (x - v) ^ 2 := by
        have := mul_le_mul hxv1 hxv1 (by linarith) (by linarith)
        nlinarith
      linarith [mul_le_mul_of_nonneg_left h5 hC₁]
    have hG : |cGreen (latticeToPlane (x - v)) - cGreen (latticeToPlane x)| ≤
        zdNorm v / (Real.pi * zdNorm x) := by
      have hu : latticeToPlane x ≠ 0 := by
        intro h0
        have := norm_latticeToPlane x
        rw [h0, norm_zero] at this
        linarith
      have e : latticeToPlane (x - v) - latticeToPlane x = -latticeToPlane v := by
        rw [latticeToPlane_sub]; ring
      have hle : ‖latticeToPlane (x - v) - latticeToPlane x‖ ≤ ‖latticeToPlane x‖ / 2 := by
        rw [e, norm_neg, norm_latticeToPlane, norm_latticeToPlane]
        linarith
      have := abs_cGreen_sub_le hu hle
      rwa [e, norm_neg, norm_latticeToPlane, norm_latticeToPlane] at this
    have e : zdGreen 2 (x - v) - zdGreen 2 x =
        (zdGreen 2 (x - v) + potentialKappa - cGreen (latticeToPlane (x - v))) -
          (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)) +
          (cGreen (latticeToPlane (x - v)) - cGreen (latticeToPlane x)) := by ring
    rw [e]
    have h1 : 4 * C₁ / zdNorm x ^ 2 ≤ 4 * C₁ / zdNorm x :=
      div_le_div_of_nonneg_left (by linarith) ht0 (by nlinarith)
    have h2 : C₁ / zdNorm x ^ 2 ≤ C₁ / zdNorm x := div_le_div_of_nonneg_left hC₁ ht0 (by nlinarith)
    have h3 : zdNorm v / (Real.pi * zdNorm x) ≤ zdNorm v / zdNorm x :=
      div_le_div_of_nonneg_left hv0 ht0 (by nlinarith [Real.pi_gt_three])
    calc |(zdGreen 2 (x - v) + potentialKappa - cGreen (latticeToPlane (x - v))) -
          (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)) +
          (cGreen (latticeToPlane (x - v)) - cGreen (latticeToPlane x))|
        ≤ |zdGreen 2 (x - v) + potentialKappa - cGreen (latticeToPlane (x - v))| +
          |zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)| +
          |cGreen (latticeToPlane (x - v)) - cGreen (latticeToPlane x)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 4 * C₁ / zdNorm x + C₁ / zdNorm x + zdNorm v / zdNorm x := by
          have := hA2.trans hA2'
          linarith
      _ = (5 * C₁ + zdNorm v) / zdNorm x := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  refine (PolynomialGrowth.finite_zdBall (d := 2) (max (2 * zdNorm v + 2) ((5 * C₁ + zdNorm v) / ε + 1))).subset
    fun x hx => ?_
  simp only [mem_setOf_eq, Real.dist_eq, sub_zero, not_lt] at hx
  show zdNorm x < max (2 * zdNorm v + 2) ((5 * C₁ + zdNorm v) / ε + 1)
  by_contra hxM
  push Not at hxM
  have hx2 : 2 * zdNorm v + 2 ≤ zdNorm x := (le_max_left _ _).trans hxM
  have hx3 : (5 * C₁ + zdNorm v) / ε + 1 ≤ zdNorm x := (le_max_right _ _).trans hxM
  have hpos : 0 < zdNorm x := by linarith
  have h := hbound x hx2
  have h4 : (5 * C₁ + zdNorm v) / zdNorm x < ε := by
    rw [div_lt_iff₀ hpos]
    rw [div_add_one hε.ne', div_le_iff₀ hε] at hx3
    linarith
  linarith

/-- Lines 512-513, "each `F_n` tends to zero at infinity by cancellation of its total mass": since `∑_y μ_n(y) = 2n`,
`F_n(x) = n(\dgreen(x - b_n) - \dgreen(x)) - ∑_y μ_n(y)(\dgreen(x - y) - \dgreen(x))`, a finite sum of terms tending to
zero (`tendsto_zdGreen_sub_sub`). -/
theorem tendsto_comparisonFun (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (n : ℕ) (b : Fin 2 → ℤ) :
    Tendsto (comparisonFun n b) cofinite (𝓝 0) := by
  set R := 2 * ‖pn n b‖ + 2 * r₀ with hRdef
  have hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R := fun z hz => norm_le_of_mem_limitShape hz
  have hsum := sum_cellArea hvol hR
  have hF : comparisonFun n b = fun x => n * (zdGreen 2 (x - b) - zdGreen 2 x) -
      ∑ y ∈ cellSites n R, cellArea n b y * (zdGreen 2 (x - y) - zdGreen 2 x) := by
    funext x
    rw [comparisonFun_eq_sum n b x _ (support_cellArea_subset hR)]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    ring
  rw [hF]
  have h1 := (tendsto_zdGreen_sub_sub b).const_mul (n : ℝ)
  have h2 := tendsto_finsetSum (cellSites n R) fun y _ => (tendsto_zdGreen_sub_sub y).const_mul (cellArea n b y)
  simpa using h1.sub h2

/-- Line 490, "The errors in the source terms are `O_η(1)` by the assumption on `x`": for `d ≥ η√n` and `n ≥ 1`,
`K n/d² ≤ (K/η²) √n`. -/
theorem source_term_le {K η d : ℝ} {n : ℕ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hη : 0 < η)
    (hd : η * Real.sqrt n ≤ d) : K * n / d ^ 2 ≤ K / η ^ 2 * Real.sqrt n := by
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hs0 : 0 < Real.sqrt n := by linarith
  have hpos : 0 < η * Real.sqrt n := mul_pos hη hs0
  have hd0 : 0 < d := lt_of_lt_of_le hpos hd
  have h1 : η ^ 2 * n ≤ d ^ 2 := by
    have h5 : η ^ 2 * (n : ℝ) = (η * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [h5]
    exact pow_le_pow_left₀ hpos.le hd 2
  have h3 : 0 ≤ K / η ^ 2 := div_nonneg hK (sq_nonneg η)
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη.ne'
  rw [div_le_iff₀ (pow_pos hd0 2)]
  calc K * n = K / η ^ 2 * (η ^ 2 * n) := by rw [← mul_assoc, div_mul_cancel₀ K hη2]
    _ ≤ K / η ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left h1 h3
    _ = K / η ^ 2 * d ^ 2 * 1 := (mul_one _).symm
    _ ≤ K / η ^ 2 * d ^ 2 * Real.sqrt n := mul_le_mul_of_nonneg_left hs1 (mul_nonneg h3 (sq_nonneg d))
    _ = K / η ^ 2 * Real.sqrt n * d ^ 2 := by ring

/-- Lines 508-510, the choice of `η`: with `2η = e^{-2π|C|}`, the lower bound `(1/2π) log(√n/(1 + r)) - C` of
`eq:ms-source-bound` is nonnegative whenever `r ≤ η√n` and `η√n ≥ 1` ("for large `n`"). -/
theorem source_bound_nonneg {C₂ η r : ℝ} {n : ℕ} (hr0 : 0 ≤ r) (hrη : r ≤ η * Real.sqrt n)
    (hηs : 1 ≤ η * Real.sqrt n) (he : Real.exp (2 * Real.pi * |C₂|) * (2 * η) = 1) :
    0 ≤ 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - C₂ := by
  have hπ := Real.pi_pos
  have h1 : Real.exp (2 * Real.pi * |C₂|) ≤ Real.sqrt n / (1 + r) := by
    rw [le_div_iff₀ (by linarith)]
    have h2 : 1 + r ≤ 2 * η * Real.sqrt n := by linarith
    have h3 : 0 < Real.exp (2 * Real.pi * |C₂|) := Real.exp_pos _
    calc Real.exp (2 * Real.pi * |C₂|) * (1 + r)
        ≤ Real.exp (2 * Real.pi * |C₂|) * (2 * η * Real.sqrt n) := mul_le_mul_of_nonneg_left h2 h3.le
      _ = Real.exp (2 * Real.pi * |C₂|) * (2 * η) * Real.sqrt n := by ring
      _ = Real.sqrt n := by rw [he, one_mul]
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have h3 : |C₂| ≤ 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  linarith [le_abs_self C₂]

/-- Lines 510-511, "`U_{p_n} ≥ 0`": at a lattice site `x` other than the two sources `0, b`, the rescaled point
`x/√n` is neither source `±p_n` of the plane, so `U_{p_n}(x/√n) ≥ 0` (`potentialU_nonneg`, from the hypothesis that
`w_a ≥ 0` away from the sources). -/
theorem potentialU_scaledSite_nonneg
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z)
    {n : ℕ} (hs0 : 0 < Real.sqrt n) {x b : Fin 2 → ℤ} (hx0 : x ≠ 0) (hxb : x ≠ b) :
    0 ≤ potentialU (pn n b) (scaledSite n x) := by
  refine potentialU_nonneg hW ?_ ?_
  · rw [scaledSite_eq]
    refine div_ne_zero (fun h0 => hx0 ?_) (by exact_mod_cast hs0.ne')
    have := norm_latticeToPlane x
    rw [h0, norm_zero] at this
    by_contra hne
    linarith [BallGreens.one_le_zdNorm hne]
  · intro h0
    have := scaledSite_sub_pn n x b
    rw [h0, sub_self, eq_comm, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · have := norm_latticeToPlane (x - b)
      rw [h1, norm_zero] at this
      linarith [BallGreens.one_le_zdNorm (sub_ne_zero.2 hxb)]
    · exact absurd h1 (by exact_mod_cast hs0.ne')

/-- `l.ms-comparison` (iii) (line 472, proof lines 508-513): for a sequence of sites `b_n` with `|p_n| ≤ P`,
there is `C` with `F_n ≥ -C√n` everywhere, for every `n ≥ 1`. Lines 508-510: `η` is chosen so that the lower bound
`eq:ms-source-bound` is nonnegative for `r ≤ η√n` once `η√n ≥ 1`; lines 510-511: elsewhere `eq:ms-comparison` and
`U_{p_n} ≥ 0`; lines 511-513: the finitely many `n` with `η√n < 1`, since each `F_n` tends to zero at infinity
(`tendsto_comparisonFun`) and is therefore bounded below. The choice of `η` is `source_bound_nonneg`, and `U_{p_n} ≥ 0`
at the sites is `potentialU_scaledSite_nonneg`. -/
theorem comparison_lower (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z)
    (P : ℝ) (b : ℕ → Fin 2 → ℤ) (hb : ∀ n, ‖pn n (b n)‖ ≤ P) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ, -(C * Real.sqrt n) ≤ comparisonFun n (b n) x := by
  obtain ⟨C₂, hii⟩ := comparison_near hvol P
  obtain ⟨K₀, K₁, hK₀, hK₁, hi⟩ := comparison_away hvol P
  have hπ := Real.pi_pos
  -- the choice of `η` (lines 508-510)
  have hη0 : 0 < Real.exp (-(2 * Real.pi * |C₂|)) / 2 := by positivity
  set η := Real.exp (-(2 * Real.pi * |C₂|)) / 2 with hη
  have hη1 : η ≤ 1 / 2 := by
    have : Real.exp (-(2 * Real.pi * |C₂|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (abs_nonneg C₂)))
    rw [hη]
    linarith
  have h2η : 2 * η = Real.exp (-(2 * Real.pi * |C₂|)) := by rw [hη]; ring
  have he : Real.exp (2 * Real.pi * |C₂|) * (2 * η) = 1 := by
    rw [h2η, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the finitely many `n` with `η√n < 1` (lines 511-513): each `F_n` is bounded below
  have hbdd : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, -B ≤ comparisonFun n (b n) x := by
    intro n
    obtain ⟨m, hm⟩ := (tendsto_comparisonFun hvol n (b n)).bddBelow_range_of_cofinite
    refine ⟨|m|, abs_nonneg _, fun x => ?_⟩
    have := hm ⟨x, rfl⟩
    linarith [neg_abs_le m]
  choose B hB0 hB using hbdd
  set N := ⌈1 / η ^ 2⌉₊ with hN
  set Bs := ∑ n ∈ Finset.range N, B n with hBs
  set Cfar := 2 * (K₀ / η ^ 2) + K₁ with hCfar
  have hCfar0 : 0 ≤ Cfar := by
    rw [hCfar]
    have : 0 ≤ K₀ / η ^ 2 := div_nonneg hK₀ (sq_nonneg η)
    linarith
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun n _ => hB0 n
  refine ⟨max Cfar Bs, fun n hn x => ?_⟩
  have hs1 : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hs0 : 0 < Real.sqrt n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnN : N ≤ n
  · -- large `n`: `η√n ≥ 1`
    have hηs : 1 ≤ η * Real.sqrt n := by
      have h1 : 1 / η ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnN)
      have h2 : 1 ≤ η ^ 2 * n := by
        rw [div_le_iff₀ (pow_pos hη0 2)] at h1
        linarith
      have h3 : η ^ 2 * n = (η * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact one_le_of_one_le_sq (mul_pos hη0 hs0).le (by rw [← h3]; exact h2)
    by_cases hrη : min (zdNorm x) (zdNorm (x - b n)) ≤ η * Real.sqrt n
    · -- near a source (lines 508-510): (ii) gives `F_n(x) ≥ 0`
      have hrn : min (zdNorm x) (zdNorm (x - b n)) ≤ Real.sqrt n :=
        hrη.trans (mul_le_of_le_one_left hs0.le (by linarith))
      have h := hii n hn (b n) (hb n) x _ rfl hrn
      have hr0 : 0 ≤ min (zdNorm x) (zdNorm (x - b n)) :=
        le_min (BallExit.zdNorm_nonneg _) (BallExit.zdNorm_nonneg _)
      have hpos := source_bound_nonneg hr0 hrη hηs he
      have hF : 0 ≤ comparisonFun n (b n) x := by
        have := hpos.trans h
        rwa [le_div_iff₀ hn0, zero_mul] at this
      have : 0 ≤ max Cfar Bs * Real.sqrt n := mul_nonneg (le_max_of_le_left hCfar0) hs0.le
      linarith
    · -- away from both sources (lines 510-511): (i) and `U_{p_n} ≥ 0`
      push Not at hrη
      have hx1 : η * Real.sqrt n < zdNorm x := lt_of_lt_of_le hrη (min_le_left _ _)
      have hx2 : η * Real.sqrt n < zdNorm (x - b n) := lt_of_lt_of_le hrη (min_le_right _ _)
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zdNorm_zero_eq] at hx1
        linarith [mul_pos hη0 hs0]
      have hxb : x ≠ b n := by
        intro h0
        rw [h0, sub_self, zdNorm_zero_eq] at hx2
        linarith [mul_pos hη0 hs0]
      have h := hi n hn (b n) (hb n) x hx0 hxb
      have hU := potentialU_scaledSite_nonneg hW hs0 hx0 hxb
      have hfar : |comparisonFun n (b n) x - n * potentialU (pn n (b n)) (scaledSite n x)| ≤
          Cfar * Real.sqrt n := by
        refine h.trans ?_
        have h1 := source_term_le hn hK₀ hη0 hx1.le
        have h2 := source_term_le hn hK₀ hη0 hx2.le
        have e : Cfar * Real.sqrt n =
            K₀ / η ^ 2 * Real.sqrt n + K₀ / η ^ 2 * Real.sqrt n + K₁ * Real.sqrt n := by
          rw [hCfar]
          ring
        rw [e]
        linarith
      have hnU : 0 ≤ n * potentialU (pn n (b n)) (scaledSite n x) := mul_nonneg hn0.le hU
      have := (abs_le.1 hfar).1
      have : Cfar * Real.sqrt n ≤ max Cfar Bs * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
      linarith
  · -- the finitely many remaining `n` (lines 511-513)
    push Not at hnN
    have h1 : B n ≤ Bs := Finset.single_le_sum (fun n _ => hB0 n) (Finset.mem_range.2 hnN)
    have h2 : Bs ≤ max Cfar Bs * Real.sqrt n := by
      calc Bs ≤ max Cfar Bs := le_max_right _ _
        _ = max Cfar Bs * 1 := (mul_one _).symm
        _ ≤ max Cfar Bs * Real.sqrt n := mul_le_mul_of_nonneg_left hs1 (le_max_of_le_right hBs0)
    linarith [hB n x]

/-! ### The lemma -/

/-- **`l.ms-comparison`** (65beea4 lines 457-474, proof lines 476-514), in the form of the frozen
`Statement.l_ms_comparison`, from the area and the sign of the potential of `t.ms-oval` (hypotheses `hvol`, `hW`,
the conjuncts of `Statement.t_ms_oval`). The constants are chosen after `p` and `(b_n)`:
the sequence `p_n` converges, so `|p_n| ≤ P` for all `n`. (i) is `comparison_away`, with the source terms at most
`K₀/η²` for `|x|, |x - b_n| ≥ η√n`; (ii) is `comparison_near`; (iii) is `comparison_lower`. -/
theorem ms_comparison (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z) :
    ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
      ∃ C : ℝ,
        (∀ η : ℝ, 0 < η → ∃ Cη : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ,
          η * Real.sqrt n ≤ zdNorm x → η * Real.sqrt n ≤ zdNorm (x - b n) →
            |comparisonFun n (b n) x - n * potentialU (pn n (b n)) (scaledSite n x)| ≤ Cη * Real.sqrt n) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ, ∀ r : ℝ, r = min (zdNorm x) (zdNorm (x - b n)) → r ≤ Real.sqrt n →
          1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - C ≤ comparisonFun n (b n) x / n) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ, -(C * Real.sqrt n) ≤ comparisonFun n (b n) x := by
  intro p b hp
  obtain ⟨P, hP⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hp)
  have hb : ∀ n, ‖pn n (b n)‖ ≤ P := fun n => hP _ ⟨n, rfl⟩
  obtain ⟨Cii, hii⟩ := comparison_near hvol P
  obtain ⟨Ciii, hiii⟩ := comparison_lower hvol hW P b hb
  obtain ⟨K₀, K₁, hK₀, hK₁, hi⟩ := comparison_away hvol P
  refine ⟨max Cii Ciii, fun η hη => ⟨2 * (K₀ / η ^ 2) + K₁, fun n hn x hx1 hx2 => ?_⟩, fun n hn x r hr hrn => ?_,
    fun n hn x => ?_⟩
  · -- (i): the source terms are `O_η(1)` (line 490)
    have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hpos : 0 < η * Real.sqrt n := mul_pos hη hs0
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zdNorm_zero_eq] at hx1
      linarith
    have hxb : x ≠ b n := by
      intro h0
      rw [h0, sub_self, zdNorm_zero_eq] at hx2
      linarith
    refine (hi n hn (b n) (hb n) x hx0 hxb).trans ?_
    have h1 := source_term_le hn hK₀ hη hx1
    have h2 := source_term_le hn hK₀ hη hx2
    have e : (2 * (K₀ / η ^ 2) + K₁) * Real.sqrt n =
        K₀ / η ^ 2 * Real.sqrt n + K₀ / η ^ 2 * Real.sqrt n + K₁ * Real.sqrt n := by ring
    rw [e]
    linarith
  · -- (ii)
    have h := hii n hn (b n) (hb n) x r hr hrn
    have : 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - max Cii Ciii ≤
        1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - Cii := by linarith [le_max_left Cii Ciii]
    linarith
  · -- (iii)
    have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h := hiii n hn x
    have : Ciii * Real.sqrt n ≤ max Cii Ciii * Real.sqrt n := mul_le_mul_of_nonneg_right (le_max_right _ _) hs0
    linarith

end LaplacianGrowth.MultipleSources.Comparison
