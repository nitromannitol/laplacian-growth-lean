import LaplacianGrowth.MultipleSources.ComparisonCells
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The comparison function, part 2: `F_n = n U_{p_n}(·/√n) + O_η(√n)` away from the sources

Lemma `l.ms-comparison` (i) of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 460-465, proof lines
477-493), in the setting of lines 419-440: `p_n = b_n/√n`, `μ_n(y) = |Q_y ∩ √n Ω(p_n)|`, and
`F_n(x) = n \dgreen(x) + n \dgreen(x - b_n) - ∑_y μ_n(y) \dgreen(x - y)` (`comparisonFun`). The cell comparison and
the sums over shells are in `ComparisonCells.lean`; the parts (ii), (iii) are in `Comparison.lean`.

The area of the shape (`|Ω(q)| = 2`, from the conjunct `volume (oval a) = 2` of `t.ms-oval`, being proved in parallel)
is the hypothesis `hvol`, stated with the library objects exactly as in `Statement.t_ms_oval`.

* Line 421, "the sets `Ω(p_n)` lie in a fixed disk": `norm_le_of_mem_limitShape` (`|z| ≤ 2|q| + 2r₀` on `Ω(q)`).
* Line 435, `∑_y μ_n(y) = 2n`: `sum_cellArea` (FILL: `|√n Ω(p_n)| = n |Ω(p_n)| = 2n`, with `|Ω(q)| = 2` from
  `t.ms-oval` read through the rotation and translation of `Ω(q)`, `volume_limitShape`).
* Line 491, "The constants `κ` cancel because the masses agree": `comparisonFun_eq`,
  `F_n(x) = n(\dgreen(x) + κ) + n(\dgreen(x - b_n) + κ) - ∫_{√nΩ(p_n)} 𝒢(x - w) dw - ∑_y E_n(x, y)`, with
  `E_n(x, y)` the error of the cell comparison (`cellError`), whose sum is at most `C√n` (`exists_abs_sum_cellError_le`, lines
  487-489).
* Lines 491-493, "After the change of variables `w = √n z`, the terms involving `log n` cancel for the same reason":
  `mul_cPotential_eq`, `n 𝒢1_{Ω(p_n)}(x/√n) = ∫_{√nΩ(p_n)} 𝒢(x - w) dw + 2n (log n)/(4π)`, and `cGreen_div_sqrt`,
  `𝒢(z/√n) = 𝒢(z) + (log n)/(4π)`.
* Line 490, "The errors in the source terms are `O_η(1)` by the assumption on `x`", and the conclusion
  `eq:ms-comparison`: `comparison_away`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.MultipleSources.Comparison

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### The shapes `Ω(q)`: Borel sets in a fixed disk, of area two -/

/-- The modulus of `q/|q|` is one. -/
theorem norm_div_norm {q : ℂ} (hq : q ≠ 0) : ‖q / (‖q‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 hq)

/-- The rotation `q/|q|` is `e^{i arg q}`. -/
theorem div_norm_eq_exp {q : ℂ} (hq : q ≠ 0) : q / (‖q‖ : ℂ) = Complex.exp ((Complex.arg q : ℂ) * Complex.I) := by
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
  rw [div_eq_iff hn, mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I q).symm

/-- The map `z ↦ q/2 + (q/|q|) z` of the definition of `Ω(q)` (lines 43-44) preserves the Lebesgue measure: it is
the rotation by `e^{i arg q}` followed by a translation. -/
theorem measurePreserving_limitShapeMap {q : ℂ} (hq : q ≠ 0) :
    MeasurePreserving (fun z : ℂ => q / 2 + q / (‖q‖ : ℂ) * z) volume volume := by
  have hrot : MeasurePreserving (rotation (Circle.exp (Complex.arg q))) (volume : Measure ℂ) volume :=
    (rotation (Circle.exp (Complex.arg q))).measurePreserving
  have h := (measurePreserving_add_left (volume : Measure ℂ) (q / 2)).comp hrot
  have e : (fun z : ℂ => q / 2 + q / (‖q‖ : ℂ) * z) =
      (fun x => q / 2 + x) ∘ rotation (Circle.exp (Complex.arg q)) := by
    funext z
    simp only [Function.comp_apply, rotation_apply, Circle.coe_exp, div_norm_eq_exp hq]
  rw [e]
  exact h

/-- The map `z ↦ q/2 + (q/|q|) z` as a homeomorphism of the plane. -/
noncomputable def limitShapeHomeomorph {q : ℂ} (hq : q ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (q / (‖q‖ : ℂ)) (by rw [← norm_ne_zero_iff, norm_div_norm hq]; exact one_ne_zero)).trans
    (Homeomorph.addLeft (q / 2))

/-- `Ω(q)` is a Borel set. -/
theorem measurableSet_limitShape (q : ℂ) : MeasurableSet (limitShape q) := by
  by_cases hq : q = 0
  · rw [limitShape, if_pos hq]
    exact measurableSet_ball
  · rw [limitShape, if_neg hq]
    have e : (fun z : ℂ => q / 2 + q / (‖q‖ : ℂ) * z) '' oval (‖q‖ / 2) =
        (limitShapeHomeomorph hq).symm ⁻¹' oval (‖q‖ / 2) := by
      rw [← Homeomorph.image_eq_preimage_symm]
      rfl
    rw [e]
    exact (limitShapeHomeomorph hq).symm.continuous.measurable (MultipleSources.DomainContinuity.measurableSet_oval _)

/-- FILL (line 435, `∑_y μ_n(y) = 2n`): `Ω(q)` has area two, from the area of `𝒪_a` (the conjunct of `t.ms-oval`)
and the measure preserving rotation and translation of the definition of `Ω(q)` (lines 43-44). -/
theorem volume_limitShape (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (q : ℂ) : volume (limitShape q) = 2 := by
  by_cases hq : q = 0
  · subst hq
    rw [limitShape_zero]
    exact hvol 0 le_rfl
  · have hm := measurePreserving_limitShapeMap hq
    have hinj : Function.Injective (fun z : ℂ => q / 2 + q / (‖q‖ : ℂ) * z) := by
      intro z z' h
      have hu : q / (‖q‖ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, norm_div_norm hq]; exact one_ne_zero
      simpa [hu] using h
    have hms : MeasurableSet (limitShape q) := measurableSet_limitShape q
    rw [limitShape, if_neg hq] at hms ⊢
    rw [← hm.measure_preimage hms.nullMeasurableSet, preimage_image_eq _ hinj]
    exact hvol _ (by positivity)

/-- `𝒪_a` lies in the disk of radius `2(a + r₀)`. -/
theorem norm_le_of_mem_oval {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ oval a) : ‖z‖ ≤ 2 * (a + r₀) := by
  have hr := r₀_pos
  by_cases h : a < r₀
  · rw [oval_of_lt h] at hz
    obtain ⟨r, θ, hr0, hlt, rfl⟩ := hz
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine hlt.le.trans ?_
    calc Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ≤ Real.sqrt ((2 * (a + r₀)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [Real.cos_le_one (2 * θ), sq_nonneg a, mul_nonneg ha hr.le]
      _ = 2 * (a + r₀) := Real.sqrt_sq (by positivity)
  · rw [oval_of_le (not_lt.1 h)] at hz
    have hc : ∀ c : ℂ, ‖c‖ = a → z ∈ ball c r₀ → ‖z‖ ≤ 2 * (a + r₀) := by
      intro c hc hzc
      rw [mem_ball, dist_eq_norm] at hzc
      have := norm_le_insert' z c
      linarith
    rcases hz with hz | hz
    · exact hc _ (by simp [abs_of_nonneg ha]) hz
    · exact hc _ (by simp [abs_of_nonneg ha]) hz

/-- Line 421, "the sets `Ω(p_n)` lie in a fixed disk": `Ω(q)` lies in the disk of radius `2|q| + 2r₀`. -/
theorem norm_le_of_mem_limitShape {q z : ℂ} (hz : z ∈ limitShape q) : ‖z‖ ≤ 2 * ‖q‖ + 2 * r₀ := by
  have hr := r₀_pos
  by_cases hq : q = 0
  · rw [limitShape, if_pos hq, mem_ball, dist_zero_right] at hz
    rw [hq, norm_zero]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  · rw [limitShape, if_neg hq] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 := norm_le_of_mem_oval (by positivity) hw
    calc ‖q / 2 + q / (‖q‖ : ℂ) * w‖ ≤ ‖q / 2‖ + ‖q / (‖q‖ : ℂ) * w‖ := norm_add_le _ _
      _ = ‖q‖ / 2 + ‖w‖ := by rw [norm_mul, norm_div_norm hq, one_mul, norm_div]; simp
      _ ≤ 2 * ‖q‖ + 2 * r₀ := by nlinarith [norm_nonneg q]

/-! ### The scaled shape `√n Ω(p_n)` and its cells -/

/-- `x/√n` is `x` divided by `√n` in `ℂ`. -/
theorem scaledSite_eq (n : ℕ) (x : Fin 2 → ℤ) : scaledSite n x = latticeToPlane x / (Real.sqrt n : ℂ) := rfl

/-- `x/√n - p_n = (x - b_n)/√n`. -/
theorem scaledSite_sub_pn (n : ℕ) (x b : Fin 2 → ℤ) :
    scaledSite n x - pn n b = latticeToPlane (x - b) / (Real.sqrt n : ℂ) := by
  rw [pn, scaledSite, scaledSite, latticeToPlane_sub, sub_div]

/-- The shape `√n Ω(p_n)` is a Borel set. -/
theorem measurableSet_scaledShape (n : ℕ) (b : Fin 2 → ℤ) :
    MeasurableSet (Real.sqrt n • limitShape (pn n b)) :=
  (measurableSet_limitShape _).const_smul₀ _

/-- `|√n Ω(p_n)| = 2n` (FILL, the scaling of the area in the plane). -/
theorem volume_scaledShape (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (n : ℕ) (b : Fin 2 → ℤ) :
    volume (Real.sqrt n • limitShape (pn n b)) = ENNReal.ofReal (2 * n) := by
  rw [Measure.addHaar_smul, volume_limitShape hvol, Complex.finrank_real_complex,
    Real.sq_sqrt (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg n), mul_comm, ENNReal.ofReal_mul (by norm_num)]
  simp

/-- `|√n Ω(p_n)| = 2n`, as a real number. -/
theorem volume_real_scaledShape (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (n : ℕ) (b : Fin 2 → ℤ) :
    (volume (Real.sqrt n • limitShape (pn n b))).toReal = 2 * n := by
  rw [volume_scaledShape hvol, ENNReal.toReal_ofReal (by positivity)]

/-- If `Ω(p_n)` lies in the disk of radius `R`, then `√n Ω(p_n)` lies in the disk of radius `√n R`. -/
theorem norm_le_of_mem_scaledShape {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R)
    {w : ℂ} (hw : w ∈ Real.sqrt n • limitShape (pn n b)) : ‖w‖ ≤ Real.sqrt n * R := by
  obtain ⟨z, hz, rfl⟩ := hw
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hR z hz) (Real.sqrt_nonneg _)

/-- The sites `|y| < √n R + 2`, a finite set containing every site whose cell meets `√n Ω(p_n)` when `Ω(p_n)` lies
in the disk of radius `R` (line 487, "the cells in a disk of radius `C√n`"). -/
noncomputable def cellSites (n : ℕ) (R : ℝ) : Finset (Fin 2 → ℤ) :=
  (PolynomialGrowth.finite_zdBall (d := 2) (Real.sqrt n * R + 2)).toFinset

theorem mem_cellSites {n : ℕ} {R : ℝ} {y : Fin 2 → ℤ} : y ∈ cellSites n R ↔ zdNorm y < Real.sqrt n * R + 2 := by
  rw [cellSites, Set.Finite.mem_toFinset]
  rfl

/-- A site whose cell meets a set of points of modulus at most `ρ` has `|y| ≤ ρ + 1`. -/
theorem zdNorm_le_of_mem_cell {y : Fin 2 → ℤ} {w : ℂ} (hw : w ∈ cell y) : zdNorm y ≤ ‖w‖ + 1 := by
  rw [← norm_latticeToPlane]
  have h1 := norm_sub_le_one_of_mem_cell hw
  have h2 := norm_le_insert' (latticeToPlane y) w
  rw [norm_sub_rev] at h1
  linarith

/-- The cells of `cellSites n R` cover `√n Ω(p_n)`. -/
theorem scaledShape_subset_cells {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) :
    Real.sqrt n • limitShape (pn n b) ⊆ ⋃ y ∈ cellSites n R, cell y := by
  intro w hw
  refine mem_iUnion₂.2 ⟨_, ?_, mem_cell_floor w⟩
  rw [mem_cellSites]
  have := zdNorm_le_of_mem_cell (mem_cell_floor w)
  have := norm_le_of_mem_scaledShape hR hw
  linarith

/-- `μ_n` vanishes off `cellSites n R`. -/
theorem support_cellArea_subset {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) :
    Function.support (cellArea n b) ⊆ cellSites n R := by
  intro y hy
  have hne : volume (cell y ∩ (Real.sqrt n • limitShape (pn n b))) ≠ 0 := fun h => hy (by simp [cellArea, h])
  obtain ⟨w, hw1, hw2⟩ := nonempty_of_measure_ne_zero hne
  rw [Finset.mem_coe, mem_cellSites]
  have := zdNorm_le_of_mem_cell hw1
  have := norm_le_of_mem_scaledShape hR hw2
  linarith

/-- Line 435, `∑_y μ_n(y) = 2n` (FILL: the cells cover `√n Ω(p_n)`, of area `2n`). -/
theorem sum_cellArea (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ}
    (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) : ∑ y ∈ cellSites n R, cellArea n b y = 2 * n := by
  rw [← volume_real_scaledShape hvol n b]
  exact sum_volume_cell_inter (measurableSet_scaledShape n b)
    (by rw [volume_scaledShape hvol]; exact ENNReal.ofReal_ne_top) (scaledShape_subset_cells hR)

/-! ### The cancellation of `κ` (line 491) -/

/-- The error of the cell comparison (lines 481-483): `E_n(x, y) = μ_n(y)(\dgreen(x - y) + κ) - ∫_{Q_y ∩ √nΩ(p_n)}
𝒢(x - w) dw`. -/
noncomputable def cellError (n : ℕ) (b x y : Fin 2 → ℤ) : ℝ :=
  cellArea n b y * (zdGreen 2 (x - y) + potentialKappa) -
    ∫ w in cell y ∩ (Real.sqrt n • limitShape (pn n b)), cGreen (latticeToPlane x - w)

/-- `𝒢(x - ·)` is integrable on `√n Ω(p_n)`. -/
theorem integrableOn_scaledShape {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R)
    (c : ℂ) : IntegrableOn (fun w => cGreen (c - w)) (Real.sqrt n • limitShape (pn n b)) := by
  refine (PotentialC1.integrableOn_comp_sub_ball (PotentialC1.integrableOn_ball_cGreen
    (‖c‖ + Real.sqrt n * R + 1))).mono_set fun w hw => ?_
  rw [mem_ball, dist_eq_norm]
  have h1 := norm_le_of_mem_scaledShape hR hw
  have h2 := norm_sub_le w c
  linarith

/-- Line 491, "The constants `κ` cancel because the masses agree": for every site `x`,
`F_n(x) = n(\dgreen(x) + κ) + n(\dgreen(x - b_n) + κ) - ∫_{√nΩ(p_n)} 𝒢(x - w) dw - ∑_y E_n(x, y)`, from
`∑_y μ_n(y) = 2n` and the additivity of the integral over the cells. -/
theorem comparisonFun_eq (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) {n : ℕ} {b : Fin 2 → ℤ} {R : ℝ}
    (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) (x : Fin 2 → ℤ) :
    comparisonFun n b x = n * (zdGreen 2 x + potentialKappa) + n * (zdGreen 2 (x - b) + potentialKappa) -
      (∫ w in Real.sqrt n • limitShape (pn n b), cGreen (latticeToPlane x - w)) -
      ∑ y ∈ cellSites n R, cellError n b x y := by
  rw [comparisonFun_eq_sum n b x _ (support_cellArea_subset hR)]
  have hsum := sum_cellArea hvol hR
  have hint := sum_setIntegral_cell (measurableSet_scaledShape n b) (scaledShape_subset_cells hR)
    (integrableOn_scaledShape hR (latticeToPlane x))
  have e : ∑ y ∈ cellSites n R, cellArea n b y * zdGreen 2 (x - y) =
      ∑ y ∈ cellSites n R, cellError n b x y +
        ∑ y ∈ cellSites n R, (∫ w in cell y ∩ (Real.sqrt n • limitShape (pn n b)), cGreen (latticeToPlane x - w)) -
        potentialKappa * ∑ y ∈ cellSites n R, cellArea n b y := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cellError]
    ring
  rw [e, hint, hsum]
  ring

/-- Lines 487-489: the sum of the errors of the cell comparison is at most `24 π C (R + 2) √n`, uniformly in `x`
(`exists_cell_comparison` and `sum_inv_one_add_le` over the sites of the disk of radius `√n R + 2`). -/
theorem exists_abs_sum_cellError_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (b : Fin 2 → ℤ) (R : ℝ), 0 ≤ R → ∀ x : Fin 2 → ℤ,
      |∑ y ∈ cellSites n R, cellError n b x y| ≤ C * (R + 2) * Real.sqrt n := by
  obtain ⟨C₃, hC₃, hcell⟩ := exists_cell_comparison
  refine ⟨24 * Real.pi * C₃, by positivity, fun n hn b R hR x => ?_⟩
  have hs : 1 ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hρ : 1 ≤ Real.sqrt n * R + 2 := by nlinarith [Real.sqrt_nonneg n]
  calc |∑ y ∈ cellSites n R, cellError n b x y| ≤ ∑ y ∈ cellSites n R, |cellError n b x y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ cellSites n R, C₃ * (1 / (1 + zdNorm (x - y))) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_one_div]
        exact hcell _ (measurableSet_scaledShape n b) x y
    _ = C₃ * ∑ y ∈ cellSites n R, 1 / (1 + zdNorm (x - y)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C₃ * (24 * Real.pi * (Real.sqrt n * R + 2)) :=
        mul_le_mul_of_nonneg_left (sum_inv_one_add_le hρ (fun y hy => (mem_cellSites.1 hy).le) x) hC₃
    _ ≤ 24 * Real.pi * C₃ * (R + 2) * Real.sqrt n := by
        have : Real.sqrt n * R + 2 ≤ (R + 2) * Real.sqrt n := by nlinarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ C₃ * (24 * Real.pi))
        nlinarith

/-! ### The change of variables `w = √n z` and the cancellation of `log n` (lines 491-493) -/

/-- `𝒢(z/√n) = 𝒢(z) + (log n)/(4π)` for `z ≠ 0` and `n ≥ 1`. -/
theorem cGreen_div_sqrt {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    cGreen (z / (Real.sqrt n : ℂ)) = cGreen z + Real.log n / (4 * Real.pi) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [cGreen_apply, cGreen_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Real.log_div (norm_ne_zero_iff.2 hz) hs.ne', Real.log_sqrt (Nat.cast_nonneg n)]
  have := Real.pi_pos
  field_simp
  ring

/-- Lines 491-493: the change of variables `w = √n z` and the area `|√n Ω(p_n)| = 2n` give
`n 𝒢1_{Ω(p_n)}(x/√n) = ∫_{√nΩ(p_n)} 𝒢(x - w) dw + 2n (log n)/(4π)`. -/
theorem mul_cPotential_eq (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) {n : ℕ} (hn : 1 ≤ n) {b : Fin 2 → ℤ}
    {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) (x : Fin 2 → ℤ) :
    n * cPotential ((limitShape (pn n b)).indicator fun _ => (1 : ℝ)) (scaledSite n x) =
      (∫ w in Real.sqrt n • limitShape (pn n b), cGreen (latticeToPlane x - w)) +
        2 * n * (Real.log n / (4 * Real.pi)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hSlt : volume (Real.sqrt n • limitShape (pn n b)) < ∞ := by
    rw [volume_scaledShape hvol]
    exact ENNReal.ofReal_lt_top
  set h : ℂ → ℝ := fun z => cGreen (scaledSite n x - z) * (limitShape (pn n b)).indicator (fun _ => (1 : ℝ)) z
    with hh
  -- the change of variables `z = w/√n`
  have hcv := Measure.integral_comp_smul (volume : Measure ℂ) h (Real.sqrt n)⁻¹
  rw [Complex.finrank_real_complex, inv_pow, inv_inv, Real.sq_sqrt (Nat.cast_nonneg n),
    abs_of_nonneg (Nat.cast_nonneg n), smul_eq_mul] at hcv
  have hpt : ∀ w : ℂ, h ((Real.sqrt n)⁻¹ • w) =
      (Real.sqrt n • limitShape (pn n b)).indicator
        (fun w => cGreen ((latticeToPlane x - w) / (Real.sqrt n : ℂ))) w := by
    intro w
    have hmem : w ∈ Real.sqrt n • limitShape (pn n b) ↔ (Real.sqrt n)⁻¹ • w ∈ limitShape (pn n b) :=
      mem_smul_set_iff_inv_smul_mem₀ hs.ne' _ w
    have e : scaledSite n x - (Real.sqrt n)⁻¹ • w = (latticeToPlane x - w) / (Real.sqrt n : ℂ) := by
      rw [scaledSite_eq, Complex.real_smul, Complex.ofReal_inv]
      field_simp
    by_cases hw : w ∈ Real.sqrt n • limitShape (pn n b)
    · rw [hh]
      simp only
      rw [indicator_of_mem (hmem.1 hw), indicator_of_mem hw, e, mul_one]
    · rw [hh]
      simp only
      rw [indicator_of_notMem (fun h' => hw (hmem.2 h')), indicator_of_notMem hw, mul_zero]
  simp_rw [hpt] at hcv
  rw [integral_indicator (measurableSet_scaledShape n b)] at hcv
  rw [cPotential_apply, ← hcv]
  -- `𝒢((x - w)/√n) = 𝒢(x - w) + (log n)/(4π)` for `w ≠ x`
  have hae : ∀ᵐ w ∂(volume.restrict (Real.sqrt n • limitShape (pn n b))),
      cGreen ((latticeToPlane x - w) / (Real.sqrt n : ℂ)) =
        cGreen (latticeToPlane x - w) + Real.log n / (4 * Real.pi) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (latticeToPlane x))] with w hw
    rw [mem_compl_singleton_iff] at hw
    exact cGreen_div_sqrt hn (sub_ne_zero.2 (Ne.symm hw))
  rw [integral_congr_ae hae, integral_add (integrableOn_scaledShape hR _) (integrableOn_const hSlt.ne),
    setIntegral_const, smul_eq_mul, measureReal_def, volume_real_scaledShape hvol]

/-! ### Part (i) -/

/-- `U_{p_n}(x/√n)` at a site `x ≠ 0, b_n`, after the change of variables: `n U_{p_n}(x/√n) = n 𝒢(x) + n 𝒢(x - b_n)
- ∫_{√nΩ(p_n)} 𝒢(x - w) dw` (lines 491-493: the terms `(log n)/(4π)` cancel because the masses agree). -/
theorem mul_potentialU_eq (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) {n : ℕ} (hn : 1 ≤ n) {b : Fin 2 → ℤ}
    {R : ℝ} (hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R) {x : Fin 2 → ℤ} (hx0 : x ≠ 0) (hxb : x ≠ b) :
    n * potentialU (pn n b) (scaledSite n x) = n * cGreen (latticeToPlane x) +
      n * cGreen (latticeToPlane (x - b)) - ∫ w in Real.sqrt n • limitShape (pn n b), cGreen (latticeToPlane x - w) := by
  have hι : ∀ v : Fin 2 → ℤ, v ≠ 0 → latticeToPlane v ≠ 0 := by
    intro v hv h0
    have := norm_latticeToPlane v
    rw [h0, norm_zero] at this
    exact absurd (BallGreens.one_le_zdNorm hv) (by rw [← this]; norm_num)
  have hc := mul_cPotential_eq hvol hn hR x
  rw [potentialU, scaledSite_sub_pn, scaledSite_eq, cGreen_div_sqrt hn (hι x hx0),
    cGreen_div_sqrt hn (hι _ (sub_ne_zero.2 hxb)), ← scaledSite_eq]
  rw [mul_sub, hc]
  ring

/-- `l.ms-comparison` (i), `eq:ms-comparison` (lines 460-465, proof lines 477-493): with `|p_n| ≤ P`, for `n ≥ 1` and
every site `x ≠ 0, b_n`, `|F_n(x) - n U_{p_n}(x/√n)| ≤ K₀ n |x|^{-2} + K₀ n |x - b_n|^{-2} + K₁ √n`: the source
terms (line 490, `eq:dggreen-asymp`) and the sum of the cell errors (lines 487-489). For `|x|, |x - b_n| ≥ η√n` the
source terms are at most `K₀/η²` each, "`O_η(1)` by the assumption on `x`". -/
theorem comparison_away (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2) (P : ℝ) :
    ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ b : Fin 2 → ℤ, ‖pn n b‖ ≤ P → ∀ x : Fin 2 → ℤ, x ≠ 0 →
      x ≠ b → |comparisonFun n b x - n * potentialU (pn n b) (scaledSite n x)| ≤
        K₀ * n / zdNorm x ^ 2 + K₀ * n / zdNorm (x - b) ^ 2 + K₁ * Real.sqrt n := by
  obtain ⟨C₁, hC₁, hasym⟩ := exists_abs_zdGreen_add_kappa_sub_le
  obtain ⟨C, hC, herr⟩ := exists_abs_sum_cellError_le
  set R := 2 * |P| + 2 * r₀ with hRdef
  have hR0 : 0 ≤ R := by have := r₀_pos; positivity
  refine ⟨C₁, C * (R + 2), hC₁, by positivity, fun n hn b hb x hx0 hxb => ?_⟩
  have hR : ∀ z ∈ limitShape (pn n b), ‖z‖ ≤ R := by
    intro z hz
    have := norm_le_of_mem_limitShape hz
    have := le_abs_self P
    linarith
  rw [comparisonFun_eq hvol hR x, mul_potentialU_eq hvol hn hR hx0 hxb]
  have h1 := hasym x hx0
  have h2 := hasym (x - b) (sub_ne_zero.2 hxb)
  have h3 := herr n hn b R hR0 x
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : n * (zdGreen 2 x + potentialKappa) + n * (zdGreen 2 (x - b) + potentialKappa) -
      (∫ w in Real.sqrt n • limitShape (pn n b), cGreen (latticeToPlane x - w)) -
      ∑ y ∈ cellSites n R, cellError n b x y -
      (n * cGreen (latticeToPlane x) + n * cGreen (latticeToPlane (x - b)) -
        ∫ w in Real.sqrt n • limitShape (pn n b), cGreen (latticeToPlane x - w)) =
      n * (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)) +
        n * (zdGreen 2 (x - b) + potentialKappa - cGreen (latticeToPlane (x - b))) -
        ∑ y ∈ cellSites n R, cellError n b x y := by ring
  rw [e]
  have h1' : |n * (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x))| ≤ C₁ * n / zdNorm x ^ 2 := by
    rw [abs_mul, abs_of_nonneg hn0]
    calc (n : ℝ) * |zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)| ≤ n * (C₁ / zdNorm x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hn0
      _ = C₁ * n / zdNorm x ^ 2 := by ring
  have h2' : |n * (zdGreen 2 (x - b) + potentialKappa - cGreen (latticeToPlane (x - b)))| ≤
      C₁ * n / zdNorm (x - b) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hn0]
    calc (n : ℝ) * |zdGreen 2 (x - b) + potentialKappa - cGreen (latticeToPlane (x - b))| ≤
          n * (C₁ / zdNorm (x - b) ^ 2) := mul_le_mul_of_nonneg_left h2 hn0
      _ = C₁ * n / zdNorm (x - b) ^ 2 := by ring
  calc |n * (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x)) +
        n * (zdGreen 2 (x - b) + potentialKappa - cGreen (latticeToPlane (x - b))) -
        ∑ y ∈ cellSites n R, cellError n b x y|
      ≤ |n * (zdGreen 2 x + potentialKappa - cGreen (latticeToPlane x))| +
        |n * (zdGreen 2 (x - b) + potentialKappa - cGreen (latticeToPlane (x - b)))| +
        |∑ y ∈ cellSites n R, cellError n b x y| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C₁ * n / zdNorm x ^ 2 + C₁ * n / zdNorm (x - b) ^ 2 + C * (R + 2) * Real.sqrt n :=
        add_le_add (add_le_add h1' h2') h3

end LaplacianGrowth.MultipleSources.Comparison
