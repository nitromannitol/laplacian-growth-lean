import LaplacianGrowth.MultipleSources.PotentialC1
import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.PotentialKernel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The comparison function, part 1: the cell comparison and the sums over shells

Lemma `l.ms-comparison` of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 457-474, proof lines
476-514). This file holds the first step of the proof of (i), lines 478-489: the comparison of a cell `Q_y` with the
lattice Green function, and the sum of the errors over the cells. The parts (i), (ii), (iii) are in
`ComparisonAway.lean` and `Comparison.lean`.

Notation: `\dgreen` is `zdGreen 2` (`= -a`, the book's `\dgreen`), `𝒢` is `cGreen` on `ℂ = ℝ²`, `κ` is `potentialKappa`,
a site `y ∈ ℤ²` is the point `latticeToPlane y` of `ℂ`, and `|y| = zdNorm y`. The cell is `Q_y = cell y` (line 431).

* Lines 424-425, `\dgreen(w) = 𝒢(w) - κ + O(|w|^{-2})` for `w ≠ 0` by `eq:dggreen-asymp`:
  `exists_abs_zdGreen_add_kappa_sub_le`. The library form of `t.greenasymp` (`GreenAsymptotics.greenasymp_two`) gives
  the bound for `|w| ≥ R`; FILL (sentence of an earlier version of the book, not in `65beea4`, "after enlarging the
  implied constants, since only finitely many sites remain"; FILL of `chapter-divisible-zd-scaling.tex`, lines 73-83): the finitely many sites `0 < |w| < R`.
* Line 479, `|∇𝒢(z)| = (2π|z|)⁻¹` (`PotentialC1.norm_fderiv_cGreen`), used through the mean value inequality on a
  disk away from the singularity: `abs_cGreen_sub_le`.
* Lines 478-485, the cell comparison for `|x - y| ≥ 2`, and lines 486-487, "after increasing `C`, the same bound holds
  for `|x - y| < 2`, by integrability of the logarithm": `exists_cell_comparison`.
* Lines 487-489, the sum over the cells in a disk of radius `ρ`: `sum_inv_one_add_le` (`≤ 24 π ρ` uniformly in `x`),
  by the shells of integer radii `j` about `x` (`card_shell_le`, FILL: "each containing `O(j + 1)` sites", by the area
  of the disjoint cells of the sites of the shell) for `|x| ≤ 2ρ`, and for `|x| > 2ρ` by the number of sites of the disk
  (`card_disk_le`, FILL, the same area count) and the denominators `≥ |x|/2`.
* Facts on the cells used here and in the next files (FILL, the book uses them silently): the cells are measurable,
  pairwise disjoint, cover the plane, and lie within distance `1` of their site; the cell integrals add up to the
  integral over a set covered by finitely many cells (`sum_setIntegral_cell`, `sum_volume_cell_inter`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.MultipleSources.Comparison

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### The asymptotics of `\dgreen` at every site `w ≠ 0` (lines 424-425) -/

/-- The embedding `ℤ² ⊂ ℂ` is additive on differences. -/
theorem latticeToPlane_sub (x y : Fin 2 → ℤ) : latticeToPlane (x - y) = latticeToPlane x - latticeToPlane y := by
  simp only [latticeToPlane, Pi.sub_apply, Int.cast_sub]
  ring

/-- `|x - y|` is the distance of the points `x` and `y` of `ℂ`. -/
theorem zdNorm_sub_eq (x y : Fin 2 → ℤ) : zdNorm (x - y) = ‖latticeToPlane x - latticeToPlane y‖ := by
  rw [← norm_latticeToPlane, latticeToPlane_sub]

/-- `eq:dggreen-asymp` (lines 424-425) at every site `w ≠ 0`: `|\dgreen(w) + κ - 𝒢(w)| ≤ C |w|^{-2}`. From the library
form of `t.greenasymp` (`GreenAsymptotics.greenasymp_two`, the bound for `|w| ≥ R`); FILL
(sentence of an earlier version of the book, not in `65beea4`, "after enlarging the implied constants, since only finitely
many sites remain"; FILL of `chapter-divisible-zd-scaling.tex`, lines 73-83): the sites `|w| < R` form a finite set (`PolynomialGrowth.finite_zdBall`). -/
theorem exists_abs_zdGreen_add_kappa_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Fin 2 → ℤ, w ≠ 0 →
      |zdGreen 2 w + potentialKappa - cGreen (latticeToPlane w)| ≤ C / zdNorm w ^ 2 := by
  obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_two
  set f : (Fin 2 → ℤ) → ℝ := fun w =>
    |zdGreen 2 w + potentialKappa - cGreen (latticeToPlane w)| * zdNorm w ^ 2 with hf
  obtain ⟨B, hB⟩ : BddAbove (f '' zdBall 2 R) := ((PolynomialGrowth.finite_zdBall R).image f).bddAbove
  refine ⟨max |C| B, le_max_of_le_left (abs_nonneg _), fun w hw => ?_⟩
  have hn : 0 < zdNorm w := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hw)
  rw [le_div_iff₀ (by positivity)]
  by_cases hR : R ≤ zdNorm w
  · have hw' := h w hR
    have key : zdGreen 2 w + potentialKappa - cGreen (latticeToPlane w) =
        -potentialKernel 2 w - (-(1 / (2 * Real.pi)) * Real.log (zdNorm w) - potentialKappa) := by
      rw [cGreen_apply, norm_latticeToPlane, BallGreens.zdGreen_two]
      ring
    rw [key]
    calc |-potentialKernel 2 w - (-(1 / (2 * Real.pi)) * Real.log (zdNorm w) - potentialKappa)| * zdNorm w ^ 2
        ≤ C * zdNorm w ^ (-(2 : ℝ)) * zdNorm w ^ 2 := mul_le_mul_of_nonneg_right hw' (by positivity)
      _ = C := by
        rw [Real.rpow_neg hn.le, Real.rpow_two, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ max |C| B := (le_abs_self C).trans (le_max_left _ _)
  · exact (hB ⟨w, not_le.1 hR, rfl⟩).trans (le_max_right _ _)

/-- The value at the origin: `\dgreen(0) = -a(0) = 0`. -/
theorem zdGreen_zero : zdGreen 2 0 = 0 := by
  rw [BallGreens.zdGreen_two, PotentialKernel.potentialKernel_zero, neg_zero]

/-! ### The gradient bound `|∇𝒢(z)| = (2π|z|)⁻¹` along a segment (line 479) -/

/-- The mean value inequality with `|∇𝒢(z)| = (2π|z|)⁻¹` (line 479, `PotentialC1.norm_fderiv_cGreen`): on the disk of
radius `|u|/2` about `u ≠ 0` every point has modulus at least `|u|/2`, so `|𝒢(v) - 𝒢(u)| ≤ |v - u|/(π|u|)` for
`|v - u| ≤ |u|/2`. -/
theorem abs_cGreen_sub_le {u v : ℂ} (hu : u ≠ 0) (h : ‖v - u‖ ≤ ‖u‖ / 2) :
    |cGreen v - cGreen u| ≤ ‖v - u‖ / (Real.pi * ‖u‖) := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hz : ∀ z ∈ closedBall u (‖u‖ / 2), ‖u‖ / 2 ≤ ‖z‖ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_norm_le u z
    rw [norm_sub_rev] at this
    linarith
  have hd : ∀ z ∈ closedBall u (‖u‖ / 2), DifferentiableAt ℝ cGreen z := fun z hz' =>
    PotentialC1.differentiableAt_cGreen (norm_pos_iff.1 (by linarith [hz z hz']))
  have hb : ∀ z ∈ closedBall u (‖u‖ / 2), ‖fderiv ℝ cGreen z‖ ≤ 1 / (Real.pi * ‖u‖) := by
    intro z hz'
    rw [PotentialC1.norm_fderiv_cGreen, one_div]
    have h1 := hz z hz'
    apply inv_anti₀ (by positivity)
    nlinarith [Real.pi_pos]
  have hmv := (convex_closedBall u (‖u‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hd hb
    (mem_closedBall_self (by positivity)) (by rw [mem_closedBall, dist_eq_norm]; exact h)
  rw [Real.norm_eq_abs] at hmv
  calc |cGreen v - cGreen u| ≤ 1 / (Real.pi * ‖u‖) * ‖v - u‖ := hmv
    _ = ‖v - u‖ / (Real.pi * ‖u‖) := by ring

/-! ### The cells `Q_y` (line 431) -/

/-- The cell `Q_y` is a Borel set. -/
theorem measurableSet_cell (y : Fin 2 → ℤ) : MeasurableSet (cell y) := by
  have h1 : Measurable fun z : ℂ => (z - latticeToPlane y).re :=
    (Complex.continuous_re.comp (continuous_sub_right _)).measurable
  have h2 : Measurable fun z : ℂ => (z - latticeToPlane y).im :=
    (Complex.continuous_im.comp (continuous_sub_right _)).measurable
  exact (h1 measurableSet_Ico).inter (h2 measurableSet_Ico)

/-- Every point of the cell `Q_y` is within distance `1` of `y`. -/
theorem norm_sub_le_one_of_mem_cell {y : Fin 2 → ℤ} {w : ℂ} (hw : w ∈ cell y) : ‖w - latticeToPlane y‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  calc ‖w - latticeToPlane y‖ ≤ |(w - latticeToPlane y).re| + |(w - latticeToPlane y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_le.2 ⟨h1, h2.le⟩) (abs_le.2 ⟨h3, h4.le⟩)
    _ = 1 := by norm_num

/-- Two integers whose half-open unit intervals about them meet are equal. -/
theorem int_eq_of_mem_Ico {a b : ℤ} {t : ℝ} (ha : t ∈ Ico ((a : ℝ) - 1 / 2) (a + 1 / 2))
    (hb : t ∈ Ico ((b : ℝ) - 1 / 2) (b + 1 / 2)) : a = b := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  have h5 : ((a - b : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h6 : ((b - a : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h7 : a - b < 1 := by exact_mod_cast h5
  have h8 : b - a < 1 := by exact_mod_cast h6
  omega

/-- The cells of distinct sites are disjoint. -/
theorem disjoint_cell {y y' : Fin 2 → ℤ} (h : y ≠ y') : Disjoint (cell y) (cell y') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_cell_iff] at hz hz'
  apply h
  funext i
  fin_cases i
  · exact int_eq_of_mem_Ico hz.1 hz'.1
  · exact int_eq_of_mem_Ico hz.2 hz'.2

/-- Every point `z` of the plane lies in a cell, that of the site `(⌊Re z + 1/2⌋, ⌊Im z + 1/2⌋)`. -/
theorem mem_cell_floor (z : ℂ) : z ∈ cell ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] := by
  rw [mem_cell_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Int.floor_le (z.re + 1 / 2)
  have h2 := Int.lt_floor_add_one (z.re + 1 / 2)
  have h3 := Int.floor_le (z.im + 1 / 2)
  have h4 := Int.lt_floor_add_one (z.im + 1 / 2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A finite set of sites whose cells lie in `A` has at most `|A|` elements (the cells are disjoint of area one). -/
theorem card_le_volume {T : Finset (Fin 2 → ℤ)} {A : Set ℂ} (h : ∀ y ∈ T, cell y ⊆ A) :
    (T.card : ℝ≥0∞) ≤ volume A := by
  calc (T.card : ℝ≥0∞) = ∑ y ∈ T, volume (cell y) := by simp [volume_cell]
    _ = volume (⋃ y ∈ T, cell y) :=
        (measure_biUnion_finset (fun y _ y' _ hyy' => disjoint_cell hyy') (fun y _ => measurableSet_cell y)).symm
    _ ≤ volume A := measure_mono (iUnion₂_subset h)

/-- The area of a disk of `ℂ`, as a real number: `|𝔹(c, r)| = π r²`. -/
theorem volume_real_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball c r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- A finite set of sites whose cells lie in a set `A` of finite area has at most `|A|` elements, as real numbers. -/
theorem card_le_volume_real {T : Finset (Fin 2 → ℤ)} {A : Set ℂ} (hA : volume A ≠ ∞) (h : ∀ y ∈ T, cell y ⊆ A) :
    (T.card : ℝ) ≤ volume.real A := by
  rw [measureReal_def]
  have := ENNReal.toReal_mono hA (card_le_volume h)
  simpa using this

/-! ### The number of sites in a shell and in a disk (line 487) -/

/-- Line 487, "shells of integer radii `j` about `x`, each containing `O(j + 1)` sites" (FILL): a set of sites `y` with
`j ≤ |x - y| < j + 1` has at most `6π(j + 1)` elements. The cells of these sites are disjoint of area one and lie in the
annulus `j - 1 ≤ |w - x| < j + 2`, of area `π(6j + 3)` (for `j ≥ 1`; the disk of radius `2` for `j = 0`). -/
theorem card_shell_le (x : Fin 2 → ℤ) (j : ℕ) {T : Finset (Fin 2 → ℤ)}
    (hT : ∀ y ∈ T, (j : ℝ) ≤ zdNorm (x - y) ∧ zdNorm (x - y) < j + 1) :
    (T.card : ℝ) ≤ 6 * Real.pi * (j + 1) := by
  have hπ := Real.pi_pos
  -- every point of the cell of a site of the shell is at distance in `[j - 1, j + 2)` from `x`
  have hcell : ∀ y ∈ T, ∀ w ∈ cell y, (j : ℝ) - 1 ≤ ‖w - latticeToPlane x‖ ∧ ‖w - latticeToPlane x‖ < j + 2 := by
    intro y hy w hw
    have h1 := norm_sub_le_one_of_mem_cell hw
    have h2 := hT y hy
    rw [zdNorm_sub_eq] at h2
    have e : w - latticeToPlane x = (w - latticeToPlane y) - (latticeToPlane x - latticeToPlane y) := by ring
    have h3 := norm_sub_le (w - latticeToPlane y) (latticeToPlane x - latticeToPlane y)
    have h4 := norm_sub_norm_le (latticeToPlane x - latticeToPlane y) (w - latticeToPlane y)
    have e2 : latticeToPlane x - latticeToPlane y - (w - latticeToPlane y) = -(w - latticeToPlane x) := by ring
    rw [e2, norm_neg] at h4
    rw [e]
    constructor
    · rw [← e]; linarith
    · linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hsub : ∀ y ∈ T, cell y ⊆ ball (latticeToPlane x) 2 := by
      intro y hy w hw
      rw [mem_ball, dist_eq_norm]
      have := (hcell y hy w hw).2
      push_cast at this
      linarith
    have h := card_le_volume_real measure_ball_lt_top.ne hsub
    rw [volume_real_ball _ (by norm_num)] at h
    push_cast
    nlinarith
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hsub : ∀ y ∈ T, cell y ⊆ ball (latticeToPlane x) (j + 2) \ ball (latticeToPlane x) (j - 1) := by
      intro y hy w hw
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        exact (hcell y hy w hw).2
      · rw [mem_ball, dist_eq_norm, not_lt]
        exact (hcell y hy w hw).1
    have hfin : volume (ball (latticeToPlane x) ((j : ℝ) + 2) \ ball (latticeToPlane x) ((j : ℝ) - 1)) ≠ ∞ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
    have h := card_le_volume_real hfin hsub
    rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball,
      volume_real_ball _ (by positivity), volume_real_ball _ (by linarith)] at h
    nlinarith

/-- The number of sites of a disk (line 487, "the cells in a disk of radius `C√n`"; FILL, the same area count): a set
of sites `y` with `|y| ≤ ρ` has at most `π(ρ + 2)²` elements. -/
theorem card_disk_le {T : Finset (Fin 2 → ℤ)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hT : ∀ y ∈ T, zdNorm y ≤ ρ) :
    (T.card : ℝ) ≤ Real.pi * (ρ + 2) ^ 2 := by
  have hsub : ∀ y ∈ T, cell y ⊆ ball (0 : ℂ) (ρ + 2) := by
    intro y hy w hw
    rw [mem_ball, dist_zero_right]
    have h1 := norm_sub_le_one_of_mem_cell hw
    have h2 := hT y hy
    rw [← norm_latticeToPlane] at h2
    have h3 := norm_le_insert' w (latticeToPlane y)
    linarith
  have h := card_le_volume_real measure_ball_lt_top.ne hsub
  rwa [volume_real_ball _ (by linarith)] at h

/-- Lines 487-489: the sum over the sites of a disk of radius `ρ ≥ 1` of `1/(1 + |x - y|)` is at most `24 π ρ`, uniformly
in `x`. For `|x| ≤ 2ρ` ("the disk of twice that radius") by the shells of integer radii `j ≤ 3ρ` about `x`
(`card_shell_le`); for `|x| > 2ρ` ("more distant `x`") every denominator is at least `|x|/2 ≥ ρ` and there are at
most `π(ρ + 2)² ≤ 9πρ²` sites (`card_disk_le`). -/
theorem sum_inv_one_add_le {D : Finset (Fin 2 → ℤ)} {ρ : ℝ} (hρ : 1 ≤ ρ) (hD : ∀ y ∈ D, zdNorm y ≤ ρ)
    (x : Fin 2 → ℤ) : ∑ y ∈ D, 1 / (1 + zdNorm (x - y)) ≤ 24 * Real.pi * ρ := by
  have hπ := Real.pi_pos
  have hnn : ∀ y : Fin 2 → ℤ, 0 ≤ zdNorm y := fun y => BallExit.zdNorm_nonneg y
  by_cases hx : zdNorm x ≤ 2 * ρ
  · -- the shells of integer radii about `x`
    set J : ℕ := ⌊3 * ρ⌋₊ with hJ
    have hmaps : ∀ y ∈ D, ⌊zdNorm (x - y)⌋₊ ∈ Finset.range (J + 1) := by
      intro y hy
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      have := KilledGreen.zdNorm_sub_le x y
      linarith [hD y hy]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ j ∈ Finset.range (J + 1), ∑ y ∈ D with ⌊zdNorm (x - y)⌋₊ = j, 1 / (1 + zdNorm (x - y))
        ≤ ∑ j ∈ Finset.range (J + 1), 6 * Real.pi := by
          refine Finset.sum_le_sum fun j _ => ?_
          set T := D.filter fun y => ⌊zdNorm (x - y)⌋₊ = j with hT
          have hshell : ∀ y ∈ T, (j : ℝ) ≤ zdNorm (x - y) ∧ zdNorm (x - y) < j + 1 := by
            intro y hy
            rw [hT, Finset.mem_filter] at hy
            rw [← hy.2]
            exact ⟨Nat.floor_le (hnn _), Nat.lt_floor_add_one _⟩
          calc ∑ y ∈ T, 1 / (1 + zdNorm (x - y)) ≤ ∑ y ∈ T, 1 / (1 + (j : ℝ)) :=
                Finset.sum_le_sum fun y hy => one_div_le_one_div_of_le (by positivity) (by linarith [(hshell y hy).1])
            _ = T.card * (1 / (1 + (j : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 6 * Real.pi * (j + 1) * (1 / (1 + (j : ℝ))) :=
                mul_le_mul_of_nonneg_right (card_shell_le x j hshell) (by positivity)
            _ = 6 * Real.pi := by field_simp; ring
      _ = (J + 1) * (6 * Real.pi) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (3 * ρ + 1) * (6 * Real.pi) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 3 * ρ)
          linarith
      _ ≤ 24 * Real.pi * ρ := by nlinarith
  · -- the distant sites: every denominator is at least `|x|/2 ≥ ρ`
    push Not at hx
    have hterm : ∀ y ∈ D, 1 / (1 + zdNorm (x - y)) ≤ 1 / ρ := by
      intro y hy
      have h1 := hD y hy
      have h2 : zdNorm x ≤ zdNorm (x - y) + zdNorm y := by
        have := KilledGreen.zdNorm_sub_le (x - y) (-y)
        rwa [sub_neg_eq_add, sub_add_cancel, KilledGreen.zdNorm_neg] at this
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc ∑ y ∈ D, 1 / (1 + zdNorm (x - y)) ≤ ∑ y ∈ D, 1 / ρ := Finset.sum_le_sum hterm
      _ = D.card * (1 / ρ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.pi * (ρ + 2) ^ 2 * (1 / ρ) :=
          mul_le_mul_of_nonneg_right (card_disk_le (by linarith) hD) (by positivity)
      _ ≤ 24 * Real.pi * ρ := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]
          have h1 : (ρ + 2) ^ 2 ≤ 24 * ρ * ρ := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 hπ.le]

/-! ### Cells and integrals over a set covered by finitely many cells -/

/-- If finitely many cells cover a Borel set `S`, the integrals over the pieces `Q_y ∩ S` add up to the integral over
`S`. -/
theorem sum_setIntegral_cell {S : Set ℂ} (hS : MeasurableSet S) {D : Finset (Fin 2 → ℤ)}
    (hD : S ⊆ ⋃ y ∈ D, cell y) {f : ℂ → ℝ} (hf : IntegrableOn f S) :
    ∑ y ∈ D, ∫ w in cell y ∩ S, f w = ∫ w in S, f w := by
  have hU : (⋃ y ∈ D, cell y ∩ S) = S := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨y, -, -, hz⟩
      exact hz
    · intro hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hD hz)
      exact ⟨y, hy, hzy, hz⟩
  have h := integral_biUnion_finset D (fun y _ => (measurableSet_cell y).inter hS)
    (fun y _ y' _ h => (disjoint_cell h).mono inter_subset_left inter_subset_left)
    (fun y _ => hf.mono_set inter_subset_right) (μ := volume) (f := f)
  rw [hU] at h
  exact h.symm

/-- If finitely many cells cover a Borel set `S` of finite area, the areas `|Q_y ∩ S|` add up to `|S|`. -/
theorem sum_volume_cell_inter {S : Set ℂ} (hS : MeasurableSet S) (hfin : volume S ≠ ∞) {D : Finset (Fin 2 → ℤ)}
    (hD : S ⊆ ⋃ y ∈ D, cell y) :
    ∑ y ∈ D, (volume (cell y ∩ S)).toReal = (volume S).toReal := by
  have h := sum_setIntegral_cell hS hD (f := fun _ => (1 : ℝ))
    (integrableOn_const hfin)
  simpa [setIntegral_const, measureReal_def] using h

/-! ### The cell comparison (lines 478-487) -/

/-- Lines 478-485, the cell comparison for `|x - y| ≥ 2`: "the asymptotics `eq:dggreen-asymp` and
`|∇𝒢(z)| = (2π|z|)⁻¹` give" `|μ(y)(\dgreen(x - y) + κ) - ∫_{Q_y ∩ S} 𝒢(x - w) dw| ≤ (2C₁ + 1)/(1 + |x - y|)`, where
`C₁` is the constant of `eq:dggreen-asymp` (`exists_abs_zdGreen_add_kappa_sub_le`): split
`μ c - ∫ 𝒢 = μ (c - 𝒢(x - y)) + ∫_Q (𝒢(x - y) - 𝒢(x - w))`, bound the first term by `eq:dggreen-asymp` and the second
by `abs_cGreen_sub_le` on the cell, within distance `1` of `y`. -/
theorem abs_cell_sub_le_of_two_le {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hasym : ∀ w : Fin 2 → ℤ, w ≠ 0 →
      |zdGreen 2 w + potentialKappa - cGreen (latticeToPlane w)| ≤ C₁ / zdNorm w ^ 2)
    {S : Set ℂ} (hS : MeasurableSet S) {x y : Fin 2 → ℤ} (h2 : 2 ≤ zdNorm (x - y)) :
    |(volume (cell y ∩ S)).toReal * (zdGreen 2 (x - y) + potentialKappa) -
          ∫ w in cell y ∩ S, cGreen (latticeToPlane x - w)| ≤
      (2 * C₁ + 1) / (1 + zdNorm (x - y)) := by
  have hπ := Real.pi_pos
  set d := zdNorm (x - y) with hd
  have hd0 : 0 ≤ d := BallExit.zdNorm_nonneg _
  set Q := cell y ∩ S with hQ
  have hQm : MeasurableSet Q := (measurableSet_cell y).inter hS
  have hQ1 : volume Q ≤ 1 := (volume_cell y) ▸ measure_mono inter_subset_left
  have hQfin : volume Q < ∞ := hQ1.trans_lt ENNReal.one_lt_top
  have hμ0 : 0 ≤ (volume Q).toReal := ENNReal.toReal_nonneg
  have hμ1 : (volume Q).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hQ1
    simpa using this
  -- `𝒢(x - ·)` is integrable on `Q`
  have hQball : Q ⊆ ball (latticeToPlane x) (d + 2) := by
    intro w hw
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have h1 := norm_sub_le_one_of_mem_cell hw.1
    have e : latticeToPlane x - w = (latticeToPlane x - latticeToPlane y) - (w - latticeToPlane y) := by ring
    rw [e]
    have := norm_sub_le (latticeToPlane x - latticeToPlane y) (w - latticeToPlane y)
    rw [hd, zdNorm_sub_eq]
    linarith
  have hint : IntegrableOn (fun w => cGreen (latticeToPlane x - w)) Q :=
    (PotentialC1.integrableOn_comp_sub_ball (PotentialC1.integrableOn_ball_cGreen (d + 2))).mono_set hQball
  have hxy : x - y ≠ 0 := by
    intro h0
    rw [hd, h0] at h2
    simp [zdNorm] at h2
    linarith
  set u := latticeToPlane x - latticeToPlane y with hu
  have hun : ‖u‖ = d := by rw [hu, hd, zdNorm_sub_eq]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hun
    linarith
  set c := zdGreen 2 (x - y) + potentialKappa with hc
  have hasym' : |c - cGreen u| ≤ C₁ / d ^ 2 := by
    have := hasym (x - y) hxy
    rwa [latticeToPlane_sub] at this
  -- the split `μ c - ∫ 𝒢 = μ (c - 𝒢(x - y)) + ∫_Q (𝒢(x - y) - 𝒢(x - w))`
  have hsplit : (volume Q).toReal * c - ∫ w in Q, cGreen (latticeToPlane x - w) =
      (volume Q).toReal * (c - cGreen u) + ∫ w in Q, (cGreen u - cGreen (latticeToPlane x - w)) := by
    have hconst : IntegrableOn (fun _ : ℂ => cGreen u) Q := integrableOn_const hQfin.ne
    rw [integral_sub hconst.integrable hint.integrable, setIntegral_const, smul_eq_mul, measureReal_def]
    ring
  have hgrad : ∀ w ∈ Q, ‖cGreen u - cGreen (latticeToPlane x - w)‖ ≤ 1 / (Real.pi * d) := by
    intro w hw
    have h1 := norm_sub_le_one_of_mem_cell hw.1
    have e : latticeToPlane x - w - u = -(w - latticeToPlane y) := by rw [hu]; ring
    have hle : ‖latticeToPlane x - w - u‖ ≤ ‖u‖ / 2 := by rw [e, norm_neg, hun]; linarith
    have := abs_cGreen_sub_le hu0 hle
    rw [Real.norm_eq_abs, abs_sub_comm]
    calc |cGreen (latticeToPlane x - w) - cGreen u| ≤ ‖latticeToPlane x - w - u‖ / (Real.pi * ‖u‖) := this
      _ ≤ 1 / (Real.pi * d) := by
          rw [hun]
          exact div_le_div_of_nonneg_right (by rw [e, norm_neg]; exact h1) (by positivity)
  have hI : |∫ w in Q, (cGreen u - cGreen (latticeToPlane x - w))| ≤ 1 / (Real.pi * d) := by
    have := norm_setIntegral_le_of_norm_le_const hQfin hgrad
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [measureReal_def]
    calc 1 / (Real.pi * d) * (volume Q).toReal ≤ 1 / (Real.pi * d) * 1 :=
          mul_le_mul_of_nonneg_left hμ1 (by positivity)
      _ = 1 / (Real.pi * d) := mul_one _
  rw [hsplit]
  have hA : |(volume Q).toReal * (c - cGreen u)| ≤ C₁ / d ^ 2 := by
    rw [abs_mul, abs_of_nonneg hμ0]
    calc (volume Q).toReal * |c - cGreen u| ≤ 1 * |c - cGreen u| :=
          mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)
      _ ≤ C₁ / d ^ 2 := by rw [one_mul]; exact hasym'
  calc |(volume Q).toReal * (c - cGreen u) + ∫ w in Q, (cGreen u - cGreen (latticeToPlane x - w))|
      ≤ C₁ / d ^ 2 + 1 / (Real.pi * d) := (abs_add_le _ _).trans (add_le_add hA hI)
    _ ≤ (2 * C₁ + 1) / (1 + d) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have hπ3 : 3 ≤ Real.pi := Real.pi_gt_three.le
        have e1 : C₁ * (Real.pi * d) * (1 + d) ≤ C₁ * (Real.pi * d) * (2 * d ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have e2 : d ^ 2 * (1 + d) ≤ d ^ 2 * (Real.pi * d) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        nlinarith [e1, e2]

/-- Lines 486-487, the cell comparison for `|x - y| < 2`: "After increasing `C`, the same bound holds for
`|x - y| < 2`, by integrability of the logarithm": `|\dgreen(x - y) + κ| ≤ |κ| + C₁ + 1` at the sites `|w| < 2`, and the
cell lies in the disk `𝔹(x, 3)`, on which `𝒢(x - ·)` is integrable, so the difference is at most
`|κ| + C₁ + 1 + ∫_{𝔹(0, 3)} |𝒢|`. -/
theorem abs_cell_sub_le_of_lt_two {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hasym : ∀ w : Fin 2 → ℤ, w ≠ 0 →
      |zdGreen 2 w + potentialKappa - cGreen (latticeToPlane w)| ≤ C₁ / zdNorm w ^ 2)
    {S : Set ℂ} (hS : MeasurableSet S) {x y : Fin 2 → ℤ} (h2 : zdNorm (x - y) < 2) :
    |(volume (cell y ∩ S)).toReal * (zdGreen 2 (x - y) + potentialKappa) -
          ∫ w in cell y ∩ S, cGreen (latticeToPlane x - w)| ≤
      (|potentialKappa| + C₁ + 1) + ∫ w in ball (0 : ℂ) 3, |cGreen w| := by
  set I₃ : ℝ := ∫ w in ball (0 : ℂ) 3, |cGreen w| with hI₃
  have hπ := Real.pi_pos
  set d := zdNorm (x - y) with hd
  have hd0 : 0 ≤ d := BallExit.zdNorm_nonneg _
  set Q := cell y ∩ S with hQ
  have hQm : MeasurableSet Q := (measurableSet_cell y).inter hS
  have hQ1 : volume Q ≤ 1 := (volume_cell y) ▸ measure_mono inter_subset_left
  have hQfin : volume Q < ∞ := hQ1.trans_lt ENNReal.one_lt_top
  have hμ0 : 0 ≤ (volume Q).toReal := ENNReal.toReal_nonneg
  have hμ1 : (volume Q).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hQ1
    simpa using this
  have hc : |zdGreen 2 (x - y) + potentialKappa| ≤ |potentialKappa| + C₁ + 1 := by
    by_cases hxy : x - y = 0
    · rw [hxy, zdGreen_zero, zero_add]
      linarith
    · have h1 : 1 ≤ d := BallGreens.one_le_zdNorm hxy
      have ha := hasym (x - y) hxy
      rw [← hd] at ha
      have hG : |cGreen (latticeToPlane (x - y))| ≤ 1 := by
        rw [cGreen_apply, norm_latticeToPlane, ← hd, abs_mul, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), abs_of_nonneg (Real.log_nonneg h1)]
        have hl : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by linarith)
        have : 1 / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Real.pi_gt_three]
        nlinarith [Real.log_nonneg h1]
      have hC : C₁ / d ^ 2 ≤ C₁ := div_le_self hC₁ (by nlinarith)
      calc |zdGreen 2 (x - y) + potentialKappa|
          ≤ |zdGreen 2 (x - y) + potentialKappa - cGreen (latticeToPlane (x - y))| +
              |cGreen (latticeToPlane (x - y))| := by
            have := abs_add_le (zdGreen 2 (x - y) + potentialKappa - cGreen (latticeToPlane (x - y)))
              (cGreen (latticeToPlane (x - y)))
            rwa [sub_add_cancel] at this
        _ ≤ C₁ + 1 := add_le_add (ha.trans hC) hG
        _ ≤ |potentialKappa| + C₁ + 1 := by linarith [abs_nonneg potentialKappa]
  have hQ3 : Q ⊆ ball (latticeToPlane x) 3 := by
    intro w hw
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have h1 := norm_sub_le_one_of_mem_cell hw.1
    have e : latticeToPlane x - w = (latticeToPlane x - latticeToPlane y) - (w - latticeToPlane y) := by ring
    rw [e]
    have := norm_sub_le (latticeToPlane x - latticeToPlane y) (w - latticeToPlane y)
    have h2' : ‖latticeToPlane x - latticeToPlane y‖ < 2 := by rw [← zdNorm_sub_eq, ← hd]; exact h2
    linarith
  have hint3 : IntegrableOn (fun w => cGreen (latticeToPlane x - w)) (ball (latticeToPlane x) 3) :=
    PotentialC1.integrableOn_comp_sub_ball (PotentialC1.integrableOn_ball_cGreen 3)
  have hI : |∫ w in Q, cGreen (latticeToPlane x - w)| ≤ I₃ := by
    calc |∫ w in Q, cGreen (latticeToPlane x - w)| ≤ ∫ w in Q, |cGreen (latticeToPlane x - w)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w in ball (latticeToPlane x) 3, |cGreen (latticeToPlane x - w)| :=
          setIntegral_mono_set hint3.abs (Eventually.of_forall fun _ => abs_nonneg _) hQ3.eventuallyLE
      _ = I₃ := PotentialC1.setIntegral_comp_sub_ball (fun w => |cGreen w|) _ 3
  calc |(volume Q).toReal * (zdGreen 2 (x - y) + potentialKappa) - ∫ w in Q, cGreen (latticeToPlane x - w)|
      ≤ |(volume Q).toReal * (zdGreen 2 (x - y) + potentialKappa)| + |∫ w in Q, cGreen (latticeToPlane x - w)| :=
        abs_sub _ _
    _ ≤ (|potentialKappa| + C₁ + 1) + I₃ := by
        refine add_le_add ?_ hI
        rw [abs_mul, abs_of_nonneg hμ0]
        calc (volume Q).toReal * |zdGreen 2 (x - y) + potentialKappa|
            ≤ 1 * (|potentialKappa| + C₁ + 1) := mul_le_mul hμ1 hc (abs_nonneg _) zero_le_one
          _ = |potentialKappa| + C₁ + 1 := one_mul _

/-- Lines 478-487, the cell comparison: there is `C` such that for every Borel set `S`, all sites `x, y`,
`|μ(y)(\dgreen(x - y) + κ) - ∫_{Q_y ∩ S} 𝒢(x - w) dw| ≤ C/(1 + |x - y|)`, with `μ(y) = |Q_y ∩ S|`.
For `|x - y| ≥ 2` (lines 478-485): `eq:dggreen-asymp` (`exists_abs_zdGreen_add_kappa_sub_le`) and
`|∇𝒢(z)| = (2π|z|)⁻¹` (`abs_cGreen_sub_le`, on the cell, within distance `1` of `y`). For `|x - y| < 2` (lines
486-487, "after increasing `C`, ... by integrability of the logarithm"): `\dgreen + κ` is bounded at the sites
`|w| < 2`, and the cell lies in the disk `𝔹(x, 3)`, on which `𝒢(x - ·)` is integrable. The two cases are
`abs_cell_sub_le_of_two_le` and `abs_cell_sub_le_of_lt_two`; this proof takes the larger constant. -/
theorem exists_cell_comparison :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Set ℂ), MeasurableSet S → ∀ x y : Fin 2 → ℤ,
      |(volume (cell y ∩ S)).toReal * (zdGreen 2 (x - y) + potentialKappa) -
          ∫ w in cell y ∩ S, cGreen (latticeToPlane x - w)| ≤ C / (1 + zdNorm (x - y)) := by
  obtain ⟨C₁, hC₁, hasym⟩ := exists_abs_zdGreen_add_kappa_sub_le
  set I₃ : ℝ := ∫ w in ball (0 : ℂ) 3, |cGreen w| with hI₃
  have hI₃0 : 0 ≤ I₃ := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  refine ⟨3 * (|potentialKappa| + 2 * C₁ + 2 + I₃), by positivity, fun S hS x y => ?_⟩
  set d := zdNorm (x - y) with hd
  have hd0 : 0 ≤ d := BallExit.zdNorm_nonneg _
  by_cases h2 : 2 ≤ d
  · -- lines 478-485: `|x - y| ≥ 2`
    refine (abs_cell_sub_le_of_two_le hC₁ hasym hS h2).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [abs_nonneg potentialKappa]
  · -- lines 486-487: `|x - y| < 2`
    push Not at h2
    refine (abs_cell_sub_le_of_lt_two hC₁ hasym hS h2).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hA : 0 ≤ |potentialKappa| + C₁ + 1 + I₃ := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + d ≤ 3) hA
    nlinarith [abs_nonneg potentialKappa]

end LaplacianGrowth.MultipleSources.Comparison
