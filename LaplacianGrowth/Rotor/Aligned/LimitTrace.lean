/-
The trace of an outermost occupied site at the scale of the radial error.

The site has coordinates `-i (1 - 100 / D)`. The occupied sites within distance `D / 4` of it have positive density, and the
unit squares centred at them lie, in the coordinates `z`, in the disk of radius `1 / 2` about `-i`.
-/
import LaplacianGrowth.Rotor.Aligned.LimitParts
import LaplacianGrowth.Rotor.Aligned.Harmonic
import LaplacianGrowth.Rotor.Aligned.Growth
import LaplacianGrowth.Rotor.Aligned.Process

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack Filter Set MeasureTheory Metric Topology

namespace Trace

/-- The half-open unit square of a site has area one. -/
theorem volume_siteOf_preimage (y : Z2) : volume (siteOf ⁻¹' {y}) = 1 := by
  have e : siteOf ⁻¹' {y} = Complex.measurableEquivRealProd ⁻¹'
      (Ico ((y 0 : ℝ) - 1 / 2) ((y 0 : ℝ) + 1 / 2) ×ˢ Ico ((y 1 : ℝ) - 1 / 2) ((y 1 : ℝ) + 1 / 2)) := by
    ext w
    have h : siteOf w = y ↔ ⌊w.re + 1 / 2⌋ = y 0 ∧ ⌊w.im + 1 / 2⌋ = y 1 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
    simp only [mem_preimage, mem_singleton_iff, h, Int.floor_eq_iff, mem_prod, mem_Ico,
      Complex.measurableEquivRealProd_apply]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have h1 : ∀ a : ℝ, a + 1 / 2 - (a - 1 / 2) = 1 := fun a => by ring
  simp only [h1, ENNReal.ofReal_one, mul_one]

/-- In the coordinates `z` the square of a site has area `D⁻²`. -/
theorem volume_cell (r D : ℝ) (hD : 0 < D) (ν : ℂ) (hν : ‖ν‖ = 1) (y : Z2) :
    volume ((fun z => siteOf (frame r D ν z)) ⁻¹' {y}) = ENNReal.ofReal (1 / D ^ 2) := by
  set a : ℂ := ν * Complex.I * D with ha
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ a) = D ^ 2 := by
    have h : LinearMap.det (LinearMap.mulLeft ℝ a) = Algebra.norm ℝ a := rfl
    rw [h, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, ha, norm_mul, norm_mul, hν, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hD.le, one_mul, one_mul]
  have e : (fun z => siteOf (frame r D ν z)) ⁻¹' {y} =
      (LinearMap.mulLeft ℝ a) ⁻¹' ((fun w => ν * (r : ℂ) + w) ⁻¹' (siteOf ⁻¹' {y})) := by
    ext z
    have h : frame r D ν z = ν * (r : ℂ) + a * z := by
      rw [frame, ha]
      ring
    simp only [mem_preimage, LinearMap.mulLeft_apply, h]
  rw [e, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; positivity), hdet, measure_preimage_add,
    volume_siteOf_preimage, mul_one, abs_of_nonneg (by positivity), one_div]

/-- The square of a site within distance `D / 4` of the outermost site lies in the disk about `-i`. -/
theorem cell_subset (r D : ℝ) (hD : 1000 < D) (ν : ℂ) (hν : ‖ν‖ = 1) (x y : Z2)
    (hx : toC x = ((r + D - 100 : ℝ) : ℂ) * ν) (hy : ‖toC y - toC x‖ < D / 4) :
    (fun z => siteOf (frame r D ν z)) ⁻¹' {y} ⊆ ball (-Complex.I) (1 / 2) := by
  intro z hz
  have hz' : siteOf (frame r D ν z) = y := hz
  set w : ℂ := frame r D ν z with hw
  have h0 : ⌊w.re + 1 / 2⌋ = y 0 := congrFun hz' 0
  have h1 : ⌊w.im + 1 / 2⌋ = y 1 := congrFun hz' 1
  rw [Int.floor_eq_iff] at h0 h1
  have hwy : ‖w - toC y‖ ≤ 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a0 : |(w - toC y).re| ≤ 1 / 2 := by
      have e : (w - toC y).re = w.re - (y 0 : ℝ) := rfl
      rw [e, abs_le]
      constructor <;> linarith [h0.1, h0.2]
    have a1 : |(w - toC y).im| ≤ 1 / 2 := by
      have e : (w - toC y).im = w.im - (y 1 : ℝ) := rfl
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    linarith
  have hxc : ‖toC x - frame r D ν (-Complex.I)‖ = 100 := by
    have e : toC x - frame r D ν (-Complex.I) = -(100 * ν) := by
      rw [hx, frame]
      push_cast
      linear_combination (ν * (D : ℂ)) * Complex.I_sq
    rw [e, norm_neg, norm_mul, hν, mul_one]
    norm_num
  have hdiff : ‖w - frame r D ν (-Complex.I)‖ = D * ‖z - -Complex.I‖ := by
    have e : w - frame r D ν (-Complex.I) = ν * Complex.I * D * (z - -Complex.I) := by
      rw [hw, frame, frame]
      ring
    rw [e, norm_mul, norm_mul, norm_mul, hν, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), one_mul, one_mul]
  have htri : ‖w - frame r D ν (-Complex.I)‖ ≤
      ‖w - toC y‖ + ‖toC y - toC x‖ + ‖toC x - frame r D ν (-Complex.I)‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (toC x) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (toC y) _) le_rfl)
  rw [mem_ball, dist_eq_norm]
  refine lt_of_mul_lt_mul_left (a := D) ?_ (by linarith)
  rw [← hdiff]
  linarith

end Trace

open Trace in
/-- **The trace of an outermost occupied site.** -/
theorem LimitTrace_holds : LimitTrace := by
  obtain ⟨c, hc, h⟩ := occupiedDensity_holds alignedStack_isRotorStack_holds
  refine ⟨c / 16, by positivity, fun G ν hB hx => ?_⟩
  filter_upwards [hB.large.eventually_gt_atTop 1000, hB.small.eventually_lt_const one_pos] with k hD hsmall
  obtain ⟨x, hxA, he, hxν⟩ := hx k
  have hr : 0 < (G k).r := Limit.r_pos (G k)
  rw [div_lt_one hr] at hsmall
  have hD0 : 0 < (G k).D := by linarith
  have hnorm : zdNorm x = ‖toC x‖ := Harmonic.zdNorm_eq_norm x
  have hxc : toC x = (((G k).r + (G k).D - 100 : ℝ) : ℂ) * ν k := by
    have e : ‖toC x‖ = (G k).r + (G k).D - 100 := by linarith
    rwa [e] at hxν
  set B : Set Z2 := (G k).A ∩ zdBallAt 2 x ((G k).D / 4) with hBdef
  have hfin : B.Finite := (PolynomialGrowth.finite_zdBallAt x _).inter_of_right _
  have hcount : c * ((G k).D / 4) ^ 2 ≤ (hfin.toFinset.card : ℝ) := by
    rw [← ncard_eq_toFinset_card B hfin]
    exact h (G k).n (G k).A (G k).v (G k).isAgg x hxA _ (by linarith) (by linarith)
  set cell : Z2 → Set ℂ := fun y => (fun z => siteOf (frame (G k).r (G k).D (ν k) z)) ⁻¹' {y} with hcell
  have hmeas : ∀ y, MeasurableSet (cell y) := by
    intro y
    have h1 : Measurable fun z => frame (G k).r (G k).D (ν k) z := by
      unfold frame
      fun_prop
    exact (Limit.measurable_siteOf.comp h1) (measurableSet_singleton y)
  have hvol : ∀ y, volume (cell y) = ENNReal.ofReal (1 / (G k).D ^ 2) := fun y =>
    volume_cell _ _ hD0 _ (hB.unit k) y
  have hsub : (⋃ y ∈ hfin.toFinset, cell y) ⊆ ball (-Complex.I) (1 / 2) := by
    refine iUnion₂_subset fun y hy => ?_
    have hy' : y ∈ B := hfin.mem_toFinset.1 hy
    have hlt : zdNorm (y - x) < (G k).D / 4 := hy'.2
    rw [Harmonic.zdNorm_eq_norm, Harmonic.toC_sub'] at hlt
    exact cell_subset _ _ hD _ (hB.unit k) x y hxc hlt
  have hdisj : (hfin.toFinset : Set Z2).PairwiseDisjoint cell := by
    intro y _ y' _ hne
    exact Disjoint.preimage _ (disjoint_singleton.2 hne)
  have hint : IntegrableOn (occ (G k) (ν k)) (ball (-Complex.I) (1 / 2)) := by
    have : IsFiniteMeasure (volume.restrict (ball (-Complex.I) (1 / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine Integrable.of_bound (Limit.measurable_occ _ _).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    have hz := Limit.occ_mem (G k) (ν k) z
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  have hone : EqOn (occ (G k) (ν k)) (fun _ => (1 : ℝ)) (⋃ y ∈ hfin.toFinset, cell y) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    have hy' : y ∈ B := hfin.mem_toFinset.1 hy
    have hzy' : siteOf (frame (G k).r (G k).D (ν k) z) = y := hzy
    show (G k).A.indicator (fun _ => (1 : ℝ)) (siteOf (frame (G k).r (G k).D (ν k) z)) = 1
    rw [hzy', indicator_of_mem hy'.1]
  have harea : volume.real (⋃ y ∈ hfin.toFinset, cell y) = (hfin.toFinset.card : ℝ) * (1 / (G k).D ^ 2) := by
    rw [measureReal_biUnion_finset hdisj (fun y _ => hmeas y) (fun y _ => by rw [hvol]; exact ENNReal.ofReal_ne_top)]
    have e : ∀ y, volume.real (cell y) = 1 / (G k).D ^ 2 := fun y => by
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
    simp only [e, Finset.sum_const, nsmul_eq_mul]
  calc c / 16 = c * ((G k).D / 4) ^ 2 * (1 / (G k).D ^ 2) := by
        field_simp
        ring
    _ ≤ (hfin.toFinset.card : ℝ) * (1 / (G k).D ^ 2) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ∫ z in ⋃ y ∈ hfin.toFinset, cell y, occ (G k) (ν k) z := by
        rw [setIntegral_congr_fun (hfin.toFinset.measurableSet_biUnion fun y _ => hmeas y) hone, setIntegral_const,
          smul_eq_mul, mul_one, harea]
    _ ≤ ∫ z in ball (-Complex.I) (1 / 2), occ (G k) (ν k) z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => (Limit.occ_mem _ _ z).1)
          (Eventually.of_forall hsub)

end AlignedRotor
