import LaplacianGrowth.Potential.GreenZd
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `x.harmonic-compactness`, fourth step: Riemann sums on `δℤ^d` (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, lines 2540-2541: "Multiplied by `δ_n^d`, this is a Riemann sum that converges to
`∫ h Δφ dx`". FILL (the solution names the Riemann sum without an argument): the cells
`Q_z = {x : ⌊x/δ⌋ = z} = ∏_i [δz_i, δz_i + δ)` have volume `δ^d` and tile `ℝ^d`, so for `Φ` with finite support
`δ^d ∑_z Φ(z) = ∫ Φ(⌊x/δ⌋) dx` (`integral_comp_zfl`), and two integrands that are `ε`-close on a compact set `B` and
vanish off it have integrals within `ε |B|` (`abs_integral_sub_le`).
-/

open MeasureTheory Set

namespace LaplacianGrowth.CompactnessRiemann

open LaplacianGrowth

variable {d : ℕ}

/-- The cell index `⌊x/δ⌋ ∈ ℤ^d` of `x ∈ ℝ^d`. -/
noncomputable def zfl (δ : ℝ) (x : EucSpace d) : Fin d → ℤ := fun i => ⌊x i / δ⌋

theorem measurable_zfl (δ : ℝ) : Measurable (zfl (d := d) δ) := by
  refine measurable_pi_lambda _ fun i => Int.measurable_floor.comp ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).div_const δ).measurable

theorem measurableSet_cell (δ : ℝ) (z : Fin d → ℤ) : MeasurableSet (zfl (d := d) δ ⁻¹' {z}) :=
  measurable_zfl δ (measurableSet_singleton z)

/-- The cell of `z` is `∏_i [δz_i, δz_i + δ)`. -/
theorem zfl_eq_iff {δ : ℝ} (hδ : 0 < δ) (x : EucSpace d) (z : Fin d → ℤ) :
    zfl δ x = z ↔ WithLp.ofLp x ∈ Set.pi univ fun i => Ico (δ * z i) (δ * z i + δ) := by
  simp only [zfl, funext_iff, Set.mem_pi, mem_univ, true_implies, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The cell of `z` has volume `δ^d`. -/
theorem volume_cell {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    volume (zfl (d := d) δ ⁻¹' {z}) = ENNReal.ofReal (δ ^ d) := by
  have e : (zfl (d := d) δ ⁻¹' {z}) = WithLp.ofLp ⁻¹' (Set.pi univ fun i => Ico (δ * z i) (δ * z i + δ)) := by
    ext x
    exact zfl_eq_iff hδ x z
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have h1 : ∀ i : Fin d, ENNReal.ofReal (δ * z i + δ - δ * z i) = ENNReal.ofReal δ := fun i => by
    congr 1
    ring
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hδ.le]

theorem volume_real_cell {δ : ℝ} (hδ : 0 < δ) (z : Fin d → ℤ) :
    volume.real (zfl (d := d) δ ⁻¹' {z}) = δ ^ d := by
  rw [measureReal_def, volume_cell hδ, ENNReal.toReal_ofReal (by positivity)]

/-- `Φ(⌊x/δ⌋) = ∑_{z ∈ T} 1_{Q_z}(x) Φ(z)` for a finite set `T` containing the support of `Φ`. -/
theorem comp_zfl_eq_sum (δ : ℝ) (Φ : (Fin d → ℤ) → ℝ) (T : Finset (Fin d → ℤ)) (hT : ∀ z, Φ z ≠ 0 → z ∈ T)
    (x : EucSpace d) : Φ (zfl δ x) = ∑ z ∈ T, (zfl δ ⁻¹' {z}).indicator (fun _ => Φ z) x := by
  rw [Finset.sum_eq_single (zfl δ x)]
  · rw [indicator_of_mem (by rfl)]
  · intro b _ hb
    exact indicator_of_notMem (fun h => hb (h : zfl δ x = b).symm) _
  · intro h
    have h0 : Φ (zfl δ x) = 0 := by
      by_contra h'
      exact h (hT _ h')
    rw [h0]
    simp

theorem integrable_comp_zfl {δ : ℝ} (hδ : 0 < δ) (Φ : (Fin d → ℤ) → ℝ) (T : Finset (Fin d → ℤ))
    (hT : ∀ z, Φ z ≠ 0 → z ∈ T) : Integrable fun x : EucSpace d => Φ (zfl δ x) := by
  simp_rw [comp_zfl_eq_sum δ Φ T hT]
  refine integrable_finsetSum _ fun z _ => ?_
  exact (integrable_indicator_iff (measurableSet_cell δ z)).2
    (integrableOn_const (by rw [volume_cell hδ]; exact ENNReal.ofReal_ne_top))

/-- `∫ Φ(⌊x/δ⌋) dx = δ^d ∑_{z ∈ T} Φ(z)`: the Riemann sum as an integral. -/
theorem integral_comp_zfl {δ : ℝ} (hδ : 0 < δ) (Φ : (Fin d → ℤ) → ℝ) (T : Finset (Fin d → ℤ))
    (hT : ∀ z, Φ z ≠ 0 → z ∈ T) : ∫ x : EucSpace d, Φ (zfl δ x) = δ ^ d * ∑ z ∈ T, Φ z := by
  simp_rw [comp_zfl_eq_sum δ Φ T hT]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_indicator_const _ (measurableSet_cell δ z), volume_real_cell hδ, smul_eq_mul]
  · intro z _
    exact (integrable_indicator_iff (measurableSet_cell δ z)).2
      (integrableOn_const (by rw [volume_cell hδ]; exact ENNReal.ofReal_ne_top))

/-- Integrands within `ε` of each other on a compact `B` and vanishing off `B` have integrals within `ε |B|`. -/
theorem abs_integral_sub_le {F g : EucSpace d → ℝ} (hF : Integrable F) (hg : Integrable g) {B : Set (EucSpace d)}
    (hB : IsCompact B) (hFB : ∀ x ∉ B, F x = 0) (hgB : ∀ x ∉ B, g x = 0) {ε : ℝ}
    (hε : ∀ x ∈ B, |F x - g x| ≤ ε) : |(∫ x, F x) - ∫ x, g x| ≤ ε * volume.real B := by
  rw [← integral_sub hF hg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
    (fun x hx => by rw [hFB x hx, hgB x hx, sub_zero])]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => F x - g x) hB.measure_lt_top
    (fun x hx => by rw [Real.norm_eq_abs]; exact hε x hx)
  rwa [Real.norm_eq_abs] at h

/-- The corner `δ⌊x/δ⌋` is within `δ` of `x` in each coordinate, so within `dδ` of `x`. -/
theorem dist_corner_le {δ : ℝ} (hδ : 0 < δ) (x : EucSpace d) :
    dist (WithLp.toLp 2 fun i => δ * (zfl δ x i : ℝ)) x ≤ d * δ := by
  have hc : ∀ i, |δ * (zfl δ x i : ℝ) - x i| ≤ δ := fun i => by
    have h1 := Int.floor_le (x i / δ)
    have h2 := Int.lt_floor_add_one (x i / δ)
    have e : x i = δ * (x i / δ) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
    have h4 := mul_lt_mul_of_pos_left h2 hδ
    rw [abs_le]
    simp only [zfl]
    constructor <;> nlinarith
  rw [EuclideanSpace.dist_eq]
  have hd : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
    exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) d⟩
  calc √(∑ i, dist ((WithLp.toLp 2 fun i => δ * (zfl δ x i : ℝ)) i) (x i) ^ 2) ≤ √(∑ _i : Fin d, δ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
          rw [Real.dist_eq]
          exact sq_le_sq.2 (by rw [abs_abs, abs_of_pos hδ]; exact hc i))
    _ = √d * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq hδ.le]
    _ ≤ d * δ := mul_le_mul_of_nonneg_right hd hδ.le

end LaplacianGrowth.CompactnessRiemann
