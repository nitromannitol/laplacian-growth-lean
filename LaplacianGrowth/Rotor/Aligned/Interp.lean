import LaplacianGrowth.Rotor.Aligned.LocalDefs

/-!
# The energy of the bilinear interpolant on a unit square

`EnergyCompare`: inside a unit square the gradient of the interpolant is affine in the other variable, with the two
differences along the parallel sides as end values. Its squared integral is `(a² + a b + b²) / 3 + (c² + c d + d²) / 3`.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

namespace Interp

/-- The interpolant on the square at `x`, written as a polynomial. -/
def bilin (f : Z2 → ℝ) (x : Z2) (z : ℂ) : ℝ :=
  (1 - (z.re - x 0)) * (1 - (z.im - x 1)) * f x +
    (z.re - x 0) * (1 - (z.im - x 1)) * f (x + unitStep 0) +
    (1 - (z.re - x 0)) * (z.im - x 1) * f (x + unitStep 1) +
    (z.re - x 0) * (z.im - x 1) * f (x + unitStep 0 + unitStep 1)

lemma interp_eq_bilin (f : Z2 → ℝ) (x : Z2) (z : ℂ) (h0 : ⌊z.re⌋ = x 0) (h1 : ⌊z.im⌋ = x 1) :
    interp f z = bilin f x z := by
  have e0 : (![x 0, x 1] : Z2) = x := by ext i; fin_cases i <;> rfl
  have e1 : (![x 0 + 1, x 1] : Z2) = x + unitStep 0 := by
    ext i; fin_cases i <;> simp [unitStep]
  have e2 : (![x 0, x 1 + 1] : Z2) = x + unitStep 1 := by
    ext i; fin_cases i <;> simp [unitStep]
  have e3 : (![x 0 + 1, x 1 + 1] : Z2) = x + unitStep 0 + unitStep 1 := by
    ext i; fin_cases i <;> simp [unitStep]
  unfold interp bilin
  rw [Int.fract, Int.fract, h0, h1, e0, e1, e2, e3]

/-- The gradient inside the open square. -/
lemma gradC_interp (f : Z2 → ℝ) (x : Z2) (z : ℂ) (hre : z.re ∈ Ioo (x 0 : ℝ) (x 0 + 1))
    (him : z.im ∈ Ioo (x 1 : ℝ) (x 1 + 1)) :
    gradC (interp f) z =
      ⟨(1 - (z.im - x 1)) * diff f 0 x + (z.im - x 1) * diff f 0 (x + unitStep 1),
        (1 - (z.re - x 0)) * diff f 1 x + (z.re - x 0) * diff f 1 (x + unitStep 0)⟩ := by
  have hev : interp f =ᶠ[nhds z] bilin f x := by
    have h1 : ∀ᶠ w in nhds z, w.re ∈ Ioo (x 0 : ℝ) (x 0 + 1) :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hre)
    have h2 : ∀ᶠ w in nhds z, w.im ∈ Ioo (x 1 : ℝ) (x 1 + 1) :=
      Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds him)
    filter_upwards [h1, h2] with w w1 w2
    exact interp_eq_bilin f x w (Int.floor_eq_iff.2 ⟨w1.1.le, w1.2⟩) (Int.floor_eq_iff.2 ⟨w2.1.le, w2.2⟩)
  have hs : HasFDerivAt (fun w : ℂ => w.re - (x 0 : ℝ)) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.sub_const _
  have ht : HasFDerivAt (fun w : ℂ => w.im - (x 1 : ℝ)) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.sub_const _
  have hs' := hs.const_sub 1
  have ht' := ht.const_sub 1
  have hd : HasFDerivAt (bilin f x) _ z :=
    ((((hs'.mul ht').mul_const (f x)).add ((hs.mul ht').mul_const (f (x + unitStep 0)))).add
      ((hs'.mul ht).mul_const (f (x + unitStep 1)))).add
      ((hs.mul ht).mul_const (f (x + unitStep 0 + unitStep 1)))
  have h12 : x + unitStep 1 + unitStep 0 = x + unitStep 0 + unitStep 1 := add_right_comm _ _ _
  unfold gradC
  rw [hev.fderiv_eq, hd.fderiv]
  apply Complex.ext
  · simp [diff, h12]; ring
  · simp [diff]; ring

/-- The square of an affine function on a unit interval. -/
lemma setIntegral_affine_sq (a c d : ℝ) :
    ∫ s in Ioo a (a + 1), ((1 - (s - a)) * c + (s - a) * d) ^ 2 = (c ^ 2 + c * d + d ^ 2) / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun s => ((1 - s) * c + s * d) ^ 2)]
  have h : (fun s : ℝ => ((1 - s) * c + s * d) ^ 2) =
      fun s => c ^ 2 + (2 * c * (d - c)) * s + (d - c) ^ 2 * s ^ 2 := by
    funext s; ring
  rw [h, sub_self, add_sub_cancel_left, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  · simp; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integral of a sum of functions of one coordinate each over a unit square. -/
lemma setIntegral_square (a b : ℝ) (F G : ℝ → ℝ) (hF : IntegrableOn F (Ioo a (a + 1)))
    (hG : IntegrableOn G (Ioo b (b + 1))) :
    ∫ p in Ioo a (a + 1) ×ˢ Ioo b (b + 1), (F p.1 + G p.2) =
      (∫ s in Ioo a (a + 1), F s) + ∫ t in Ioo b (b + 1), G t := by
  have h1 : (volume : Measure (ℝ × ℝ)).restrict (Ioo a (a + 1) ×ˢ Ioo b (b + 1)) =
      (volume.restrict (Ioo a (a + 1))).prod (volume.restrict (Ioo b (b + 1))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hu : ∀ c : ℝ, IsProbabilityMeasure (volume.restrict (Ioo c (c + 1))) := fun c =>
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]⟩
  haveI := hu a
  haveI := hu b
  rw [h1, integral_add (hF.comp_fst _) (hG.comp_snd _), integral_fun_fst, integral_fun_snd]
  simp

/-- The energy on a unit square. -/
lemma integral_energy (f : Z2 → ℝ) (x : Z2) :
    ∫ z in {z : ℂ | (x 0 : ℝ) ≤ z.re ∧ z.re < x 0 + 1 ∧ (x 1 : ℝ) ≤ z.im ∧ z.im < x 1 + 1},
        ‖gradC (interp f) z‖ ^ 2 =
      (diff f 0 x ^ 2 + diff f 0 x * diff f 0 (x + unitStep 1) + diff f 0 (x + unitStep 1) ^ 2) / 3 +
      (diff f 1 x ^ 2 + diff f 1 x * diff f 1 (x + unitStep 0) + diff f 1 (x + unitStep 0) ^ 2) / 3 := by
  set a := diff f 0 x
  set b := diff f 0 (x + unitStep 1) with hb
  set c := diff f 1 x with hc
  set d := diff f 1 (x + unitStep 0) with hd
  set F : ℝ → ℝ := fun s => ((1 - (s - x 0)) * c + (s - x 0) * d) ^ 2 with hF
  set G : ℝ → ℝ := fun t => ((1 - (t - x 1)) * a + (t - x 1) * b) ^ 2 with hG
  set g : ℝ × ℝ → ℝ := fun p => ‖gradC (interp f) (Complex.measurableEquivRealProd.symm p)‖ ^ 2 with hg
  have hset : {z : ℂ | (x 0 : ℝ) ≤ z.re ∧ z.re < x 0 + 1 ∧ (x 1 : ℝ) ≤ z.im ∧ z.im < x 1 + 1} =
      Complex.measurableEquivRealProd ⁻¹' (Ico (x 0 : ℝ) (x 0 + 1) ×ˢ Ico (x 1 : ℝ) (x 1 + 1)) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply, and_assoc]
  have h1 : ∫ z in {z : ℂ | (x 0 : ℝ) ≤ z.re ∧ z.re < x 0 + 1 ∧ (x 1 : ℝ) ≤ z.im ∧ z.im < x 1 + 1},
        ‖gradC (interp f) z‖ ^ 2 =
      ∫ p in Ico (x 0 : ℝ) (x 0 + 1) ×ˢ Ico (x 1 : ℝ) (x 1 + 1), g p := by
    rw [hset, ← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding g]
    simp only [hg, MeasurableEquiv.symm_apply_apply]
  have h2 : (Ioo (x 0 : ℝ) (x 0 + 1) ×ˢ Ioo (x 1 : ℝ) (x 1 + 1) : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ico (x 0 : ℝ) (x 0 + 1) ×ˢ Ico (x 1 : ℝ) (x 1 + 1) : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ico Ioo_ae_eq_Ico
  have h3 : ∫ p in Ioo (x 0 : ℝ) (x 0 + 1) ×ˢ Ioo (x 1 : ℝ) (x 1 + 1), g p =
      ∫ p in Ioo (x 0 : ℝ) (x 0 + 1) ×ˢ Ioo (x 1 : ℝ) (x 1 + 1), (F p.1 + G p.2) := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have h4 := gradC_interp f x (Complex.measurableEquivRealProd.symm p) hp.1 hp.2
    simp only [hg]
    rw [h4, Complex.sq_norm, Complex.normSq_mk, add_comm]
    simp only [hF, hG, sq]
    rfl
  have hint : ∀ (e u v : ℝ), IntegrableOn (fun s => ((1 - (s - e)) * u + (s - e) * v) ^ 2) (Ioo e (e + 1)) :=
    fun e u v => (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [h1, ← setIntegral_congr_set h2, h3, setIntegral_square _ _ F G (hint _ _ _) (hint _ _ _), hF, hG,
    setIntegral_affine_sq, setIntegral_affine_sq, add_comm]

end Interp

theorem EnergyCompare_holds : EnergyCompare := by
  refine ⟨1 / 6, 1 / 2, by norm_num, by norm_num, fun f x => ?_⟩
  intro E I
  have h : I = _ := Interp.integral_energy f x
  have hE : E = diff f 0 x ^ 2 + diff f 0 (x + unitStep 1) ^ 2 + diff f 1 x ^ 2 + diff f 1 (x + unitStep 0) ^ 2 := rfl
  set a := diff f 0 x
  set b := diff f 0 (x + unitStep 1)
  set c := diff f 1 x
  set d := diff f 1 (x + unitStep 0)
  rw [h, hE]
  constructor
  · nlinarith only [sq_nonneg (a + b), sq_nonneg (c + d)]
  · nlinarith only [sq_nonneg (a - b), sq_nonneg (c - d)]

end AlignedRotor
