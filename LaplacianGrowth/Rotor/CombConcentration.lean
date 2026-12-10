import LaplacianGrowth.Rotor.Comb
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists

/-!
# Hoeffding's inequality with the constant `2` (`l.comb-concentration`)

Book `chapter-rotor-basic.tex` at `65beea4`, lines 2220-2280. The upper bound is the book's proof: `X² ≤ X`
gives `f'' ≤ f'(1 - f') ≤ 1/4` for `f = log E e^{λX}` (`iteratedDeriv_two_cgf_le`), Taylor's theorem gives
`E e^{λ(X - EX)} ≤ e^{λ²/8}` (`cgf_taylor`, `mgf_sub_mean_le`), independence multiplies the moment generating functions
(`iIndepFun.mgf_sum`), Markov's inequality with `λ = 4u/N` gives the upper tail `e^{-2u²/N}` (`upper_tail`), and the lower tail is the
upper tail of `N - Y` (`hoeffdingWith_two`).
Sharpness follows the book: fair coins, the central limit theorem (Mathlib, `tendstoInDistribution_inv_sqrt_mul_sum_sub`) with the
portmanteau inequality for the open set `{|x| > a}`, and the Gaussian lower bound on `(a, a + 1/2)` (the book's `(z, z + 1)` after
the scaling `a = z/2`, as the limit has variance `1/4`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LaplacianGrowth

universe u

section UpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem integrableExpSet_of_mem_Icc01 (hm : AEMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) [IsFiniteMeasure μ] :
    integrableExpSet X μ = Set.univ := by
  ext v
  simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact integrable_exp_mul_of_mem_Icc hm hX

/-- The book's bound `f'' ≤ 1/4` for `f(λ) = log E e^{λX}`, `X ∈ [0, 1]` (`chapter-rotor-basic.tex` lines 2233-2236): from
`X² ≤ X` one gets `f'' = E[X² e^{λX}]/E e^{λX} - f'² ≤ f'(1 - f') ≤ 1/4`. -/
theorem iteratedDeriv_two_cgf_le (hm : AEMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) :
    iteratedDeriv 2 (cgf X μ) v ≤ 1 / 4 := by
  have hv : v ∈ interior (integrableExpSet X μ) := by
    rw [integrableExpSet_of_mem_Icc01 hm hX, interior_univ]; trivial
  have hi : Integrable (fun ω => Real.exp (v * X ω)) μ := integrable_exp_mul_of_mem_Icc hm hX
  have hM : 0 < mgf X μ v := mgf_pos hi
  have hb : ∀ᵐ ω ∂μ, Real.exp (v * X ω) ≤ Real.exp |v| := by
    filter_upwards [hX] with ω hω
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [hω.1, hω.2])
  have hint1 : Integrable (fun ω => X ω * Real.exp (v * X ω)) μ := by
    refine Integrable.of_mem_Icc 0 (Real.exp |v|) (hm.mul (Real.measurable_exp.comp_aemeasurable (hm.const_mul v))) ?_
    filter_upwards [hX, hb] with ω h1 h2
    exact ⟨mul_nonneg h1.1 (Real.exp_pos _).le, (mul_le_of_le_one_left (Real.exp_pos _).le h1.2).trans h2⟩
  have hint2 : Integrable (fun ω => X ω ^ 2 * Real.exp (v * X ω)) μ := by
    refine Integrable.of_mem_Icc 0 (Real.exp |v|) ((hm.pow_const 2).mul (Real.measurable_exp.comp_aemeasurable (hm.const_mul v))) ?_
    filter_upwards [hX, hb] with ω h1 h2
    exact ⟨mul_nonneg (sq_nonneg _) (Real.exp_pos _).le,
      (mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith [h1.1, h1.2])).trans h2⟩
  -- `X² ≤ X`
  have hBA : ∫ ω, X ω ^ 2 * Real.exp (v * X ω) ∂μ ≤ ∫ ω, X ω * Real.exp (v * X ω) ∂μ := by
    refine integral_mono_ae hint2 hint1 ?_
    filter_upwards [hX] with ω h1
    exact mul_le_mul_of_nonneg_right (by nlinarith [h1.1, h1.2]) (Real.exp_pos _).le
  have hA0 : 0 ≤ ∫ ω, X ω * Real.exp (v * X ω) ∂μ :=
    integral_nonneg_of_ae (by filter_upwards [hX] with ω h1; exact mul_nonneg h1.1 (Real.exp_pos _).le)
  have hAM : ∫ ω, X ω * Real.exp (v * X ω) ∂μ ≤ mgf X μ v := by
    refine integral_mono_ae hint1 hi ?_
    filter_upwards [hX] with ω h1
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1.2
  rw [iteratedDeriv_two_cgf hv, deriv_cgf hv]
  set A := ∫ ω, X ω * Real.exp (v * X ω) ∂μ
  set B := ∫ ω, X ω ^ 2 * Real.exp (v * X ω) ∂μ
  have h1 : B / mgf X μ v ≤ A / mgf X μ v := div_le_div_of_nonneg_right hBA hM.le
  have h2 : 0 ≤ A / mgf X μ v := div_nonneg hA0 hM.le
  have h3 : A / mgf X μ v ≤ 1 := (div_le_one hM).2 hAM
  nlinarith [sq_nonneg (A / mgf X μ v - 1 / 2)]

/-- Taylor's theorem with the Lagrange remainder for `f = cgf X μ`, with `f(0) = 0` and `f'(0) = E X`
(`chapter-rotor-basic.tex` lines 2237-2238). -/
theorem cgf_taylor {t : ℝ} (ht : 0 < t) (hs : Set.Icc 0 t ⊆ interior (integrableExpSet X μ)) :
    ∃ u ∈ Set.Ioo 0 t, cgf X μ t = t * μ[X] + iteratedDeriv 2 (cgf X μ) u * t ^ 2 / 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 t) := uniqueDiffOn_Icc ht
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := hs ⟨le_refl 0, ht.le⟩
  obtain ⟨u, hu', h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := cgf X μ) (x := t) (x₀ := 0) (n := 1) ht.ne
    (by rw [Set.uIcc_of_lt ht]; exact (analyticOn_cgf.mono hs).contDiffOn hu)
  refine ⟨u, by rwa [Set.uIoo_of_lt ht] at hu', ?_⟩
  have hd : derivWithin (cgf X μ) (Set.Icc 0 t) 0 = μ[X] := by
    rw [(analyticAt_cgf h0).differentiableAt.derivWithin (hu 0 ⟨le_refl 0, ht.le⟩), deriv_cgf_zero h0]
    simp
  rw [Set.uIcc_of_lt ht] at h
  rw [taylor_within_apply] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.factorial_one,
    iteratedDerivWithin_zero, iteratedDerivWithin_one, hd, cgf_zero] at h
  simp only [Nat.cast_one, inv_one, one_mul, pow_zero, smul_eq_mul, sub_zero, Nat.factorial] at h
  linarith

/-- The book's bound `E e^{λ(X - EX)} ≤ e^{λ²/8}` for `λ ≥ 0` and `X ∈ [0, 1]` (`chapter-rotor-basic.tex` lines 2237-2240). -/
theorem mgf_sub_mean_le (hm : AEMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω => X ω - μ[X]) μ t ≤ Real.exp (t ^ 2 / 8) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [mgf_zero']
  have hi : Integrable (fun ω => Real.exp (t * X ω)) μ := integrable_exp_mul_of_mem_Icc hm hX
  have hs : Set.Icc 0 t ⊆ interior (integrableExpSet X μ) := by
    rw [integrableExpSet_of_mem_Icc01 hm hX, interior_univ]; exact Set.subset_univ _
  obtain ⟨u, -, hu⟩ := cgf_taylor ht hs
  have hf : cgf X μ t ≤ t * μ[X] + t ^ 2 / 8 := by
    have := iteratedDeriv_two_cgf_le hm hX u
    rw [hu]
    nlinarith [sq_nonneg t]
  have h1 : mgf (fun ω => X ω - μ[X]) μ t = Real.exp (t * -μ[X]) * mgf X μ t := by
    rw [← mgf_const_add (-μ[X])]
    simp only [sub_eq_add_neg, add_comm]
  rw [h1, ← exp_cgf hi, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end UpperBound

/-- The upper tail with the constant `2` (`chapter-rotor-basic.tex` lines 2241-2243): independence multiplies the moment
generating functions, Markov's inequality gives `exp(-λu + Nλ²/8)`, and `λ = 4u/N` gives `e^{-2u²/N}`. -/
theorem upper_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (hN : 1 ≤ N)
    (X : Fin N → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ ∑ i, (X i ω - ∫ ω', X i ω' ∂P)} ≤ Real.exp (-2 * u ^ 2 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set Z : Fin N → Ω → ℝ := fun i ω => X i ω - ∫ ω', X i ω' ∂P with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i => (hXm i).sub_const _
  have hZi : iIndepFun Z P := hind.comp (fun i x => x - ∫ ω', X i ω' ∂P) (fun i => measurable_id.sub_const _)
  set t : ℝ := 4 * u / N with ht
  have ht0 : 0 ≤ t := by positivity
  have hint : ∀ i, Integrable (fun ω => Real.exp (t * Z i ω)) P := fun i => by
    have hint1 : Integrable (X i) P := Integrable.of_mem_Icc 0 1 (hXm i).aemeasurable (ae_of_all _ (hX i))
    have hm1 : mgf (Z i) P t ≤ Real.exp (t ^ 2 / 8) := mgf_sub_mean_le (hXm i).aemeasurable (ae_of_all _ (hX i)) ht0
    have : Integrable (fun ω => Real.exp (t * (X i ω - ∫ ω', X i ω' ∂P))) P := by
      have h2 := integrable_exp_mul_of_mem_Icc (μ := P) (X := fun ω => X i ω - ∫ ω', X i ω' ∂P) (a := -1) (b := 1) (t := t)
        ((hXm i).sub_const _).aemeasurable (ae_of_all _ fun ω => by
          have h3 := hX i ω
          have h4 : (0 : ℝ) ≤ ∫ ω', X i ω' ∂P := integral_nonneg fun ω' => (hX i ω').1
          have h5 : ∫ ω', X i ω' ∂P ≤ 1 := by
            have := integral_mono (f := X i) (g := fun _ => (1 : ℝ)) hint1 (integrable_const _) fun ω' => (hX i ω').2
            simpa using this
          exact ⟨by linarith [h3.1], by linarith [h3.2]⟩)
      exact h2
    exact this
  have hS : Integrable (fun ω => Real.exp (t * (∑ i ∈ Finset.univ, Z i) ω)) P :=
    hZi.integrable_exp_mul_sum hZm (fun i _ => hint i)
  have hmark := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ Finset.univ, Z i) u ht0 hS
  have hprod : mgf (∑ i ∈ Finset.univ, Z i) P t = ∏ i, mgf (Z i) P t := hZi.mgf_sum hZm Finset.univ
  have hle : ∏ i, mgf (Z i) P t ≤ Real.exp (N * (t ^ 2 / 8)) := by
    calc ∏ i, mgf (Z i) P t ≤ ∏ _i : Fin N, Real.exp (t ^ 2 / 8) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => mgf_sub_mean_le (hXm i).aemeasurable (ae_of_all _ (hX i)) ht0
      _ = Real.exp (N * (t ^ 2 / 8)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hset : {ω | u ≤ ∑ i, (X i ω - ∫ ω', X i ω' ∂P)} = {ω | u ≤ (∑ i ∈ Finset.univ, Z i) ω} := by
    ext ω; simp [hZ, Finset.sum_apply]
  rw [hset]
  refine hmark.trans ?_
  rw [hprod]
  calc Real.exp (-t * u) * ∏ i, mgf (Z i) P t ≤ Real.exp (-t * u) * Real.exp (N * (t ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-2 * u ^ 2 / N) := by
        rw [← Real.exp_add]
        congr 1
        rw [ht]
        field_simp
        ring

/-- The upper bound with the constant `2`, for every probability space (`chapter-rotor-basic.tex` lines 2226-2244): the
upper tail by `upper_tail`, the lower tail by applying it to `1 - X_i` (the book's `N - Y`), and the sum of the two bounds. -/
theorem hoeffdingWith_two : HoeffdingWith.{u} 2 := by
  intro Ω _ P _ N hN X hXm hind hX t ht
  set m : Fin N → ℝ := fun i => ∫ ω', X i ω' ∂P with hm
  have hint : ∀ i, Integrable (X i) P := fun i => Integrable.of_mem_Icc 0 1 (hXm i).aemeasurable (ae_of_all _ (hX i))
  have hup := upper_tail P N hN X hXm hind hX ht
  -- the lower tail: `N - Y = ∑ (1 - X_i)`
  have hY : ∀ i ω, (fun i ω => 1 - X i ω) i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω => by
    have := hX i ω
    exact ⟨by simp only; linarith [this.2], by simp only; linarith [this.1]⟩
  have hdn := upper_tail P N hN (fun i ω => 1 - X i ω) (fun i => measurable_const.sub (hXm i))
    (hind.comp (fun _ x => 1 - x) (fun _ => measurable_const.sub measurable_id)) hY ht
  have hsum : ∫ ω', ∑ i, X i ω' ∂P = ∑ i, m i := integral_finsetSum _ fun i _ => hint i
  have hsub' : {ω | t < |∑ i, X i ω - ∫ ω', ∑ i, X i ω' ∂P|} ⊆
      {ω | t ≤ ∑ i, (X i ω - ∫ ω', X i ω' ∂P)} ∪
        {ω | t ≤ ∑ i, ((fun i ω => 1 - X i ω) i ω - ∫ ω', (fun i ω => 1 - X i ω) i ω' ∂P)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, hsum] at hω
    have e : ∑ i, X i ω - ∑ i, m i = ∑ i, (X i ω - ∫ ω', X i ω' ∂P) := by simp [hm, Finset.sum_sub_distrib]
    have e' : ∑ i, ((fun i ω => 1 - X i ω) i ω - ∫ ω', (fun i ω => 1 - X i ω) i ω' ∂P) =
        -(∑ i, (X i ω - ∫ ω', X i ω' ∂P)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only
      rw [integral_sub (integrable_const _) (hint i)]
      simp
    rw [e] at hω
    rcases lt_abs.1 hω with h | h
    · exact Or.inl h.le
    · exact Or.inr (show t ≤ _ by rw [e']; linarith)
  refine (measure_mono hsub').trans ((measure_union_le _ _).trans ?_)
  have h1 := ofReal_measureReal (μ := P) (s := {ω | t ≤ ∑ i, (X i ω - ∫ ω', X i ω' ∂P)})
  have h2 := ofReal_measureReal (μ := P)
    (s := {ω | t ≤ ∑ i, ((fun i ω => 1 - X i ω) i ω - ∫ ω', (fun i ω => 1 - X i ω) i ω' ∂P)})
  rw [← h1, ← h2, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by
    have e : -2 * t ^ 2 / (N : ℝ) = -(2 : ℝ) * t ^ 2 / N := rfl
    linarith)

/-- The Gaussian tail: the interval `(a, a + 1/2)` carries mass at least `1/2` times the density at `a + 1/2`. -/
theorem gaussian_tail_lower (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal ((1 / 2) * gaussianPDFReal 0 (1 / 4 : ℝ).toNNReal (a + 1 / 2)) ≤
      gaussianReal 0 (1 / 4 : ℝ).toNNReal {x | a < |x|} := by
  have hv : (1 / 4 : ℝ).toNNReal ≠ 0 := by simp
  have hsub : Set.Ioo a (a + 1 / 2) ⊆ {x : ℝ | a < |x|} := by
    intro x hx
    exact lt_of_lt_of_le hx.1 (le_abs_self x)
  refine le_trans ?_ (measure_mono hsub)
  rw [gaussianReal_apply _ hv]
  calc ENNReal.ofReal ((1 / 2) * gaussianPDFReal 0 (1 / 4 : ℝ).toNNReal (a + 1 / 2))
      = ∫⁻ _ in Set.Ioo a (a + 1 / 2), gaussianPDF 0 (1 / 4 : ℝ).toNNReal (a + 1 / 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, gaussianPDF_def]
        simp only [add_sub_cancel_left]
        rw [mul_comm, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    _ ≤ _ := by
        refine setLIntegral_mono (measurable_gaussianPDF _ _) fun x hx => ?_
        simp only [gaussianPDF_def]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : 0 ≤ x := by linarith [hx.1]
        have h2 : x ≤ a + 1 / 2 := hx.2.le
        have hc : ((1 / 4 : ℝ).toNNReal : ℝ) = 1 / 4 := Real.coe_toNNReal _ (by norm_num)
        rw [hc]
        simp only [sub_zero]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        nlinarith

/-- For `c > 2` the Gaussian tail beats `2 e^{-c a^2}` for large `a` (`chapter-rotor-basic.tex` lines 2272-2277). -/
theorem exists_gap (c : ℝ) (hc : 2 < c) :
    ∃ a : ℝ, 0 ≤ a ∧ 2 * Real.exp (-c * a ^ 2) < (1 / 2) * gaussianPDFReal 0 (1 / 4 : ℝ).toNNReal (a + 1 / 2) := by
  have hcv : ((1 / 4 : ℝ).toNNReal : ℝ) = 1 / 4 := Real.coe_toNNReal _ (by norm_num)
  set D : ℝ := (1 / 2) * (√(2 * Real.pi * (1 / 4)))⁻¹ with hD
  have hDpos : 0 < D := by positivity
  set M : ℝ := 2 / D with hM
  have hMpos : 0 ≤ M := by positivity
  set ε : ℝ := c - 2 with hε
  have hεpos : 0 < ε := by linarith
  refine ⟨max 1 ((M + 3) / ε), by positivity, ?_⟩
  set a : ℝ := max 1 ((M + 3) / ε) with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have hεa : M + 3 ≤ ε * a := by
    have : (M + 3) / ε ≤ a := le_max_right _ _
    rwa [div_le_iff₀ hεpos, mul_comm] at this
  have hE : M < c * a ^ 2 - 2 * (a + 1 / 2) ^ 2 := by
    have : ε * a ^ 2 - 2 * a - 1 / 2 ≥ M := by nlinarith
    nlinarith
  have hexp : M < Real.exp (c * a ^ 2 - 2 * (a + 1 / 2) ^ 2) := by
    linarith [Real.add_one_le_exp (c * a ^ 2 - 2 * (a + 1 / 2) ^ 2)]
  have e1 : (1 / 2) * gaussianPDFReal 0 (1 / 4 : ℝ).toNNReal (a + 1 / 2) = D * Real.exp (-2 * (a + 1 / 2) ^ 2) := by
    rw [gaussianPDFReal_def]
    simp only [hcv, sub_zero]
    have : -(a + 1 / 2) ^ 2 / (2 * (1 / 4 : ℝ)) = -2 * (a + 1 / 2) ^ 2 := by ring
    rw [this, hD]
    ring
  rw [e1]
  have e2 : Real.exp (-2 * (a + 1 / 2) ^ 2) = Real.exp (c * a ^ 2 - 2 * (a + 1 / 2) ^ 2) * Real.exp (-c * a ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  have h3 : 2 < D * Real.exp (c * a ^ 2 - 2 * (a + 1 / 2) ^ 2) := by
    have := (div_lt_iff₀ hDpos).1 (hM ▸ hexp : 2 / D < _)
    linarith
  have h4 : 0 < Real.exp (-c * a ^ 2) := Real.exp_pos _
  nlinarith

/-- The fair coin on `ULift Bool`. -/
noncomputable def coinLaw : Measure (ULift.{u} Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (ULift.up true) + Measure.dirac (ULift.up false))

instance : IsProbabilityMeasure coinLaw.{u} :=
  ⟨by
    simp only [coinLaw, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

theorem coin_integral (φ : ULift.{u} Bool → ℝ) : ∫ b, φ b ∂coinLaw.{u} = (φ (ULift.up true) + φ (ULift.up false)) / 2 := by
  have hi : ∀ x : ULift.{u} Bool, Integrable φ (Measure.dirac x) := fun x => Integrable.of_finite
  unfold coinLaw
  rw [integral_smul_measure, integral_add_measure (hi _) (hi _), integral_dirac, integral_dirac]
  simp
  ring

/-- The indicator of the coin. -/
def coinVal (b : ULift.{u} Bool) : ℝ := if b.down then 1 else 0

theorem measurable_coinVal : Measurable coinVal.{u} := by
  have : coinVal.{u} = (fun b : Bool => if b then (1 : ℝ) else 0) ∘ ULift.down := rfl
  rw [this]
  exact (measurable_from_top).comp measurable_down

theorem coinVal_mem (b : ULift.{u} Bool) : coinVal b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coinVal; split_ifs <;> simp

/-- Sharpness (`chapter-rotor-basic.tex` lines 2262-2277): for `c > 2` the inequality fails for sums of fair coins. -/
theorem not_hoeffdingWith (c : ℝ) (hc : 2 < c) : ¬ HoeffdingWith.{u} c := by
  intro H
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ := exists_iid ℕ coinLaw.{u}
  set Y : ℕ → Ω → ℝ := fun i ω => coinVal (X i ω) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => measurable_coinVal.comp (hXm i)
  have hYind : iIndepFun Y P := hind.comp (fun _ => coinVal) (fun _ => measurable_coinVal)
  have hmean : ∀ i, P[Y i] = 1 / 2 := by
    intro i
    have := (hlaw i).integral_comp (f := coinVal) measurable_coinVal.aestronglyMeasurable
    rw [show Y i = coinVal ∘ X i from rfl, this, coin_integral]
    simp [coinVal]
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i =>
    ((hlaw i).identDistrib (hlaw 0)).comp measurable_coinVal
  have hL2 : MemLp (Y 0) 2 P := MemLp.of_bound (hYm 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simpa using (by have := coinVal_mem (X 0 ω); simp [abs_of_nonneg this.1, this.2] : |coinVal (X 0 ω)| ≤ 1))
  have hvar : Var[Y 0; P] = 1 / 4 := by
    rw [variance_eq_integral (hYm 0).aemeasurable, hmean 0]
    have : ∀ ω, (Y 0 ω - 1 / 2) ^ 2 = 1 / 4 := by
      intro ω
      simp only [hY, coinVal]
      split_ifs <;> norm_num
    simp only [this]
    simp
  have hGauss : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Y 0; P].toNNReal) (gaussianReal 0 (1 / 4 : ℝ).toNNReal) := by
    rw [hvar]; exact HasLaw.id
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hGauss hL2 hYind hident
  obtain ⟨a, ha0, hgap⟩ := exists_gap c hc
  set G : Set ℝ := {x | a < |x|} with hG
  have hGo : IsOpen G := isOpen_lt continuous_const continuous_abs
  have key := ProbabilityMeasure.le_liminf_measure_open_of_tendsto clt.tendsto hGo
  have hint : ∀ i, Integrable (Y i) P := fun i => Integrable.of_mem_Icc 0 1 (hYm i).aemeasurable
    (ae_of_all _ fun ω => coinVal_mem _)
  have hupper : ∀ n : ℕ, 1 ≤ n →
      P.map (fun ω => (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * P[Y 0])) G ≤
        ENNReal.ofReal (2 * Real.exp (-c * a ^ 2)) := by
    intro n hn
    rw [Measure.map_apply₀ (clt.forall_aemeasurable n) hGo.nullMeasurableSet]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hH := H P n hn (fun i : Fin n => Y i) (fun i => hYm i) (hYind.precomp Fin.val_injective)
      (fun i ω => coinVal_mem _) (a * √(n : ℝ)) (by positivity)
    have hsum : ∫ ω', ∑ i : Fin n, Y i ω' ∂P = n / 2 := by
      rw [integral_finsetSum Finset.univ (fun (i : Fin n) _ => hint (i : ℕ))]
      simp [hmean]
      ring
    refine le_trans (measure_mono ?_) (hH.trans (le_of_eq ?_))
    · intro ω hω
      simp only [Set.mem_preimage, hG, Set.mem_setOf_eq] at hω ⊢
      have hs : ∑ i : Fin n, Y i ω = ∑ k ∈ Finset.range n, Y k ω := Fin.sum_univ_eq_sum_range (fun k => Y k ω) n
      rw [hsum, hs]
      rw [hmean 0, abs_mul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hn'))] at hω
      have h1 : a * √(n : ℝ) < |∑ k ∈ Finset.range n, Y k ω - n * (1 / 2)| := by
        have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
        rw [inv_mul_eq_div, lt_div_iff₀ hs0] at hω
        exact hω
      have e : (n : ℝ) / 2 = n * (1 / 2) := by ring
      rw [e]; exact h1
    · congr 2
      rw [mul_pow, Real.sq_sqrt hn'.le]
      field_simp
  have hlim : gaussianReal 0 (1 / 4 : ℝ).toNNReal G ≤ ENNReal.ofReal (2 * Real.exp (-c * a ^ 2)) := by
    refine le_trans ?_ (Filter.liminf_le_of_frequently_le' (Filter.eventually_atTop.2 ⟨1, fun n hn => hupper n hn⟩).frequently)
    simpa using key
  have hlow := gaussian_tail_lower a ha0
  have := hlow.trans hlim
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith


/-- `l.comb-concentration` (`chapter-rotor-basic.tex` lines 2220-2280). -/
theorem comb_concentration : HoeffdingWith.{u} 2 ∧ ∀ c : ℝ, 2 < c → ¬ HoeffdingWith.{u} c :=
  ⟨hoeffdingWith_two, fun c hc => not_hoeffdingWith c hc⟩

end LaplacianGrowth
