import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinality
import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinalitySums
import LaplacianGrowth.Potential.DiscreteHarnackBalls

/-!
# `x.hd-cardinality` (b): one-step bound and radius of external DLA, `d ≥ 3`

`chapter-external-dla.tex` (pin `65beea4`) lines 1388-1407; solution `chapter-solutions.tex` lines 3873-3891. Here
`α = (d - 2)/d` and the hypothesis `hcap` is the capacity bound of (a), `1/cap(K) ≤ C |K|^{-α}`
(`one_div_zdCap_le`).

* lines 3873-3875: `𝒳̄_{j-1}` has at least `j` sites, so by `eq:hd-dla-law` and (a) `P{Z_j = z ∣ 𝓕_{j-1}} ≤ C j^{-α}`
  (`one_div_zdCap_closure_le`, `condProb_le`; library `hd_one_step`, which is `eq:hd-dla-law` with `esc ≤ 1`);
* lines 3875-3878: if `rad(𝒳_n) ≥ ℓ`, the ancestral path of a site of maximal norm gives `ℓ` sites forming a
  nearest-neighbour path from a neighbour of `0`, added at times `1 ≤ j_1 < ⋯ < j_ℓ ≤ n` (`subset_iUnion_stepPath`;
  library `HighDimAncestral.exists_ancestral_path`);
* lines 3878-3880: for a fixed path and fixed times, conditioning successively on `𝓕_{j_ℓ - 1}, …, 𝓕_{j_1 - 1}`, the
  event has probability at most `∏_i C j_i^{-α}` (`measure_inter_path_le_card`; library
  `HighDimLawler.lintegral_prod_attachWeight_le`, which is the successive conditioning);
* lines 3880-3886: at most `(2d)^ℓ` paths (`stepPath`: a path from `0` is determined by its `ℓ` steps), the sum over
  times (`sum_timeChoices_prod_le`, `sum_rpow_neg_le`, `pow_div_factorial_le`), so
  `P{rad(𝒳_n) ≥ ℓ} ≤ (C_1 n^{2/d}/ℓ)^ℓ` with `C_1 = d² e C` (`measure_le_zdRad_le`);
* lines 3886-3891: with `ℓ = ⌈2C_1 n^{2/d}⌉` the bound is at most `2^{-ℓ}`, summable in `n`, and Borel-Cantelli
  (`ae_eventually_zdRad_le`).

FILL: the exponent `-α ≤ 0`; the finite closure as a `Finset`; `|p_j| ≤ j` along a nearest-neighbour path from `0`
(so the path has at least `ℓ` steps); the positivity of `C` in the successive conditioning (the weight is `∞` on the
null event `{Z_j = z, ℋ = 0}`); `ℓ = 0` at `n = 0`; `⌈x⌉ < x + 1` and `n^{2/d} ≥ 1`, so the final constant is
`2C_1 + 1`.
-/

universe u

namespace LaplacianGrowth.ExternalDLA.ExercisesCardinality

open MeasureTheory Filter Topology
open scoped ENNReal ProbabilityTheory
open LaplacianGrowth HighDimLawler

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- FILL: the exponent `-α = -(d - 2)/d` is nonpositive for `d ≥ 2`. -/
theorem neg_exponent_nonpos (hd : 2 ≤ d) : -((d : ℝ) - 2) / d ≤ 0 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [neg_div]
  exact neg_nonpos.2 (div_nonneg (by linarith) (by linarith))

/-- Lines 3873-3874: the closure `𝒳̄_n = 𝒳_n ∪ ∂𝒳_n` has at least `n + 1` sites (`IsGrowthProcess.card`), so by (a)
`1/cap(𝒳̄_n) ≤ C (n + 1)^{-α}`. FILL: `𝒳̄_n` is finite and is read as a `Finset`. -/
theorem one_div_zdCap_closure_le (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) :
    1 / zdCap d ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) ≤
      C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d) := by
  have hKfin : ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))).Finite :=
    (X n ω).finite_toSet.union (BallExit.outerBoundary_finite _ (X n ω).finite_toSet)
  have hsub : X n ω ⊆ hKfin.toFinset := fun x hx => hKfin.mem_toFinset.2 (Or.inl (Finset.mem_coe.2 hx))
  have hne : hKfin.toFinset.Nonempty := ⟨0, hsub (h.zero_mem n ω)⟩
  have h1 := hcap _ hne
  rw [hKfin.coe_toFinset] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hcard : (n : ℝ) + 1 ≤ hKfin.toFinset.card := by
    have := Finset.card_le_card hsub
    rw [h.card] at this
    exact_mod_cast this
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hcard (neg_exponent_nonpos (by omega))

/-- Lines 3873-3875 (S5): `P{Z_{n+1} = z ∣ 𝓕_n} ≤ C (n + 1)^{-α}` almost surely, by `eq:hd-dla-law` with `esc ≤ 1`
(library `hd_one_step`) and `one_div_zdCap_closure_le`. -/
theorem condProb_le (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ z : Fin d → ℤ,
      (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω ≤ C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d) := by
  filter_upwards [hd_one_step hd_harmonic hd h n] with ω hω z
  exact (hω.1 z).trans (one_div_zdCap_closure_le hd hC hcap h.toIsGrowthProcess n ω)

/-- Line 3874: the conditional probability `ℋ_{∂𝒳_n}(z) = esc_{𝒳̄_n}(z)/cap(𝒳̄_n)` of `eq:hd-dla-law` (library
`zdHarmonicMeasureInf_outerBoundary_eq`) is at most `C (n + 1)^{-α}`, pathwise. -/
theorem zdHarmonicMeasureInf_outerBoundary_le (hd : 3 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) (u : Fin d → ℤ) :
    zdHarmonicMeasureInf d ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) u ≤
      C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d) := by
  rw [zdHarmonicMeasureInf_outerBoundary_eq hd ⟨0, h.zero_mem n ω⟩ u]
  exact (div_le_div_of_nonneg_right (zdEsc_le_one _ u) (zdCap_nonneg _)).trans
    (one_div_zdCap_closure_le hd hC hcap h n ω)

/-- Lines 3878-3880 (S7): for fixed sites `u_1, …, u_ℓ` and fixed times `1 ≤ t_1 < ⋯ < t_ℓ`,
`P{Z_{t_i} = u_i for all i} ≤ ∏_i C t_i^{-α}`, by conditioning successively on `𝓕_{t_ℓ - 1}, …, 𝓕_{t_1 - 1}` (library
`lintegral_prod_attachWeight_le`: the product of the weights `𝟙{Z_{t_i} = u_i}/ℋ_{∂𝒳_{t_i - 1}}(u_i)` has expectation at
most one) and `ℋ_{∂𝒳_{t_i - 1}}(u_i) ≤ C t_i^{-α}` (`zdHarmonicMeasureInf_outerBoundary_le`). -/
theorem measure_inter_path_le_card (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) {ℓ : ℕ} (t : Fin ℓ → ℕ) (ht : StrictMono t)
    (ht1 : ∀ i, 1 ≤ t i) (u : Fin ℓ → Fin d → ℤ) :
    μ (⋂ i, Z (t i) ⁻¹' {u i}) ≤ ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) := by
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  haveI := hg.isProbabilityMeasure
  have hBpos : ∀ i, 0 < C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d) := fun i => by
    have : (0 : ℝ) < t i := Nat.cast_pos.2 (ht1 i)
    positivity
  have hE : MeasurableSet (⋂ i, Z (t i) ⁻¹' {u i}) := MeasurableSet.iInter fun i => by
    obtain ⟨n, hn⟩ : ∃ n, t i = n + 1 := ⟨t i - 1, by have := ht1 i; omega⟩
    rw [hn]
    exact hg.measurable_Z n (measurableSet_singleton _)
  have hpt : ∀ ω, (⋂ i, Z (t i) ⁻¹' {u i}).indicator 1 ω ≤
      (∏ i, attachWeight X Z (t i) (u i) ω) * ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) := by
    intro ω
    by_cases hω : ω ∈ ⋂ i, Z (t i) ⁻¹' {u i}
    · rw [Set.indicator_of_mem hω, Pi.one_apply, ENNReal.ofReal_prod_of_nonneg fun i _ => (hBpos i).le,
        ← Finset.prod_mul_distrib]
      refine Finset.one_le_prod' fun i _ => ?_
      have hZ : Z (t i) ω = u i := Set.mem_iInter.1 hω i
      obtain ⟨n, hn⟩ : ∃ n, t i = n + 1 := ⟨t i - 1, by have := ht1 i; omega⟩
      have haw : attachWeight X Z (t i) (u i) ω =
          (ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) (u i)))⁻¹ := by
        unfold attachWeight
        rw [Set.indicator_of_mem (show ω ∈ Z (t i) ⁻¹' {u i} from hZ), hn, Nat.add_sub_cancel]
      have hq := zdHarmonicMeasureInf_outerBoundary_le hd hC.le hcap hg n ω (u i)
      have hBi : C * ((t i : ℕ) : ℝ) ^ (-((d : ℝ) - 2) / d) = C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d) := by
        rw [hn, Nat.cast_add, Nat.cast_one]
      rw [haw]
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal (C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)))⁻¹ *
            ENNReal.ofReal (C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) :=
            (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hBpos i)).ne' ENNReal.ofReal_ne_top).symm
        _ ≤ _ := mul_le_mul_left (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by rw [hBi]; exact hq))) _
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  calc μ (⋂ i, Z (t i) ⁻¹' {u i}) = ∫⁻ ω, (⋂ i, Z (t i) ⁻¹' {u i}).indicator 1 ω ∂μ :=
        (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ ω, (∏ i, attachWeight X Z (t i) (u i) ω) *
          ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) ∂μ := lintegral_mono hpt
    _ = (∫⁻ ω, ∏ i, attachWeight X Z (t i) (u i) ω ∂μ) *
          ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ 1 * ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) := by
        refine mul_le_mul_left ?_ _
        have := lintegral_prod_attachWeight_le (by omega) h (k₀ := 0) (G := Set.univ) MeasurableSet.univ ℓ t u ht
          fun i => ht1 i
        rwa [Measure.restrict_univ, measure_univ] at this
    _ = _ := one_mul _

/-- Line 3880: the nearest-neighbour path from `0` with steps `(zd d).head 0 (k_i)`, `i < ℓ`: its `m`th site is the sum of
the first `m` steps. A path of `ℓ` steps from `0` is determined by its steps, each among the `2d` steps of `ℤ^d`, so
there are at most `(2d)^ℓ` such paths. -/
noncomputable def stepPath {ℓ : ℕ} (k : Fin ℓ → Fin (2 * d)) (m : ℕ) : Fin d → ℤ :=
  ∑ i ∈ Finset.range m, if h : i < ℓ then (zd d).head 0 (k ⟨i, h⟩) else 0

/-- Lines 3875-3878 (S6): if `rad(𝒳_n) ≥ ℓ`, take a site `w ∈ 𝒳_n` of maximal norm and its ancestral path
`p_0 = 0, …, p_L = w` (library `exists_ancestral_path`); `|p_j| ≤ j` (FILL), so `L ≥ ℓ`, and the sites
`p_1, …, p_ℓ` form a path from a neighbour of `0` whose steps are `k_1, …, k_ℓ`, added at the times
`1 ≤ τ_1 < ⋯ < τ_ℓ ≤ n`. -/
theorem subset_iUnion_stepPath (h : IsGrowthProcess μ X Z) {n ℓ : ℕ} :
    {ω | (ℓ : ℝ) ≤ zdRad (X n ω)} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin ℓ → Fin (2 * d))), ⋃ t ∈ timeChoices ℓ n,
        ⋂ i : Fin ℓ, Z (t i) ⁻¹' {stepPath k (i.val + 1)} := by
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω
  obtain ⟨w, hw, hwr⟩ := exists_zdNorm_eq_zdRad (⟨0, h.zero_mem n ω⟩ : (X n ω).Nonempty)
  obtain ⟨L, p, τ, hp0, hpL, hadj, hτ, hτL, hZ⟩ := exists_ancestral_path h ω n hw
  -- `|p_j| ≤ j` (FILL)
  have hnorm : ∀ j ≤ L, zdNorm (p j) ≤ j := by
    intro j
    induction j with
    | zero => intro _; rw [hp0]; simp [zdNorm]
    | succ j ih =>
      intro hj
      have := DiscreteHarnack.zdNorm_le_of_adj (hadj j (by omega))
      push_cast
      linarith [ih (by omega)]
  have hℓL : ℓ ≤ L := by
    have h1 := hnorm L le_rfl
    rw [hpL, hwr] at h1
    exact_mod_cast hω.trans h1
  have hstep : ∀ i : Fin ℓ, ∃ k : Fin (2 * d), (zd d).head 0 k = p (i.val + 1) - p i.val := fun i => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (HighDimAncestral.sub_mem_steps_of_adj (hadj i.val (by omega)))
    exact ⟨k, hk⟩
  choose k hk using hstep
  have hpath : ∀ m ≤ ℓ, stepPath k m = p m := by
    intro m
    induction m with
    | zero => intro _; simp [stepPath, hp0]
    | succ m ih =>
      intro hm
      have e : stepPath k (m + 1) = stepPath k m + (if h : m < ℓ then (zd d).head 0 (k ⟨m, h⟩) else 0) :=
        Finset.sum_range_succ _ _
      have hkm := hk ⟨m, by omega⟩
      simp only at hkm
      rw [e, ih (by omega), dif_pos (by omega), hkm]
      abel
  refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ _, Set.mem_iUnion₂.2 ⟨fun i => τ (i.val + 1), ?_, ?_⟩⟩
  · refine mem_timeChoices (fun a b hab => hτ (by have : a.val < b.val := hab; omega))
      fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have := hτ (show 0 < i.val + 1 by omega)
      show 1 ≤ τ (i.val + 1)
      omega
    · exact (hτ.monotone (by omega : i.val + 1 ≤ L)).trans hτL
  · refine Set.mem_iInter.2 fun i => ?_
    show Z (τ (i.val + 1)) ω = stepPath k (i.val + 1)
    rw [hZ _ (by omega) (by omega), hpath _ (by omega)]

/-- Lines 3880-3886 (S8, S9): `P{rad(𝒳_n) ≥ ℓ} ≤ (C_1 n^{2/d}/ℓ)^ℓ` with `C_1 = d² e C`, for `ℓ ≥ 1`. The event is
covered by the `(2d)^ℓ` paths and the increasing times (`subset_iUnion_stepPath`); each has probability at most
`∏_i C j_i^{-α}` (`measure_inter_path_le_card`); the sum over the times is at most `(C ∑_{j ≤ n} j^{-α})^ℓ/ℓ!`
(`sum_timeChoices_prod_le`), `∑_{j ≤ n} j^{-α} ≤ (d/2) n^{2/d}` (`sum_rpow_neg_le`) and `ℓ! ≥ (ℓ/e)^ℓ`
(`pow_div_factorial_le`). -/
theorem measure_le_zdRad_le (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    μ {ω | (ℓ : ℝ) ≤ zdRad (X n ω)} ≤
      ENNReal.ofReal (((d : ℝ) ^ 2 * Real.exp 1 * C * (n : ℝ) ^ (2 / (d : ℝ)) / ℓ) ^ ℓ) := by
  classical
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  have hf0 : ∀ j : ℕ, 0 ≤ C * (j : ℝ) ^ (-((d : ℝ) - 2) / d) :=
    fun j => mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  have hS0 : 0 ≤ ∑ t ∈ timeChoices ℓ n, ∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d) :=
    Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun i _ => hf0 _
  have hN0 : 0 ≤ (n : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  -- the real bound (lines 3881-3886)
  have hreal : (2 * (d : ℝ)) ^ ℓ * ∑ t ∈ timeChoices ℓ n, ∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d) ≤
      ((d : ℝ) ^ 2 * Real.exp 1 * C * (n : ℝ) ^ (2 / (d : ℝ)) / ℓ) ^ ℓ := by
    have h1 := sum_timeChoices_prod_le (fun j => C * (j : ℝ) ^ (-((d : ℝ) - 2) / d)) hf0 ℓ n
    have h2 : ∑ j ∈ Finset.Icc 1 n, C * (j : ℝ) ^ (-((d : ℝ) - 2) / d) ≤
        C * ((d / 2) * (n : ℝ) ^ (2 / (d : ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_neg_le (by omega) n) hC.le
    have h3 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hf0 j) h2 ℓ)
      (Nat.cast_nonneg ℓ.factorial)
    calc (2 * (d : ℝ)) ^ ℓ * ∑ t ∈ timeChoices ℓ n, ∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)
        ≤ (2 * (d : ℝ)) ^ ℓ * ((C * ((d / 2) * (n : ℝ) ^ (2 / (d : ℝ)))) ^ ℓ / ℓ.factorial) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ = (2 * d * (C * ((d / 2) * (n : ℝ) ^ (2 / (d : ℝ))))) ^ ℓ / ℓ.factorial := by
          rw [← mul_div_assoc, ← mul_pow]
      _ ≤ (Real.exp 1 * (2 * d * (C * ((d / 2) * (n : ℝ) ^ (2 / (d : ℝ))))) / ℓ) ^ ℓ :=
          pow_div_factorial_le (by positivity) hℓ
      _ = _ := by ring
  calc μ {ω | (ℓ : ℝ) ≤ zdRad (X n ω)}
      ≤ μ (⋃ k ∈ (Finset.univ : Finset (Fin ℓ → Fin (2 * d))), ⋃ t ∈ timeChoices ℓ n,
          ⋂ i : Fin ℓ, Z (t i) ⁻¹' {stepPath k (i.val + 1)}) := measure_mono (subset_iUnion_stepPath hg)
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin ℓ → Fin (2 * d))), ∑ t ∈ timeChoices ℓ n,
          ENNReal.ofReal (∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun t ht => by
            obtain ⟨htm, ht1⟩ := of_mem_timeChoices ht
            exact measure_inter_path_le_card hd hC hcap h t htm ht1 _))
    _ = (((2 * d) ^ ℓ : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (∑ t ∈ timeChoices ℓ n, ∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_sum_of_nonneg fun t _ => Finset.prod_nonneg fun i _ => hf0 _]
    _ = ENNReal.ofReal ((2 * (d : ℝ)) ^ ℓ *
          ∑ t ∈ timeChoices ℓ n, ∏ i, C * (t i : ℝ) ^ (-((d : ℝ) - 2) / d)) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- Lines 3886-3891 (S10): almost surely `rad(𝒳_n) ≤ (2C_1 + 1) n^{2/d}` for all large `n`, `C_1 = d² e C`. With
`ℓ_n = ⌈2C_1 n^{2/d}⌉`, `measure_le_zdRad_le` gives `P{rad(𝒳_n) ≥ ℓ_n} ≤ 2^{-ℓ_n}`, which is summable
(`summable_two_pow_neg`), so by Borel-Cantelli (Mathlib `ae_eventually_notMem`) `rad(𝒳_n) < ℓ_n` eventually, and
`ℓ_n < 2C_1 n^{2/d} + 1 ≤ (2C_1 + 1) n^{2/d}` for `n ≥ 1` (FILL). -/
theorem ae_eventually_zdRad_le (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    (hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d))
    (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      zdRad (X n ω) ≤ (2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) + 1) * (n : ℝ) ^ (2 / (d : ℝ)) := by
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  haveI := hg.isProbabilityMeasure
  have hC₁ : 0 < (d : ℝ) ^ 2 * Real.exp 1 * C := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hN0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (2 / (d : ℝ)) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hbound : ∀ n : ℕ,
      μ {ω | ((⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊ : ℕ) : ℝ) ≤ zdRad (X n ω)} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ ⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊) := by
    intro n
    rcases Nat.eq_zero_or_pos ⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊ with h0 | hpos
    · rw [h0, pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
    · refine (measure_le_zdRad_le hd hC hcap h hpos).trans (ENNReal.ofReal_le_ofReal ?_)
      have hN := Nat.le_ceil (2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ)))
      have hℓ0 : (0 : ℝ) < (⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊ : ℕ) :=
        Nat.cast_pos.2 hpos
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg hC₁.le (hN0 n)) hℓ0.le) ?_ _
      rw [div_le_iff₀ hℓ0]
      linarith
  have hsum := summable_two_pow_neg (d := d) (by omega) (mul_pos two_pos hC₁)
    (fun n => ⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊) fun n => Nat.le_ceil _
  have htsum : ∑' n : ℕ, μ {ω | ((⌈2 * ((d : ℝ) ^ 2 * Real.exp 1 * C) * (n : ℝ) ^ (2 / (d : ℝ))⌉₊ : ℕ) : ℝ) ≤
      zdRad (X n ω)} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  have hn' := not_le.1 hn
  have hN1 : 1 ≤ (n : ℝ) ^ (2 / (d : ℝ)) := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg zero_le_two hC₁.le) (hN0 n))
  nlinarith

/-- `x.hd-cardinality` (65beea4 lines 1388-1407, solution `chapter-solutions.tex` lines 3857-3897). Part (a):
`two_mul_sum_green_le`, `one_div_zdCap_le`, `zdHarmonicMeasureInf_le_one_div_zdCap`. Part (b), with the constant `C` of
(a) increased by one: `condProb_le`, `measure_le_zdRad_le`, `ae_eventually_zdRad_le`. The one constant is
`2C_1 + 1`, `C_1 = d² e (C + 1)`, which is at least each of the constants of the parts. -/
theorem x_hd_cardinality :
    ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ,
      (∀ K : Finset (Fin d → ℤ), K.Nonempty →
        (∀ y : Fin d → ℤ, 2 * d * ∑ x ∈ K, zdGreen d (x - y) ≤ C * (K.card : ℝ) ^ (2 / (d : ℝ))) ∧
        (∀ x ∈ K, zdHarmonicMeasureInf d (K : Set (Fin d → ℤ)) x ≤ 1 / zdCap d (K : Set (Fin d → ℤ))) ∧
        1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
        (Z : ℕ → Ω → Fin d → ℤ),
        IsExternalDLA (zdHarmonicMeasureInf d) μ X Z →
          (∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ z : Fin d → ℤ,
            (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω ≤ C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d)) ∧
          (∀ n ℓ : ℕ, 1 ≤ n → 1 ≤ ℓ →
            μ {ω | (ℓ : ℝ) ≤ zdRad (X n ω)} ≤ ENNReal.ofReal ((C * (n : ℝ) ^ (2 / (d : ℝ)) / ℓ) ^ ℓ)) ∧
          ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (2 / (d : ℝ)) := by
  intro d hd
  obtain ⟨Ca, hCa0, hCa⟩ := one_div_zdCap_le hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  -- the constant `C = Ca + 1` of (b), and `C_1 = d² e C`
  have hC : (0 : ℝ) < Ca + 1 := by linarith
  have hcap : ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ (Ca + 1) * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d) := fun K hK =>
    (hCa K hK).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hC1 : Ca + 1 ≤ (d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1) := by
    have h9 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * Real.exp 1 := by nlinarith
    nlinarith
  have hCf : (d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1) ≤ 2 * ((d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1)) + 1 := by linarith
  have hCaf : Ca ≤ 2 * ((d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1)) + 1 := by linarith
  refine ⟨2 * ((d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1)) + 1, fun K hK => ⟨fun y => ?_, fun x hx => ?_, ?_⟩,
    fun Ω _ μ X Z h => ⟨fun n => ?_, fun n ℓ _ hℓ => ?_, ?_⟩⟩
  · exact ((hCa K hK).1 y).trans (mul_le_mul_of_nonneg_right hCaf (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · exact zdHarmonicMeasureInf_le_one_div_zdCap hd hK hx
  · exact (hCa K hK).2.trans (mul_le_mul_of_nonneg_right hCaf (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [condProb_le hd hC.le hcap h n] with ω hω z
    exact (hω z).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))
  · refine (measure_le_zdRad_le hd hC hcap h hℓ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hN : 0 ≤ (n : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hC10 : 0 ≤ (d : ℝ) ^ 2 * Real.exp 1 * (Ca + 1) := by positivity
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hC10 hN) (Nat.cast_nonneg ℓ))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCf hN) (Nat.cast_nonneg ℓ)) ℓ
  · exact ae_eventually_zdRad_le hd hC hcap h

end LaplacianGrowth.ExternalDLA.ExercisesCardinality
