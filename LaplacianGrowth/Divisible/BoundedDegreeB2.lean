import LaplacianGrowth.Divisible.BoundedDegreeB
import LaplacianGrowth.Divisible.CenteredMoments
import LaplacianGrowth.Divisible.BoundedDifferences

/-!
# Part (b) of `t.divsand-bounded-degree`, Steps 2 and 3 (`chapter-divisible-sandpile.tex`, lines 1169-1227)
-/

open MeasureTheory ProbabilityTheory

universe u

namespace LaplacianGrowth.BoundedDegreeB

variable {V : Type u} [DecidableEq V] (G : Digraph V)

open Digraph DiracPlusOne BoundedDegree

omit [DecidableEq V] in
/-- The payoff of a bounded stopping time is integrable along the walk. -/
theorem payoff_integrable (hc : G.IsStronglyConnected) [Nontrivial V] (ζ : V → ℝ) {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) {N : ℕ}
    (hTN : ∀ p, T p ≤ N) (x : V) : Integrable (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) driverLaw := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  haveI := countable_of_isStronglyConnected G hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact (G.rwRep_payoff_trunc ζ (G.rwRep_ball_finite x N) hT hTN x
    (fun ω k hk => G.rwRep_walkPath_mem_ball hdeg x ω hk.le)).2

/-- Book lines 1192-1196, one-sided: for a stopping time `T ≤ n`, changing `σ` changes `E_x[B_T]` by at most the expected number of visits,
weighted by `|σ - σ'|`, before time `n`; by `t.rwrep` this gives `U_n^σ(x) - U_n^{σ'}(x) ≤ ∑_v 𝒢_{<n}(x, v) |σ(v) - σ'(v)|`. -/
theorem odometer_sub_le (hc : G.IsStronglyConnected) [Nontrivial V] (σ σ' : V → ℝ) (n : ℕ) (x : V) :
    G.parallelOdometer σ n x - G.parallelOdometer σ' n x ≤ ∑ v ∈ Sset G n x, hh G n x v * |σ v - σ' v| := by
  obtain ⟨⟨T, hT, hTn, hTeq⟩, -⟩ := parallelOdometer_eq_max_walkExp G hc σ x n
  have hle := (parallelOdometer_eq_max_walkExp G hc σ' x n).2 T hT hTn
  have hcT : IsPathStoppingTime (fun _ : ℕ → V => n) := fun p p' k h _ => h
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  set ζ' : V → ℝ := fun v => (σ' v - 1) / G.deg v with hζ'
  set ζd : V → ℝ := fun v => (σ v - σ' v) / G.deg v with hζd
  set ζa : V → ℝ := fun v => |σ v - σ' v| / G.deg v with hζa
  have i1 := payoff_integrable G hc ζ hT hTn x
  have i2 := payoff_integrable G hc ζ' hT hTn x
  have id := payoff_integrable G hc ζd hT hTn x
  have ia := payoff_integrable G hc ζa hcT (fun _ => le_rfl) x
  have hTeq' : G.walkExp x (rwRepPayoff ζ T) = G.parallelOdometer σ n x := hTeq
  have hle' : G.walkExp x (rwRepPayoff ζ' T) ≤ G.parallelOdometer σ' n x := hle
  have hdiff : ∀ p, rwRepPayoff ζ T p - rwRepPayoff ζ' T p = rwRepPayoff ζd T p := fun p => by
    unfold rwRepPayoff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hζ, hζ', hζd]
    ring
  have hsub : G.walkExp x (rwRepPayoff ζ T) - G.walkExp x (rwRepPayoff ζ' T) = ∫ ω, rwRepPayoff ζd T (G.walkPath x ω) ∂driverLaw := by
    unfold Digraph.walkExp
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun ω => hdiff _)
  have hmono : ∫ ω, rwRepPayoff ζd T (G.walkPath x ω) ∂driverLaw ≤ ∫ ω, rwRepPayoff ζa (fun _ => n) (G.walkPath x ω) ∂driverLaw := by
    refine integral_mono id ia fun ω => ?_
    unfold rwRepPayoff
    calc ∑ k ∈ Finset.range (T (G.walkPath x ω)), ζd (G.walkPath x ω k)
        ≤ ∑ k ∈ Finset.range (T (G.walkPath x ω)), ζa (G.walkPath x ω k) :=
          Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range n, ζa (G.walkPath x ω k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hTn _)) fun k _ _ =>
            div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hZ : ∫ ω, rwRepPayoff ζa (fun _ => n) (G.walkPath x ω) ∂driverLaw = ∑ v ∈ Sset G n x, hh G n x v * |σ v - σ' v| := by
    have h := walkExp_const G hc (fun v => |σ v - σ' v| + 1) n x
    unfold Digraph.walkExp at h
    have e : (fun ω => ∑ k ∈ Finset.range n, ((|σ (G.walkPath x ω k) - σ' (G.walkPath x ω k)| + 1) - 1) / G.deg (G.walkPath x ω k)) =
        fun ω => rwRepPayoff ζa (fun _ => n) (G.walkPath x ω) := by
      funext ω
      unfold rwRepPayoff
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hζa, add_sub_cancel_right]
    rw [e] at h
    rw [h]
    unfold Zn
    exact Finset.sum_congr rfl fun v _ => by simp
  linarith

/-- The `ℓ¹`-Lipschitz bound on `U_n(x)` (book lines 1192-1196): `|U_n^σ(x) - U_n^{σ'}(x)| ≤ ∑_v 𝒢_{<n}(x, v) |σ(v) - σ'(v)|`. -/
theorem odometer_lip (hc : G.IsStronglyConnected) [Nontrivial V] (σ σ' : V → ℝ) (n : ℕ) (x : V) :
    |G.parallelOdometer σ n x - G.parallelOdometer σ' n x| ≤ ∑ v ∈ Sset G n x, hh G n x v * |σ v - σ' v| := by
  rw [abs_le]
  refine ⟨?_, odometer_sub_le G hc σ σ' n x⟩
  have := odometer_sub_le G hc σ' σ n x
  have e : ∑ v ∈ Sset G n x, hh G n x v * |σ' v - σ v| = ∑ v ∈ Sset G n x, hh G n x v * |σ v - σ' v| :=
    Finset.sum_congr rfl fun v _ => by rw [abs_sub_comm]
  linarith

section PZ

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Cauchy-Schwarz for square-integrable measurable functions. -/
theorem integral_mul_sq_le {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (hf2 : Integrable (fun ω => f ω ^ 2) P)
    (hg2 : Integrable (fun ω => g ω ^ 2) P) : (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P := by
  have hfg : Integrable (fun ω => f ω * g ω) P := by
    refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    show |f ω * g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f ω + g ω), sq_nonneg (f ω - g ω)]
  have hq : ∀ t : ℝ, 0 ≤ (∫ ω, g ω ^ 2 ∂P) * (t * t) + 2 * (∫ ω, f ω * g ω ∂P) * t + ∫ ω, f ω ^ 2 ∂P := by
    intro t
    have h0 : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have : ∫ ω, (f ω + t * g ω) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) + 2 * t * (∫ ω, f ω * g ω ∂P) + t ^ 2 * ∫ ω, g ω ^ 2 ∂P := by
      have e : ∀ ω, (f ω + t * g ω) ^ 2 = f ω ^ 2 + (2 * t) * (f ω * g ω) + t ^ 2 * g ω ^ 2 := fun ω => by ring
      simp only [e]
      have hA1 : Integrable (fun ω => f ω ^ 2 + 2 * t * (f ω * g ω)) P := hf2.add (hfg.const_mul _)
      rw [integral_add hA1 (hg2.const_mul _), integral_add hf2 (hfg.const_mul _),
        integral_const_mul, integral_const_mul]
    nlinarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- Paley-Zygmund type bound used in Step 2 (book lines 1202-1210): for `U ≥ 0` with mean `m > 0`,
`P{U ≥ m/2} ≥ m² / (4 E U²)`. -/
theorem paley_zygmund {U : Ω → ℝ} (hU : Measurable U) (hU1 : Integrable U P)
    (hU2 : Integrable (fun ω => U ω ^ 2) P) (hm : 0 < ∫ ω, U ω ∂P) :
    (∫ ω, U ω ∂P) ^ 2 / 4 ≤ (∫ ω, U ω ^ 2 ∂P) * P.real {ω | (∫ ω, U ω ∂P) / 2 ≤ U ω} := by
  set m := ∫ ω, U ω ∂P with hmdef
  set A : Set Ω := {ω | m / 2 ≤ U ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hU
  have hsplit : ∫ ω in A, U ω ∂P + ∫ ω in Aᶜ, U ω ∂P = m := integral_add_compl hAm hU1
  have hcompl : ∫ ω in Aᶜ, U ω ∂P ≤ m / 2 := by
    have h1 : ∫ ω in Aᶜ, U ω ∂P ≤ ∫ ω in Aᶜ, m / 2 ∂P :=
      setIntegral_mono_on hU1.integrableOn (integrable_const _).integrableOn hAm.compl fun ω hω => by
        simp only [hA, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω; exact hω.le
    refine h1.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    have : P.real Aᶜ ≤ 1 := measureReal_le_one
    nlinarith
  have hAint : m / 2 ≤ ∫ ω in A, U ω ∂P := by linarith
  set W : Ω → ℝ := A.indicator U with hW
  have hWm : Measurable W := hU.indicator hAm
  have hW2 : ∀ ω, W ω ^ 2 ≤ U ω ^ 2 := fun ω => by
    by_cases h : ω ∈ A
    · simp [hW, h]
    · simp only [hW, h, Set.indicator_of_notMem, not_false_eq_true]; nlinarith [sq_nonneg (U ω)]
  have hW2i : Integrable (fun ω => W ω ^ 2) P :=
    Integrable.mono' hU2 (hWm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hW2 ω)
  have hint1 : ∫ ω, W ω ∂P = ∫ ω in A, U ω ∂P := integral_indicator hAm
  have hind : Measurable (A.indicator (fun _ : Ω => (1 : ℝ))) := measurable_const.indicator hAm
  have hind2 : Integrable (fun ω => (A.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ 2) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hind.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ A <;> simp [h]
  have hWI : ∀ ω, W ω * A.indicator (fun _ : Ω => (1 : ℝ)) ω = W ω := fun ω => by
    by_cases h : ω ∈ A <;> simp [hW, h]
  have hcs := integral_mul_sq_le P hWm hind hW2i hind2
  simp only [hWI] at hcs
  have hI2 : ∫ ω, (A.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ 2 ∂P = P.real A := by
    have : ∀ ω, (A.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ 2 = A.indicator (fun _ : Ω => (1 : ℝ)) ω := fun ω => by
      by_cases h : ω ∈ A <;> simp [h]
    simp only [this]
    exact integral_indicator_one hAm
  rw [hI2, hint1] at hcs
  have hWU : ∫ ω, W ω ^ 2 ∂P ≤ ∫ ω, U ω ^ 2 ∂P := integral_mono hW2i hU2 hW2
  have hpA : 0 ≤ P.real A := measureReal_nonneg
  have hm2 : (m / 2) ^ 2 ≤ (∫ ω in A, U ω ∂P) ^ 2 := by nlinarith
  calc m ^ 2 / 4 = (m / 2) ^ 2 := by ring
    _ ≤ (∫ ω in A, U ω ∂P) ^ 2 := hm2
    _ ≤ (∫ ω, W ω ^ 2 ∂P) * P.real A := hcs
    _ ≤ (∫ ω, U ω ^ 2 ∂P) * P.real A := mul_le_mul_of_nonneg_right hWU hpA

end PZ

section ZeroOne

/-- Kolmogorov's zero-one law in the form used in Step 3 (book lines 1216-1223): an event of the independent masses that is not changed by
modifying finitely many (bounded) masses is a tail event, hence has probability `0` or `1`. -/
theorem zero_one_finite_change [Countable V] [Infinite V] (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ s ∂ν, |s| ≤ C) (E : Set (V → ℝ)) (hE : MeasurableSet E)
    (hinv : ∀ (F : Finset V) (σ σ' : V → ℝ), (∀ v, |σ v| ≤ C) → (∀ v, |σ' v| ≤ C) → (∀ v ∉ F, σ v = σ' v) →
      (σ ∈ E ↔ σ' ∈ E)) :
    iidLaw V ν E = 0 ∨ iidLaw V ν E = 1 := by
  classical
  set P := iidLaw V ν with hP
  -- clip the masses to `[-C, C]`
  set clip : (V → ℝ) → (V → ℝ) := fun σ v => max (-C) (min C (σ v)) with hclip
  have hclipm : Measurable clip :=
    measurable_pi_lambda _ fun v => measurable_const.max (measurable_const.min (measurable_pi_apply v))
  have hclip_abs : ∀ σ v, |clip σ v| ≤ C := fun σ v => by
    simp only [hclip]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclip_id : ∀ σ : V → ℝ, (∀ v, |σ v| ≤ C) → clip σ = σ := fun σ h => by
    funext v
    have := abs_le.1 (h v)
    simp only [hclip]
    rw [min_eq_right this.2, max_eq_right this.1]
  set E' : Set (V → ℝ) := clip ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := hclipm hE
  have hae : E' =ᵐ[P] E := by
    filter_upwards [ae_all_coord_bound ν hC] with σ hσ
    show (clip σ ∈ E) = (σ ∈ E)
    rw [hclip_id σ hσ]
  rw [← measure_congr hae]
  have hinv' : ∀ (F : Finset V) (σ σ' : V → ℝ), (∀ v ∉ F, σ v = σ' v) → (σ ∈ E' ↔ σ' ∈ E') := by
    intro F σ σ' h
    simp only [hE', Set.mem_preimage]
    refine hinv F _ _ (hclip_abs σ) (hclip_abs σ') fun v hv => ?_
    simp only [hclip, h v hv]
  -- an enumeration of the vertices
  obtain ⟨hden⟩ := nonempty_denumerable V
  set e : ℕ ≃ V := (Denumerable.eqv V).symm with he
  have hind : iIndepFun (fun (v : V) (σ : V → ℝ) => σ v) P :=
    iIndepFun_infinitePi (P := fun _ : V => ν) (X := fun _ s => s) (fun _ => measurable_id)
  have hind' : iIndepFun (fun (k : ℕ) (σ : V → ℝ) => σ (e k)) P := hind.precomp e.injective
  set sk : ℕ → MeasurableSpace (V → ℝ) := fun k => MeasurableSpace.comap (fun σ : V → ℝ => σ (e k)) inferInstance with hsk
  have hind'' : iIndep sk P := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace ℝ)) _ P).1 hind'
  have hle : ∀ k, sk k ≤ (inferInstance : MeasurableSpace (V → ℝ)) := fun k =>
    ((measurable_pi_apply (e k)).comap_le)
  have htail : MeasurableSet[Filter.limsup sk Filter.atTop] E' := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    set f : (V → ℝ) → (V → ℝ) := fun σ v => if n ≤ e.symm v then σ v else 0 with hf
    have hfm : Measurable[⨆ i ≥ n, sk i, inferInstance] f := by
      refine @measurable_pi_lambda _ _ _ (⨆ i ≥ n, sk i) _ _ fun v => ?_
      by_cases hv : n ≤ e.symm v
      · simp only [hf, if_pos hv]
        have h1 : Measurable[sk (e.symm v), inferInstance] (fun σ : V → ℝ => σ v) := by
          have : (fun σ : V → ℝ => σ v) = fun σ => σ (e (e.symm v)) := by simp
          rw [this]
          exact comap_measurable _
        exact h1.mono (le_iSup₂ (f := fun i (_ : i ≥ n) => sk i) (e.symm v) hv) le_rfl
      · simp only [hf, if_neg hv]
        exact @measurable_const _ _ _ (⨆ i ≥ n, sk i) _
    have hEf : E' = f ⁻¹' E' := by
      ext σ
      simp only [Set.mem_preimage]
      refine hinv' ((Finset.range n).image e) σ (f σ) fun v hv => ?_
      have : n ≤ e.symm v := by
        by_contra h
        exact hv (Finset.mem_image.2 ⟨e.symm v, Finset.mem_range.2 (not_le.1 h), by simp⟩)
      simp only [hf, if_pos this]
    rw [hEf]
    exact hfm hE'm
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hle hind'' htail

open Filter Topology in
/-- Step 3 (book lines 1220-1222), the change at finitely many sites: if `x_n - y_n → 0` and `x_n > 1/2 - 1/(k+4)` for
infinitely many `n` for every `k`, then the same holds for `y`. Applied to `x_n = U_n^σ(o)/m_n(o)`, `y_n = U_n^{σ'}(o)/m_n(o)`,
this is "this change of `U_n^σ(o)/m_n(o)` tends to zero, so it does not affect whether `E` occurs". -/
theorem frequently_half_of_tendsto_sub {x y : ℕ → ℝ} (hlim : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (hmem : ∀ k : ℕ, ∃ᶠ n in atTop, 1 / 2 - 1 / ((k : ℝ) + 4) < x n) :
    ∀ k : ℕ, ∃ᶠ n in atTop, 1 / 2 - 1 / ((k : ℝ) + 4) < y n := by
  intro k
  have hk := hmem (2 * k + 4)
  have hpos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 4)) := by positivity
  have hev : ∀ᶠ n in atTop, |x n - y n| < 1 / (2 * ((k : ℝ) + 4)) := by
    have := hlim.eventually (Metric.ball_mem_nhds 0 hpos)
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact hn
  refine (hk.and_eventually hev).mono fun n ⟨h1, h2⟩ => ?_
  have h4 : x n - y n < 1 / (2 * ((k : ℝ) + 4)) := (le_abs_self _).trans_lt h2
  have h6 : (1 : ℝ) / (((2 * k + 4 : ℕ) : ℝ) + 4) = 1 / (2 * ((k : ℝ) + 4)) := by push_cast; ring
  have h7 : 1 / (2 * ((k : ℝ) + 4)) + 1 / (2 * ((k : ℝ) + 4)) = 1 / ((k : ℝ) + 4) := by field_simp; ring
  rw [h6] at h1
  linarith

open Filter Topology in
/-- Step 3 (book lines 1214-1215): "By Step 2 and Fatou's lemma applied to the indicators of the complementary events,
`P(E) ≥ c > 0`": if `P(A_n) ≥ c₀` for all `n ≥ N₀`, then `A_n` occurs infinitely often with probability `≥ c₀`. -/
theorem ofReal_le_measure_frequently {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hAm : ∀ n, MeasurableSet (A n)) {c₀ : ℝ} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ENNReal.ofReal c₀ ≤ P (A n)) :
    ENNReal.ofReal c₀ ≤ P {σ | ∃ᶠ n in atTop, σ ∈ A n} := by
  set L : Set Ω := {σ | ∃ᶠ n in atTop, σ ∈ A n} with hLdef
  have hLm : MeasurableSet L := by
    have : L = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), A n := by
      ext σ; simp [hLdef, Filter.frequently_atTop]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hAm n
  let f : ℕ → Ω → ENNReal := fun n => (A n)ᶜ.indicator 1
  have hfm : ∀ n, Measurable (f n) := fun n => measurable_one.indicator (hAm n).compl
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop) hfm
  have hI : ∀ n, ∫⁻ σ, f n σ ∂P = P (A n)ᶜ := fun n => lintegral_indicator_one (hAm n).compl
  have hr : liminf (fun n => ∫⁻ σ, f n σ ∂P) atTop ≤ 1 - ENNReal.ofReal c₀ := by
    refine Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [hI n, prob_compl_eq_one_sub (hAm n)]
    exact tsub_le_tsub_left (hN₀ n hn) 1
  have hl : P Lᶜ ≤ ∫⁻ σ, liminf (fun n => f n σ) atTop ∂P := by
    rw [← lintegral_indicator_one hLm.compl]
    refine lintegral_mono fun σ => ?_
    by_cases hσ : σ ∈ Lᶜ
    · rw [Set.indicator_of_mem hσ]
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      have hσ' : ¬ ∃ᶠ n in atTop, σ ∈ A n := hσ
      have : ∀ᶠ n in atTop, σ ∈ (A n)ᶜ := Filter.not_frequently.1 hσ'
      filter_upwards [this] with n hn
      simp [f, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hσ]; exact zero_le
  have hPLc : P Lᶜ ≤ 1 - ENNReal.ofReal c₀ := hl.trans (hfatou.trans hr)
  have hc1 : ENNReal.ofReal c₀ ≤ 1 := (hN₀ N₀ le_rfl).trans prob_le_one
  have hsum : P L + P Lᶜ = 1 := by rw [measure_add_measure_compl hLm, measure_univ]
  have h1c : 1 - ENNReal.ofReal c₀ + ENNReal.ofReal c₀ = 1 := tsub_add_cancel_of_le hc1
  have hne : (1 : ENNReal) - ENNReal.ofReal c₀ ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  refine (ENNReal.add_le_add_iff_left hne).1 ?_
  calc 1 - ENNReal.ofReal c₀ + ENNReal.ofReal c₀ = 1 := h1c
    _ = P Lᶜ + P L := by rw [add_comm, hsum]
    _ ≤ (1 - ENNReal.ofReal c₀) + P L := add_le_add_left hPLc _

open Filter Topology in
/-- Step 3 (book lines 1212-1227), abstract form: if `a_n/m_n` is `≥ 1/2` with probability bounded below, `m_n → ∞`, and finite changes of
(bounded) masses change `a_n/m_n` by `o(1)`, then `a_n ≥ m_n/4` for infinitely many `n`, almost surely. Assembly in the printed
order: the event `E` (book lines 1213-1214), `P(E) ≥ c` by Fatou (`ofReal_le_measure_frequently`, lines 1214-1215), invariance
under finite changes (`frequently_half_of_tendsto_sub`, lines 1216-1222), the zero-one law (lines 1222-1223), and the
conclusion on `E` (lines 1223-1224). -/
theorem frequently_ge_of_zero_one [Countable V] [Infinite V] (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ s ∂ν, |s| ≤ C) {a : ℕ → (V → ℝ) → ℝ} (ha : ∀ n, Measurable (a n)) {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h2 : ∀ᶠ n in atTop, ENNReal.ofReal c₀ ≤ iidLaw V ν {σ | m n / 2 ≤ a n σ})
    (h3 : ∀ (F : Finset V) (σ σ' : V → ℝ), (∀ v, |σ v| ≤ C) → (∀ v, |σ' v| ≤ C) → (∀ v ∉ F, σ v = σ' v) →
      Tendsto (fun n => (a n σ - a n σ') / m n) atTop (𝓝 0)) :
    ∀ᵐ σ ∂(iidLaw V ν), ∃ᶠ n in atTop, m n / 4 ≤ a n σ := by
  set P := iidLaw V ν with hP
  have hmpos : ∀ᶠ n in atTop, 0 < m n := hm.eventually_gt_atTop 0
  set E : Set (V → ℝ) := {σ | ∀ k : ℕ, ∃ᶠ n in atTop, 1 / 2 - 1 / ((k : ℝ) + 4) < a n σ / m n} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ k : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {σ | 1 / 2 - 1 / ((k : ℝ) + 4) < a n σ / m n} := by
      ext σ; simp [hE, Filter.frequently_atTop]
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_lt measurable_const ((ha n).div_const _)
  -- `P E ≥ c₀`: Fatou's lemma applied to the indicators of the complementary events (book lines 1214-1215)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h2.and hmpos)
  set A : ℕ → Set (V → ℝ) := fun n => {σ | m n / 2 ≤ a n σ} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_le measurable_const (ha n)
  have hLc : ENNReal.ofReal c₀ ≤ P {σ | ∃ᶠ n in atTop, σ ∈ A n} :=
    ofReal_le_measure_frequently P hAm fun n hn => (hN₀ n hn).1
  have hLE : {σ | ∃ᶠ n in atTop, σ ∈ A n} ⊆ E := by
    intro σ hσ k
    have hσ' : ∃ᶠ n in atTop, σ ∈ A n := hσ
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hB⟩ := Filter.frequently_atTop.1 hσ' (N + N₀)
    refine ⟨n, by omega, ?_⟩
    have hmn : 0 < m n := (hN₀ n (by omega)).2
    have hB' : m n / 2 ≤ a n σ := hB
    have : (1 : ℝ) / 2 ≤ a n σ / m n := by rw [le_div_iff₀ hmn]; linarith
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
    linarith
  have hPE : P E ≠ 0 := by
    intro h0
    have := (hLc.trans (measure_mono hLE)).trans_eq h0
    exact absurd (ENNReal.ofReal_pos.2 hc₀) (not_lt.2 this)
  -- changing the masses at a finite set does not affect whether `E` occurs (book lines 1216-1222)
  have hinv1 : ∀ (F : Finset V) (σ σ' : V → ℝ), (∀ v, |σ v| ≤ C) → (∀ v, |σ' v| ≤ C) → (∀ v ∉ F, σ v = σ' v) →
      σ ∈ E → σ' ∈ E := fun F σ σ' hσ hσ' hF hmem =>
    frequently_half_of_tendsto_sub (by simpa only [sub_div] using h3 F σ σ' hσ hσ' hF) hmem
  have hinv : ∀ (F : Finset V) (σ σ' : V → ℝ), (∀ v, |σ v| ≤ C) → (∀ v, |σ' v| ≤ C) → (∀ v ∉ F, σ v = σ' v) →
      (σ ∈ E ↔ σ' ∈ E) := fun F σ σ' h h' hF =>
    ⟨hinv1 F σ σ' h h' hF, hinv1 F σ' σ h' h fun v hv => (hF v hv).symm⟩
  -- Kolmogorov's zero-one law gives `P(E) = 1` (book lines 1222-1223)
  have h01 := zero_one_finite_change (V := V) ν hC0 hC E hEm hinv
  have hPE1 : P E = 1 := h01.resolve_left hPE
  have hEae : ∀ᵐ σ ∂P, σ ∈ E := by
    have : P Eᶜ = 0 := by rw [prob_compl_eq_zero_iff hEm]; exact hPE1
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun σ hσ => not_not.1 hσ
  -- on `E`, `U_n ≥ m_n/4` for infinitely many `n` (book lines 1223-1224)
  filter_upwards [hEae] with σ hσ
  have h0 := hσ 0
  refine (h0.and_eventually hmpos).mono fun n ⟨h1, hmn⟩ => ?_
  have h2' : (1 : ℝ) / 4 < a n σ / m n := by norm_num at h1; linarith
  rw [lt_div_iff₀ hmn] at h2'
  linarith

end ZeroOne

section Step2

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Clipping the masses to `[-C, C]` (used to work with everywhere bounded functions; a.s. no change). -/
def clipC (C : ℝ) (σ : V → ℝ) : V → ℝ := fun v => max (-C) (min C (σ v))

omit [DecidableEq V] in
theorem measurable_clipC (C : ℝ) : Measurable (clipC (V := V) C) :=
  measurable_pi_lambda _ fun v => measurable_const.max (measurable_const.min (measurable_pi_apply v))

omit [DecidableEq V] in
theorem abs_clipC_le {C : ℝ} (hC0 : 0 ≤ C) (σ : V → ℝ) (v : V) : |clipC C σ v| ≤ C := by
  simp only [clipC]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [DecidableEq V] in
theorem clipC_eq {C : ℝ} (σ : V → ℝ) (h : ∀ v, |σ v| ≤ C) : clipC C σ = σ := by
  funext v
  have := abs_le.1 (h v)
  simp only [clipC]
  rw [min_eq_right this.2, max_eq_right this.1]

/-- The comparison of the mean odometer with the `L²` norm of the Green function (book lines 1169-1191):
`s⁶ ‖𝒢_{<n}(o, ·)‖₂² ≤ 12 C₀⁴ m_n(o)²` (with `s² = Var σ(v)` and `C₀ = C + 1`, `s⁶ = (s²)³`). -/
theorem moment_bound [Countable V] [Nontrivial V] (hc : G.IsStronglyConnected) (hdeg : ∀ x, 1 ≤ G.deg x) {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1)
    (n : ℕ) (o : V) :
    (∫ s, (s - 1) ^ 2 ∂ν) ^ 3 * ∑ v ∈ Sset G n o, hh G n o v ^ 2 ≤ 12 * (C + 1) ^ 4 * (mOd G ν n o) ^ 2 := by
  have hC0 : 0 ≤ C := by obtain ⟨s, hs⟩ := hC.exists; exact (abs_nonneg s).trans hs
  have hb : ∀ᵐ s ∂ν, |s - 1| ≤ C + 1 := hC.mono fun s hs => by
    have := abs_sub s 1; simp at this; linarith
  have hdeg0 : ∀ x, 0 < G.deg x := fun x => hdeg x
  set P := iidLaw V ν with hP
  set T := Sset G n o with hT
  set w : V → ℝ := hh G n o with hw
  set A : ℝ := ∑ v ∈ T, w v ^ 2 with hA
  set s2 : ℝ := ∫ s, (s - 1) ^ 2 ∂ν with hs2
  set Z : (V → ℝ) → ℝ := fun σ => ∑ v ∈ T, w v * (σ v - 1) with hZ
  have hZm : Measurable Z := Finset.measurable_sum _ fun v _ =>
    measurable_const.mul ((measurable_pi_apply v).sub measurable_const)
  have hZn : ∀ σ, Z σ = Zn G n o σ := fun σ => rfl
  set B : ℝ := ∑ v ∈ T, |w v| * (C + 1) with hB
  have hZcb : ∀ σ, |Z (clipC C σ)| ≤ B := fun σ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_clipC_le hC0 σ v
    have h2 := abs_sub (clipC C σ v) 1
    simp at h2; linarith
  have hZae : ∀ᵐ σ ∂P, Z (clipC C σ) = Z σ := by
    filter_upwards [ae_all_coord_bound ν hC] with σ hσ
    rw [clipC_eq σ hσ]
  have hZi : Integrable Z P := by
    refine Integrable.mono' (integrable_const B) hZm.aestronglyMeasurable ?_
    filter_upwards [hZae] with σ hσ
    rw [Real.norm_eq_abs, ← hσ]; exact hZcb σ
  have hU := odometer_integrable G ν hdeg hC n o
  have hZ0 : ∫ σ, Z σ ∂P = 0 := by
    have hc : ∀ v, Integrable (fun σ : V → ℝ => σ v) P := fun v => (coord_memLp ν hC v).integrable (by norm_num)
    have hint : ∀ v ∈ T, Integrable (fun σ : V → ℝ => w v * (σ v - 1)) P := fun v _ =>
      ((hc v).sub (integrable_const 1)).const_mul _
    simp only [hZ]
    rw [integral_finsetSum T hint]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [integral_const_mul, integral_sub (hc v) (integrable_const 1), coord_integral ν v, hμ]
    simp
  -- book lines 1181-1187: `m_n(o) ≥ E[Z_+]` by `eq:divsand-fixed-time` (`fixed_time`), and `E[Z_+] = ½ E|Z|` since `Z` is centered
  have hZpi : Integrable (fun σ => max 0 (Z σ)) P := (integrable_const 0).sup hZi
  have hplus : ∫ σ, max 0 (Z σ) ∂P ≤ mOd G ν n o :=
    integral_mono hZpi hU fun σ => fixed_time G hc σ n o
  have hhalf : ∫ σ, |Z σ| ∂P = 2 * ∫ σ, max 0 (Z σ) ∂P := by
    have e : ∀ σ, |Z σ| = 2 * max 0 (Z σ) - Z σ := fun σ => by
      rcases le_total 0 (Z σ) with h | h
      · rw [abs_of_nonneg h, max_eq_right h]; ring
      · rw [abs_of_nonpos h, max_eq_left h]; ring
    simp_rw [e]
    rw [integral_sub (hZpi.const_mul 2) hZi, hZ0, integral_const_mul, sub_zero]
  have habs : ∫ σ, |Z σ| ∂P ≤ 2 * mOd G ν n o := by rw [hhalf]; linarith
  have hcube := CenteredMoments.cube_le P (fun σ => Z (clipC C σ)) (hZm.comp (measurable_clipC C)) hZcb
  have e2 : ∫ σ, Z (clipC C σ) ^ 2 ∂P = ∫ σ, Z σ ^ 2 ∂P := integral_congr_ae (hZae.mono fun σ h => by simp only [h])
  have e1 : ∫ σ, |Z (clipC C σ)| ∂P = ∫ σ, |Z σ| ∂P := integral_congr_ae (hZae.mono fun σ h => by simp only [h])
  have e4 : ∫ σ, Z (clipC C σ) ^ 4 ∂P = ∫ σ, Z σ ^ 4 ∂P := integral_congr_ae (hZae.mono fun σ h => by simp only [h])
  rw [e2, e1, e4] at hcube
  have hm2 : ∫ σ, Z σ ^ 2 ∂P = s2 * A := CenteredMoments.second_moment ν T w hb hμ
  have hm4 : ∫ σ, Z σ ^ 4 ∂P ≤ 3 * (C + 1) ^ 4 * A ^ 2 := CenteredMoments.fourth_moment ν T w hb hμ
  have hF4 : 0 ≤ ∫ σ, Z σ ^ 4 ∂P := integral_nonneg fun σ => by positivity
  have hEa : 0 ≤ ∫ σ, |Z σ| ∂P := integral_nonneg fun σ => abs_nonneg _
  have hm0 : 0 ≤ mOd G ν n o := mOd_nonneg G ν n o
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hs20 : 0 ≤ s2 := integral_nonneg fun s => sq_nonneg _
  rw [hm2] at hcube
  have hkey : (s2 * A) ^ 3 ≤ (2 * mOd G ν n o) ^ 2 * (3 * (C + 1) ^ 4 * A ^ 2) := by
    calc (s2 * A) ^ 3 ≤ (∫ σ, |Z σ| ∂P) ^ 2 * ∫ σ, Z σ ^ 4 ∂P := hcube
      _ ≤ (2 * mOd G ν n o) ^ 2 * ∫ σ, Z σ ^ 4 ∂P :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hEa habs 2) hF4
      _ ≤ _ := mul_le_mul_of_nonneg_left hm4 (by positivity)
  rcases hA0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have : A ^ 2 * (s2 ^ 3 * A) ≤ A ^ 2 * (12 * (C + 1) ^ 4 * mOd G ν n o ^ 2) := by nlinarith [hkey]
    exact le_of_mul_le_mul_left this (by positivity)

/-- Step 2, conclusion (book lines 1192-1210): `P{U_n(o) ≥ m_n(o)/2} ≥ c` with `c` independent of `n`. -/
theorem prob_half_ge [Countable V] [Nontrivial V] (hc : G.IsStronglyConnected) (hdeg : ∀ x, 1 ≤ G.deg x) {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1)
    (hs2 : 0 < ∫ s, (s - 1) ^ 2 ∂ν) (n : ℕ) (o : V) (hm : 0 < mOd G ν n o) :
    1 / (4 * (4 * C ^ 2 * (12 * (C + 1) ^ 4 / (∫ s, (s - 1) ^ 2 ∂ν) ^ 3) + 1)) ≤
      (iidLaw V ν).real {σ : V → ℝ | mOd G ν n o / 2 ≤ G.parallelOdometer σ n o} := by
  have hC0 : 0 ≤ C := by obtain ⟨s, hs⟩ := hC.exists; exact (abs_nonneg s).trans hs
  set P := iidLaw V ν with hP
  set s2 : ℝ := ∫ s, (s - 1) ^ 2 ∂ν with hs2d
  set m : ℝ := mOd G ν n o with hmd
  set A : ℝ := ∑ v ∈ Sset G n o, hh G n o v ^ 2 with hA
  set K₁ : ℝ := 12 * (C + 1) ^ 4 / s2 ^ 3 with hK₁
  have hUm : Measurable fun σ : V → ℝ => G.parallelOdometer σ n o := G.measurable_parallelOdometer n o
  have hmem : MemLp (fun σ : V → ℝ => G.parallelOdometer σ n o) 2 P :=
    MemLp.of_bound hUm.aestronglyMeasurable ((C + 1) * n)
      ((ae_odometer_le G ν hdeg hC n o).mono fun σ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hU1 : Integrable (fun σ : V → ℝ => G.parallelOdometer σ n o) P := odometer_integrable G ν hdeg hC n o
  have hU2 : Integrable (fun σ : V → ℝ => G.parallelOdometer σ n o ^ 2) P := hmem.integrable_sq
  have hvar : variance (fun σ : V → ℝ => G.parallelOdometer σ n o) P ≤ 4 * C ^ 2 * A :=
    BoundedDifferences.variance_le_of_lipschitz ν (Sset G n o) (hh G n o) _ hUm
      (fun σ σ' => odometer_lip G hc σ σ' n o) hC
  have hvs := variance_eq_sub hmem
  have hEU2 : ∫ σ, G.parallelOdometer σ n o ^ 2 ∂P = variance (fun σ : V → ℝ => G.parallelOdometer σ n o) P + m ^ 2 := by
    rw [hvs]
    simp only [Pi.pow_apply, hmd, mOd]
    ring
  have hAK : A ≤ K₁ * m ^ 2 := by
    have := moment_bound G ν hc hdeg hC hμ n o
    have h3 : 0 < s2 ^ 3 := pow_pos hs2 3
    rw [hK₁, div_mul_eq_mul_div, le_div_iff₀ h3]
    linarith
  have hQ : ∫ σ, G.parallelOdometer σ n o ^ 2 ∂P ≤ (4 * C ^ 2 * K₁ + 1) * m ^ 2 := by
    rw [hEU2]
    nlinarith [mul_le_mul_of_nonneg_left hAK (by positivity : (0 : ℝ) ≤ 4 * C ^ 2)]
  have hpz := paley_zygmund P hUm hU1 hU2 hm
  have hp0 : 0 ≤ P.real {σ : V → ℝ | m / 2 ≤ G.parallelOdometer σ n o} := measureReal_nonneg
  have hQ0 : 0 < 4 * C ^ 2 * K₁ + 1 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have h1 : m ^ 2 / 4 ≤ (4 * C ^ 2 * K₁ + 1) * m ^ 2 * P.real {σ : V → ℝ | m / 2 ≤ G.parallelOdometer σ n o} :=
    hpz.trans (mul_le_mul_of_nonneg_right hQ hp0)
  have h2 : m ^ 2 * 1 ≤ m ^ 2 * (P.real {σ : V → ℝ | m / 2 ≤ G.parallelOdometer σ n o} * (4 * (4 * C ^ 2 * K₁ + 1))) := by
    nlinarith [h1]
  exact le_of_mul_le_mul_left h2 hm2

theorem hh_le_nat (hdeg : ∀ x, 1 ≤ G.deg x) (n : ℕ) (x v : V) : hh G n x v ≤ n := by
  have hd0 : ∀ x, 0 < G.deg x := fun x => hdeg x
  by_cases hv : v ∈ Sset G n x
  · have h1 : (G.deg v : ℝ) * hh G n x v ≤ ∑ w ∈ Sset G n x, (G.deg w : ℝ) * hh G n x w :=
      Finset.single_le_sum (f := fun w => (G.deg w : ℝ) * hh G n x w)
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hh_nonneg G n x w)) hv
    rw [sum_deg_hh G hd0] at h1
    have h2 : (1 : ℝ) ≤ G.deg v := by exact_mod_cast hdeg v
    nlinarith [hh_nonneg G n x v]
  · rw [hh_eq_zero G hd0 n x v hv]; exact Nat.cast_nonneg _

/-- Step 3, the perturbation estimate (book lines 1216-1222): changing finitely many bounded masses changes `U_n(o)/m_n(o)` by `o(1)`. -/
theorem perturb_tendsto [Countable V] [Infinite V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    {D : ℕ} (hD : ∀ v, G.deg v ≤ D) {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (hμ : ∫ s, s ∂ν = 1)
    (hs2 : 0 < ∫ s, (s - 1) ^ 2 ∂ν) (o : V)
    (hm : Filter.Tendsto (fun n => mOd G ν n o) Filter.atTop Filter.atTop) (F : Finset V) (σ σ' : V → ℝ)
    (hσ : ∀ v, |σ v| ≤ C) (hσ' : ∀ v, |σ' v| ≤ C) (hF : ∀ v ∉ F, σ v = σ' v) :
    Filter.Tendsto (fun n => (G.parallelOdometer σ n o - G.parallelOdometer σ' n o) / mOd G ν n o) Filter.atTop (nhds 0) := by
  have hdeg : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G hc
  have hdeg0 : ∀ x, 0 < G.deg x := fun x => hdeg x
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hσ o)
  set s2 : ℝ := ∫ s, (s - 1) ^ 2 ∂ν with hs2d
  set κ : ℝ := 2 * C * F.card with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set K₃ : ℝ := 4 * κ ^ 3 * (12 * (C + 1) ^ 4 / s2 ^ 3) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  -- the cubic bound `(|Δ_n| / m_n)^3 ≤ K₃ / m_n`
  have hcube : ∀ n : ℕ, 1 ≤ n → 0 < mOd G ν n o →
      (|(G.parallelOdometer σ n o - G.parallelOdometer σ' n o) / mOd G ν n o|) ^ 3 ≤ K₃ / mOd G ν n o := by
    intro n hn hmn
    set m := mOd G ν n o with hmd
    have hbdd : BddAbove (Set.range fun v => G.greenLt n o v) :=
      ⟨n, by rintro _ ⟨v, rfl⟩; show G.greenLt n o v ≤ n; rw [greenLt_eq]; exact hh_le_nat G hdeg n o v⟩
    set M : ℝ := ⨆ v, G.greenLt n o v with hM
    have hle : ∀ v, hh G n o v ≤ M := fun v => by rw [← greenLt_eq]; exact le_ciSup hbdd v
    have hUR := universal_return G hs hsym hc D hD o n hn M hM
    have hM3 : M ^ 3 ≤ 4 * ∑ v ∈ Sset G n o, hh G n o v ^ 2 := by
      have := hUR.1.1
      have ht : ∑' v, G.greenLt n o v ^ 2 = ∑ v ∈ Sset G n o, hh G n o v ^ 2 := by
        rw [tsum_eq_sum (s := Sset G n o)]
        · exact Finset.sum_congr rfl fun v _ => by rw [greenLt_eq]
        · intro v hv; rw [greenLt_eq, hh_eq_zero G hdeg0 n o v hv]; simp
      rwa [ht] at this
    have hmb := moment_bound G ν hc hdeg hC hμ n o
    have hA : ∑ v ∈ Sset G n o, hh G n o v ^ 2 ≤ (12 * (C + 1) ^ 4 / s2 ^ 3) * m ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs2 3)]; linarith
    -- the Lipschitz bound
    have hlip := odometer_lip G hc σ σ' n o
    have hMn : 0 ≤ M := (hh_nonneg G n o o).trans (hle o)
    have hterm : ∀ v ∈ Sset G n o, hh G n o v * |σ v - σ' v| ≤ if v ∈ F then 2 * C * M else 0 := by
      intro v _
      split_ifs with hvF
      · have h1 : |σ v - σ' v| ≤ 2 * C := by
          have := abs_sub (σ v) (σ' v); have := hσ v; have := hσ' v
          simp at *; linarith
        calc hh G n o v * |σ v - σ' v| ≤ M * (2 * C) :=
              mul_le_mul (hle v) h1 (abs_nonneg _) hMn
          _ = 2 * C * M := by ring
      · rw [hF v hvF]; simp
    have hΔ : |G.parallelOdometer σ n o - G.parallelOdometer σ' n o| ≤ κ * M := by
      refine hlip.trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have hx : 0 ≤ 2 * C * M := by positivity
      have hcard : ((Sset G n o ∩ F).card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      calc ((Sset G n o ∩ F).card : ℝ) * (2 * C * M) ≤ F.card * (2 * C * M) := mul_le_mul_of_nonneg_right hcard hx
        _ = κ * M := by rw [hκ]; ring
    have hΔ3 : |G.parallelOdometer σ n o - G.parallelOdometer σ' n o| ^ 3 ≤ κ ^ 3 * (4 * ((12 * (C + 1) ^ 4 / s2 ^ 3) * m ^ 2)) := by
      calc _ ≤ (κ * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hΔ 3
        _ = κ ^ 3 * M ^ 3 := by ring
        _ ≤ κ ^ 3 * (4 * ∑ v ∈ Sset G n o, hh G n o v ^ 2) := mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [abs_div, abs_of_pos hmn, div_pow, div_le_div_iff₀ (pow_pos hmn 3) hmn]
    calc _ ≤ κ ^ 3 * (4 * ((12 * (C + 1) ^ 4 / s2 ^ 3) * m ^ 2)) * m := mul_le_mul_of_nonneg_right hΔ3 hmn.le
      _ = K₃ * m ^ 3 := by rw [hK₃]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm.eventually_gt_atTop (K₃ / ε ^ 3), Filter.eventually_ge_atTop 1] with n hn1 hn2
  have hmn : 0 < mOd G ν n o := (div_nonneg hK₃0 (pow_pos hε 3).le).trans_lt hn1
  rw [Real.dist_eq, sub_zero]
  have h1 := hcube n hn2 hmn
  have h2 : K₃ / mOd G ν n o < ε ^ 3 := by
    rw [div_lt_iff₀ hmn]
    rw [div_lt_iff₀ (pow_pos hε 3)] at hn1
    linarith
  by_contra hnot
  push Not at hnot
  have : ε ^ 3 ≤ |(G.parallelOdometer σ n o - G.parallelOdometer σ' n o) / mOd G ν n o| ^ 3 :=
    pow_le_pow_left₀ hε.le hnot 3
  linarith

end Step2

/-- Part (b) of `t.divsand-bounded-degree` (book lines 1112-1227): if `μ = 1` and `σ` is not almost surely constant, the sandpile explodes
almost surely. Step 1: `expected_odometer_tendsto`; Step 2: `moment_bound`, `prob_half_ge`; Step 3: `frequently_ge_of_zero_one`, `perturb_tendsto`. -/
theorem explodes_of_eq_one (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hb : ∃ C : ℝ, ∀ᵐ s ∂ν, |s| ≤ C)
    (μ : ℝ) (hμ : ∫ s, s ∂ν = μ) (h1 : μ = 1) (hnc : ¬ ∃ c : ℝ, ∀ᵐ s ∂ν, s = c) :
    ∀ᵐ σ ∂(iidLaw V ν), ¬ G.DivStabilizes σ := by
  subst h1
  haveI : Nontrivial V := inferInstance
  haveI := G.countable_of_isStronglyConnected hc
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := by obtain ⟨s, hs⟩ := hC.exists; exact (abs_nonneg s).trans hs
  obtain ⟨o⟩ : Nonempty V := inferInstance
  have hdeg : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G hc
  -- the variance is positive
  have hs2 : 0 < ∫ s, (s - 1) ^ 2 ∂ν := by
    have hint : Integrable (fun s : ℝ => (s - 1) ^ 2) ν := by
      refine Integrable.of_bound (C := (C + 1) ^ 2) (by fun_prop) ?_
      filter_upwards [hC] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have : |s - 1| ≤ C + 1 := by have := abs_sub s 1; simp at this; linarith
      nlinarith [abs_nonneg (s - 1), sq_abs (s - 1)]
    refine lt_of_le_of_ne (integral_nonneg fun s => sq_nonneg _) fun h0 => hnc ⟨1, ?_⟩
    have := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (s - 1)) hint).1 h0.symm
    filter_upwards [this] with s hs
    have : (s - 1) ^ 2 = 0 := hs
    nlinarith [sq_nonneg (s - 1)]
  set s2 : ℝ := ∫ s, (s - 1) ^ 2 ∂ν with hs2d
  have hm := expected_odometer_tendsto G ν hc hD hC hμ hnc o
  set c₀ : ℝ := 1 / (4 * (4 * C ^ 2 * (12 * (C + 1) ^ 4 / s2 ^ 3) + 1)) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hfreq := frequently_ge_of_zero_one (V := V) ν hC0 hC (a := fun n σ => G.parallelOdometer σ n o)
    (fun n => G.measurable_parallelOdometer n o) (m := fun n => mOd G ν n o) hm hc₀pos
    (by
      filter_upwards [hm.eventually_gt_atTop 0] with n hn
      have := prob_half_ge G ν hc hdeg hC hμ hs2 n o hn
      rw [Measure.real] at this
      calc ENNReal.ofReal c₀ ≤ ENNReal.ofReal ((iidLaw V ν {σ : V → ℝ | mOd G ν n o / 2 ≤ G.parallelOdometer σ n o}).toReal) :=
            ENNReal.ofReal_le_ofReal this
        _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _))
    (fun F σ σ' h h' hF => perturb_tendsto G ν hs hsym hc hD hC hμ hs2 o hm F σ σ' h h' hF)
  filter_upwards [hfreq] with σ hσ hst
  rw [G.divStabilizes_iff_nonempty hs hc] at hst
  obtain ⟨f, hf⟩ := hst
  have hle : G.divOdometerInf σ o ≤ ENNReal.ofReal (f o) := by
    unfold Digraph.divOdometerInf
    exact iInf₂_le f hf
  have hlt : G.divOdometerInf σ o < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  set L : ℝ := (G.divOdometerInf σ o).toReal with hL
  have hUL : ∀ n, G.parallelOdometer σ n o ≤ L := fun n => by
    have h2 := ofReal_odometer_le G hs hsym hc σ n o
    calc G.parallelOdometer σ n o = (ENNReal.ofReal (G.parallelOdometer σ n o)).toReal := by
          rw [ENNReal.toReal_ofReal (G.parallelOdometer_nonneg σ n o)]
      _ ≤ L := ENNReal.toReal_mono hlt.ne h2
  obtain ⟨n, hn1, hn2⟩ := ((hm.eventually_gt_atTop (4 * L)).and_frequently hσ).exists
  have := hUL n
  linarith


end LaplacianGrowth.BoundedDegreeB

