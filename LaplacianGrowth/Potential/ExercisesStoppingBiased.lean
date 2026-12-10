import LaplacianGrowth.Potential.ExercisesStoppingDefs
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.OptionalStopping
import LaplacianGrowth.Walk.HitProb

/-!
# The exit of the biased random walk on `ℤ` from an interval

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.optional.stopping.simple` (b), on the route of
its solution: `ℓ + r` consecutive positive increments force the walk to hit `r`, so the hitting time `τ` of
`{-ℓ, r}` is finite almost surely; `ρ^{X_{t ∧ τ}}`, `ρ = (1 - p)/p`, is a bounded martingale; optional stopping
gives `1 = q ρ^r + (1 - q) ρ^{-ℓ}`.
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth.ExercisesStopping

theorem biasedWalk_succ (p : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    biasedWalk p ω (n + 1) = biasedWalk p ω n + (if ω n < p then 1 else -1) := rfl

/-! ### Measurability -/

theorem measurableSet_coord_lt (n : ℕ) (p : ℝ) {m : ℕ} (h : n < m) :
    MeasurableSet[driverSigma m] {ω : ℕ → ℝ | ω n < p} := by
  have hc : Measurable[driverSigma m] fun ω : ℕ → ℝ => ω n :=
    (measurable_pi_apply (⟨n, h⟩ : Fin m)).comp (comap_measurable (fun (ω : ℕ → ℝ) (i : Fin m) => ω i))
  exact hc measurableSet_Iio

theorem measurableSet_biasedWalk_eq (p : ℝ) :
    ∀ (n : ℕ) (z : ℤ), MeasurableSet[driverSigma n] {ω : ℕ → ℝ | biasedWalk p ω n = z}
  | 0, z => by
    by_cases h : (0 : ℤ) = z
    · have e : {ω : ℕ → ℝ | biasedWalk p ω 0 = z} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact h
      rw [e]
      exact @MeasurableSet.univ _ (driverSigma 0)
    · have e : {ω : ℕ → ℝ | biasedWalk p ω 0 = z} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact h
      rw [e]
      exact @MeasurableSet.empty _ (driverSigma 0)
  | n + 1, z => by
    have hset : {ω : ℕ → ℝ | biasedWalk p ω (n + 1) = z} =
        ({ω | biasedWalk p ω n = z - 1} ∩ {ω | ω n < p}) ∪ ({ω | biasedWalk p ω n = z + 1} ∩ {ω | ω n < p}ᶜ) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, biasedWalk_succ]
      by_cases h : ω n < p
      · simp only [h, if_true, and_true, not_true, and_false, or_false]
        omega
      · simp only [h, if_false, and_false, not_false_iff, and_true, false_or]
        omega
    rw [hset]
    have h1 : ∀ z : ℤ, MeasurableSet[driverSigma (n + 1)] {ω : ℕ → ℝ | biasedWalk p ω n = z} := fun z =>
      Digraph.schr_driverSigma_mono (Nat.le_succ n) _ (measurableSet_biasedWalk_eq p n z)
    have h2 : MeasurableSet[driverSigma (n + 1)] {ω : ℕ → ℝ | ω n < p} :=
      measurableSet_coord_lt n p (Nat.lt_succ_self n)
    exact ((h1 _).inter h2).union ((h1 _).inter h2.compl)

theorem measurable_biasedWalk (p : ℝ) (n : ℕ) : Measurable[driverSigma n] fun ω : ℕ → ℝ => biasedWalk p ω n := by
  letI : MeasurableSpace (ℕ → ℝ) := driverSigma n
  exact measurable_to_countable' fun z => measurableSet_biasedWalk_eq p n z

theorem measurable_biasedWalk' (p : ℝ) (n : ℕ) : Measurable fun ω : ℕ → ℝ => biasedWalk p ω n :=
  (measurable_biasedWalk p n).mono (walkSM_driverSigma_le n) le_rfl

theorem neg_le_biasedWalk (p : ℝ) (ω : ℕ → ℝ) : ∀ n : ℕ, -(n : ℤ) ≤ biasedWalk p ω n
  | 0 => le_refl _
  | n + 1 => by
    have ih := neg_le_biasedWalk p ω n
    rw [biasedWalk_succ]
    split_ifs <;> push_cast <;> omega

/-! ### The martingale `ρ^{X_n}` -/

/-- `ρ = (1 - p)/p`. -/
noncomputable def rho (p : ℝ) : ℝ := (1 - p) / p

theorem rho_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) : 0 < rho p := div_pos (by linarith) (by linarith)

theorem rho_lt_one {p : ℝ} (hp : 1 / 2 < p) : rho p < 1 := by
  unfold rho
  rw [div_lt_one (by linarith)]
  linarith

/-- The martingale of the hint: `ρ^{X_n}`. -/
noncomputable def biasedMart (p : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ := rho p ^ biasedWalk p ω n

theorem measurable_biasedMart (p : ℝ) (n : ℕ) : Measurable[driverSigma n] (biasedMart p n) :=
  (measurable_of_countable (fun z : ℤ => rho p ^ z)).comp (measurable_biasedWalk p n)

theorem integrable_biasedMart {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    Integrable (biasedMart p n) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Integrable.of_bound ((measurable_biasedMart p n).mono (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable
    (rho p ^ (-(n : ℤ))) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, biasedMart, abs_of_pos (zpow_pos (rho_pos hp hp1) _)]
  exact zpow_le_zpow_right_of_le_one₀ (rho_pos hp hp1) (rho_lt_one hp).le (neg_le_biasedWalk p ω n)

/-- The factor of one step: `ρ` for a positive increment, `ρ⁻¹` for a negative one. -/
noncomputable def stepWeight (p : ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ := if ω n < p then rho p else (rho p)⁻¹

theorem biasedMart_succ {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) (ω : ℕ → ℝ) :
    biasedMart p (n + 1) ω = biasedMart p n ω * stepWeight p n ω := by
  have h0 : rho p ≠ 0 := (rho_pos hp hp1).ne'
  unfold biasedMart stepWeight
  rw [biasedWalk_succ, zpow_add₀ h0]
  split_ifs
  · rw [zpow_one]
  · rw [zpow_neg_one]

theorem measurable_stepWeight (p : ℝ) (n : ℕ) : Measurable (stepWeight p n) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply n) measurable_const) measurable_const measurable_const

/-- The mean of the factor of one step is `1`: `p ρ + (1 - p) ρ⁻¹ = 1`. FILL (part of the martingale property of
`ρ^{X_n}`, asserted without proof at `chapter-solutions.tex`, lines 1746-1747). -/
theorem integral_stepWeight {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) :
    ∫ ω, stepWeight p n ω ∂driverLaw = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm : MeasurableSet {ω : ℕ → ℝ | ω n < p} := measurableSet_lt (measurable_pi_apply n) measurable_const
  have hfun : stepWeight p n = fun ω => (rho p)⁻¹ +
      (rho p - (rho p)⁻¹) * {ω : ℕ → ℝ | ω n < p}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    unfold stepWeight
    by_cases h : ω n < p
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : ℕ → ℝ | ω n < p} from h)]
      ring
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : ℕ → ℝ | ω n < p} from h)]
      ring
  have hreal : driverLaw.real {ω : ℕ → ℝ | ω n < p} = p := by
    unfold Measure.real
    rw [driverLaw_coord_lt n p hp1.le, ENNReal.toReal_ofReal (by linarith)]
  rw [hfun, integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hm).const_mul _),
    integral_const_mul, integral_indicator_const _ hm, hreal, integral_const]
  have hp0 : p ≠ 0 := by linarith
  have hp2 : 1 - p ≠ 0 := by linarith
  simp only [probReal_univ, smul_eq_mul, mul_one, one_mul]
  unfold rho
  field_simp
  ring

/-- `∫_s ρ^{X_{n+1}} = ∫_s ρ^{X_n}` for events `s` determined by the first `n` instructions: the instruction at time
`n` is independent of them. -/
theorem setIntegral_biasedMart_succ {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (n : ℕ) (s : Set (ℕ → ℝ))
    (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, biasedMart p (n + 1) ω ∂driverLaw = ∫ ω in s, biasedMart p n ω ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  have hΦ : Measurable[driverSigma n] (s.indicator (biasedMart p n)) := by
    letI : MeasurableSpace (ℕ → ℝ) := driverSigma n
    exact Measurable.indicator (measurable_biasedMart p n) hs
  have hind : IndepFun (s.indicator (biasedMart p n)) (stepWeight p n) driverLaw := by
    unfold IndepFun
    refine indep_of_indep_of_le (BallExit.indep_driver_present n) hΦ.comap_le ?_
    have hW : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ => ω n) inferInstance] (stepWeight p n) :=
      (Measurable.ite (measurableSet_Iio (a := p)) measurable_const measurable_const).comp
        (comap_measurable (fun ω : ℕ → ℝ => ω n))
    exact hW.comap_le
  have hΦ' : Measurable (s.indicator (biasedMart p n)) := hΦ.mono (walkSM_driverSigma_le n) le_rfl
  have h1 : ∫ ω in s, biasedMart p (n + 1) ω ∂driverLaw =
      ∫ ω, (s.indicator (biasedMart p n)) ω * stepWeight p n ω ∂driverLaw := by
    rw [← integral_indicator hsm]
    congr 1
    funext ω
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, biasedMart_succ hp hp1]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [h1, hind.integral_fun_mul_eq_mul_integral hΦ'.aestronglyMeasurable
    (measurable_stepWeight p n).aestronglyMeasurable, integral_stepWeight hp hp1, mul_one, integral_indicator hsm]

/-- `ρ^{X_n}` is a martingale for the biased walk. FILL (`chapter-solutions.tex`, lines 1746-1747: the solution asserts
that `ρ^{X_{t∧τ}}` is a martingale without proof): the mean of the factor of a step is `1` and the step at time `n` is
independent of the first `n` instructions.
DIFFERENCE OF FORM (E-069): for the instruction filtration `driverFiltration`,
as the body lemma `SlicedBall.martingale_harmonic`; the book's σ(X_0, …, X_n) is coarser, and q does not
depend on the filtration. -/
theorem martingale_biasedMart {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    Martingale (biasedMart p) BallExit.driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (integrable_biasedMart hp hp1) (fun n s hs => ?_)
  · exact (measurable_biasedMart p n).stronglyMeasurable
  · exact (setIntegral_biasedMart_succ hp hp1 n s hs).symm

/-! ### The hitting time of `{-ℓ, r}` -/

/-- The hitting time `τ` of `{-ℓ, r}` by the biased walk. -/
noncomputable def biasedTau (p : ℝ) (ℓ r : ℕ) (ω : ℕ → ℝ) : ℕ∞ :=
  Digraph.hitTime ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ) (biasedWalk p ω)

/-- `τ` is a stopping time.
DIFFERENCE OF FORM (E-069): for the instruction filtration `driverFiltration`,
as the body lemma `SlicedBall.martingale_harmonic`; the book's σ(X_0, …, X_n) is coarser, and q does not
depend on the filtration. -/
theorem isStoppingTime_biasedTau (p : ℝ) (ℓ r : ℕ) : IsStoppingTime BallExit.driverFiltration (biasedTau p ℓ r) := by
  intro n
  have hset : {ω : ℕ → ℝ | biasedTau p ℓ r ω ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1), {ω | biasedWalk p ω k ∈ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      have hne : biasedTau p ℓ r ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hne
      refine ⟨j, ?_, hj⟩
      have h' : ((j : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
        rw [← hjeq]
        exact h
      have : j ≤ n := by exact_mod_cast h'
      omega
    · rintro ⟨k, hk, hkA⟩
      exact (Digraph.hitT_le_of_mem _ _ k hkA).trans (by exact_mod_cast Nat.lt_succ_iff.1 hk)
  change MeasurableSet[driverSigma n] {ω : ℕ → ℝ | biasedTau p ℓ r ω ≤ (n : ℕ∞)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : MeasurableSet[driverSigma k] {ω : ℕ → ℝ | biasedWalk p ω k ∈ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} :=
    measurable_biasedWalk p k (Set.to_countable _).measurableSet
  exact Digraph.schr_driverSigma_mono hkn _ h1

/-- Before `τ` the walk is in `[-ℓ, r]`. -/
theorem biasedWalk_mem_Icc (p : ℝ) (ω : ℕ → ℝ) (ℓ r : ℕ) :
    ∀ m : ℕ, (∀ j < m, biasedWalk p ω j ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)) →
      -(ℓ : ℤ) ≤ biasedWalk p ω m ∧ biasedWalk p ω m ≤ r
  | 0, _ => by
    show -(ℓ : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ r
    omega
  | m + 1, h => by
    have ih := biasedWalk_mem_Icc p ω ℓ r m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hm := h m (Nat.lt_succ_self m)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm
    rw [biasedWalk_succ]
    split_ifs <;> omega

/-- Along positive increments the walk moves up by one at each step. -/
theorem biasedWalk_add_of_up (p : ℝ) (ω : ℕ → ℝ) (m : ℕ) :
    ∀ i : ℕ, (∀ t < i, ω (m + t) < p) → biasedWalk p ω (m + i) = biasedWalk p ω m + i
  | 0, _ => by simp
  | i + 1, h => by
    have ih := biasedWalk_add_of_up p ω m i (fun t ht => h t (Nat.lt_succ_of_lt ht))
    rw [← Nat.add_assoc, biasedWalk_succ, ih, if_pos (h i (Nat.lt_succ_self i))]
    push_cast
    ring

/-- `ℓ + r` consecutive positive increments force the walk to hit `r`. -/
theorem biasedTau_le_of_block (p : ℝ) (ω : ℕ → ℝ) (ℓ r m : ℕ) (hm : (m : ℕ∞) < biasedTau p ℓ r ω)
    (hup : ∀ t < ℓ + r, ω (m + t) < p) : biasedTau p ℓ r ω ≤ ((m + (ℓ + r) : ℕ) : ℕ∞) := by
  have hnot : ∀ j ≤ m, biasedWalk p ω j ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ) := fun j hj hmem => by
    have h1 : biasedTau p ℓ r ω ≤ (j : ℕ∞) := Digraph.hitT_le_of_mem _ _ j hmem
    have h2 : (j : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hj
    exact absurd (lt_of_lt_of_le hm (h1.trans h2)) (lt_irrefl _)
  have hI := biasedWalk_mem_Icc p ω ℓ r m (fun j hj => hnot j hj.le)
  have hmZ := hnot m le_rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmZ
  have hnn : 0 ≤ (r : ℤ) - biasedWalk p ω m := by omega
  have hi := Int.toNat_of_nonneg hnn
  have hiL : ((r : ℤ) - biasedWalk p ω m).toNat ≤ ℓ + r := by omega
  have hX := biasedWalk_add_of_up p ω m ((r : ℤ) - biasedWalk p ω m).toNat (fun t ht => hup t (by omega))
  have hval : biasedWalk p ω (m + ((r : ℤ) - biasedWalk p ω m).toNat) = (r : ℤ) := by
    rw [hX]
    omega
  have hmem : biasedWalk p ω (m + ((r : ℤ) - biasedWalk p ω m).toNat) ∈ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ) :=
    Set.mem_insert_of_mem _ hval
  calc biasedTau p ℓ r ω ≤ ((m + ((r : ℤ) - biasedWalk p ω m).toNat : ℕ) : ℕ∞) := Digraph.hitT_le_of_mem _ _ _ hmem
    _ ≤ ((m + (ℓ + r) : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add_left hiL m

/-- The event that the first `L` increments are positive. -/
def upBlock (p : ℝ) (L : ℕ) : Set (ℕ → ℝ) := {ω | ∀ t < L, ω t < p}

theorem measurableSet_upBlock (p : ℝ) (L : ℕ) : MeasurableSet[driverSigma L] (upBlock p L) := by
  have e : upBlock p L = ⋂ t ∈ Finset.range L, {ω : ℕ → ℝ | ω t < p} := by
    ext ω
    simp [upBlock]
  rw [e]
  exact Finset.measurableSet_biInter _ fun t ht => measurableSet_coord_lt t p (Finset.mem_range.1 ht)

/-- `L` consecutive positive increments have probability `p^L`. -/
theorem driverLaw_upBlock (p : ℝ) (hp1 : p ≤ 1) :
    ∀ L : ℕ, driverLaw (upBlock p L) = ENNReal.ofReal p ^ L
  | 0 => by
    haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
    have e : upBlock p 0 = Set.univ := by
      ext ω
      simp [upBlock]
    rw [e, pow_zero]
    exact measure_univ
  | L + 1 => by
    have hset : upBlock p (L + 1) = upBlock p L ∩ shiftDrivers L ⁻¹' {ω : ℕ → ℝ | ω 0 < p} := by
      ext ω
      simp only [upBlock, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, shiftDrivers, add_zero]
      constructor
      · intro h
        exact ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h L (Nat.lt_succ_self L)⟩
      · rintro ⟨h1, h2⟩ t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
        · exact h1 t h
        · rw [h]
          exact h2
    have hB : MeasurableSet {ω : ℕ → ℝ | ω 0 < p} := measurableSet_lt (measurable_pi_apply 0) measurable_const
    rw [hset, driverLaw_inter_preimage_shiftDrivers L _ (measurableSet_upBlock p L) _ hB,
      driverLaw_upBlock p hp1 L, driverLaw_coord_lt 0 p hp1, pow_succ]

/-- By the Markov property, `P{τ > k (ℓ + r)} ≤ (1 - p^{ℓ+r})^k`. -/
theorem driverLaw_biasedTau_gt (p : ℝ) (hp1 : p ≤ 1) (ℓ r : ℕ) (k : ℕ) :
    driverLaw {ω | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} ≤ (1 - ENNReal.ofReal p ^ (ℓ + r)) ^ k := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero =>
    rw [pow_zero]
    exact prob_le_one
  | succ k ih =>
    have hle : MeasurableSet[driverSigma (k * (ℓ + r))]
        {ω : ℕ → ℝ | biasedTau p ℓ r ω ≤ ((k * (ℓ + r) : ℕ) : ℕ∞)} := isStoppingTime_biasedTau p ℓ r (k * (ℓ + r))
    have hset : {ω : ℕ → ℝ | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} =
        {ω : ℕ → ℝ | biasedTau p ℓ r ω ≤ ((k * (ℓ + r) : ℕ) : ℕ∞)}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    have hA : MeasurableSet[driverSigma (k * (ℓ + r))]
        {ω : ℕ → ℝ | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} := by
      rw [hset]
      exact hle.compl
    have hU : MeasurableSet (upBlock p (ℓ + r)) :=
      walkSM_driverSigma_le (ℓ + r) _ (measurableSet_upBlock p (ℓ + r))
    have hsub : {ω : ℕ → ℝ | (((k + 1) * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} ⊆
        {ω : ℕ → ℝ | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} ∩
          shiftDrivers (k * (ℓ + r)) ⁻¹' (upBlock p (ℓ + r))ᶜ := by
      intro ω hω
      have hω' : (((k + 1) * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω := hω
      have hkk : ((k * (ℓ + r) : ℕ) : ℕ∞) ≤ (((k + 1) * (ℓ + r) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.mul_le_mul_right (ℓ + r) (Nat.le_succ k)
      have h1 : ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω := lt_of_le_of_lt hkk hω'
      refine ⟨h1, fun hup => ?_⟩
      have h2 := biasedTau_le_of_block p ω ℓ r (k * (ℓ + r)) h1 (fun t ht => hup t ht)
      have e : k * (ℓ + r) + (ℓ + r) = (k + 1) * (ℓ + r) := by ring
      rw [e] at h2
      exact absurd (lt_of_lt_of_le hω' h2) (lt_irrefl _)
    calc driverLaw {ω | (((k + 1) * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω}
        ≤ driverLaw ({ω : ℕ → ℝ | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} ∩
          shiftDrivers (k * (ℓ + r)) ⁻¹' (upBlock p (ℓ + r))ᶜ) := measure_mono hsub
      _ = driverLaw {ω : ℕ → ℝ | ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω} *
          driverLaw (upBlock p (ℓ + r))ᶜ := driverLaw_inter_preimage_shiftDrivers _ _ hA _ hU.compl
      _ ≤ (1 - ENNReal.ofReal p ^ (ℓ + r)) ^ k * (1 - ENNReal.ofReal p ^ (ℓ + r)) := by
        rw [measure_compl hU (measure_ne_top _ _), measure_univ, driverLaw_upBlock p hp1 (ℓ + r)]
        exact mul_le_mul' ih le_rfl
      _ = (1 - ENNReal.ofReal p ^ (ℓ + r)) ^ (k + 1) := (pow_succ _ _).symm

/-- `τ < ∞` almost surely. -/
theorem biasedTau_ae_ne_top (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (ℓ r : ℕ) :
    ∀ᵐ ω ∂driverLaw, biasedTau p ℓ r ω ≠ ⊤ := by
  rw [ae_iff]
  simp only [not_not]
  have hc1 : 1 - ENNReal.ofReal p ^ (ℓ + r) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hp0).ne')
  have hle : ∀ k : ℕ, driverLaw {ω | biasedTau p ℓ r ω = ⊤} ≤ (1 - ENNReal.ofReal p ^ (ℓ + r)) ^ k := fun k =>
    (measure_mono fun ω (hω : biasedTau p ℓ r ω = ⊤) => by
      show ((k * (ℓ + r) : ℕ) : ℕ∞) < biasedTau p ℓ r ω
      rw [hω]
      exact ENat.coe_lt_top _).trans (driverLaw_biasedTau_gt p hp1 ℓ r k)
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc1
  exact le_antisymm (ge_of_tendsto' hlim hle) (by positivity)

/-! ### Optional stopping -/

/-- Solution of `x.optional.stopping.simple` (b): `1 = q ρ^r + (1 - q) ρ^{-ℓ}`, hence
`q = (1 - ρ^ℓ) / (1 - ρ^{ℓ+r})`. -/
theorem biased_exit (ℓ r : ℕ) (hr : 1 ≤ r) (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    (driverLaw {ω | ∃ n, biasedWalk p ω n = r ∧
      ∀ k < n, biasedWalk p ω k ≠ -(ℓ : ℤ) ∧ biasedWalk p ω k ≠ r}).toReal =
      (1 - ((1 - p) / p) ^ ℓ) / (1 - ((1 - p) / p) ^ (ℓ + r)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hρ0 : 0 < rho p := rho_pos hp hp1
  have hρ1 : rho p < 1 := rho_lt_one hp
  have hEeq : {ω : ℕ → ℝ | ∃ n, biasedWalk p ω n = r ∧
      ∀ k < n, biasedWalk p ω k ≠ -(ℓ : ℤ) ∧ biasedWalk p ω k ≠ r} =
      {ω | ∃ n, biasedWalk p ω n ∈ ({(r : ℤ)} : Set ℤ) ∧
        ∀ k < n, biasedWalk p ω k ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  rw [hEeq]
  obtain ⟨E, hE⟩ : ∃ E : Set (ℕ → ℝ), E = {ω | ∃ n, biasedWalk p ω n ∈ ({(r : ℤ)} : Set ℤ) ∧
      ∀ k < n, biasedWalk p ω k ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} := ⟨_, rfl⟩
  rw [← hE]
  have hEm : MeasurableSet E := by
    rw [hE]
    exact Digraph.hitP_measurableSet _ _ (fun ω => biasedWalk p ω) (fun n => measurable_biasedWalk' p n)
  have hfin := biasedTau_ae_ne_top p (by linarith) hp1.le ℓ r
  -- the stopped martingale is bounded
  have hbd : ∀ n : ℕ, ∀ ω : ℕ → ℝ,
      |stoppedProcess (biasedMart p) (biasedTau p ℓ r) n ω| ≤ rho p ^ (-(ℓ : ℤ)) := by
    intro n ω
    rw [BallExit.stoppedProcess_eq_toNat]
    have hne : min (n : ℕ∞) (biasedTau p ℓ r ω) ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
    have hmle : ((min (n : ℕ∞) (biasedTau p ℓ r ω)).toNat : ℕ∞) ≤ biasedTau p ℓ r ω := by
      rw [ENat.coe_toNat hne]
      exact min_le_right _ _
    have hI := biasedWalk_mem_Icc p ω ℓ r (min (n : ℕ∞) (biasedTau p ℓ r ω)).toNat (fun j hj hmem => by
      have h1 : biasedTau p ℓ r ω ≤ (j : ℕ∞) := Digraph.hitT_le_of_mem _ _ j hmem
      have h2 : (j : ℕ∞) < ((min (n : ℕ∞) (biasedTau p ℓ r ω)).toNat : ℕ∞) := by exact_mod_cast hj
      exact absurd (lt_of_lt_of_le h2 (hmle.trans h1)) (lt_irrefl _))
    rw [biasedMart, abs_of_pos (zpow_pos hρ0 _)]
    exact zpow_le_zpow_right_of_le_one₀ hρ0 hρ1.le hI.1
  obtain ⟨-, hdost⟩ := dost_of_bound (martingale_biasedMart hp hp1) (isStoppingTime_biasedTau p ℓ r) hfin
    (fun _ => rho p ^ (-(ℓ : ℤ))) (integrable_const _) (fun n => ae_of_all _ (hbd n))
  -- the stopped value
  have hae : ∀ᵐ ω ∂driverLaw, stoppedValue (biasedMart p) (biasedTau p ℓ r) ω =
      rho p ^ (-(ℓ : ℤ)) + (rho p ^ r - rho p ^ (-(ℓ : ℤ))) * E.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
    have hjn := (Digraph.hitT_eq_nat_iff _ _ j).1 hjeq
    have hjeq' : biasedTau p ℓ r ω = (j : ℕ∞) := hjeq
    have hsv : stoppedValue (biasedMart p) (biasedTau p ℓ r) ω = rho p ^ biasedWalk p ω j := by
      rw [stoppedValue, hjeq']
      rfl
    rw [hsv]
    by_cases hω' : ω ∈ E
    · have hω'' := hω'
      rw [hE] at hω''
      obtain ⟨n, hn, hk⟩ := hω''
      have hnj : n = j := by
        rcases lt_trichotomy n j with h | h | h
        · exact absurd (Set.mem_insert_of_mem _ hn) (hjn.2 n h)
        · exact h
        · exact absurd hj (hk j h)
      have hval : biasedWalk p ω j = (r : ℤ) := by
        rw [← hnj]
        exact hn
      rw [Set.indicator_of_mem hω', hval, zpow_natCast]
      ring
    · have hval : biasedWalk p ω j = -(ℓ : ℤ) := by
        rcases Set.mem_insert_iff.1 hj with h | h
        · exact h
        · refine absurd ?_ hω'
          rw [hE]
          exact ⟨j, h, hjn.2⟩
      rw [Set.indicator_of_notMem hω', hval]
      ring
  have hint : ∫ ω, (rho p ^ (-(ℓ : ℤ)) + (rho p ^ r - rho p ^ (-(ℓ : ℤ))) * E.indicator (fun _ => (1 : ℝ)) ω)
      ∂driverLaw = rho p ^ (-(ℓ : ℤ)) + (rho p ^ r - rho p ^ (-(ℓ : ℤ))) * driverLaw.real E := by
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hEm).const_mul _),
      integral_const_mul, integral_indicator_const _ hEm, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one, one_mul]
  have h0 : ∫ ω, biasedMart p 0 ω ∂driverLaw = 1 := by
    have e : biasedMart p 0 = fun _ => (1 : ℝ) := by
      funext ω
      show rho p ^ (0 : ℤ) = 1
      exact zpow_zero _
    rw [e, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
  rw [integral_congr_ae hae, hint, h0] at hdost
  -- the algebra
  have ha : 0 < rho p ^ ℓ := pow_pos hρ0 ℓ
  have hinv : rho p ^ (-(ℓ : ℤ)) = (rho p ^ ℓ)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hinv] at hdost
  have hac : rho p ^ (ℓ + r) < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have e : rho p ^ ℓ * ((rho p ^ ℓ)⁻¹ + (rho p ^ r - (rho p ^ ℓ)⁻¹) * driverLaw.real E) =
      rho p ^ ℓ * (rho p ^ ℓ)⁻¹ + (rho p ^ ℓ * rho p ^ r - rho p ^ ℓ * (rho p ^ ℓ)⁻¹) * driverLaw.real E := by
    ring
  rw [hdost, mul_inv_cancel₀ ha.ne', mul_one, ← pow_add] at e
  show (driverLaw E).toReal = (1 - rho p ^ ℓ) / (1 - rho p ^ (ℓ + r))
  rw [eq_div_iff (by linarith)]
  have hreal : driverLaw.real E = (driverLaw E).toReal := rfl
  rw [← hreal]
  linarith

end LaplacianGrowth.ExercisesStopping
