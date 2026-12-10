import LaplacianGrowth.Walk.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Finset.Max

/-!
# The binomial coupling (`x.binomial-coupling`): the construction and the conditional identity

The solution of `x.binomial-coupling` (`chapter-solutions.tex` at `65beea4`, lines 3357-3395). Events `E_1, …, E_n`
adapted to a filtration `(𝓕_j)`, with `P(E_j | 𝓕_{j-1}) ≤ p < 1` (the case `p = 1` is line 3358, `Y_j = 1`).

* `condProb`, the conditional probability `q_j = P(E_j | 𝓕_{j-1})` (line 3360), in the version with values in `[0, p]`
  (FILL: the conditional expectation is a class of functions; the version `max 0 (min p ·)` is equal to it almost
  surely, `condProb_ae_eq`, and is `𝓕_{j-1}`-measurable, `measurable_condProb`);
* `thinProb`, `α_j = (p - q_j)/(1 - q_j) ∈ [0, 1]` (lines 3366-3372, `thinProb_nonneg`, `thinProb_le_one`);
* `couplingVar`, `Y_j = 1_{E_j} + 1_{E_j^c} 1{U_j ≤ α_j}` (line 3368) on the enlarged space `Ω × (ℕ → ℝ)`, where the
  uniform variables `U_j` are the coordinates of the second factor under `driverLaw` (independent uniform on `[0, 1)`,
  independent of `Ω`; line 3364); `1_{E_j} ≤ Y_j` (line 3372, `indicator_le_couplingVar`);
* `stepProb j ω k`, the probability that `Y_j = k` when `ω` is fixed, and the identity
  `q_j + (1 - q_j) α_j = p` of lines 3382-3383 (`thinProb_identity`);
* the conditional identity `P{Y_j = 1 | 𝓕̃_{j-1}} = p` (lines 3374-3385), iterated (line 3387), in the form: for indices
  `S ⊂ {1, …, n}` and values `ε`, `P{Y_i = ε_i for i ∈ S} = ∏_{i ∈ S} P{Bernoulli(p) = ε_i}` (`prod_couplingVar_eq`).
  The `𝓕̃_{j-1}`-measurable events are integrated over the uniform variables first (Fubini, `prod_couplingVar_eq_integral`):
  what remains is `∫ G · stepProb j · (ε_j) dμ` with `G` an `𝓕_{j-1}`-measurable function, and
  `E[G 1_{E_j}] = E[G q_j]` (`integral_mul_indicator_eq`) gives `E[G (q_j + (1 - q_j) α_j)] = p E[G]`
  (`integral_stepProb_mul`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.BinomialCoupling

variable {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (𝓕 : Filtration ℕ m0) (E : ℕ → Set Ω) (p : ℝ)

/-- The conditional probability `q_j = P(E_j | 𝓕_{j-1})` (line 3360), in the version with values in `[0, p]`. -/
noncomputable def condProb (j : ℕ) (ω : Ω) : ℝ :=
  max 0 (min p ((μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)]) ω))

/-- `α_j = (p - q_j)/(1 - q_j)` (line 3367). -/
noncomputable def thinProb (j : ℕ) (ω : Ω) : ℝ := (p - condProb μ 𝓕 E p j ω) / (1 - condProb μ 𝓕 E p j ω)

open Classical in
/-- The coupled Bernoulli variable `Y_j = 1_{E_j} + 1_{E_j^c} 1{U_j ≤ α_j}` (line 3368) on `Ω × (ℕ → ℝ)`, `U_j` the
`j`-th coordinate of the second factor; `Y_j = 1` if `p = 1` (line 3358); `Y_j = 0` for `j ∉ {1, …, n}`, where the book
does not define it. -/
noncomputable def couplingVar (n j : ℕ) (z : Ω × (ℕ → ℝ)) : ℕ :=
  if j ∈ Finset.Icc 1 n then
    if p = 1 then 1 else if z.1 ∈ E j then 1 else if z.2 j ≤ thinProb μ 𝓕 E p j z.1 then 1 else 0
  else 0

/-- The probability that `Y_j = k` when `ω` is fixed: `1_{E_j} + (1 - 1_{E_j}) α_j` for `k = 1`,
`(1 - 1_{E_j})(1 - α_j)` for `k = 0`, and `0` otherwise. -/
noncomputable def stepProb (j : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  if k = 1 then (E j).indicator (fun _ => (1 : ℝ)) ω + (1 - (E j).indicator (fun _ => (1 : ℝ)) ω) * thinProb μ 𝓕 E p j ω
  else if k = 0 then (1 - (E j).indicator (fun _ => (1 : ℝ)) ω) * (1 - thinProb μ 𝓕 E p j ω) else 0

/-- The Bernoulli(`p`) probability of the value `k`. -/
noncomputable def berProb (k : ℕ) : ℝ := if k = 1 then p else if k = 0 then 1 - p else 0

/-! ### `q_j` and `α_j` -/

variable {μ 𝓕 E p}

theorem condProb_nonneg (j : ℕ) (ω : Ω) : 0 ≤ condProb μ 𝓕 E p j ω := le_max_left _ _

theorem condProb_le (hp0 : 0 ≤ p) (j : ℕ) (ω : Ω) : condProb μ 𝓕 E p j ω ≤ p :=
  max_le hp0 (min_le_left _ _)

/-- FILL: the version `condProb` is `𝓕_{j-1}`-measurable. -/
theorem measurable_condProb (j : ℕ) : Measurable[𝓕 (j - 1)] (condProb μ 𝓕 E p j) :=
  measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

/-- FILL: the version `condProb` is the conditional probability `P(E_j | 𝓕_{j-1})` almost surely (since it lies in
`[0, p]` almost surely). -/
theorem condProb_ae_eq (j : ℕ)
    (hle : μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p) :
    condProb μ 𝓕 E p j =ᵐ[μ] μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] := by
  have h0 : 0 ≤ᵐ[μ] μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] :=
    condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  filter_upwards [h0, hle] with ω h0 h1
  simp only [condProb, min_eq_right h1]
  exact max_eq_right h0

theorem one_sub_condProb_pos (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) : 0 < 1 - condProb μ 𝓕 E p j ω := by
  linarith [condProb_le (μ := μ) (𝓕 := 𝓕) (E := E) hp0 j ω]

/-- Line 3371: `0 ≤ α_j`. -/
theorem thinProb_nonneg (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) : 0 ≤ thinProb μ 𝓕 E p j ω :=
  div_nonneg (by linarith [condProb_le (μ := μ) (𝓕 := 𝓕) (E := E) hp0 j ω]) (one_sub_condProb_pos hp0 hp1 j ω).le

/-- Line 3371: `α_j ≤ 1`. -/
theorem thinProb_le_one (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) : thinProb μ 𝓕 E p j ω ≤ 1 :=
  (div_le_one (one_sub_condProb_pos hp0 hp1 j ω)).2 (by linarith)

/-- Lines 3382-3383: `α_j (1 - q_j) = p - q_j`. -/
theorem thinProb_mul (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) :
    thinProb μ 𝓕 E p j ω * (1 - condProb μ 𝓕 E p j ω) = p - condProb μ 𝓕 E p j ω :=
  div_mul_cancel₀ _ (one_sub_condProb_pos hp0 hp1 j ω).ne'

theorem measurable_thinProb (j : ℕ) : Measurable[𝓕 (j - 1)] (thinProb μ 𝓕 E p j) :=
  (measurable_const.sub (measurable_condProb j)).div (measurable_const.sub (measurable_condProb j))

/-! ### The variables `Y_j` -/

/-- `Y_j` takes the values `0` and `1`. -/
theorem couplingVar_le_one (n j : ℕ) (z : Ω × (ℕ → ℝ)) : couplingVar μ 𝓕 E p n j z ≤ 1 := by
  unfold couplingVar
  split_ifs <;> omega

/-- Line 3372: `1_{E_j} ≤ Y_j` for `1 ≤ j ≤ n`. -/
theorem indicator_le_couplingVar {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) (z : Ω × (ℕ → ℝ)) :
    (E j).indicator (fun _ => (1 : ℕ)) z.1 ≤ couplingVar μ 𝓕 E p n j z := by
  by_cases hz : z.1 ∈ E j
  · rw [Set.indicator_of_mem hz]
    unfold couplingVar
    simp [hj, hz]
  · rw [Set.indicator_of_notMem hz]
    exact Nat.zero_le _

theorem measurable_couplingVar {n : ℕ} (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j)) (j : ℕ) :
    Measurable (couplingVar μ 𝓕 E p n j) := by
  classical
  unfold couplingVar
  by_cases hj : j ∈ Finset.Icc 1 n
  · simp only [hj, if_true]
    by_cases hp : p = 1
    · simp only [hp, if_true]; exact measurable_const
    · simp only [hp, if_false]
      have hEm : MeasurableSet {z : Ω × (ℕ → ℝ) | z.1 ∈ E j} := measurable_fst (𝓕.le j _ (hE j hj))
      have hU : MeasurableSet {z : Ω × (ℕ → ℝ) | z.2 j ≤ thinProb μ 𝓕 E p j z.1} :=
        measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
          (((measurable_thinProb j).mono (𝓕.le _) le_rfl).comp measurable_fst)
      exact Measurable.ite hEm measurable_const (Measurable.ite hU measurable_const measurable_const)
  · simp only [hj, if_false]
    exact measurable_const

/-! ### `stepProb` -/

theorem stepProb_nonneg (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) (k : ℕ) : 0 ≤ stepProb μ 𝓕 E p j ω k := by
  have h0 := thinProb_nonneg (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  have h1 := thinProb_le_one (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  have hi0 : 0 ≤ (E j).indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hi1 : (E j).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) ω
  unfold stepProb
  split_ifs
  · nlinarith
  · nlinarith
  · exact le_rfl

theorem stepProb_le_one (hp0 : 0 ≤ p) (hp1 : p < 1) (j : ℕ) (ω : Ω) (k : ℕ) : stepProb μ 𝓕 E p j ω k ≤ 1 := by
  have h0 := thinProb_nonneg (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  have h1 := thinProb_le_one (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  have hi0 : 0 ≤ (E j).indicator (fun _ => (1 : ℝ)) ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hi1 : (E j).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) ω
  unfold stepProb
  split_ifs
  · nlinarith
  · nlinarith
  · exact zero_le_one

/-- `stepProb j · k` is `𝓕_j`-measurable (`E_j ∈ 𝓕_j`, `α_j` is `𝓕_{j-1}`-measurable). -/
theorem measurable_stepProb {j : ℕ} (hE : MeasurableSet[𝓕 j] (E j)) (k : ℕ) :
    Measurable[𝓕 j] fun ω => stepProb μ 𝓕 E p j ω k := by
  have hα : Measurable[𝓕 j] (thinProb μ 𝓕 E p j) := (measurable_thinProb j).mono (𝓕.mono (Nat.sub_le j 1)) le_rfl
  have hI : Measurable[𝓕 j] ((E j).indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
  unfold stepProb
  split_ifs
  · exact hI.add ((measurable_const.sub hI).mul hα)
  · exact (measurable_const.sub hI).mul (measurable_const.sub hα)
  · exact measurable_const

/-! ### The slice probabilities and Fubini -/

/-- Under `stepLaw` (uniform on `[0, 1)`), `P{U ≤ a} = a` for `0 ≤ a ≤ 1`. -/
theorem stepLaw_le (a : ℝ) (_h0 : 0 ≤ a) (h1 : a ≤ 1) : stepLaw {u | u ≤ a} = ENNReal.ofReal a := by
  unfold stepLaw
  rw [Measure.restrict_apply' measurableSet_Ico]
  refine le_antisymm ?_ ?_
  · calc volume ({u : ℝ | u ≤ a} ∩ Set.Ico 0 1) ≤ volume (Set.Icc 0 a) := by
          refine measure_mono fun u hu => ⟨hu.2.1, hu.1⟩
      _ = ENNReal.ofReal a := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal a = volume (Set.Ico 0 a) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume ({u : ℝ | u ≤ a} ∩ Set.Ico 0 1) :=
          measure_mono fun u hu => ⟨hu.2.le, hu.1, lt_of_lt_of_le hu.2 h1⟩

/-- The slice probability: with `ω` fixed and `p < 1`, `P_U{Y_j = k} = stepProb j ω k` for `1 ≤ j ≤ n`. -/
theorem stepLaw_couplingVar (hp0 : 0 ≤ p) (hp1 : p < 1) {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) (ω : Ω) (k : ℕ) :
    stepLaw {u | couplingVar μ 𝓕 E p n j (ω, Function.update (fun _ => (0 : ℝ)) j u) = k} =
      ENNReal.ofReal (stepProb μ 𝓕 E p j ω k) := by
  have hp : p ≠ 1 := hp1.ne
  have h0 := thinProb_nonneg (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  have h1 := thinProb_le_one (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j ω
  haveI : IsProbabilityMeasure stepLaw := inferInstance
  simp only [couplingVar, hj, if_true, hp, if_false, Function.update_self]
  unfold stepProb
  by_cases hω : ω ∈ E j
  · simp only [hω, if_true, Set.indicator_of_mem hω]
    by_cases hk : k = 1
    · subst hk; simp
    · have hne : (1 : ℕ) ≠ k := fun h => hk h.symm
      simp only [hne, hk, if_false, Set.setOf_false, measure_empty]
      split_ifs <;> simp
  · simp only [hω, if_false, Set.indicator_of_notMem hω]
    by_cases hk : k = 1
    · subst hk
      rw [if_pos rfl]
      have : {u : ℝ | (if u ≤ thinProb μ 𝓕 E p j ω then 1 else 0) = 1} = {u | u ≤ thinProb μ 𝓕 E p j ω} := by
        ext u; by_cases hu : u ≤ thinProb μ 𝓕 E p j ω <;> simp [hu]
      rw [this, stepLaw_le _ h0 h1]
      ring_nf
    · by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (zero_ne_one : (0 : ℕ) ≠ 1), if_pos rfl]
        have : {u : ℝ | (if u ≤ thinProb μ 𝓕 E p j ω then 1 else 0) = 0} =
            {u | u ≤ thinProb μ 𝓕 E p j ω}ᶜ := by
          ext u
          by_cases hu : u ≤ thinProb μ 𝓕 E p j ω
          · simp [hu]
          · simp [hu, lt_of_not_ge hu]
        rw [this, prob_compl_eq_one_sub (s := {u : ℝ | u ≤ thinProb μ 𝓕 E p j ω})
          (measurableSet_le measurable_id measurable_const), stepLaw_le _ h0 h1,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]
        ring_nf
      · simp only [hk, hk0, if_false]
        have : {u : ℝ | (if u ≤ thinProb μ 𝓕 E p j ω then 1 else 0) = k} = ∅ := by
          ext u; by_cases hu : u ≤ thinProb μ 𝓕 E p j ω <;> simp [hu, Ne.symm hk, Ne.symm hk0]
        rw [this, measure_empty, ENNReal.ofReal_zero]

/-- The coordinate `j` of the uniform variables is all that `Y_j` reads of them. -/
theorem couplingVar_congr (n j : ℕ) (ω : Ω) (v v' : ℕ → ℝ) (h : v j = v' j) :
    couplingVar μ 𝓕 E p n j (ω, v) = couplingVar μ 𝓕 E p n j (ω, v') := by
  simp only [couplingVar, h]

/-- With `ω` fixed and `p < 1`, the `Y_i`, `i ∈ S ⊂ {1, …, n}`, are independent under the uniform variables:
`P_U{Y_i = ε_i for i ∈ S} = ∏_{i ∈ S} stepProb i ω ε_i`. -/
theorem driverLaw_couplingVar (hp0 : 0 ≤ p) (hp1 : p < 1) {n : ℕ} (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) (ε : ℕ → ℕ) (ω : Ω) :
    driverLaw {v | ∀ i ∈ S, couplingVar μ 𝓕 E p n i (ω, v) = ε i} =
      ENNReal.ofReal (∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i)) := by
  set t : ℕ → Set ℝ := fun i => {u | couplingVar μ 𝓕 E p n i (ω, Function.update (fun _ => (0 : ℝ)) i u) = ε i}
  have hset : {v : ℕ → ℝ | ∀ i ∈ S, couplingVar μ 𝓕 E p n i (ω, v) = ε i} = Set.pi (↑S) t := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, t]
    refine forall₂_congr fun i _ => ?_
    rw [couplingVar_congr n i ω v (Function.update (fun _ => (0 : ℝ)) i (v i)) (by simp)]
  have hmeas : ∀ i ∈ S, MeasurableSet (t i) := fun i _ => by
    have hm : Measurable fun u : ℝ => couplingVar μ 𝓕 E p n i (ω, Function.update (fun _ => (0 : ℝ)) i u) :=
      (measurable_couplingVar hE i).comp (measurable_const.prodMk (measurable_update _))
    exact hm (measurableSet_singleton (ε i))
  rw [hset, ENNReal.ofReal_prod_of_nonneg fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i)]
  unfold driverLaw
  rw [Measure.infinitePi_pi _ hmeas]
  exact Finset.prod_congr rfl fun i hi => stepLaw_couplingVar hp0 hp1 (hS hi) ω (ε i)

theorem measurable_prod_stepProb {n : ℕ} (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j)) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (ε : ℕ → ℕ) :
    Measurable fun ω => ∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i) :=
  Finset.measurable_prod _ fun i hi => (measurable_stepProb (hE i (hS hi)) (ε i)).mono (𝓕.le i) le_rfl

/-- Fubini (the uniform variables are integrated first): `P{Y_i = ε_i for i ∈ S} = E ∏_{i ∈ S} stepProb i · ε_i`. -/
theorem prod_couplingVar_eq_integral [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p < 1) {n : ℕ}
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j)) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (ε : ℕ → ℕ) :
    (μ.prod driverLaw) {z | ∀ i ∈ S, couplingVar μ 𝓕 E p n i z = ε i} =
      ENNReal.ofReal (∫ ω, ∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i) ∂μ) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hA : MeasurableSet {z : Ω × (ℕ → ℝ) | ∀ i ∈ S, couplingVar μ 𝓕 E p n i z = ε i} := by
    simp only [Set.setOf_forall]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (measurable_couplingVar hE i) (measurableSet_singleton (ε i))
  have hm := measurable_prod_stepProb (μ := μ) (p := p) hE hS ε
  have hint : Integrable (fun ω => ∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i)) μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i))]
    exact Finset.prod_le_one (fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i))
      fun i _ => stepProb_le_one hp0 hp1 i ω (ε i)
  rw [Measure.prod_apply hA, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω => Finset.prod_nonneg fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i))]
  exact lintegral_congr fun ω => driverLaw_couplingVar hp0 hp1 hE hS ε ω

/-! ### The conditional identity, iterated (lines 3374-3387) -/

/-- Lines 3374-3376 (`P{E_j | 𝓕̃_{j-1}} = q_j`): for a bounded `𝓕_{j-1}`-measurable `H`, `E[H 1_{E_j}] = E[H q_j]`. -/
theorem integral_mul_indicator_eq [IsProbabilityMeasure μ] {j : ℕ} (hEj : MeasurableSet (E j))
    (hle : μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    {H : Ω → ℝ} (hH : Measurable[𝓕 (j - 1)] H) {K : ℝ} (hK : ∀ ω, |H ω| ≤ K) :
    ∫ ω, H ω * (E j).indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, H ω * condProb μ 𝓕 E p j ω ∂μ := by
  have hm : 𝓕 (j - 1) ≤ m0 := 𝓕.le _
  have hHm : Measurable H := hH.mono hm le_rfl
  have hHint : Integrable H μ := Integrable.of_bound hHm.aestronglyMeasurable K
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hK ω)
  have hIint : Integrable ((E j).indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hEj
  have hprod : Integrable (H * (E j).indicator fun _ => (1 : ℝ)) μ := by
    refine Integrable.of_bound (hHm.mul (measurable_const.indicator hEj)).aestronglyMeasurable K
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    have h1 : |(E j).indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
      by_cases h : ω ∈ E j <;> simp [h]
    nlinarith [abs_nonneg (H ω), abs_nonneg ((E j).indicator (fun _ => (1 : ℝ)) ω), hK ω]
  have _ : SigmaFinite (μ.trim hm) := inferInstance
  calc ∫ ω, H ω * (E j).indicator (fun _ => (1 : ℝ)) ω ∂μ
      = ∫ ω, (μ[H * (E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (H * μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)]) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hH.stronglyMeasurable hprod hIint)
    _ = ∫ ω, H ω * condProb μ 𝓕 E p j ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [condProb_ae_eq j hle] with ω h
        simp only [Pi.mul_apply, h]

/-- A measurable function with `|f| ≤ C` is integrable for a probability measure. -/
theorem integrable_of_abs_le [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)


/-- The algebra of lines 3382-3385 under the integral: with `I = 1_{E_j}`, `α = α_j`, `q = q_j`, `α (1 - q) = p - q`,
and `E[(1 - α) G I] = E[(1 - α) G q]` (the conditional step), for `G` in `[0, 1]`:
`E[stepProb_j(·, k) G] = P{Bernoulli(p) = k} E[G]`; for `k = 1` this is `q + (1 - q) α = p`, for `k = 0` it is
`(1 - q)(1 - α) = 1 - p`. -/
theorem integral_step_aux [IsProbabilityMeasure μ] {I α q G : Ω → ℝ} (hI : Measurable I)
    (hIb : ∀ ω, |I ω| ≤ 1) (hα : Measurable α) (hα0 : ∀ ω, 0 ≤ α ω) (hα1 : ∀ ω, α ω ≤ 1) (hq : Measurable q)
    (hqb : ∀ ω, |q ω| ≤ 1) (hG : Measurable G) (hG0 : ∀ ω, 0 ≤ G ω) (hG1 : ∀ ω, G ω ≤ 1)
    (hid : ∀ ω, α ω * (1 - q ω) = p - q ω)
    (key : ∫ ω, (1 - α ω) * G ω * I ω ∂μ = ∫ ω, (1 - α ω) * G ω * q ω ∂μ) (k : ℕ) :
    ∫ ω, (if k = 1 then I ω + (1 - I ω) * α ω else if k = 0 then (1 - I ω) * (1 - α ω) else 0) * G ω ∂μ =
      berProb p k * ∫ ω, G ω ∂μ := by
  have hb1 : ∀ ω, |1 - α ω| ≤ 1 := fun ω => by rw [abs_le]; constructor <;> linarith [hα0 ω, hα1 ω]
  have hGb : ∀ ω, |G ω| ≤ 1 := fun ω => by rw [abs_le]; constructor <;> linarith [hG0 ω, hG1 ω]
  have hαb : ∀ ω, |α ω| ≤ 1 := fun ω => by rw [abs_le]; constructor <;> linarith [hα0 ω, hα1 ω]
  have iαG : Integrable (fun ω => α ω * G ω) μ :=
    integrable_of_abs_le (μ := μ) (C := 1) (hα.mul hG) fun ω => by
      rw [abs_mul]; nlinarith [hαb ω, hGb ω, abs_nonneg (α ω), abs_nonneg (G ω)]
  have i1G : Integrable (fun ω => (1 - α ω) * G ω) μ :=
    integrable_of_abs_le (μ := μ) (C := 1) ((measurable_const.sub hα).mul hG) fun ω => by
      rw [abs_mul]; nlinarith [hb1 ω, hGb ω, abs_nonneg (1 - α ω), abs_nonneg (G ω)]
  have i1GI : Integrable (fun ω => (1 - α ω) * G ω * I ω) μ :=
    integrable_of_abs_le (μ := μ) (C := 1) (((measurable_const.sub hα).mul hG).mul hI) fun ω => by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (hb1 ω) (hGb ω) (abs_nonneg _) zero_le_one
      nlinarith [hIb ω, abs_nonneg (1 - α ω), abs_nonneg (G ω), abs_nonneg (I ω),
        mul_nonneg (abs_nonneg (1 - α ω)) (abs_nonneg (G ω))]
  have i1Gq : Integrable (fun ω => (1 - α ω) * G ω * q ω) μ :=
    integrable_of_abs_le (μ := μ) (C := 1) (((measurable_const.sub hα).mul hG).mul hq) fun ω => by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (hb1 ω) (hGb ω) (abs_nonneg _) zero_le_one
      nlinarith [hqb ω, abs_nonneg (1 - α ω), abs_nonneg (G ω), abs_nonneg (q ω),
        mul_nonneg (abs_nonneg (1 - α ω)) (abs_nonneg (G ω))]
  by_cases hk1 : k = 1
  · subst hk1
    calc ∫ ω, (if 1 = 1 then I ω + (1 - I ω) * α ω else if 1 = 0 then (1 - I ω) * (1 - α ω) else 0) * G ω ∂μ
        = ∫ ω, (α ω * G ω + (1 - α ω) * G ω * I ω) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by
            simp only [if_true, one_ne_zero, if_false]; ring)
      _ = ∫ ω, α ω * G ω ∂μ + ∫ ω, (1 - α ω) * G ω * q ω ∂μ := by rw [integral_add iαG i1GI, key]
      _ = ∫ ω, (α ω * G ω + (1 - α ω) * G ω * q ω) ∂μ := (integral_add iαG i1Gq).symm
      _ = ∫ ω, p * G ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by
            show α ω * G ω + (1 - α ω) * G ω * q ω = p * G ω
            linear_combination G ω * hid ω)
      _ = berProb p 1 * ∫ ω, G ω ∂μ := by rw [integral_const_mul]; simp [berProb]
  by_cases hk0 : k = 0
  · subst hk0
    calc ∫ ω, (if 0 = 1 then I ω + (1 - I ω) * α ω else if 0 = 0 then (1 - I ω) * (1 - α ω) else 0) * G ω ∂μ
        = ∫ ω, ((1 - α ω) * G ω - (1 - α ω) * G ω * I ω) ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by
            simp only [if_true, zero_ne_one, if_false]; ring)
      _ = ∫ ω, (1 - α ω) * G ω ∂μ - ∫ ω, (1 - α ω) * G ω * q ω ∂μ := by rw [integral_sub i1G i1GI, key]
      _ = ∫ ω, ((1 - α ω) * G ω - (1 - α ω) * G ω * q ω) ∂μ := (integral_sub i1G i1Gq).symm
      _ = ∫ ω, (1 - p) * G ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω => by
            show (1 - α ω) * G ω - (1 - α ω) * G ω * q ω = (1 - p) * G ω
            linear_combination (-G ω) * hid ω)
      _ = berProb p 0 * ∫ ω, G ω ∂μ := by rw [integral_const_mul]; simp [berProb]
  · simp only [integral_zero, berProb, hk1, hk0, if_false, zero_mul]

/-- Lines 3374-3385: for `1 ≤ j ≤ n` and an `𝓕_{j-1}`-measurable `G` with values in `[0, 1]`,
`E[stepProb_j(·, k) G] = P{Bernoulli(p) = k} E[G]`; for `k = 1`, `P{Y_j = 1 | 𝓕̃_{j-1}} = q_j + (1 - q_j) α_j = p`.
The conditional identities given `𝓕̃_{j-1}` (`P{E_j | 𝓕̃_{j-1}} = q_j` and `P{Y_j = 1 | 𝓕̃_{j-1}} = p`) are proved in
their defining integral form, tested on the events `{Y_i = ε_i, i < j}`, from the independence of the `U`'s (among
themselves and from `𝓕_n`) and the definition of `q_j`. -/
theorem integral_stepProb_mul [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p < 1) {j : ℕ}
    (hEj : MeasurableSet (E j)) (hle : μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    {G : Ω → ℝ} (hG : Measurable[𝓕 (j - 1)] G) (hG0 : ∀ ω, 0 ≤ G ω) (hG1 : ∀ ω, G ω ≤ 1) (k : ℕ) :
    ∫ ω, stepProb μ 𝓕 E p j ω k * G ω ∂μ = berProb p k * ∫ ω, G ω ∂μ := by
  have hm : 𝓕 (j - 1) ≤ m0 := 𝓕.le _
  have hα0 := thinProb_nonneg (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j
  have hα1 := thinProb_le_one (μ := μ) (𝓕 := 𝓕) (E := E) hp0 hp1 j
  have hαm : Measurable[𝓕 (j - 1)] (thinProb μ 𝓕 E p j) := measurable_thinProb j
  have hH : Measurable[𝓕 (j - 1)] fun ω => (1 - thinProb μ 𝓕 E p j ω) * G ω := (measurable_const.sub hαm).mul hG
  have hHb : ∀ ω, |(1 - thinProb μ 𝓕 E p j ω) * G ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hα1 ω]) (hG0 ω))]
    nlinarith [hα0 ω, hα1 ω, hG0 ω, hG1 ω]
  have key := integral_mul_indicator_eq hEj hle hH hHb
  have hqb : ∀ ω, |condProb μ 𝓕 E p j ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (condProb_nonneg j ω)]; linarith [condProb_le (μ := μ) (𝓕 := 𝓕) (E := E) hp0 j ω]
  exact integral_step_aux (measurable_const.indicator hEj)
    (fun ω => by by_cases h : ω ∈ E j <;> simp [h]) (hαm.mono hm le_rfl) hα0 hα1
    ((measurable_condProb j).mono hm le_rfl) hqb (hG.mono hm le_rfl) hG0 hG1
    (thinProb_mul hp0 hp1 j) key k

/-- Line 3387 ("iterating this conditional identity"): for `S ⊂ {1, …, n}` and values `ε`,
`E ∏_{i ∈ S} stepProb_i(·, ε_i) = ∏_{i ∈ S} P{Bernoulli(p) = ε_i}`, by induction on the largest index of `S`. -/
theorem integral_prod_stepProb [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p < 1) {n : ℕ}
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    (ε : ℕ → ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 n) :
    ∫ ω, ∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i) ∂μ = ∏ i ∈ S, berProb p (ε i) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert j S hlt ih =>
    have hjS : j ∉ S := fun h => lt_irrefl j (hlt j h)
    have hj : j ∈ Finset.Icc 1 n := hS (Finset.mem_insert_self j S)
    have hS' : S ⊆ Finset.Icc 1 n := (Finset.subset_insert j S).trans hS
    have hG : Measurable[𝓕 (j - 1)] fun ω => ∏ i ∈ S, stepProb μ 𝓕 E p i ω (ε i) := by
      refine Finset.measurable_prod _ fun i hi => ?_
      have hi' := hS' hi
      have hij := hlt i hi
      rw [Finset.mem_Icc] at hi'
      exact (measurable_stepProb (hE i (hS' hi)) (ε i)).mono (𝓕.mono (by omega)) le_rfl
    simp_rw [Finset.prod_insert hjS]
    rw [integral_stepProb_mul hp0 hp1 (𝓕.le j _ (hE j hj)) (hcond j hj) hG
      (fun ω => Finset.prod_nonneg fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i))
      (fun ω => Finset.prod_le_one (fun i _ => stepProb_nonneg hp0 hp1 i ω (ε i))
        fun i _ => stepProb_le_one hp0 hp1 i ω (ε i)), ih hS']

/-- The iterated identity, for `p < 1`: `P{Y_i = ε_i for i ∈ S} = ∏_{i ∈ S} P{Bernoulli(p) = ε_i}`. -/
theorem prod_couplingVar_eq_of_lt [IsProbabilityMeasure μ] (hp0 : 0 ≤ p) (hp1 : p < 1) {n : ℕ}
    (hE : ∀ j ∈ Finset.Icc 1 n, MeasurableSet[𝓕 j] (E j))
    (hcond : ∀ j ∈ Finset.Icc 1 n, μ[(E j).indicator (fun _ => (1 : ℝ)) | 𝓕 (j - 1)] ≤ᵐ[μ] fun _ => p)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) (ε : ℕ → ℕ) :
    (μ.prod driverLaw) {z | ∀ i ∈ S, couplingVar μ 𝓕 E p n i z = ε i} =
      ENNReal.ofReal (∏ i ∈ S, berProb p (ε i)) := by
  rw [prod_couplingVar_eq_integral hp0 hp1 hE hS ε, integral_prod_stepProb hp0 hp1 hE hcond ε S hS]

end LaplacianGrowth.IDLA.BinomialCoupling
