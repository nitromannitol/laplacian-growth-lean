import LaplacianGrowth.Stack.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# `x.sharing-discrepancy` (c): the discrepancy of a stack of independent uniform arrows

`chapter-rotor-router-single-source.tex` ("RR") at `65beea4`, exercise RR 679-698, part (c) RR 692-697; solution in
`chapter-solutions.tex` ("S"), lines 3442-3471.

A random stack at `x` is `ρ : Ω → Stacks (zd d)` on a probability space `(Ω, P)`, whose arrows `ω ↦ ρ ω x j` are
measurable, independent, and each points to every neighbour of `x` with probability `1/(2d)`. Fix a neighbour `y`.

* S 3442-3445: `p = 1/(2d)`, `ξ_j` the indicator that the `j`-th arrow points to `y` (`arrowInd`; the arrows are numbered
  from `0`), and `Disc_ρ(x, y, m) = ∑_{j<m} (ξ_j - p)` (`stackDisc_eq_sum`); the `ξ_j` are independent with mean `p`
  (`iIndepFun_centered`, `integral_arrowInd`), and `ξ_j - p` has variance `p(1 - p)` (`integral_centered_sq`).
* S 3445-3453: `E Disc_ρ(x, y, m) = 0` (`integral_stackDisc`) and `E[Disc_ρ(x, y, m)²] = m p(1 - p) = m(2d - 1)/(2d)²`
  (`integral_stackDisc_sq`, by `IndepFun.variance_sum`).
* S 3453-3471: the central limit theorem (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum`, for the
  standardized terms `(ξ_j - p)/√(p(1 - p))`, which are identically distributed, FILL `identDistrib_arrow`) and the
  portmanteau theorem for the set `{|t| > ε}`, whose frontier `{±ε}` is null for the standard normal law
  (`tendsto_prob_std_gt`); the choice of `ε` (`exists_eps`); `P{sup_{m≥1} |Disc_ρ(x, y, m)| > K} = 1` for every `K`
  (`prob_exists_gt`), hence the supremum is infinite almost surely (`ae_not_bddAbove`).
-/

namespace LaplacianGrowth.RotorAggregate.ExDiscRandom

open Finset MeasureTheory ProbabilityTheory Filter LaplacianGrowth LaplacianGrowth.Stack
open scoped ENNReal Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `ξ_j` (S 3443-3444): the indicator that the arrow `ρ_{j+1}(x)` (the arrow `ρ ω x j`) points to `y`. -/
noncomputable def arrowInd (ρ : Ω → Stacks (zd d)) (x y : Fin d → ℤ) (j : ℕ) (ω : Ω) : ℝ :=
  if (zd d).head x (ρ ω x j) = y then 1 else 0

/-- The variance `p(1 - p)` of `ξ_j - p`, `p = 1/(2d)` (S 3445). -/
noncomputable def pVar (d : ℕ) : ℝ := 1 / (2 * d) * (1 - 1 / (2 * d))

omit [MeasurableSpace Ω] in
/-- S 3444-3445: `Disc_ρ(x, y, m) = ∑_{j=1}^m (ξ_j - p)`. -/
theorem stackDisc_eq_sum (ρ : Ω → Stacks (zd d)) {x y : Fin d → ℤ} (hxy : (zd d).Adj x y) (m : ℕ) (ω : Ω) :
    stackDisc (ρ ω) x y m = ∑ j ∈ range m, (arrowInd ρ x y j ω - 1 / (2 * d)) := by
  rw [stackDisc_zd _ hxy, Finset.card_filter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  simp only [arrowInd]
  ring

section Moments

variable (ρ : Ω → Stacks (zd d)) (x y : Fin d → ℤ) (hmeas : ∀ j, Measurable fun ω => ρ ω x j)
include hmeas

theorem measurable_arrowInd (j : ℕ) : Measurable (arrowInd ρ x y j) :=
  (measurable_of_countable (fun a : Fin ((zd d).deg x) => if (zd d).head x a = y then (1 : ℝ) else 0)).comp (hmeas j)

theorem measurableSet_arrow (j : ℕ) : MeasurableSet {ω | (zd d).head x (ρ ω x j) = y} :=
  (hmeas j) (Set.toFinite {a : Fin ((zd d).deg x) | (zd d).head x a = y}).measurableSet

theorem integrable_arrowInd (j : ℕ) : Integrable (arrowInd ρ x y j) P :=
  Integrable.of_bound (measurable_arrowInd ρ x y hmeas j).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by unfold arrowInd; split_ifs <;> simp)

omit [IsProbabilityMeasure P] in
/-- S 3444: `ξ_j` has mean `p = 1/(2d)`. -/
theorem integral_arrowInd (hunif : ∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹)
    (hy : y ∈ zdNbrs d x) (j : ℕ) : ∫ ω, arrowInd ρ x y j ω ∂P = 1 / (2 * d) := by
  have e : arrowInd ρ x y j = Set.indicator {ω | (zd d).head x (ρ ω x j) = y} 1 := by
    funext ω
    simp [arrowInd, Set.indicator_apply]
  rw [e, integral_indicator_one (measurableSet_arrow ρ x y hmeas j), measureReal_def, hunif j y hy]
  simp

/-- S 3444-3445: `ξ_j - p` has variance `p(1 - p)`: `E[(ξ_j - p)²] = p(1 - p)` (FILL: `ξ_j² = ξ_j`). -/
theorem integral_centered_sq (hunif : ∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹)
    (hy : y ∈ zdNbrs d x) (j : ℕ) : ∫ ω, (arrowInd ρ x y j ω - 1 / (2 * d)) ^ 2 ∂P = pVar d := by
  have e : ∀ ω, (arrowInd ρ x y j ω - 1 / (2 * d)) ^ 2 =
      (1 - 2 * (1 / (2 * d))) * arrowInd ρ x y j ω + (1 / (2 * d)) ^ 2 := by
    intro ω
    unfold arrowInd
    split_ifs <;> ring
  simp_rw [e]
  rw [integral_add ((integrable_arrowInd ρ x y hmeas j).const_mul _) (integrable_const _), integral_const_mul,
    integral_arrowInd ρ x y hmeas hunif hy j, integral_const]
  simp only [probReal_univ, one_smul, pVar]
  ring

omit [IsProbabilityMeasure P] hmeas in
/-- S 3444: the `ξ_j - p` are independent (functions of the independent arrows). -/
theorem iIndepFun_centered (hind : iIndepFun (fun j ω => ρ ω x j) P) :
    iIndepFun (fun j ω => arrowInd ρ x y j ω - 1 / (2 * d)) P :=
  hind.comp (fun _ a => (if (zd d).head x a = y then (1 : ℝ) else 0) - 1 / (2 * d))
    fun _ => measurable_of_countable _

theorem memLp_centered (j : ℕ) (q : ℝ≥0∞) : MemLp (fun ω => arrowInd ρ x y j ω - 1 / (2 * d)) q P :=
  MemLp.of_bound ((measurable_arrowInd ρ x y hmeas j).sub_const _).aestronglyMeasurable (1 + 1 / (2 * d))
    (ae_of_all _ fun ω => by
      have h0 : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h0]
      unfold arrowInd
      split_ifs <;> simp)

omit [MeasurableSpace Ω] hmeas in
/-- `Disc_ρ(x, y, m)`, as a function of `ω`, is the sum of the centered terms `ξ_j - p` (S 3444-3445). -/
theorem stackDisc_fun_eq_sum (hy : y ∈ zdNbrs d x) (m : ℕ) :
    (fun ω => stackDisc (ρ ω) x y m) = fun ω => ∑ j ∈ range m, (arrowInd ρ x y j ω - 1 / (2 * d)) := by
  funext ω
  rw [stackDisc_eq_sum ρ (mem_zdNbrs.1 hy) m ω]

/-- `x.sharing-discrepancy` (c), first identity (S 3445-3447): `Disc_ρ(x, y, m)` is integrable and
`E Disc_ρ(x, y, m) = 0`, a sum of centered terms. -/
theorem integral_stackDisc
    (hunif : ∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹)
    (hy : y ∈ zdNbrs d x) (m : ℕ) :
    Integrable (fun ω => stackDisc (ρ ω) x y m) P ∧ ∫ ω, stackDisc (ρ ω) x y m ∂P = 0 := by
  have hint : ∀ j, Integrable (fun ω => arrowInd ρ x y j ω - 1 / (2 * d)) P :=
    fun j => (memLp_centered ρ x y hmeas j 1).integrable le_rfl
  rw [stackDisc_fun_eq_sum ρ x y hy m]
  refine ⟨integrable_finsetSum _ fun j _ => hint j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_sub (integrable_arrowInd ρ x y hmeas j) (integrable_const _), integral_arrowInd ρ x y hmeas hunif hy j, integral_const]
  simp

/-- `x.sharing-discrepancy` (c), second identity (S 3445-3453): `Disc_ρ(x, y, m)` is a sum of `m` independent centered
terms of variance `p(1 - p)`, so `E[Disc_ρ(x, y, m)²] = Var Disc_ρ(x, y, m) = m p(1 - p) = m(2d - 1)/(2d)²`
(`IndepFun.variance_sum`). -/
theorem integral_stackDisc_sq (hd : 1 ≤ d) (hind : iIndepFun (fun j ω => ρ ω x j) P)
    (hunif : ∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹)
    (hy : y ∈ zdNbrs d x) (m : ℕ) :
    ∫ ω, stackDisc (ρ ω) x y m ^ 2 ∂P = m * (2 * d - 1) / (2 * d) ^ 2 := by
  have hD := integral_stackDisc ρ x y hmeas hunif hy m
  have hDm : AEMeasurable (fun ω => stackDisc (ρ ω) x y m) P := hD.1.aemeasurable
  have hY := iIndepFun_centered ρ x y hind
  have e : (fun ω => ∑ j ∈ range m, (arrowInd ρ x y j ω - 1 / (2 * d))) =
      ∑ j ∈ range m, fun ω => arrowInd ρ x y j ω - 1 / (2 * d) := by
    funext ω
    rw [Finset.sum_apply]
  rw [← variance_of_integral_eq_zero hDm hD.2, stackDisc_fun_eq_sum ρ x y hy m, e,
    IndepFun.variance_sum (fun j _ => memLp_centered ρ x y hmeas j 2)
      (fun i _ j _ hij => hY.indepFun hij)]
  have hvar : ∀ j, variance (fun ω => arrowInd ρ x y j ω - 1 / (2 * d)) P = pVar d := by
    intro j
    have hm : AEMeasurable (fun ω => arrowInd ρ x y j ω - 1 / (2 * d)) P :=
      ((measurable_arrowInd ρ x y hmeas j).sub_const _).aemeasurable
    have h0 : ∫ ω, (arrowInd ρ x y j ω - 1 / (2 * d)) ∂P = 0 := by
      rw [integral_sub (integrable_arrowInd ρ x y hmeas j) (integrable_const _), integral_arrowInd ρ x y hmeas hunif hy j, integral_const]
      simp
    rw [variance_of_integral_eq_zero hm h0, integral_centered_sq ρ x y hmeas hunif hy j]
  simp_rw [hvar]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pVar]
  have hd' : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
  field_simp

end Moments

/-! ### The supremum is infinite almost surely (S 3453-3471) -/

theorem pVar_pos (hd : 1 ≤ d) : 0 < pVar d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1 / (2 * d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold pVar
  have h3 : 0 < 1 / (2 * d : ℝ) := by positivity
  nlinarith

/-- S 3453-3455: given `δ > 0`, there is `ε > 0` with `P{|Z| > ε} > 1 - δ` for a standard normal `Z` (FILL: the sets
`{|t| > 1/(n + 1)}` increase to `{t ≠ 0}`, which has probability `1`). -/
theorem exists_eps {δ : ℝ≥0∞} (hδ : δ ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ 1 - δ < gaussianReal 0 1 {t | ε < |t|} := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hmono : Monotone fun n : ℕ => {t : ℝ | 1 / ((n : ℝ) + 1) < |t|} := by
    intro n n' hnn' t ht
    have ht' : 1 / ((n : ℝ) + 1) < |t| := ht
    show 1 / ((n' : ℝ) + 1) < |t|
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnn' 1)) ht'
  have hU : (⋃ n : ℕ, {t : ℝ | 1 / ((n : ℝ) + 1) < |t|}) = {0}ᶜ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩ rfl
      simp at hn
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 ht)
      exact ⟨n, hn⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hmono
  rw [hU, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_singleton, tsub_zero,
    measure_univ] at hlim
  have hlt : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

section CLT

variable (ρ : Ω → Stacks (zd d)) (x y : Fin d → ℤ) (hmeas : ∀ j, Measurable fun ω => ρ ω x j)
  (hunif : ∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹)
include hmeas hunif

omit [IsProbabilityMeasure P] in
/-- FILL (used in S 3458-3463, the central limit theorem needs identically distributed terms): every arrow is uniform on
the `2d` out-edges of `x`, so all the arrows have the same law. -/
theorem identDistrib_arrow (j : ℕ) : IdentDistrib (fun ω => ρ ω x j) (fun ω => ρ ω x 0) P P := by
  have hprob : ∀ k (a : Fin ((zd d).deg x)), P ((fun ω => ρ ω x k) ⁻¹' {a}) = (2 * d : ℝ≥0∞)⁻¹ := by
    intro k a
    have e : (fun ω => ρ ω x k) ⁻¹' {a} = {ω | (zd d).head x (ρ ω x k) = (zd d).head x a} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      exact ⟨fun h => by rw [h], fun h => (zd_isSimple d).2 x h⟩
    rw [e, hunif k _ (mem_zdNbrs.2 ⟨a, rfl⟩)]
  refine ⟨(hmeas j).aemeasurable, (hmeas 0).aemeasurable, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (hmeas j) (measurableSet_singleton a), Measure.map_apply (hmeas 0) (measurableSet_singleton a),
    hprob, hprob]

/-- The standardized term `(ξ_j - p)/√(p(1 - p))` (S 3456-3462), as a function of the arrow. -/
noncomputable def stdFun (x y : Fin d → ℤ) (a : Fin ((zd d).deg x)) : ℝ :=
  ((if (zd d).head x a = y then 1 else 0) - 1 / (2 * d)) / √(pVar d)

/-- S 3456-3463, by the central limit theorem (`tendstoInDistribution_inv_sqrt_mul_sum`, the standardized terms being
independent, identically distributed, centered, of variance `1`) and the portmanteau theorem
(`ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`; the frontier of `{|t| > ε}` is `{±ε}`, null for the
standard normal law): `P{|Disc_ρ(x, y, m)|/√(m p(1 - p)) > ε} → P{|Z| > ε}`, where
`|Disc_ρ(x, y, m)|/√(m p(1 - p)) = |(√m)⁻¹ ∑_{j<m} (ξ_j - p)/√(p(1 - p))|`. -/
theorem tendsto_prob_std_gt (hd : 1 ≤ d) (hind : iIndepFun (fun j ω => ρ ω x j) P) (hy : y ∈ zdNbrs d x) (ε : ℝ) :
    Tendsto (fun m : ℕ => P {ω | ε < |(√m)⁻¹ * ∑ k ∈ range m, stdFun x y (ρ ω x k)|}) atTop
      (𝓝 (gaussianReal 0 1 {t | ε < |t|})) := by
  have hZm : ∀ k, Measurable fun ω => stdFun x y (ρ ω x k) := fun k => (measurable_of_countable (stdFun x y)).comp (hmeas k)
  have hc0 : ∫ ω, (arrowInd ρ x y 0 ω - 1 / (2 * d)) ∂P = 0 := by
    rw [integral_sub (integrable_arrowInd ρ x y hmeas 0) (integrable_const _), integral_arrowInd ρ x y hmeas hunif hy 0, integral_const]
    simp
  have hstd : ∀ ω k, stdFun x y (ρ ω x k) = (arrowInd ρ x y k ω - 1 / (2 * d)) / √(pVar d) := fun ω k => rfl
  have hv := pVar_pos hd
  have h0 : ∫ ω, stdFun x y (ρ ω x 0) ∂P = 0 := by
    simp_rw [hstd]
    rw [integral_div, hc0, zero_div]
  have h1 : ∫ ω, ((fun ω => stdFun x y (ρ ω x 0)) ^ 2) ω ∂P = 1 := by
    simp only [Pi.pow_apply, hstd, div_pow, Real.sq_sqrt hv.le]
    rw [integral_div, integral_centered_sq ρ x y hmeas hunif hy 0, div_self hv.ne']
  have hindZ : iIndepFun (fun k ω => stdFun x y (ρ ω x k)) P :=
    hind.comp (fun _ => stdFun x y) fun _ => measurable_of_countable _
  have hident : ∀ k, IdentDistrib (fun ω => stdFun x y (ρ ω x k)) (fun ω => stdFun x y (ρ ω x 0)) P P :=
    fun k => (identDistrib_arrow ρ x hmeas hunif k).comp (measurable_of_countable (stdFun x y))
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P := P) (P' := gaussianReal 0 1) (Y := id)
    (X := fun k ω => stdFun x y (ρ ω x k)) HasLaw.id h0 h1 hindZ hident
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hfront : (gaussianReal 0 1).map id (frontier {t : ℝ | ε < |t|}) = 0 := by
    rw [Measure.map_id]
    refine measure_mono_null (t := {ε, -ε}) ?_ ((Set.toFinite _).measure_zero _)
    intro t ht
    have hopen : IsOpen {t : ℝ | ε < |t|} := isOpen_lt continuous_const continuous_abs
    rw [frontier, hopen.interior_eq] at ht
    have hcl : closure {t : ℝ | ε < |t|} ⊆ {t | ε ≤ |t|} := closure_lt_subset_le continuous_const continuous_abs
    have h1' : ε ≤ |t| := hcl ht.1
    have h2' : ¬ ε < |t| := ht.2
    have h3 : |t| = ε := le_antisymm (not_lt.1 h2') h1'
    have hε0 : 0 ≤ ε := h3 ▸ abs_nonneg t
    rcases (abs_eq hε0).1 h3 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have key : Tendsto (fun m : ℕ => (P.map (fun ω => (√(m : ℝ))⁻¹ * ∑ k ∈ range m, stdFun x y (ρ ω x k)))
      {t : ℝ | ε < |t|}) atTop (𝓝 (((gaussianReal 0 1).map id) {t : ℝ | ε < |t|})) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto hfront
  rw [Measure.map_id] at key
  refine key.congr fun m => ?_
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable m)
    (isOpen_lt continuous_const continuous_abs).measurableSet]
  rfl

/-- S 3453-3470: for every `K`, `P{sup_{m≥1} |Disc_ρ(x, y, m)| > K} = 1`. Given `δ > 0`, choose `ε` with
`P{|Z| > ε} > 1 - δ` (`exists_eps`); for large `m`, `K < ε √(m p(1 - p))`, so
`P{|Disc_ρ(x, y, m)| > K} ≥ P{|Disc_ρ(x, y, m)|/√(m p(1 - p)) > ε}`, which tends to `P{|Z| > ε}` (`tendsto_prob_std_gt`);
hence `P{sup_{m≥1} |Disc_ρ(x, y, m)| > K} ≥ P{|Z| > ε} > 1 - δ`, and `δ` is arbitrary. -/
theorem prob_exists_gt (hd : 1 ≤ d) (hind : iIndepFun (fun j ω => ρ ω x j) P) (hy : y ∈ zdNbrs d x) (K : ℝ) :
    P {ω | ∃ m, 1 ≤ m ∧ K < |stackDisc (ρ ω) x y m|} = 1 := by
  have hv := pVar_pos hd
  -- `(√m)⁻¹ ∑_{k<m} (ξ_k - p)/√(p(1 - p)) = Disc_ρ(x, y, m)/√(m p(1 - p))`
  have hW : ∀ (m : ℕ) (ω : Ω), (√(m : ℝ))⁻¹ * ∑ k ∈ range m, stdFun x y (ρ ω x k) = stackDisc (ρ ω) x y m / (√m * √(pVar d)) := by
    intro m ω
    have e : ∀ k, stdFun x y (ρ ω x k) = (arrowInd ρ x y k ω - 1 / (2 * d)) / √(pVar d) := fun k => rfl
    simp only [e]
    rw [stackDisc_eq_sum ρ (mem_zdNbrs.1 hy) m ω, ← Finset.sum_div]
    ring
  have hge : ∀ δ : ℝ≥0∞, δ ≠ 0 → 1 - δ < P {ω | ∃ m, 1 ≤ m ∧ K < |stackDisc (ρ ω) x y m|} := by
    intro δ hδ
    obtain ⟨ε, hε, hεδ⟩ := exists_eps hδ
    refine hεδ.trans_le (le_of_tendsto (tendsto_prob_std_gt ρ x y hmeas hunif hd hind hy ε) ?_)
    -- for large `m`, `K < ε √(m p(1 - p))`
    have hgrow : Tendsto (fun m : ℕ => ε * (√(m : ℝ) * √(pVar d))) atTop atTop :=
      (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (Real.sqrt_pos.2 hv))
        |>.const_mul_atTop hε)
    filter_upwards [hgrow.eventually_gt_atTop K, eventually_ge_atTop 1] with m hm hm1
    refine measure_mono fun ω hω => ⟨m, hm1, ?_⟩
    simp only [Set.mem_setOf_eq, hW] at hω
    have hpos : 0 < √(m : ℝ) * √(pVar d) :=
      mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hm1)) (Real.sqrt_pos.2 hv)
    rw [abs_div, abs_of_pos hpos, lt_div_iff₀ hpos] at hω
    linarith
  refine le_antisymm prob_le_one (le_of_not_gt fun hlt => ?_)
  have h := hge (1 - P {ω | ∃ m, 1 ≤ m ∧ K < |stackDisc (ρ ω) x y m|}) (tsub_pos_of_lt hlt).ne'
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at h
  exact lt_irrefl _ h

/-- `x.sharing-discrepancy` (c), last assertion (S 3470-3471): since `P{sup_{m≥1} |Disc_ρ(x, y, m)| > K} = 1` for every
`K` (`prob_exists_gt`; here `K = 0, 1, 2, …`, FILL: countably many `K`), the supremum is infinite almost surely. -/
theorem ae_not_bddAbove (hd : 1 ≤ d) (hind : iIndepFun (fun j ω => ρ ω x j) P) (hy : y ∈ zdNbrs d x) :
    ∀ᵐ ω ∂P, ¬ BddAbove ((fun m => |stackDisc (ρ ω) x y m|) '' Set.Ici 1) := by
  have hDm : ∀ m, Measurable fun ω => stackDisc (ρ ω) x y m := by
    intro m
    have e := funext fun ω => stackDisc_eq_sum ρ (mem_zdNbrs.1 hy) m ω
    rw [e]
    exact Finset.measurable_sum _ fun j _ => (measurable_arrowInd ρ x y hmeas j).sub_const _
  have hK : ∀ K : ℕ, ∀ᵐ ω ∂P, ∃ m, 1 ≤ m ∧ (K : ℝ) < |stackDisc (ρ ω) x y m| := by
    intro K
    have hmeasS : MeasurableSet {ω | ∃ m, 1 ≤ m ∧ (K : ℝ) < |stackDisc (ρ ω) x y m|} := by
      simp only [Set.setOf_exists]
      exact MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter
        (measurableSet_lt measurable_const (hDm m).abs)
    rw [ae_iff_measure_eq hmeasS.nullMeasurableSet, measure_univ]
    exact prob_exists_gt ρ x y hmeas hunif hd hind hy K
  filter_upwards [ae_all_iff.2 hK] with ω hω
  rintro ⟨B, hB⟩
  obtain ⟨m, hm1, hm⟩ := hω (⌈B⌉₊)
  have := hB ⟨m, Set.mem_Ici.2 hm1, rfl⟩
  linarith [Nat.le_ceil B]

end CLT

end LaplacianGrowth.RotorAggregate.ExDiscRandom
