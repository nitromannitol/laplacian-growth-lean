import LaplacianGrowth.Walk.StrongMarkov
import LaplacianGrowth.Walk.FirstStepIntegral
import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Potential.BallExit
import Mathlib.Probability.Martingale.Basic

/-!
# `x.vanishing-sum-recurrent`: the stopped process `h(X_{n ∧ τ_K})` is a bounded martingale

`chapter-discrete-potential-theory.tex` (65beea4), line 3265; solution `chapter-solutions.tex`, lines 2624-2626 ("since `h` is harmonic away
from `v`, the stopped process `h(X_{n∧τ_v})` is a bounded martingale") and lines 2635-2636 (optional stopping at `τ_K`), on a general graph, for
the filtration `BallExit.driverFiltration` of the first `n` instructions of the walk.

Solution-line map.
* lines 2624-2626 (the stopped process is a bounded martingale): `stopAt`, `martingale_stopped`; the one-step identity uses the Markov property
  at time `n` (`setIntegral_step`, FILL: the real form of `Digraph.walkSM_setLIntegral_markov`) and the harmonicity of `h` off `K`
  (`walkExp_step_of_harmonic`).
* lines 2626-2629 (expectation of the martingale, before bounded convergence): `walkExp_stopAt`, `E_u[h(X_{n ∧ τ_K})] = E_u[h(X_0)] = h(u)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth

variable {V : Type*} (G : Digraph V)

/-! ### The stopped position -/

/-- The position `X_{n ∧ τ_K}` of a path stopped at its hitting time of `K`. -/
noncomputable def stopAt (K : Set V) (n : ℕ) (p : ℕ → V) : V := p (min (n : ℕ∞) (Digraph.hitTime K p)).toNat

theorem stopAt_zero (K : Set V) (p : ℕ → V) : stopAt K 0 p = p 0 := by
  have h : min ((0 : ℕ) : ℕ∞) (Digraph.hitTime K p) = 0 := by
    rw [Nat.cast_zero]
    exact min_eq_left (by simp)
  unfold stopAt
  rw [h, ENat.toNat_zero]

/-- If the hitting time is at most `n`, the stopped position is the position at the hitting time. -/
theorem stopAt_of_le (K : Set V) (n : ℕ) (p : ℕ → V) (h : Digraph.hitTime K p ≤ (n : ℕ∞)) :
    stopAt K n p = p (Digraph.hitTime K p).toNat := by
  unfold stopAt
  rw [min_eq_right h]

/-- Before the hitting time, the stopped position is the position. -/
theorem stopAt_of_ge (K : Set V) (n : ℕ) (p : ℕ → V) (h : (n : ℕ∞) ≤ Digraph.hitTime K p) : stopAt K n p = p n := by
  unfold stopAt
  rw [min_eq_left h, ENat.toNat_coe]

theorem measurable_stopAt [MeasurableSpace V] (hV : ∀ s : Set V, MeasurableSet s) (K : Set V) (n : ℕ) :
    Measurable (stopAt K n : (ℕ → V) → V) := by
  intro A _
  have hT : Measurable fun p : ℕ → V => (min (n : ℕ∞) (Digraph.hitTime K p)).toNat :=
    (measurable_of_countable fun t : ℕ∞ => (min (n : ℕ∞) t).toNat).comp (Digraph.measurable_hitTime_of_measurableSet K (hV K))
  have hset : stopAt K n ⁻¹' A =
      ⋃ j : ℕ, ({p : ℕ → V | (min (n : ℕ∞) (Digraph.hitTime K p)).toNat = j} ∩ {p | p j ∈ A}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, stopAt]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨j, hj, h⟩
      rw [hj]
      exact h
  rw [hset]
  exact MeasurableSet.iUnion fun j => (hT (measurableSet_singleton j)).inter (measurable_pi_apply j (hV A))

/-- A walk from a vertex without neighbours stays there. -/
theorem walkPath_of_deg_eq_zero (u : V) (hdeg : ¬ 0 < G.deg u) (ω : ℕ → ℝ) (k : ℕ) : G.walkPath u ω k = u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show G.stepTo (G.walkPath u ω k) (ω k) = u
    rw [ih]
    exact dif_neg hdeg

/-! ### `τ_K` is a stopping time and `X_{n ∧ τ_K}` is adapted -/

/-- If two paths agree up to time `n` and the first one hits `K` by time `n`, they have the same hitting time. -/
theorem hitTime_eq_of_le (K : Set V) (n : ℕ) (p p' : ℕ → V) (hpp : ∀ j ≤ n, p j = p' j) (hT : Digraph.hitTime K p ≤ (n : ℕ∞)) :
    Digraph.hitTime K p' = Digraph.hitTime K p := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) hT)
  have hkn : k ≤ n := by
    rw [← hk] at hT
    exact_mod_cast hT
  rw [← hk]
  exact Digraph.isPathStoppingTimeENat_hitTime K p p' k hk.symm fun j hj => hpp j (hj.trans hkn)

/-- `X_{n ∧ τ_K}` is decided by the first `n + 1` positions. -/
theorem stopAt_congr (K : Set V) (n : ℕ) (p p' : ℕ → V) (hpp : ∀ j ≤ n, p j = p' j) : stopAt K n p = stopAt K n p' := by
  have hmin : min (n : ℕ∞) (Digraph.hitTime K p') = min (n : ℕ∞) (Digraph.hitTime K p) := by
    by_cases hT : Digraph.hitTime K p ≤ (n : ℕ∞)
    · rw [hitTime_eq_of_le K n p p' hpp hT]
    · by_cases hT' : Digraph.hitTime K p' ≤ (n : ℕ∞)
      · rw [hitTime_eq_of_le K n p' p (fun j hj => (hpp j hj).symm) hT']
      · rw [min_eq_left (not_le.1 hT).le, min_eq_left (not_le.1 hT').le]
  unfold stopAt
  rw [hmin]
  exact hpp _ (ENat.toNat_le_of_le_coe (min_le_left _ _))

/-- The stopped process `h(X_{n ∧ τ_K})` is adapted to the filtration of the instructions. -/
theorem measurable_stopped_driverSigma (K : Set V) (h : V → ℝ) (u : V) (n : ℕ) :
    Measurable[driverSigma n] fun ω => h (stopAt K n (G.walkPath u ω)) := by
  intro A _
  exact G.walkSM_measurableSet_prefix u n {p | h (stopAt K n p) ∈ A} fun p p' hpp hp => by
    show h (stopAt K n p') ∈ A
    rw [← stopAt_congr K n p p' hpp]
    exact hp

/-- The event `{n < τ_K}` is an event of the first `n` instructions (`τ_K` is a stopping time). -/
theorem measurableSet_lt_hitTime (K : Set V) (u : V) (n : ℕ) :
    MeasurableSet[driverSigma n] {ω | (n : ℕ∞) < Digraph.hitTime K (G.walkPath u ω)} :=
  G.walkSM_measurableSet_prefix u n {p | (n : ℕ∞) < Digraph.hitTime K p} fun p p' hpp hp => by
    show (n : ℕ∞) < Digraph.hitTime K p'
    rw [← not_le]
    intro hle
    exact (not_le.2 hp) ((hitTime_eq_of_le K n p' p (fun j hj => (hpp j hj).symm) hle).le.trans hle)

/-! ### One step of the walk -/

/-- FILL (the Markov property at time `n`, used without comment in "is a martingale"; the library has it for integrals of nonnegative
functions, `Digraph.walkSM_setLIntegral_markov`): for an event `S` of the first `n` instructions and a bounded `f`,
`∫_S f(X_{n+1}) = ∫_S E_{X_n}[f(X_1)]`. -/
theorem setIntegral_step (x : V) (n : ℕ) (S : Set (ℕ → ℝ)) (hS : MeasurableSet[driverSigma n] S) (f : V → ℝ) {C : ℝ}
    (hC : ∀ v, |f v| ≤ C) :
    ∫ ω in S, f (G.walkPath x ω (n + 1)) ∂driverLaw = ∫ ω in S, G.walkExp (G.walkPath x ω n) (fun q => f (q 1)) ∂driverLaw := by
  letI : MeasurableSpace V := ⊤
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hfm : Measurable f := fun s _ => hV _
  have hF : Measurable fun q : ℕ → V => f (q 1) := hfm.comp (measurable_pi_apply 1)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hFpm : Measurable fun q : ℕ → V => ENNReal.ofReal (f (q 1)) := ENNReal.measurable_ofReal.comp hF
  have hFmm : Measurable fun q : ℕ → V => ENNReal.ofReal (-f (q 1)) := ENNReal.measurable_ofReal.comp hF.neg
  have haC : ∀ y, ∫⁻ ω', ENNReal.ofReal (f (G.walkPath y ω' 1)) ∂driverLaw ≤ ENNReal.ofReal C := fun y =>
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _))).trans (by simp)
  have hbC : ∀ y, ∫⁻ ω', ENNReal.ofReal (-f (G.walkPath y ω' 1)) ∂driverLaw ≤ ENNReal.ofReal C := fun y =>
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC _))).trans (by simp)
  have hwalk : ∀ y, G.walkExp y (fun q => f (q 1)) = (∫⁻ ω', ENNReal.ofReal (f (G.walkPath y ω' 1)) ∂driverLaw).toReal -
      (∫⁻ ω', ENNReal.ofReal (-f (G.walkPath y ω' 1)) ∂driverLaw).toReal := fun y =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (Integrable.of_bound
      (hF.comp (G.measurable_walkPath y)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _))
  have hXn : Measurable fun ω => G.walkPath x ω n := G.measurable_walkPath_apply x n
  have ham : Measurable fun ω => ∫⁻ ω', ENNReal.ofReal (f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw :=
    (measurable_from_top (f := fun y => ∫⁻ ω', ENNReal.ofReal (f (G.walkPath y ω' 1)) ∂driverLaw)).comp hXn
  have hbm : Measurable fun ω => ∫⁻ ω', ENNReal.ofReal (-f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw :=
    (measurable_from_top (f := fun y => ∫⁻ ω', ENNReal.ofReal (-f (G.walkPath y ω' 1)) ∂driverLaw)).comp hXn
  have hFY : Integrable (fun ω => f (G.walkPath x ω (n + 1))) (driverLaw.restrict S) :=
    Integrable.of_bound (hfm.comp (G.measurable_walkPath_apply x (n + 1))).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _)
  have hia : Integrable (fun ω =>
      (∫⁻ ω', ENNReal.ofReal (f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw).toReal) (driverLaw.restrict S) :=
    Integrable.of_bound ham.ennreal_toReal.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hC0 (haC _))
  have hib : Integrable (fun ω =>
      (∫⁻ ω', ENNReal.ofReal (-f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw).toReal) (driverLaw.restrict S) :=
    Integrable.of_bound hbm.ennreal_toReal.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hC0 (hbC _))
  have hmp : ∫⁻ ω in S, ENNReal.ofReal (f (G.walkPath x ω (n + 1))) ∂driverLaw =
      ∫⁻ ω in S, ∫⁻ ω', ENNReal.ofReal (f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw ∂driverLaw :=
    G.walkSM_setLIntegral_markov x n S hS _ hFpm
  have hmm : ∫⁻ ω in S, ENNReal.ofReal (-f (G.walkPath x ω (n + 1))) ∂driverLaw =
      ∫⁻ ω in S, ∫⁻ ω', ENNReal.ofReal (-f (G.walkPath (G.walkPath x ω n) ω' 1)) ∂driverLaw ∂driverLaw :=
    G.walkSM_setLIntegral_markov x n S hS _ hFmm
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFY]
  simp only [hwalk]
  rw [integral_sub hia hib,
    integral_toReal ham.aemeasurable (Filter.Eventually.of_forall fun _ => (haC _).trans_lt ENNReal.ofReal_lt_top),
    integral_toReal hbm.aemeasurable (Filter.Eventually.of_forall fun _ => (hbC _).trans_lt ENNReal.ofReal_lt_top), hmp, hmm]

/-- Harmonicity at `y` (`Δh(y) = 0`) is the mean value property over one step: `E_y[h(X_1)] = h(y)`. By the first step of the walk
(`Digraph.walkExp_firstStep`); a walk from a vertex without neighbours stays there. -/
theorem walkExp_step_of_harmonic (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (y : V) (hy : G.laplacian h y = 0) :
    G.walkExp y (fun q => h (q 1)) = h y := by
  letI : MeasurableSpace V := ⊤
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hhm : Measurable h := fun s _ => hV _
  by_cases hdeg : 0 < G.deg y
  · rw [G.walkExp_firstStep y hdeg (fun q => h (q 1)) (hhm.comp (measurable_pi_apply 1)) C (fun p => hC _)]
    have hs : ∀ i : Fin (G.deg y), G.walkExp (G.head y i) (fun p => h (seqCons y p 1)) = h (G.head y i) := fun i => by
      show ∫ _ω, h (G.head y i) ∂driverLaw = h (G.head y i)
      simp
    simp only [hs]
    have hl := hy
    unfold Digraph.laplacian at hl
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
    have hdegR : (G.deg y : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
    rw [sub_eq_zero.1 hl, ← mul_assoc, inv_mul_cancel₀ hdegR, one_mul]
  · have h0 : ∀ ω : ℕ → ℝ, h (G.walkPath y ω 1) = h y := fun ω => by rw [walkPath_of_deg_eq_zero G y hdeg]
    show ∫ ω, h (G.walkPath y ω 1) ∂driverLaw = h y
    simp only [h0]
    simp

/-! ### The martingale (solution lines 2624-2626) -/

/-- Solution lines 2624-2626: for `h` bounded by `C` and harmonic off `K`, the stopped process `h(X_{n ∧ τ_K})` of the walk from `u` is a
martingale for the filtration of the instructions. On `{τ_K ≤ n}` the process does not move; on `{n < τ_K}` (an event of the first `n`
instructions, since `τ_K` is a stopping time) it is `h(X_n)` and `h(X_{n+1})`, with `X_n ∉ K`, and the Markov property at time `n` and
the harmonicity of `h` at `X_n` give the one-step identity. -/
theorem martingale_stopped (K : Set V) (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (hh : ∀ x, x ∉ K → G.laplacian h x = 0) (u : V) :
    Martingale (fun n ω => h (stopAt K n (G.walkPath u ω))) BallExit.driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm : ∀ n, Measurable fun ω => h (stopAt K n (G.walkPath u ω)) := fun n =>
    (measurable_stopped_driverSigma G K h u n).mono (walkSM_driverSigma_le n) le_rfl
  have hint : ∀ n, Integrable (fun ω => h (stopAt K n (G.walkPath u ω))) driverLaw := fun n =>
    Integrable.of_bound (hm n).aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  refine martingale_of_setIntegral_eq_succ (fun n => (measurable_stopped_driverSigma G K h u n).stronglyMeasurable) hint
    fun n s hs => ?_
  have hs' : MeasurableSet[driverSigma n] s := hs
  set B : Set (ℕ → ℝ) := {ω | (n : ℕ∞) < Digraph.hitTime K (G.walkPath u ω)} with hBdef
  have hB : MeasurableSet[driverSigma n] B := measurableSet_lt_hitTime G K u n
  have hBm : MeasurableSet B := walkSM_driverSigma_le n B hB
  have hsm : MeasurableSet s := walkSM_driverSigma_le n s hs'
  rw [← integral_inter_add_sdiff hBm (hint n).integrableOn, ← integral_inter_add_sdiff hBm (hint (n + 1)).integrableOn]
  congr 1
  · -- on `{n < τ_K}`: the one-step identity
    have e1 : ∫ ω in s ∩ B, h (stopAt K n (G.walkPath u ω)) ∂driverLaw = ∫ ω in s ∩ B, h (G.walkPath u ω n) ∂driverLaw :=
      setIntegral_congr_fun (hsm.inter hBm) fun ω hω => by
        rw [stopAt_of_ge K n _ (le_of_lt hω.2)]
    have e2 : ∫ ω in s ∩ B, h (stopAt K (n + 1) (G.walkPath u ω)) ∂driverLaw =
        ∫ ω in s ∩ B, h (G.walkPath u ω (n + 1)) ∂driverLaw :=
      setIntegral_congr_fun (hsm.inter hBm) fun ω hω => by
        have hle : ((n + 1 : ℕ) : ℕ∞) ≤ Digraph.hitTime K (G.walkPath u ω) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact Order.add_one_le_of_lt hω.2
        rw [stopAt_of_ge K (n + 1) _ hle]
    have e3 : ∫ ω in s ∩ B, G.walkExp (G.walkPath u ω n) (fun q => h (q 1)) ∂driverLaw =
        ∫ ω in s ∩ B, h (G.walkPath u ω n) ∂driverLaw :=
      setIntegral_congr_fun (hsm.inter hBm) fun ω hω => by
        refine walkExp_step_of_harmonic G h hC _ (hh _ fun hK => ?_)
        exact absurd hω.2 (not_lt.2 (Digraph.hitT_le_of_mem K _ n hK))
    rw [e1, e2, setIntegral_step G u n (s ∩ B) (hs'.inter hB) h hC, e3]
  · -- on `{τ_K ≤ n}` the process is stopped
    refine setIntegral_congr_fun (hsm.diff hBm) fun ω hω => ?_
    have hT : Digraph.hitTime K (G.walkPath u ω) ≤ (n : ℕ∞) := not_lt.1 hω.2
    have hT1 : Digraph.hitTime K (G.walkPath u ω) ≤ ((n + 1 : ℕ) : ℕ∞) := hT.trans (by exact_mod_cast Nat.le_succ n)
    show h (stopAt K n (G.walkPath u ω)) = h (stopAt K (n + 1) (G.walkPath u ω))
    rw [stopAt_of_le K n _ hT, stopAt_of_le K (n + 1) _ hT1]

/-- Solution lines 2626-2629 (the expectation of the martingale, before bounded convergence): `E_u[h(X_{n ∧ τ_K})] = E_u[h(X_0)] = h(u)`
for every `n`, by `martingale_stopped`. -/
theorem walkExp_stopAt (K : Set V) (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (hh : ∀ x, x ∉ K → G.laplacian h x = 0) (n : ℕ) (u : V) :
    G.walkExp u (fun p => h (stopAt K n p)) = h u := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have e := (martingale_stopped G K h hC hh u).setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at e
  have h0 : ∀ ω : ℕ → ℝ, h (stopAt K 0 (G.walkPath u ω)) = h u := fun ω => by rw [stopAt_zero]; rfl
  show ∫ ω, h (stopAt K n (G.walkPath u ω)) ∂driverLaw = h u
  rw [← e]
  simp only [h0]
  simp

end LaplacianGrowth.ExercisesGrowth
