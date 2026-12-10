import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Walk.Markov

/-!
# A randomized stopping rule for simple random walk (solution of `x.discretemeanvalue`, first part)

`chapter-solutions.tex` at `65beea4`, solution of `x.discretemeanvalue` (lines 2958-3017). Simple random walk `X` from
`x` is `walkPath x ω₁`; the i.i.d. uniforms `U₀, U₁, …` independent of the walk are the second factor `ω₂` of the law
`driverLaw.prod driverLaw`. Given stopping probabilities `q : V → [0, 1]`, the rule stops at
`τ = inf {n ≥ 0 : U_n ≤ q(X_n)}` (lines 2967-2972). This file proves, for any such `q`, the steps of the solution that do
not use the sandpile:

* `τ` is a stopping time for `X₀, …, X_n, U₀, …, U_n` (lines 2973-2975): `stopTime_isStopping`;
* the first-step equation for `h(x) = P_x{τ < ∞, X_τ = z}` (lines 2977-2985): `stopProb_firstStep`;
* `P{τ = n, X_n = z} = q(z) P{τ ≥ n, X_n = z}` (lines 2999-3001): `prod_stopTime_eq`;
* `E(τ + 1) = ∑_z P{τ < ∞, X_τ = z} / q(z)` (lines 3001-3007): `lintegral_stopTime_add_one`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.MeanValueStop

open LaplacianGrowth.Digraph

variable {V : Type*}

/-- The pairs `(x, u)` at which the rule stops: `u ≤ q(x)`. -/
def stopSet (q : V → ℝ) : Set (V × ℝ) := {b | b.2 ≤ q b.1}

/-- The time `τ = inf {n ≥ 0 : U_n ≤ q(X_n)}` (line 2971) of a path `a.1` and uniforms `a.2`; `⊤` if the rule never
stops. -/
noncomputable def stopTime (q : V → ℝ) (a : (ℕ → V) × (ℕ → ℝ)) : ℕ∞ :=
  hitTime (stopSet q) fun n => (a.1 n, a.2 n)

theorem stopTime_eq_iff (q : V → ℝ) (a : (ℕ → V) × (ℕ → ℝ)) (n : ℕ) :
    stopTime q a = n ↔ a.2 n ≤ q (a.1 n) ∧ ∀ j < n, q (a.1 j) < a.2 j := by
  unfold stopTime
  rw [hitT_eq_nat_iff]
  simp only [stopSet, Set.mem_setOf_eq, not_le]

theorem le_stopTime_iff (q : V → ℝ) (a : (ℕ → V) × (ℕ → ℝ)) (n : ℕ) :
    (n : ℕ∞) ≤ stopTime q a ↔ ∀ j < n, q (a.1 j) < a.2 j := by
  constructor
  · intro h j hj
    by_contra hc
    have hle : stopTime q a ≤ (j : ℕ∞) := hitT_le_of_mem (stopSet q) _ j (not_lt.1 hc)
    have : n ≤ j := by exact_mod_cast h.trans hle
    omega
  · intro h
    exact hitT_ge_of_forall (stopSet q) _ n fun j hj => by
      by_contra hc
      exact (not_le.2 (h j (not_le.1 hc))) hj

/-- `τ` is a stopping time for `X₀, …, X_n` and `U₀, …, U_n` (lines 2973-2975): whether `τ = n` is decided by the first
`n + 1` positions and uniforms. -/
theorem stopTime_isStopping (q : V → ℝ) (a b : (ℕ → V) × (ℕ → ℝ)) (n : ℕ) (h : stopTime q a = n)
    (hab : ∀ j ≤ n, a.1 j = b.1 j ∧ a.2 j = b.2 j) : stopTime q b = n := by
  rw [stopTime_eq_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← (hab n le_rfl).1, ← (hab n le_rfl).2]
    exact h1
  · rw [← (hab j hj.le).1, ← (hab j hj.le).2]
    exact h2 j hj

/-- The event `{τ < ∞, X_τ = z}`. -/
def stopAt (q : V → ℝ) (z : V) : Set ((ℕ → V) × (ℕ → ℝ)) := {a | ∃ n : ℕ, stopTime q a = n ∧ a.1 n = z}

/-- After the first uniform `u`: the rule stops at time `0` (at `p 0`) if `u ≤ q(p 0)`, and otherwise it is the same rule
for the shifted path and the remaining uniforms. -/
theorem mem_stopAt_seqCons (q : V → ℝ) (z : V) (p : ℕ → V) (u : ℝ) (U : ℕ → ℝ) :
    (p, seqCons u U) ∈ stopAt q z ↔
      (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z) := by
  simp only [stopAt, Set.mem_setOf_eq, stopTime_eq_iff]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3⟩
    cases n with
    | zero => exact Or.inl ⟨h1, h3⟩
    | succ k => exact Or.inr ⟨h2 0 (Nat.succ_pos k), k, ⟨h1, fun j hj => h2 (j + 1) (by omega)⟩, h3⟩
  · rintro (⟨h1, h3⟩ | ⟨h0, k, ⟨h1, h2⟩, h3⟩)
    · exact ⟨0, ⟨h1, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, h3⟩
    · refine ⟨k + 1, ⟨h1, fun j hj => ?_⟩, h3⟩
      cases j with
      | zero => exact h0
      | succ i => exact h2 i (by omega)

/-- A uniform falls below `c ∈ [0, 1]` with probability `c`. -/
theorem stepLaw_Iic (c : ℝ) (_h0 : 0 ≤ c) (h1 : c ≤ 1) : stepLaw (Set.Iic c) = ENNReal.ofReal c := by
  rw [stepLaw, Measure.restrict_apply measurableSet_Iic]
  apply le_antisymm
  · calc volume (Set.Iic c ∩ Set.Ico 0 1) ≤ volume (Set.Icc 0 c) :=
          measure_mono fun x hx => ⟨hx.2.1, hx.1⟩
      _ = ENNReal.ofReal c := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal c = volume (Set.Ico 0 c) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume (Set.Iic c ∩ Set.Ico 0 1) :=
          measure_mono fun x hx => ⟨hx.2.le, hx.1, hx.2.trans_le h1⟩

/-- A uniform exceeds `c ∈ [0, 1]` with probability `1 - c`. -/
theorem stepLaw_Ioi (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : stepLaw (Set.Ioi c) = ENNReal.ofReal (1 - c) := by
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, stepLaw_Iic c h0 h1, ENNReal.ofReal_sub _ h0,
    ENNReal.ofReal_one]

/-- The conjunction of two measurable conditions is measurable. -/
theorem mvStop_measurableSet_and {α : Type*} [MeasurableSpace α] {P Q : α → Prop} (hP : MeasurableSet {a | P a})
    (hQ : MeasurableSet {a | Q a}) : MeasurableSet {a | P a ∧ Q a} :=
  hP.inter hQ

section Measurable

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

theorem measurableSet_stopSet (q : V → ℝ) : MeasurableSet (stopSet q) := by
  have hset : stopSet q = ⋃ x : V, ({x} : Set V) ×ˢ Set.Iic (q x) := by
    ext ⟨x, u⟩
    simp [stopSet]
  rw [hset]
  exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod measurableSet_Iic

theorem measurable_stopTime (q : V → ℝ) : Measurable (stopTime q : (ℕ → V) × (ℕ → ℝ) → ℕ∞) := by
  have hpair : Measurable fun a : (ℕ → V) × (ℕ → ℝ) => fun n => (a.1 n, a.2 n) :=
    measurable_pi_lambda _ fun n =>
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
  exact (measurable_hitTime_of_measurableSet _ (measurableSet_stopSet q)).comp hpair

theorem measurableSet_stopAt (q : V → ℝ) (z : V) : MeasurableSet (stopAt q z) := by
  have hset : stopAt q z = ⋃ n : ℕ, (stopTime q ⁻¹' {(n : ℕ∞)} ∩ (fun a : (ℕ → V) × (ℕ → ℝ) => a.1 n) ⁻¹' {z}) := by
    ext a
    simp [stopAt]
  rw [hset]
  exact MeasurableSet.iUnion fun n => (measurable_stopTime q (measurableSet_singleton _)).inter
    (((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton z))

/-- For a fixed path `p`, the probability over the uniforms that the rule stops, and stops at `z`. -/
noncomputable def stopProbPath (q : V → ℝ) (z : V) (p : ℕ → V) : ℝ≥0∞ := driverLaw (Prod.mk p ⁻¹' stopAt q z)

theorem measurable_stopProbPath (q : V → ℝ) (z : V) : Measurable (stopProbPath q z) := by
  unfold stopProbPath
  exact measurable_measure_prodMk_left (measurableSet_stopAt q z)

/-- Lines 2979-2983 for a fixed path `p`: the rule stops at once with probability `q(p 0)`, and otherwise it is the same
rule for the shifted path. -/
theorem stopProbPath_eq [DecidableEq V] (q : V → ℝ) (z : V) (p : ℕ → V) (h0 : 0 ≤ q (p 0)) (h1 : q (p 0) ≤ 1) :
    stopProbPath q z p = (if p 0 = z then ENNReal.ofReal (q (p 0)) else 0) +
      ENNReal.ofReal (1 - q (p 0)) * stopProbPath q z (fun n => p (n + 1)) := by
  have hmeas : MeasurableSet (Prod.mk p ⁻¹' stopAt q z) := measurable_prodMk_left (measurableSet_stopAt q z)
  have hset : ∀ u : ℝ, Prod.mk u ⁻¹' ((fun r : ℝ × (ℕ → ℝ) => seqCons r.1 r.2) ⁻¹' (Prod.mk p ⁻¹' stopAt q z)) =
      {U | (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z)} := by
    intro u
    ext U
    exact mem_stopAt_seqCons q z p u U
  have hfun : ∀ u : ℝ,
      driverLaw {U | (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z)} =
        (Set.Iic (q (p 0))).indicator (fun _ => if p 0 = z then (1 : ℝ≥0∞) else 0) u +
          (Set.Ioi (q (p 0))).indicator (fun _ => stopProbPath q z (fun n => p (n + 1))) u := by
    intro u
    by_cases hu : u ≤ q (p 0)
    · have hu' : u ∉ Set.Ioi (q (p 0)) := fun h => absurd hu (not_le.2 h)
      rw [Set.indicator_of_mem (show u ∈ Set.Iic (q (p 0)) from hu), Set.indicator_of_notMem hu', add_zero]
      by_cases hz : p 0 = z
      · rw [if_pos hz]
        have he : {U | (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z)} =
            Set.univ := Set.eq_univ_of_forall fun U => Or.inl ⟨hu, hz⟩
        rw [he, measure_univ]
      · rw [if_neg hz]
        have he : {U | (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun U h =>
            h.elim (fun h' => hz h'.2) (fun h' => absurd hu (not_le.2 h'.1))
        rw [he, measure_empty]
    · have hu' : q (p 0) < u := not_le.1 hu
      rw [Set.indicator_of_notMem (show u ∉ Set.Iic (q (p 0)) from hu),
        Set.indicator_of_mem (show u ∈ Set.Ioi (q (p 0)) from hu'), zero_add]
      have he : {U | (u ≤ q (p 0) ∧ p 0 = z) ∨ (q (p 0) < u ∧ ((fun n => p (n + 1)), U) ∈ stopAt q z)} =
          Prod.mk (fun n => p (n + 1)) ⁻¹' stopAt q z := by
        ext U
        simp only [Set.mem_setOf_eq, Set.mem_preimage]
        exact ⟨fun h => h.elim (fun h' => absurd h'.1 hu) And.right, fun h => Or.inr ⟨hu', h⟩⟩
      rw [he]
      rfl
  show driverLaw (Prod.mk p ⁻¹' stopAt q z) = _
  rw [driverLaw_eq_map_seqCons, Measure.map_apply measurable_seqCons_real hmeas,
    Measure.prod_apply (measurable_seqCons_real hmeas)]
  refine (lintegral_congr fun u => by rw [hset u, hfun u]).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic), lintegral_indicator_const measurableSet_Iic,
    lintegral_indicator_const measurableSet_Ioi, stepLaw_Iic _ h0 h1, stepLaw_Ioi _ h0 h1]
  split_ifs <;> simp [mul_comm]

variable (G : Digraph V)

/-- `h(x) = P_x{τ < ∞, X_τ = z}` for the walk from `x` and independent uniforms (line 2977). -/
noncomputable def stopProb (q : V → ℝ) (z x : V) : ℝ≥0∞ :=
  (driverLaw.prod driverLaw) {ω | (G.walkPath x ω.1, ω.2) ∈ stopAt q z}

omit [MeasurableSingletonClass V] [Countable V] in
/-- An event of the walk and the uniforms has, by Fubini, the probability of its section in the uniforms, averaged over
the walk. -/
theorem prod_walk_apply (x : V) (S : Set ((ℕ → V) × (ℕ → ℝ))) (hS : MeasurableSet S) :
    (driverLaw.prod driverLaw) {ω | (G.walkPath x ω.1, ω.2) ∈ S} =
      ∫⁻ ω₁, driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹' S) ∂driverLaw := by
  have hm : Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => (G.walkPath x ω.1, ω.2) :=
    ((G.measurable_walkPath x).comp measurable_fst).prodMk measurable_snd
  exact Measure.prod_apply (hm hS)

/-- The first-step equation (lines 2979-2985): the walk stops at once with probability `q(x)`, and otherwise moves to a
uniform neighbour and starts afresh. -/
theorem stopProb_firstStep [DecidableEq V] (q : V → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) (z x : V)
    (hdeg : 0 < G.deg x) :
    stopProb G q z x = (if x = z then ENNReal.ofReal (q x) else 0) +
      ENNReal.ofReal (1 - q x) * ((G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x), stopProb G q z (G.head x i)) := by
  have htail : Measurable fun p : ℕ → V => fun n => p (n + 1) :=
    measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  have hF : Measurable fun p : ℕ → V => stopProbPath q z (fun n => p (n + 1)) :=
    (measurable_stopProbPath q z).comp htail
  have hx : ∀ y, stopProb G q z y = ∫⁻ ω, stopProbPath q z (G.walkPath y ω) ∂driverLaw := fun y =>
    prod_walk_apply G y (stopAt q z) (measurableSet_stopAt q z)
  have hstep : ∀ ω, stopProbPath q z (G.walkPath x ω) = (if x = z then ENNReal.ofReal (q x) else 0) +
      ENNReal.ofReal (1 - q x) * stopProbPath q z (fun n => G.walkPath x ω (n + 1)) := fun ω =>
    stopProbPath_eq q z (G.walkPath x ω) (hq0 x) (hq1 x)
  have hfs : ∫⁻ ω, stopProbPath q z (fun n => G.walkPath x ω (n + 1)) ∂driverLaw =
      (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x),
        ∫⁻ ω, stopProbPath q z (fun n => seqCons x (G.walkPath (G.head x i) ω) (n + 1)) ∂driverLaw :=
    G.lintegral_walkPath_firstStep x hdeg _ hF
  rw [hx x, lintegral_congr hstep, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul (f := fun ω => stopProbPath q z (fun n => G.walkPath x ω (n + 1))) _
      (hF.comp (G.measurable_walkPath x)), hfs]
  refine congrArg₂ (· + ·) rfl (congrArg _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)))
  rw [hx (G.head x i)]
  rfl

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- For a fixed path, `{τ ≥ n}` does not depend on `U_n` (lines 2999-3001): `P{τ = n} = q(p n) P{τ ≥ n}`. -/
theorem driverLaw_stopTime_eq (q : V → ℝ) (p : ℕ → V) (n : ℕ) (h0 : 0 ≤ q (p n)) (h1 : q (p n) ≤ 1) :
    driverLaw {U | stopTime q (p, U) = n} =
      ENNReal.ofReal (q (p n)) * driverLaw {U | (n : ℕ∞) ≤ stopTime q (p, U)} := by
  have hAeq : {U : ℕ → ℝ | (n : ℕ∞) ≤ stopTime q (p, U)} = {U | ∀ j < n, q (p j) < U j} := by
    ext U
    exact le_stopTime_iff q (p, U) n
  have hTeq : {U : ℕ → ℝ | stopTime q (p, U) = n} =
      {U | ∀ j < n, q (p j) < U j} ∩ shiftDrivers n ⁻¹' {U' | U' 0 ≤ q (p n)} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, stopTime_eq_iff, shiftDrivers, add_zero]
    exact and_comm
  have hAm : MeasurableSet[driverSigma n] {U : ℕ → ℝ | ∀ j < n, q (p j) < U j} := by
    refine MeasurableSpace.measurableSet_comap.2 ⟨⋂ i : Fin n, {a : Fin n → ℝ | q (p i) < a i}, ?_, ?_⟩
    · exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    · ext U
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h j hj => h ⟨j, hj⟩, fun h i => h i i.isLt⟩
  have hB : MeasurableSet {U' : ℕ → ℝ | U' 0 ≤ q (p n)} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  have hB' : driverLaw {U' : ℕ → ℝ | U' 0 ≤ q (p n)} = ENNReal.ofReal (q (p n)) := by
    have he : {U' : ℕ → ℝ | U' 0 ≤ q (p n)} = (fun U' : ℕ → ℝ => U' 0) ⁻¹' Set.Iic (q (p n)) := rfl
    rw [he, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic, driverLaw,
      Measure.infinitePi_map_eval, stepLaw_Iic _ h0 h1]
  rw [hTeq, driverLaw_inter_preimage_shiftDrivers n _ hAm _ hB, hB', hAeq, mul_comm]

/-- `P{τ = n, X_n = z} = q(z) P{τ ≥ n, X_n = z}` (lines 2999-3001). -/
theorem prod_stopTime_eq (q : V → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) (x z : V) (n : ℕ) :
    (driverLaw.prod driverLaw) {ω | stopTime q (G.walkPath x ω.1, ω.2) = n ∧ G.walkPath x ω.1 n = z} =
      ENNReal.ofReal (q z) * (driverLaw.prod driverLaw)
        {ω | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2) ∧ G.walkPath x ω.1 n = z} := by
  have hXn : Measurable fun a : (ℕ → V) × (ℕ → ℝ) => a.1 n := (measurable_pi_apply n).comp measurable_fst
  have hS1 : MeasurableSet {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z} :=
    mvStop_measurableSet_and (measurable_stopTime q (measurableSet_singleton _)) (hXn (measurableSet_singleton z))
  have hS2 : MeasurableSet {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z} :=
    mvStop_measurableSet_and (measurable_stopTime q (MeasurableSet.of_discrete (s := {t : ℕ∞ | (n : ℕ∞) ≤ t})))
      (hXn (measurableSet_singleton z))
  have hpt : ∀ ω₁ : ℕ → ℝ,
      driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹' {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z}) =
        ENNReal.ofReal (q z) * driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹'
          {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z}) := by
    intro ω₁
    by_cases hz : G.walkPath x ω₁ n = z
    · have e1 : Prod.mk (G.walkPath x ω₁) ⁻¹' {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z} =
          {U | stopTime q (G.walkPath x ω₁, U) = n} := by
        ext U
        simp [hz]
      have e2 : Prod.mk (G.walkPath x ω₁) ⁻¹' {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z} =
          {U | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω₁, U)} := by
        ext U
        simp [hz]
      rw [e1, e2, driverLaw_stopTime_eq q _ n (hq0 _) (hq1 _), hz]
    · have e1 : Prod.mk (G.walkPath x ω₁) ⁻¹' {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z} = ∅ := by
        ext U
        simp [hz]
      have e2 : Prod.mk (G.walkPath x ω₁) ⁻¹' {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z} =
          ∅ := by
        ext U
        simp [hz]
      rw [e1, e2, measure_empty, mul_zero]
  calc (driverLaw.prod driverLaw) {ω | stopTime q (G.walkPath x ω.1, ω.2) = n ∧ G.walkPath x ω.1 n = z}
      = ∫⁻ ω₁, driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹'
          {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z}) ∂driverLaw :=
          prod_walk_apply G x {a : (ℕ → V) × (ℕ → ℝ) | stopTime q a = n ∧ a.1 n = z} hS1
    _ = ∫⁻ ω₁, ENNReal.ofReal (q z) * driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹'
          {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z}) ∂driverLaw := lintegral_congr hpt
    _ = ENNReal.ofReal (q z) * ∫⁻ ω₁, driverLaw (Prod.mk (G.walkPath x ω₁) ⁻¹'
          {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z}) ∂driverLaw :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (ENNReal.ofReal (q z) * ·)
        (prod_walk_apply G x {a : (ℕ → V) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q a ∧ a.1 n = z} hS2).symm

/-- `t + 1 = ∑_{n ≥ 0} 1{n ≤ t}` for `t ∈ ℕ ∪ {∞}`. -/
theorem tsum_ite_le (t : ℕ∞) : ∑' n : ℕ, (if (n : ℕ∞) ≤ t then (1 : ℝ≥0∞) else 0) = (t : ℝ≥0∞) + 1 := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [le_top, if_true, ENat.toENNReal_top]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    simp
  | coe k =>
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun n hn => if_neg fun h =>
      hn (Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast h)))]
    rw [Finset.sum_congr rfl fun n hn => if_pos (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    simp

/-- `E(τ + 1) = ∑_z P{τ < ∞, X_τ = z} / q(z)` (lines 3001-3007): `E(τ + 1) = ∑_n P{τ ≥ n}`, split by `X_n`, sum over `n`
first by Tonelli, and use `P{τ = n, X_n = z} = q(z) P{τ ≥ n, X_n = z}`. -/
theorem lintegral_stopTime_add_one (q : V → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∀ y, q y ≤ 1) (hqpos : ∀ y, 0 < q y)
    (x : V) :
    ∫⁻ ω, ((stopTime q (G.walkPath x ω.1, ω.2) : ℕ∞) : ℝ≥0∞) + 1 ∂(driverLaw.prod driverLaw) =
      ∑' z, (ENNReal.ofReal (q z))⁻¹ * stopProb G q z x := by
  have hτ : Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => stopTime q (G.walkPath x ω.1, ω.2) :=
    (measurable_stopTime q).comp (((G.measurable_walkPath x).comp measurable_fst).prodMk measurable_snd)
  have hX : ∀ n, Measurable fun ω : (ℕ → ℝ) × (ℕ → ℝ) => G.walkPath x ω.1 n :=
    fun n => (measurable_walkPath_apply G x n).comp measurable_fst
  have hge : ∀ n : ℕ, MeasurableSet {ω : (ℕ → ℝ) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2)} :=
    fun n => hτ (MeasurableSet.of_discrete (s := {t : ℕ∞ | (n : ℕ∞) ≤ t}))
  -- `E(τ + 1) = ∑_n P{τ ≥ n}` (line 3002)
  have h1 : ∫⁻ ω, ((stopTime q (G.walkPath x ω.1, ω.2) : ℕ∞) : ℝ≥0∞) + 1 ∂(driverLaw.prod driverLaw) =
      ∑' n : ℕ, (driverLaw.prod driverLaw) {ω | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2)} := by
    have hpt : ∀ ω : (ℕ → ℝ) × (ℕ → ℝ), ((stopTime q (G.walkPath x ω.1, ω.2) : ℕ∞) : ℝ≥0∞) + 1 =
        ∑' n : ℕ, {ω : (ℕ → ℝ) × (ℕ → ℝ) | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2)}.indicator 1 ω := by
      intro ω
      rw [← tsum_ite_le]
      refine tsum_congr fun n => ?_
      by_cases h : (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2) <;> simp [h]
    rw [lintegral_congr hpt, lintegral_tsum fun n => (measurable_one.indicator (hge n)).aemeasurable]
    exact tsum_congr fun n => lintegral_indicator_one (hge n)
  -- `P{τ ≥ n} = ∑_z P{τ ≥ n, X_n = z}`
  have h2 : ∀ n : ℕ, (driverLaw.prod driverLaw) {ω | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2)} =
      ∑' z, (driverLaw.prod driverLaw)
        {ω | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2) ∧ G.walkPath x ω.1 n = z} := by
    intro n
    rw [← measure_iUnion]
    · congr 1
      ext ω
      simp
    · intro z z' hzz'
      simp only [Function.onFun]
      exact Set.disjoint_left.2 fun ω h h' => hzz' (h.2.symm.trans h'.2)
    · intro z
      exact mvStop_measurableSet_and (hge n) (hX n (measurableSet_singleton z))
  -- `∑_n P{τ ≥ n, X_n = z} = P{τ < ∞, X_τ = z} / q(z)`
  have h3 : ∀ z, ∑' n : ℕ, (driverLaw.prod driverLaw)
      {ω | (n : ℕ∞) ≤ stopTime q (G.walkPath x ω.1, ω.2) ∧ G.walkPath x ω.1 n = z} =
        (ENNReal.ofReal (q z))⁻¹ * stopProb G q z x := by
    intro z
    have hne0 : ENNReal.ofReal (q z) ≠ 0 := (ENNReal.ofReal_pos.2 (hqpos z)).ne'
    have hu : stopProb G q z x = ∑' n : ℕ, (driverLaw.prod driverLaw)
        {ω | stopTime q (G.walkPath x ω.1, ω.2) = n ∧ G.walkPath x ω.1 n = z} := by
      rw [← measure_iUnion]
      · unfold stopProb
        congr 1
        ext ω
        simp [stopAt]
      · intro n n' hnn'
        simp only [Function.onFun]
        exact Set.disjoint_left.2 fun ω h h' => hnn' (by exact_mod_cast h.1.symm.trans h'.1)
      · intro n
        exact mvStop_measurableSet_and (hτ (measurableSet_singleton _)) (hX n (measurableSet_singleton z))
    rw [hu, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [prod_stopTime_eq G q hq0 hq1 x z n, ← mul_assoc, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
  rw [h1, tsum_congr h2, ENNReal.tsum_comm, tsum_congr h3]

end Measurable

end LaplacianGrowth.MeanValueStop
