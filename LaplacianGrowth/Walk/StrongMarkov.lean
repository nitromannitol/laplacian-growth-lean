import LaplacianGrowth.Walk.Markov
import LaplacianGrowth.Walk.HitTime
import Mathlib.Probability.Independence.Integration

/-!
# The strong Markov property of the walk

Let `T` be a stopping time with values in `ℕ∞` for the natural filtration of the path (`{T = k}` is decided by the
first `k + 1` sites; book `chapter-divisible-sandpile.tex`, lines 670-671: "All stopping times are for the natural
filtration of the walk"), `E` an event decided by the path up to `T`, and `F ≥ 0` a measurable function of paths. Then
`E_x[F(X_{T+·}); E ∩ {T < ∞}] = E_x[E_{X_T}[F]; E ∩ {T < ∞}]` (`lintegral_strongMarkov`), with the probability form
`driverLaw_strongMarkov` and the bounded real form `integral_strongMarkov`; the hitting time of a set is such a stopping
time (`isPathStoppingTimeENat_hitTime`).

The book uses "the strong Markov property" by name, without proof: `chapter-idla-single-source.tex` lines 600-601,
658-661, 795-797; `chapter-rotor-router-single-source.tex` lines 325-327; `chapter-external-dla.tex` lines 705-706,
757-758; and without the name at `chapter-multiple-sources.tex` lines 892-894 ("their continuations are independent
simple random walks"). The uses at IDLA 658-661, 795-797 and MS 892-894 concern the past of several walks; this file
has the one-walk form.
FILL (the book omits the proof): split over the countably many values `{T = k}`, and on each apply the Markov property
at the fixed time `k` (`walkPath_add`, `driverLaw_inter_preimage_shiftDrivers`, `Walk/Markov.lean`), further split
over the finitely many values of `X_k`. No σ-algebra on `V` is needed for `T` and `E`: an event decided by the first
`k + 1` sites of the walk from `x` is always measurable, because each `X_j` takes finitely many values with measurable
fibers.
-/

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal

namespace LaplacianGrowth

/-- A stopping time with values in `ℕ∞` (`⊤` for "never") for the natural filtration of a path: whether `T = k` is
decided by the first `k + 1` positions (book `chapter-divisible-sandpile.tex`, lines 670-671). The `ℕ`-valued version
is `IsPathStoppingTime`. -/
def IsPathStoppingTimeENat {V : Type*} (T : (ℕ → V) → ℕ∞) : Prop :=
  ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → T p' = k

/-- A measurable set of instructions that depends only on the first `n` instructions lies in `driverSigma n`. -/
theorem walkSM_measurableSet_driverSigma (n : ℕ) (A : Set (ℕ → ℝ)) (hA : MeasurableSet A)
    (h : ∀ ω ω', (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A) : MeasurableSet[driverSigma n] A := by
  -- the instructions `a` at the first `n` positions, the others set to `0`
  let ext : (Fin n → ℝ) → ℕ → ℝ := fun a i => if h : i < n then a ⟨i, h⟩ else 0
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k < n
    · have hfun : (fun a : Fin n → ℝ => ext a k) = fun a => a ⟨k, hk⟩ := by
        funext a; simp [ext, hk]
      rw [hfun]; exact measurable_pi_apply _
    · have hfun : (fun a : Fin n → ℝ => ext a k) = fun _ => (0 : ℝ) := by
        funext a; simp [ext, hk]
      rw [hfun]; exact measurable_const
  have hagree : ∀ ω : ℕ → ℝ, ∀ i < n, ext (fun j : Fin n => ω j) i = ω i := fun ω i hi => by simp [ext, hi]
  refine ⟨ext ⁻¹' A, hext hA, ?_⟩
  ext ω
  simp only [Set.mem_preimage]
  exact ⟨fun hω => h _ _ (hagree ω) hω, fun hω => h _ _ (fun i hi => (hagree ω i hi).symm) hω⟩

/-- The instructions after time `n` are independent of the first `n` instructions, as σ-algebras. -/
theorem walkSM_indep_shiftDrivers (n : ℕ) :
    Indep (driverSigma n) (MeasurableSpace.comap (shiftDrivers n) inferInstance) driverLaw := by
  rw [Indep_iff]
  rintro A _ hA ⟨B, hB, rfl⟩
  rw [driverLaw_inter_preimage_shiftDrivers n A hA B hB, ← Measure.map_apply (measurable_shiftDrivers n) hB,
    driverLaw_map_shiftDrivers]

/-- The Markov property at time `n` for the instructions: on an event `S` of the first `n` instructions,
`∫_S H(ω(n + ·)) = P(S) ∫ H`. -/
theorem walkSM_setLIntegral_shiftDrivers (n : ℕ) (S : Set (ℕ → ℝ)) (hS : MeasurableSet[driverSigma n] S)
    (H : (ℕ → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω in S, H (shiftDrivers n ω) ∂driverLaw = driverLaw S * ∫⁻ ω, H ω ∂driverLaw := by
  have hS' : MeasurableSet S := walkSM_driverSigma_le n S hS
  have hind : S.indicator (fun ω => H (shiftDrivers n ω)) = fun ω => S.indicator 1 ω * H (shiftDrivers n ω) := by
    funext ω
    by_cases h : ω ∈ S <;> simp [h]
  have hmf : Measurable[driverSigma n] (S.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) := measurable_const.indicator hS
  have hmg : Measurable[MeasurableSpace.comap (shiftDrivers n) inferInstance] fun ω => H (shiftDrivers n ω) :=
    hH.comp (comap_measurable (shiftDrivers n))
  rw [← lintegral_indicator hS', hind,
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (walkSM_driverSigma_le n)
      (measurable_shiftDrivers n).comap_le (walkSM_indep_shiftDrivers n) hmf hmg,
    lintegral_indicator_one hS', ← lintegral_map hH (measurable_shiftDrivers n), driverLaw_map_shiftDrivers]

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The hitting time of a set is a stopping time: `τ_A = k` is decided by the first `k + 1` sites. -/
theorem isPathStoppingTimeENat_hitTime (A : Set V) : IsPathStoppingTimeENat (hitTime A : (ℕ → V) → ℕ∞) := by
  intro p p' k hk h
  rw [hitT_eq_nat_iff] at hk ⊢
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← h k le_rfl]
    exact hk.1
  · rw [← h j hj.le]
    exact hk.2 j hj

/-- An event decided by the first `n + 1` sites of the walk from `x` is an event of the first `n` instructions; no
σ-algebra on `V` is involved. -/
theorem walkSM_measurableSet_prefix (x : V) (n : ℕ) (S : Set (ℕ → V))
    (hS : ∀ p p', (∀ j ≤ n, p j = p' j) → p ∈ S → p' ∈ S) :
    MeasurableSet[driverSigma n] {ω | G.walkPath x ω ∈ S} := by
  classical
  refine walkSM_measurableSet_driverSigma n _ ?_ ?_
  · -- the first `n + 1` sites take finitely many values, each on a measurable set of instructions
    choose R hR hm using fun j => G.walkPath_finite_measurable_fibers x j
    let C : Set (Fin (n + 1) → V) := {v | (∀ j : Fin (n + 1), v j ∈ R j) ∧ ∃ p ∈ S, ∀ j : Fin (n + 1), p j = v j}
    have hC : C.Countable := by
      refine ((Set.Finite.pi (t := fun j : Fin (n + 1) => (R j : Set V)) fun j => (R j).finite_toSet).subset
        fun v hv => ?_).countable
      simp only [Set.mem_pi, Set.mem_univ, Finset.mem_coe, forall_const]
      exact hv.1
    have hset : {ω | G.walkPath x ω ∈ S} = ⋃ v ∈ C, ⋂ j : Fin (n + 1), {ω | G.walkPath x ω j = v j} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro h
        exact ⟨fun j => G.walkPath x ω j, ⟨fun j => hR j ω, _, h, fun j => rfl⟩, fun j => rfl⟩
      · rintro ⟨v, ⟨-, p, hp, hpv⟩, hv⟩
        exact hS p _ (fun j hj => (hpv ⟨j, Nat.lt_succ_of_le hj⟩).trans (hv ⟨j, Nat.lt_succ_of_le hj⟩).symm) hp
    rw [hset]
    exact MeasurableSet.biUnion hC fun v _ => MeasurableSet.iInter fun j => hm j (v j)
  · -- the first `n + 1` sites depend only on the first `n` instructions
    intro ω ω' h hω
    exact hS _ _ (fun j hj => G.walkPath_eq_of_eqOn x ω ω' j fun i hi => h i (by omega)) hω

/-- The event `{X ∈ E, T(X) = k}` is an event of the first `k` instructions. -/
theorem walkSM_measurableSet_stop (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) (E : Set (ℕ → V))
    (hE : ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E) (k : ℕ) :
    MeasurableSet[driverSigma k] {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) = k} :=
  G.walkSM_measurableSet_prefix x k {p | p ∈ E ∧ T p = k} fun p p' h hp =>
    ⟨hE p p' k hp.2 h hp.1, hT p p' k hp.2 h⟩

/-- The stopping time of the walk is a measurable function of the instructions. -/
theorem walkSM_measurable_stop (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) :
    Measurable fun ω => T (G.walkPath x ω) := by
  rw [ENat.measurable_iff]
  intro k
  exact walkSM_driverSigma_le k _
    (G.walkSM_measurableSet_prefix x k {p | T p = k} fun p p' h hp => hT p p' k hp h)

/-- The site `X_{T+n}` (with `T` read as `0` where it is `⊤`) is a measurable function of the instructions, for every
σ-algebra on `V`. -/
theorem walkSM_measurable_stopped [mV : MeasurableSpace V] (x : V) {T : (ℕ → V) → ℕ∞}
    (hT : IsPathStoppingTimeENat T) (n : ℕ) :
    Measurable fun ω => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n) := by
  have h2 : Measurable fun q : (ℕ → ℝ) × ℕ∞ => G.walkPath x q.1 (q.2.toNat + n) :=
    measurable_from_prod_countable_left fun t => by exact G.measurable_walkPath_apply x (t.toNat + n)
  exact h2.comp (measurable_id.prodMk (G.walkSM_measurable_stop x hT))

/-- The event `E ∩ {T < ∞}` of the strong Markov property is measurable. -/
theorem walkSM_measurableSet_stopFinite (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T)
    (E : Set (ℕ → V)) (hE : ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E) :
    MeasurableSet {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤} := by
  have hU : {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤} =
      ⋃ k : ℕ, {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) = k} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(T (G.walkPath x ω)).toNat, h1, (ENat.coe_toNat h2.ne).symm⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨h1, h2 ▸ ENat.coe_lt_top k⟩
  rw [hU]
  exact MeasurableSet.iUnion fun k => walkSM_driverSigma_le k _ (G.walkSM_measurableSet_stop x hT E hE k)

variable [MeasurableSpace V]

/-- The path after the stopping time, `X_{T+·}` (with `T` read as `0` where it is `⊤`), is a measurable function of the
instructions. -/
theorem walkSM_measurable_shift (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) :
    Measurable fun ω => fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n) :=
  measurable_pi_lambda _ fun n => G.walkSM_measurable_stopped x hT n

/-- The Markov property at the fixed time `n` on an event `S` of the first `n` instructions:
`E_x[F(X_{n+·}); S] = E_x[E_{X_n}[F]; S]`. -/
theorem walkSM_setLIntegral_markov (x : V) (n : ℕ) (S : Set (ℕ → ℝ)) (hS : MeasurableSet[driverSigma n] S)
    (F : (ℕ → V) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω in S, F (fun k => G.walkPath x ω (n + k)) ∂driverLaw =
      ∫⁻ ω in S, ∫⁻ ω', F (G.walkPath (G.walkPath x ω n) ω') ∂driverLaw ∂driverLaw := by
  classical
  obtain ⟨R, hR, -⟩ := G.walkPath_finite_measurable_fibers x n
  -- split `S` over the finitely many values `y` of `X_n`
  have hfib : ∀ y : V, MeasurableSet[driverSigma n] (S ∩ {ω | G.walkPath x ω n = y}) := fun y =>
    hS.inter (G.walkSM_measurableSet_prefix x n {p | p n = y} fun p p' h hp => (h n le_rfl).symm.trans hp)
  have hmeas : ∀ y : R, MeasurableSet (S ∩ {ω | G.walkPath x ω n = y}) := fun y =>
    walkSM_driverSigma_le n _ (hfib y)
  have hSU : S = ⋃ y : R, S ∩ {ω | G.walkPath x ω n = y} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨⟨_, hR ω⟩, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun y : R => S ∩ {ω | G.walkPath x ω n = y}) := fun y y' hyy' =>
    Set.disjoint_left.2 fun ω h h' => hyy' (Subtype.ext (h.2.symm.trans h'.2))
  rw [hSU, lintegral_iUnion hmeas hdisj, lintegral_iUnion hmeas hdisj]
  refine tsum_congr fun y => ?_
  -- on `{X_n = y}` the path after `n` is the walk from `y` driven by the instructions after `n`
  have hL : ∀ ω ∈ S ∩ {ω | G.walkPath x ω n = y},
      F (fun k => G.walkPath x ω (n + k)) = F (G.walkPath y (shiftDrivers n ω)) := fun ω hω => by
    have hpath : (fun k => G.walkPath x ω (n + k)) = G.walkPath (G.walkPath x ω n) (shiftDrivers n ω) :=
      funext (G.walkPath_add x ω n)
    rw [hpath, hω.2]
  have hR' : ∀ ω ∈ S ∩ {ω | G.walkPath x ω n = y},
      ∫⁻ ω', F (G.walkPath (G.walkPath x ω n) ω') ∂driverLaw = ∫⁻ ω', F (G.walkPath y ω') ∂driverLaw :=
    fun ω hω => by rw [hω.2]
  rw [setLIntegral_congr_fun (hmeas y) hL, setLIntegral_congr_fun (hmeas y) hR',
    walkSM_setLIntegral_shiftDrivers n _ (hfib y) (fun ω' => F (G.walkPath y ω'))
      (hF.comp (measurable_walkPath G y)), setLIntegral_const, mul_comm]

/-- The strong Markov property: for a stopping time `T` with values in `ℕ∞`, an event `E` decided by the path up to `T`,
and a measurable `F ≥ 0` on paths, `E_x[F(X_{T+·}); E ∩ {T < ∞}] = E_x[E_{X_T}[F]; E ∩ {T < ∞}]`. FILL: the book
uses it by name without proof (see the module docstring); the proof splits over `{T = k}` and applies
`walkSM_setLIntegral_markov` at the fixed time `k`. -/
theorem lintegral_strongMarkov (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) (E : Set (ℕ → V))
    (hE : ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E)
    (F : (ℕ → V) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        F (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∂driverLaw =
      ∫⁻ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        ∫⁻ ω', F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω') ∂driverLaw ∂driverLaw := by
  -- split `E ∩ {T < ∞}` over the values `k` of `T`
  let A : ℕ → Set (ℕ → ℝ) := fun k => {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) = k}
  have hAk : ∀ k, MeasurableSet[driverSigma k] (A k) := G.walkSM_measurableSet_stop x hT E hE
  have hAm : ∀ k, MeasurableSet (A k) := fun k => walkSM_driverSigma_le k _ (hAk k)
  have hU : {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤} = ⋃ k, A k := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(T (G.walkPath x ω)).toNat, h1, (ENat.coe_toNat h2.ne).symm⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨h1, h2 ▸ ENat.coe_lt_top k⟩
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun k k' hkk' =>
    Set.disjoint_left.2 fun ω h h' => hkk' (by exact_mod_cast h.2.symm.trans h'.2)
  rw [hU, lintegral_iUnion hAm hdisj, lintegral_iUnion hAm hdisj]
  refine tsum_congr fun k => ?_
  -- on `{T = k}` both sides are those of the Markov property at time `k`
  have hTk : ∀ ω ∈ A k, (T (G.walkPath x ω)).toNat = k := fun ω h => by
    rw [h.2, ENat.toNat_coe]
  have hL : ∀ ω ∈ A k, F (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) =
      F (fun n => G.walkPath x ω (k + n)) := fun ω h => by rw [hTk ω h]
  have hR : ∀ ω ∈ A k, ∫⁻ ω', F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω') ∂driverLaw =
      ∫⁻ ω', F (G.walkPath (G.walkPath x ω k) ω') ∂driverLaw := fun ω h => by rw [hTk ω h]
  rw [setLIntegral_congr_fun (hAm k) hL, setLIntegral_congr_fun (hAm k) hR]
  exact G.walkSM_setLIntegral_markov x k (A k) (hAk k) F hF

/-- The strong Markov property for events: `P_x{X_{T+·} ∈ B, E, T < ∞} = E_x[P_{X_T}{X ∈ B}; E ∩ {T < ∞}]`. -/
theorem driverLaw_strongMarkov (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) (E : Set (ℕ → V))
    (hE : ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E)
    (B : Set (ℕ → V)) (hB : MeasurableSet B) :
    driverLaw {ω | (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∈ B ∧
        G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤} =
      ∫⁻ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        driverLaw {ω' | G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω' ∈ B} ∂driverLaw := by
  have hYB : MeasurableSet {ω | (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∈ B} :=
    G.walkSM_measurable_shift x hT hB
  -- the left side, as the integral of the indicator of `B` along the path after `T`
  have hL : ∫⁻ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
      B.indicator 1 (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∂driverLaw =
      driverLaw {ω | (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∈ B ∧
        G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤} := by
    have h1 : ∫⁻ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        B.indicator 1 (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∂driverLaw =
        ∫⁻ ω, {ω | (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∈ B}.indicator 1 ω
          ∂(driverLaw.restrict {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤}) := rfl
    rw [h1, lintegral_indicator_one hYB, Measure.restrict_apply hYB]
    rfl
  have hR : ∀ y : V, ∫⁻ ω', B.indicator 1 (G.walkPath y ω') ∂driverLaw = driverLaw {ω' | G.walkPath y ω' ∈ B} :=
    fun y => lintegral_indicator_one (s := {ω' | G.walkPath y ω' ∈ B}) (measurable_walkPath G y hB)
  rw [← hL, G.lintegral_strongMarkov x hT E hE (B.indicator 1) (measurable_one.indicator hB)]
  simp only [hR]

/-- The strong Markov property for bounded real functions of the path:
`E_x[F(X_{T+·}); E ∩ {T < ∞}] = E_x[E_{X_T}[F]; E ∩ {T < ∞}]`, with `E_y[F] = walkExp y F`. -/
theorem integral_strongMarkov (x : V) {T : (ℕ → V) → ℕ∞} (hT : IsPathStoppingTimeENat T) (E : Set (ℕ → V))
    (hE : ∀ p p' (k : ℕ), T p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E)
    (F : (ℕ → V) → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ p, |F p| ≤ C) :
    ∫ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        F (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)) ∂driverLaw =
      ∫ ω in {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤},
        G.walkExp (G.walkPath x ω (T (G.walkPath x ω)).toNat) F ∂driverLaw := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => x)
  -- the positive and negative parts of `F`
  have hFpm : Measurable fun p => ENNReal.ofReal (F p) := ENNReal.measurable_ofReal.comp hF
  have hFmm : Measurable fun p => ENNReal.ofReal (-F p) := ENNReal.measurable_ofReal.comp hF.neg
  -- their expectations from each site are at most `C`
  have haC : ∀ y, ∫⁻ ω', ENNReal.ofReal (F (G.walkPath y ω')) ∂driverLaw ≤ ENNReal.ofReal C := fun y =>
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC _))).trans (by simp)
  have hbC : ∀ y, ∫⁻ ω', ENNReal.ofReal (-F (G.walkPath y ω')) ∂driverLaw ≤ ENNReal.ofReal C := fun y =>
    (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC _))).trans (by simp)
  -- `E_y[F]` is the difference of these expectations
  have hwalk : ∀ y, G.walkExp y F = (∫⁻ ω', ENNReal.ofReal (F (G.walkPath y ω')) ∂driverLaw).toReal -
      (∫⁻ ω', ENNReal.ofReal (-F (G.walkPath y ω')) ∂driverLaw).toReal := fun y =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (Integrable.of_bound
      (hF.comp (measurable_walkPath G y)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _))
  -- measurability of the integrands: `X_T` is measurable for the discrete σ-algebra on `V`
  have hXT : @Measurable _ V _ ⊤ fun ω => G.walkPath x ω (T (G.walkPath x ω)).toNat :=
    G.walkSM_measurable_stopped (mV := ⊤) x hT 0
  have ham : Measurable fun ω =>
      ∫⁻ ω', ENNReal.ofReal (F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω')) ∂driverLaw :=
    (measurable_from_top (f := fun y => ∫⁻ ω', ENNReal.ofReal (F (G.walkPath y ω')) ∂driverLaw)).comp hXT
  have hbm : Measurable fun ω =>
      ∫⁻ ω', ENNReal.ofReal (-F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω')) ∂driverLaw :=
    (measurable_from_top (f := fun y => ∫⁻ ω', ENNReal.ofReal (-F (G.walkPath y ω')) ∂driverLaw)).comp hXT
  have hFY : Integrable (fun ω => F (fun n => G.walkPath x ω ((T (G.walkPath x ω)).toNat + n)))
      (driverLaw.restrict {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤}) :=
    Integrable.of_bound (hF.comp (G.walkSM_measurable_shift x hT)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hC _)
  have hia : Integrable (fun ω =>
      (∫⁻ ω', ENNReal.ofReal (F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω')) ∂driverLaw).toReal)
      (driverLaw.restrict {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤}) :=
    Integrable.of_bound ham.ennreal_toReal.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hC0 (haC _))
  have hib : Integrable (fun ω =>
      (∫⁻ ω', ENNReal.ofReal (-F (G.walkPath (G.walkPath x ω (T (G.walkPath x ω)).toNat) ω')) ∂driverLaw).toReal)
      (driverLaw.restrict {ω | G.walkPath x ω ∈ E ∧ T (G.walkPath x ω) < ⊤}) :=
    Integrable.of_bound hbm.ennreal_toReal.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hC0 (hbC _))
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFY]
  simp only [hwalk]
  rw [integral_sub hia hib,
    integral_toReal ham.aemeasurable (Filter.Eventually.of_forall fun _ => (haC _).trans_lt ENNReal.ofReal_lt_top),
    integral_toReal hbm.aemeasurable (Filter.Eventually.of_forall fun _ => (hbC _).trans_lt ENNReal.ofReal_lt_top),
    G.lintegral_strongMarkov x hT E hE _ hFpm, G.lintegral_strongMarkov x hT E hE _ hFmm]

end Digraph

end LaplacianGrowth
