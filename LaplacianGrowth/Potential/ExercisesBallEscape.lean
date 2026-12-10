import LaplacianGrowth.Potential.ExitDistribution
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic
import LaplacianGrowth.Walk.StrongMarkov
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The number of visits to a site before leaving a finite set

First step of the solution of the exercise `x.numberofreturns` of `chapter-discrete-potential-theory.tex` (book pin
`65beea4`; `chapter-solutions.tex`, lines 2239-2245): for `B = 𝔹^∙(0, r)` and `q = P_0{τ_{∂B} < τ_0^+}`, "the number of
visits to the origin before leaving `B`, including the initial visit, is geometric with mean `1/q`, hence
`q = 1/(4 𝒢_B(0, 0))`".

Here for a finite `A ⊂ ℤ^d` and `o ∈ A`: the number of visits `N = ∑_n 1{X_n = o, n < τ_{A^c}}` is geometric,
`P_o{N > k} = (1 - q)^k` (`prob_visits_gt`, `prob_visits_gt_escape`), by the strong Markov property at `τ_o^+`
(`lintegral_afterReturn`): `N > k + 1` exactly when the walk returns to `o` before leaving `A` and the walk after the
return has `N > k`. Its mean is `E_o N = ∑_k P_o{N > k} = 1/q` (`lintegral_visits_eq_inv_escape`), and
`E_o N = 2d 𝒢_A(o, o)` (`eq:thegreenkernel`), so `q · 2d 𝒢_A(o, o) = 1` (`escape_mul_killedGreen`).

FILL (line 2242): `E_o N = 2d 𝒢_A(o, o)` is `eq:thegreenkernel` read as an expectation (`lintegral_visits`).
FILL (lines 2239-2241): the escape event `{τ_{∂A} < τ_o^+}` is almost surely the complement of the return event
`{τ_o^+ < τ_{A^c}}` (`ae_hitTime_compl_lt_top`, `escape_iff_not_ret`, `escape_eq_one_sub`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesBall

open LaplacianGrowth Digraph ExternalDLA.HighDimHarmonic

variable {d : ℕ}

/-! ### Paths: hitting times, return times, the number of visits -/

/-- A finite return time `τ_E^+ = k`: `k ≥ 1`, the path is in `E` at time `k` and outside `E` at the times
`1, …, k - 1`. -/
theorem returnTime_eq_coe {V : Type*} {E : Set V} {p : ℕ → V} {k : ℕ} (h : returnTime E p = k) :
    1 ≤ k ∧ p k ∈ E ∧ ∀ j, 1 ≤ j → j < k → p j ∉ E := by
  unfold returnTime at h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, hitTime E (fun n => p (n + 1)) = m := by
    refine ⟨(hitTime E fun n => p (n + 1)).toNat, (ENat.coe_toNat fun htop => ?_).symm⟩
    rw [htop, top_add] at h
    exact ENat.top_ne_coe k h
  rw [hm] at h
  have hkm : k = m + 1 := by
    have : ((m + 1 : ℕ) : ℕ∞) = k := by push_cast; exact h
    exact_mod_cast this.symm
  subst hkm
  obtain ⟨h1, h2⟩ := (hitT_eq_nat_iff E _ m).1 hm
  refine ⟨by omega, h1, fun j hj1 hj2 => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact h2 i (by omega)

/-- The paths that are at `o` at time `n`, before leaving `A`. -/
def visitSet {V : Type*} (A : Set V) (o : V) (n : ℕ) : Set (ℕ → V) := {p | p n = o ∧ (n : ℕ∞) < hitTime Aᶜ p}

/-- The number of visits of a path to `o` before it leaves `A` (`chapter-solutions.tex`, line 2240), in `[0, ∞]`. -/
noncomputable def visits {V : Type*} (A : Set V) (o : V) (p : ℕ → V) : ℝ≥0∞ :=
  ∑' n : ℕ, (visitSet A o n).indicator (1 : (ℕ → V) → ℝ≥0∞) p

/-- The paths that return to `o` before leaving `A`: `τ_o^+ < τ_{A^c}`. -/
def retBeforeExit {V : Type*} (A : Set V) (o : V) : Set (ℕ → V) := {p | returnTime {o} p < hitTime Aᶜ p}

/-- The path after its first return to `o`. -/
noncomputable def afterReturn {V : Type*} (o : V) (p : ℕ → V) : ℕ → V := fun n => p ((returnTime {o} p).toNat + n)

theorem indicator_one_congr {α β : Type*} {s : Set α} {t : Set β} {a : α} {b : β} (h : a ∈ s ↔ b ∈ t) :
    s.indicator (1 : α → ℝ≥0∞) a = t.indicator (1 : β → ℝ≥0∞) b := by
  by_cases ha : a ∈ s
  · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem (h.1 ha), Pi.one_apply]
  · simp only [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun hb => ha (h.2 hb))]

/-- A series whose terms of index `1, …, k - 1` vanish. -/
theorem tsum_eq_zero_add_shift (f : ℕ → ℝ≥0∞) (k : ℕ) (hk : 1 ≤ k) (h : ∀ n, 1 ≤ n → n < k → f n = 0) :
    ∑' n, f n = f 0 + ∑' i, f (k + i) := by
  rw [ENNReal.tsum_eq_add_tsum_ite 0]
  congr 1
  have hinj : Function.Injective (fun i : ℕ => k + i) := fun a b hab => by
    have hab' : k + a = k + b := hab
    omega
  have key := hinj.tsum_eq (f := fun n => if n = 0 then (0 : ℝ≥0∞) else f n) (by
    intro n hn
    by_contra hnr
    apply hn
    have hlt : n < k := by
      by_contra hge
      exact hnr ⟨n - k, by show k + (n - k) = n; omega⟩
    show (if n = 0 then (0 : ℝ≥0∞) else f n) = 0
    by_cases h0 : n = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      exact h n (by omega) hlt)
  have h2 : ∑' i, f (k + i) = ∑' i, (fun n => if n = 0 then (0 : ℝ≥0∞) else f n) (k + i) :=
    tsum_congr fun i => (if_neg (by omega)).symm
  rw [h2, key]
  exact tsum_congr fun n => by by_cases h0 : n = 0 <;> simp [h0]

/-- A path from `o ∈ A` is at `o` at time `0`, before leaving `A`. -/
theorem mem_visitSet_zero {V : Type*} {A : Set V} {o : V} (ho : o ∈ A) {p : ℕ → V} (hp : p 0 = o) :
    p ∈ visitSet A o 0 := by
  refine ⟨hp, (RotorAggregate.lt_hitTime_iff Aᶜ p 0).2 fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [hp]
  exact fun h => h ho

/-- The visits after the first return are the visits of the path after the return: if `τ_o^+ < τ_{A^c}`, then
`N = 1 + N ∘ θ_{τ_o^+}`. -/
theorem visits_of_mem_retBeforeExit {V : Type*} {A : Set V} {o : V} (ho : o ∈ A) {p : ℕ → V} (hp : p 0 = o)
    (hR : p ∈ retBeforeExit A o) : visits A o p = 1 + visits A o (afterReturn o p) := by
  have hR' : returnTime {o} p < hitTime Aᶜ p := hR
  obtain ⟨k, hk⟩ : ∃ k : ℕ, returnTime {o} p = k := ⟨_, (ENat.coe_toNat (ne_top_of_lt hR')).symm⟩
  obtain ⟨hk1, -, hkmin⟩ := returnTime_eq_coe hk
  rw [hk] at hR'
  have hshift : afterReturn o p = fun n => p (k + n) := by
    unfold afterReturn
    rw [hk, ENat.toNat_coe]
  rw [hshift]
  unfold visits
  rw [tsum_eq_zero_add_shift (fun n => (visitSet A o n).indicator (1 : (ℕ → V) → ℝ≥0∞) p) k hk1 fun n hn1 hnk =>
    Set.indicator_of_notMem (fun hmem : p ∈ visitSet A o n => hkmin n hn1 hnk hmem.1) _]
  congr 1
  · simp only [Set.indicator_of_mem (mem_visitSet_zero ho hp), Pi.one_apply]
  · refine tsum_congr fun i => indicator_one_congr ?_
    show (p (k + i) = o ∧ ((k + i : ℕ) : ℕ∞) < hitTime Aᶜ p) ↔
      (p (k + i) = o ∧ (i : ℕ∞) < hitTime Aᶜ (fun n => p (k + n)))
    rw [ExercisesKilledSplit.lt_hitTime_shift Aᶜ p k i hR']

/-- If the path leaves `A` before returning to `o`, its only visit to `o` before leaving `A` is the initial one. -/
theorem visits_of_not_mem_retBeforeExit {V : Type*} {A : Set V} {o : V} (ho : o ∈ A) {p : ℕ → V} (hp : p 0 = o)
    (hR : p ∉ retBeforeExit A o) : visits A o p = 1 := by
  unfold visits
  rw [tsum_eq_single 0]
  · simp only [Set.indicator_of_mem (mem_visitSet_zero ho hp), Pi.one_apply]
  · intro j hj0
    refine Set.indicator_of_notMem (fun hmem : p ∈ visitSet A o j => hR ?_) _
    exact lt_of_le_of_lt (returnTime_le_of_mem (Nat.pos_of_ne_zero hj0) (show p j ∈ ({o} : Set V) from hmem.1))
      hmem.2

/-- Whether the path returns to `o` before leaving `A` is decided by the path up to the return time. -/
theorem retBeforeExit_of_prefix {V : Type*} (A : Set V) (o : V) (p p' : ℕ → V) (k : ℕ)
    (hk : returnTime {o} p = k) (h : ∀ j ≤ k, p j = p' j) (hp : p ∈ retBeforeExit A o) :
    p' ∈ retBeforeExit A o := by
  have hk' : returnTime {o} p' = k := isPathStoppingTimeENat_returnTime {o} p p' k hk h
  have hp' : returnTime {o} p < hitTime Aᶜ p := hp
  show returnTime {o} p' < hitTime Aᶜ p'
  rw [hk] at hp'
  rw [hk']
  rw [RotorAggregate.lt_hitTime_iff] at hp' ⊢
  intro j hj
  rw [← h j hj]
  exact hp' j hj

/-! ### Measurability and expectations for simple random walk on `ℤ^d` -/

theorem measurableSet_visitSet (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) (n : ℕ) :
    MeasurableSet (visitSet A o n) := by
  have h1 : MeasurableSet {p : ℕ → Fin d → ℤ | p n = o} :=
    measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  have h2 : MeasurableSet {p : ℕ → Fin d → ℤ | (n : ℕ∞) < hitTime Aᶜ p} :=
    (measurable_hitTime Aᶜ) (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet
  exact h1.inter h2

theorem measurable_visits (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) :
    Measurable (visits A o : (ℕ → Fin d → ℤ) → ℝ≥0∞) := by
  delta visits
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun n _ => measurable_one.indicator (measurableSet_visitSet A o n)

theorem measurableSet_retBeforeExit (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) : MeasurableSet (retBeforeExit A o) := by
  have h : retBeforeExit A o = ⋃ k : ℕ, ({p : ℕ → Fin d → ℤ | returnTime {o} p = k} ∩
      {p | (k : ℕ∞) < hitTime Aᶜ p}) := by
    ext p
    simp only [retBeforeExit, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hp
      have hk := (ENat.coe_toNat (ne_top_of_lt hp)).symm
      exact ⟨(returnTime {o} p).toNat, hk, by rw [← hk]; exact hp⟩
    · rintro ⟨k, hk, hlt⟩
      rw [hk]
      exact hlt
  rw [h]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_returnTime {o}) (Set.to_countable {t : ℕ∞ | t = k}).measurableSet).inter
      ((measurable_hitTime Aᶜ) (Set.to_countable {t : ℕ∞ | (k : ℕ∞) < t}).measurableSet)

/-- `E_x N = ∑_n P_x{X_n = o, n < τ_{A^c}}` (the sum in `eq:thegreenkernel`). -/
theorem lintegral_visits (A : Set (Fin d → ℤ)) (x o : Fin d → ℤ) :
    ∫⁻ ω, visits A o ((zd d).walkPath x ω) ∂driverLaw = ∑' n, KilledGreen.kP d A n x o := by
  have hterm : ∀ n : ℕ, ∫⁻ ω, (visitSet A o n).indicator 1 ((zd d).walkPath x ω) ∂driverLaw =
      driverLaw {ω | (zd d).walkPath x ω ∈ visitSet A o n} := fun n =>
    lintegral_indicator_one (s := {ω | (zd d).walkPath x ω ∈ visitSet A o n})
      ((measurable_walkPath (zd d) x) (measurableSet_visitSet A o n))
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => (visitSet A o n).indicator (1 : (ℕ → Fin d → ℤ) → ℝ≥0∞)
      ((zd d).walkPath x ω)) driverLaw := fun n =>
    ((measurable_one.indicator (measurableSet_visitSet A o n)).comp (measurable_walkPath (zd d) x)).aemeasurable
  unfold visits
  rw [lintegral_tsum hmeas]
  exact tsum_congr fun n => hterm n

/-- The strong Markov property at the first return to `o` (`chapter-solutions.tex`, line 2240: the path after a return
is a walk restarted at `o`): for a measurable `F ≥ 0` on paths,
`E_o[F ∘ θ_{τ_o^+}; τ_o^+ < τ_{A^c}] = P_o{τ_o^+ < τ_{A^c}} E_o F`. -/
theorem lintegral_afterReturn (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω in {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤},
        F (afterReturn o ((zd d).walkPath o ω)) ∂driverLaw =
      driverLaw {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤} *
        ∫⁻ ω, F ((zd d).walkPath o ω) ∂driverLaw := by
  have hWm : MeasurableSet {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧
      returnTime {o} ((zd d).walkPath o ω) < ⊤} :=
    ((measurable_walkPath (zd d) o) (measurableSet_retBeforeExit A o)).inter
      (((measurable_returnTime {o}).comp (measurable_walkPath (zd d) o))
        (Set.to_countable {t : ℕ∞ | t < ⊤}).measurableSet)
  have hSM := (zd d).lintegral_strongMarkov o (isPathStoppingTimeENat_returnTime {o}) (retBeforeExit A o)
    (retBeforeExit_of_prefix A o) F hF
  have hXT : Set.EqOn
      (fun ω => ∫⁻ ω', F ((zd d).walkPath
        ((zd d).walkPath o ω (returnTime {o} ((zd d).walkPath o ω)).toNat) ω') ∂driverLaw)
      (fun _ => ∫⁻ ω', F ((zd d).walkPath o ω') ∂driverLaw)
      {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤} := by
    intro ω hω
    obtain ⟨k, hk⟩ : ∃ k : ℕ, returnTime {o} ((zd d).walkPath o ω) = k :=
      ⟨_, (ENat.coe_toNat hω.2.ne).symm⟩
    have hko : (zd d).walkPath o ω k = o := (returnTime_eq_coe hk).2.1
    show ∫⁻ ω', F ((zd d).walkPath
        ((zd d).walkPath o ω (returnTime {o} ((zd d).walkPath o ω)).toNat) ω') ∂driverLaw = _
    rw [hk, ENat.toNat_coe, hko]
  calc ∫⁻ ω in {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤},
        F (afterReturn o ((zd d).walkPath o ω)) ∂driverLaw
      = ∫⁻ ω in {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤},
          ∫⁻ ω', F ((zd d).walkPath
            ((zd d).walkPath o ω (returnTime {o} ((zd d).walkPath o ω)).toNat) ω') ∂driverLaw ∂driverLaw := hSM
    _ = ∫⁻ _ω in {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤},
          ∫⁻ ω', F ((zd d).walkPath o ω') ∂driverLaw ∂driverLaw := setLIntegral_congr_fun hWm hXT
    _ = _ := by rw [setLIntegral_const, mul_comm]

theorem measurableSet_visits_gt (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) (k : ℕ) :
    MeasurableSet {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p} :=
  measurableSet_lt measurable_const (measurable_visits A o)

/-- The path starts with a visit to `o`: `N ≥ 1`. -/
theorem one_le_visits {A : Set (Fin d → ℤ)} {o : Fin d → ℤ} (ho : o ∈ A) (ω : ℕ → ℝ) :
    1 ≤ visits A o ((zd d).walkPath o ω) := by
  by_cases h : (zd d).walkPath o ω ∈ retBeforeExit A o
  · rw [visits_of_mem_retBeforeExit ho rfl h]
    exact le_self_add
  · rw [visits_of_not_mem_retBeforeExit ho rfl h]

/-- The number of visits is geometric (`chapter-solutions.tex`, lines 2240-2241): `P_o{N > k} = ρ^k` with
`ρ = P_o{τ_o^+ < τ_{A^c}}`, by induction on `k` and the strong Markov property at `τ_o^+` (`lintegral_afterReturn`):
`N > k + 1` exactly when the walk returns to `o` before leaving `A` and the walk after the return has `N > k`. -/
theorem prob_visits_gt {A : Set (Fin d → ℤ)} {o : Fin d → ℤ} (ho : o ∈ A) (k : ℕ) :
    driverLaw {ω | (k : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)} =
      driverLaw {ω | (zd d).walkPath o ω ∈ retBeforeExit A o} ^ k := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero =>
    have h : {ω | ((0 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Nat.cast_zero]
      exact lt_of_lt_of_le one_pos (one_le_visits ho ω)
    rw [h, measure_univ, pow_zero]
  | succ k ih =>
    set W := {ω | (zd d).walkPath o ω ∈ retBeforeExit A o} with hW
    have hWeq : {ω | (zd d).walkPath o ω ∈ retBeforeExit A o ∧ returnTime {o} ((zd d).walkPath o ω) < ⊤} = W := by
      ext ω
      exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le (show returnTime {o} ((zd d).walkPath o ω) <
        hitTime Aᶜ ((zd d).walkPath o ω) from h) le_top⟩⟩
    have hWm : MeasurableSet W := (measurable_walkPath (zd d) o) (measurableSet_retBeforeExit A o)
    have hS : ∀ k : ℕ, MeasurableSet {ω | (k : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)} := fun k =>
      (measurable_walkPath (zd d) o) (measurableSet_visits_gt A o k)
    have hF : Measurable ({p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator (1 : (ℕ → Fin d → ℤ) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_visits_gt A o k)
    -- `{N > k + 1} = W ∩ {N ∘ θ > k}`
    have hpt : ∀ ω, {ω | ((k + 1 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
        W.indicator (fun ω => {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator 1
          (afterReturn o ((zd d).walkPath o ω))) ω := by
      intro ω
      by_cases h : (zd d).walkPath o ω ∈ retBeforeExit A o
      · rw [Set.indicator_of_mem (show ω ∈ W from h)]
        refine indicator_one_congr ?_
        show ((k + 1 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω) ↔
          (k : ℝ≥0∞) < visits A o (afterReturn o ((zd d).walkPath o ω))
        rw [visits_of_mem_retBeforeExit ho rfl h, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ≥0∞),
          ENNReal.add_lt_add_iff_right ENNReal.one_ne_top]
      · rw [Set.indicator_of_notMem (show ω ∉ W from h)]
        refine Set.indicator_of_notMem (fun hmem => ?_) _
        have hmem' : ((k + 1 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω) := hmem
        rw [visits_of_not_mem_retBeforeExit ho rfl h] at hmem'
        exact absurd hmem' (not_lt.2 (by exact_mod_cast Nat.le_add_left 1 k))
    have hSM := lintegral_afterReturn A o _ hF
    rw [hWeq] at hSM
    calc driverLaw {ω | ((k + 1 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)}
        = ∫⁻ ω, {ω | ((k + 1 : ℕ) : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)}.indicator 1 ω ∂driverLaw :=
          (lintegral_indicator_one (hS (k + 1))).symm
      _ = ∫⁻ ω, W.indicator (fun ω => {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator 1
            (afterReturn o ((zd d).walkPath o ω))) ω ∂driverLaw := lintegral_congr hpt
      _ = driverLaw W * ∫⁻ ω, {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator 1
            ((zd d).walkPath o ω) ∂driverLaw := by rw [lintegral_indicator hWm, hSM]
      _ = driverLaw W * driverLaw {ω | (k : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)} := by
          congr 1
          exact lintegral_indicator_one (hS k)
      _ = _ := by rw [ih, pow_succ, mul_comm]

/-- A count in `[0, ∞]` is the sum of the indicators of the events `{N > k}`: `N = ∑_k 1{N > k}` (the number of visits
takes values in `ℕ ∪ {∞}`, being a sum of `0`'s and `1`'s). -/
theorem visits_eq_tsum_gt (A : Set (Fin d → ℤ)) (o : Fin d → ℤ) (p : ℕ → Fin d → ℤ) :
    visits A o p = ∑' k : ℕ, {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator 1 p := by
  have h1 : visits A o p = ((({n : ℕ | p ∈ visitSet A o n}).encard : ℕ∞) : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype {n : ℕ | p ∈ visitSet A o n} (fun _ => (1 : ℝ≥0∞))]
    exact tsum_congr fun n => indicator_one_congr Iff.rfl
  have h2 : ∀ k : ℕ, {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator (1 : (ℕ → Fin d → ℤ) → ℝ≥0∞) p =
      if (k : ℝ≥0∞) < visits A o p then 1 else 0 := fun k => by
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  simp_rw [h2]
  rw [h1]
  generalize ({n : ℕ | p ∈ visitSet A o n}).encard = e
  induction e using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENNReal.natCast_lt_top, if_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m) fun k hk => if_neg (by simpa using hk)]
    rw [Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)]
    simp

/-- The mean of the geometric law (`chapter-solutions.tex`, line 2241): `E_o N = ∑_k P_o{N > k} = ∑_k ρ^k = 1/(1 - ρ)`. -/
theorem lintegral_visits_eq_inv {A : Set (Fin d → ℤ)} {o : Fin d → ℤ} (ho : o ∈ A) :
    ∫⁻ ω, visits A o ((zd d).walkPath o ω) ∂driverLaw =
      (1 - driverLaw {ω | (zd d).walkPath o ω ∈ retBeforeExit A o})⁻¹ := by
  have hm : ∀ k : ℕ, AEMeasurable (fun ω => {p : ℕ → Fin d → ℤ | (k : ℝ≥0∞) < visits A o p}.indicator
      (1 : (ℕ → Fin d → ℤ) → ℝ≥0∞) ((zd d).walkPath o ω)) driverLaw := fun k =>
    ((measurable_one.indicator (measurableSet_visits_gt A o k)).comp (measurable_walkPath (zd d) o)).aemeasurable
  simp_rw [visits_eq_tsum_gt A o ((zd d).walkPath o _)]
  rw [lintegral_tsum hm, ← ENNReal.tsum_geometric]
  refine tsum_congr fun k => ?_
  rw [← prob_visits_gt ho k]
  exact lintegral_indicator_one ((measurable_walkPath (zd d) o) (measurableSet_visits_gt A o k))

/-! ### The escape probability -/

/-- The walk from `o ∈ A` leaves the finite set `A` almost surely. FILL (identification of the escape event with
"no return before the exit", needed to call `q` the success probability of the geometric law, lines 2239-2241). -/
theorem ae_hitTime_compl_lt_top (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (o : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, hitTime Aᶜ ((zd d).walkPath o ω) < ⊤ := by
  have hm : Measurable fun ω : ℕ → ℝ => ((hitTime Aᶜ ((zd d).walkPath o ω) : ℕ∞) : ℝ≥0∞) :=
    (measurable_of_countable (fun t : ℕ∞ => (t : ℝ≥0∞))).comp
      ((measurable_hitTime Aᶜ).comp (measurable_walkPath (zd d) o))
  have hfin : ∫⁻ ω, ((hitTime Aᶜ ((zd d).walkPath o ω) : ℕ∞) : ℝ≥0∞) ∂driverLaw ≠ ⊤ :=
    (KilledGreenFacts.expHitTime_compl_lt_top hd A hA o).ne
  filter_upwards [ae_lt_top hm hfin] with ω hω
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at hω
  exact absurd hω (by simp)

/-- FILL (lines 2239-2241, the escape event is "no return before the exit"): almost surely, the walk from `o ∈ A`
leaves `A` through `∂A` before returning to `o` exactly when it does not return to `o` before leaving `A` (the return
time and the exit time are different when finite). -/
theorem escape_iff_not_ret (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} {o : Fin d → ℤ} (ho : o ∈ A) (ω : ℕ → ℝ)
    (hfin : hitTime Aᶜ ((zd d).walkPath o ω) < ⊤) :
    hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) < returnTime {o} ((zd d).walkPath o ω) ↔
      (zd d).walkPath o ω ∉ retBeforeExit A o := by
  rw [ExitDistribution.hitTime_bdry_eq_compl hd A ho ω]
  show _ ↔ ¬ (returnTime {o} ((zd d).walkPath o ω) < hitTime Aᶜ ((zd d).walkPath o ω))
  rw [not_lt]
  refine ⟨le_of_lt, fun hle => lt_of_le_of_ne hle fun heq => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := hitT_attain Aᶜ ((zd d).walkPath o ω) hfin.ne
  have hret : returnTime {o} ((zd d).walkPath o ω) = j := by rw [← heq, hjeq]
  have hjo : (zd d).walkPath o ω j = o := (returnTime_eq_coe hret).2.1
  rw [hjo] at hj
  exact hj ho

/-- FILL (lines 2239-2241): `q = P_o{τ_{∂A} < τ_o^+} = 1 - P_o{τ_o^+ < τ_{A^c}}`, the escape event being almost surely
the complement of the return event (`escape_iff_not_ret`). -/
theorem escape_eq_one_sub (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {o : Fin d → ℤ} (ho : o ∈ A) :
    driverLaw {ω | hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) < returnTime {o} ((zd d).walkPath o ω)} =
      1 - driverLaw {ω | (zd d).walkPath o ω ∈ retBeforeExit A o} := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hWm : MeasurableSet {ω | (zd d).walkPath o ω ∈ retBeforeExit A o} :=
    (measurable_walkPath (zd d) o) (measurableSet_retBeforeExit A o)
  rw [← prob_compl_eq_one_sub hWm]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [ae_hitTime_compl_lt_top hd hA o] with ω hω
  exact escape_iff_not_ret hd ho ω hω

/-- The number of visits to `o` before leaving `A`, including the initial visit, is geometric with success probability
`q = P_o{τ_{∂A} < τ_o^+}` (`chapter-solutions.tex`, lines 2240-2241): `P_o{N > k} = (1 - q)^k`. -/
theorem prob_visits_gt_escape (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {o : Fin d → ℤ} (ho : o ∈ A)
    (k : ℕ) :
    driverLaw {ω | (k : ℝ≥0∞) < visits A o ((zd d).walkPath o ω)} =
      (1 - driverLaw {ω | hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) <
        returnTime {o} ((zd d).walkPath o ω)}) ^ k := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [escape_eq_one_sub hd hA ho, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, prob_visits_gt ho k]

/-- The mean of the geometric law (`chapter-solutions.tex`, line 2241): `E_o N = 1/q`. -/
theorem lintegral_visits_eq_inv_escape (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {o : Fin d → ℤ}
    (ho : o ∈ A) :
    ∫⁻ ω, visits A o ((zd d).walkPath o ω) ∂driverLaw =
      (driverLaw {ω | hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) <
        returnTime {o} ((zd d).walkPath o ω)})⁻¹ := by
  rw [lintegral_visits_eq_inv ho, escape_eq_one_sub hd hA ho]

/-- `q = 1/(2d 𝒢_A(o, o))` (`chapter-solutions.tex`, lines 2240-2245, with `A = B`, `o = 0`, `2d = 4`): for a finite
`A ⊂ ℤ^d` and `o ∈ A`, `P_o{τ_{∂A} < τ_o^+} · 2d 𝒢_A(o, o) = 1`, from the mean `E_o N = 1/q` of the geometric law and
`E_o N = 2d 𝒢_A(o, o)` (`lintegral_visits`). FILL: `q > 0` follows from `𝒢_A(o, o) < ∞` for finite `A`
(`killedGreen_lt_top`; `chapter-discrete-potential-theory.tex` lines 823-825). -/
theorem escape_mul_killedGreen (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {o : Fin d → ℤ} (ho : o ∈ A) :
    (driverLaw {ω | hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) <
        returnTime {o} ((zd d).walkPath o ω)}).toReal * (2 * d * (zdKilledGreen d A o o).toReal) = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set q := driverLaw {ω | hitTime ((zd d).outerBoundary A) ((zd d).walkPath o ω) <
    returnTime {o} ((zd d).walkPath o ω)} with hq
  have hE : ∑' n, KilledGreen.kP d A n o o = q⁻¹ := by
    rw [← lintegral_visits A o o, lintegral_visits_eq_inv_escape hd hA ho]
  -- the expected number of visits is finite
  have hd0 : (2 * d : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (by simp) (by simp))
  have hStop : ∑' n, KilledGreen.kP d A n o o ≠ ⊤ := by
    intro htop
    have h := KilledGreen.killedGreen_lt_top hd A hA o o
    rw [KilledGreen.zdKilledGreen_eq_tsum, htop, ENNReal.mul_top hd0] at h
    exact lt_irrefl _ h
  have hq0 : q ≠ 0 := fun h => hStop (by rw [hE, h, ENNReal.inv_zero])
  have hqT : q ≠ ⊤ := measure_ne_top _ _
  have hG : (zdKilledGreen d A o o).toReal = (2 * (d : ℝ))⁻¹ * (∑' n, KilledGreen.kP d A n o o).toReal := by
    rw [KilledGreen.zdKilledGreen_eq_tsum, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h2 : 2 * (d : ℝ) * ((2 * (d : ℝ))⁻¹ * (∑' n, KilledGreen.kP d A n o o).toReal) =
      (∑' n, KilledGreen.kP d A n o o).toReal := by
    field_simp
  rw [hG, h2, hE, ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hq0 hqT, ENNReal.toReal_one]

end LaplacianGrowth.ExercisesBall
