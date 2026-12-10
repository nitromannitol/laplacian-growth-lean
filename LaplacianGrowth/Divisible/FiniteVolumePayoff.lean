import LaplacianGrowth.Divisible.RandomWalkRep
import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Divisible.HarmonicMass

/-!
# Exit times of finite sets, admissible stopping times, their payoffs and the Bellman inequality eq:bellmanvK

The first sections of `FiniteVolume`, moved unchanged; `LaplacianGrowth.Divisible.FiniteVolume` imports this module.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth
namespace FiniteVolume

open Digraph

variable {V : Type*} (G : Digraph V)

/-! ### Distance to a vertex outside the set -/

theorem distTo_le_succ' (hc : G.IsStronglyConnected) (s v : V) (i : Fin (G.deg v)) :
    G.distTo s v ≤ G.distTo s (G.head v i) + 1 := by
  have hp : G.ReachesIn (G.distTo s (G.head v i)) (G.head v i) s := G.reachesIn_distTo (hc _ _)
  exact Nat.sInf_le (ReachesIn.step ⟨i, rfl⟩ hp)

theorem exists_head_distTo' (hc : G.IsStronglyConnected) {s v : V} (hv : v ≠ s) :
    ∃ i : Fin (G.deg v), G.distTo s (G.head v i) + 1 = G.distTo s v := by
  have key : ∀ n, G.ReachesIn n v s → G.distTo s v = n →
      ∃ i : Fin (G.deg v), G.distTo s (G.head v i) + 1 = G.distTo s v := by
    intro n hr hn
    cases hr with
    | refl => exact absurd rfl hv
    | step h hrest =>
      obtain ⟨i, rfl⟩ := h
      have h1 : G.distTo s (G.head v i) ≤ _ := Nat.sInf_le hrest
      have h2 := distTo_le_succ' G hc s v i
      exact ⟨i, by omega⟩
  exact key _ (G.reachesIn_distTo (hc v s)) rfl

theorem distTo_pos' (hc : G.IsStronglyConnected) {s v : V} (hv : v ≠ s) : 0 < G.distTo s v := by
  obtain ⟨i, hi⟩ := exists_head_distTo' G hc hv
  omega

/-! ### The expected exit time of a finite proper set is finite -/

theorem min_add_one_enat (t : ℕ∞) (n : ℕ) : min (t + 1) ((n + 1 : ℕ) : ℕ∞) = min t (n : ℕ∞) + 1 := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t =>
    rcases le_total t n with h | h
    · have h1 : (t : ℕ∞) + 1 ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.succ_le_succ h
      rw [min_eq_left h1, min_eq_left (by exact_mod_cast h)]
    · have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) + 1 := by exact_mod_cast Nat.succ_le_succ h
      rw [min_eq_right h1, min_eq_right (by exact_mod_cast h)]
      norm_cast

theorem truncExit_succ (hdeg : ∀ v, 1 ≤ G.deg v) (B : Set V) (n : ℕ) (x : V) (hx : x ∉ B) :
    Digraph.truncHitTime G B (n + 1) x = 1 + (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x), Digraph.truncHitTime G B n (G.head x i) := by
  letI : MeasurableSpace V := ⊤
  have hF : ∀ m : ℕ, Measurable (fun p : ℕ → V => ((min (hitTime B p) (m : ℕ∞) : ℕ∞) : ℝ≥0∞)) := fun m =>
    (measurable_of_countable (fun t : ℕ∞ => ((min t (m : ℕ∞) : ℕ∞) : ℝ≥0∞))).comp
      (measurable_hitTime_of_measurableSet B MeasurableSpace.measurableSet_top)
  have hpt : ∀ q : ℕ → V, ((min (hitTime B (seqCons x q)) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) =
      ((min (hitTime B q) (n : ℕ∞) : ℕ∞) : ℝ≥0∞) + 1 := fun q => by
    rw [hitTime_seqCons_of_not_mem B x q hx, min_add_one_enat, ENat.toENNReal_add, ENat.toENNReal_one]
  have hstep : ∀ i : Fin (G.deg x),
      ∫⁻ ω, ((min (hitTime B (seqCons x (G.walkPath (G.head x i) ω))) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) ∂driverLaw =
        1 + Digraph.truncHitTime G B n (G.head x i) := by
    intro i
    have hm : Measurable fun ω : ℕ → ℝ => ((min (hitTime B (G.walkPath (G.head x i) ω)) (n : ℕ∞) : ℕ∞) : ℝ≥0∞) :=
      (hF n).comp (measurable_walkPath G _)
    simp only [hpt]
    rw [lintegral_add_left hm (fun _ => (1 : ℝ≥0∞)), lintegral_const, measure_univ, mul_one]
    exact add_comm _ _
  have hmain := lintegral_walkPath_firstStep G x (hdeg x) (fun p => ((min (hitTime B p) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞))
    (hF (n + 1))
  have hdeg' : (G.deg x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hdeg x).trans_lt' Nat.zero_lt_one |>.ne'
  have hdegT : (G.deg x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  change ∫⁻ ω, ((min (hitTime B (G.walkPath x ω)) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) ∂driverLaw = _
  rw [hmain]
  simp only [hstep]
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ENNReal.inv_mul_cancel hdeg' hdegT]

/-- A supersolution of the exit-time equation on a finite proper set, built from the distance to a vertex outside it. -/
theorem exists_supersolution (hc : G.IsStronglyConnected) [Nontrivial V] (A : Set V) (hA : A.Finite)
    (hAu : A ≠ Set.univ) :
    ∃ φ : V → ℝ, (∀ x, 0 ≤ φ x) ∧ ∀ x ∈ A, 1 + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), φ (G.head x i) ≤ φ x := by
  obtain ⟨s, hs⟩ : ∃ s, s ∉ A := by
    by_contra h
    push Not at h
    exact hAu (Set.eq_univ_of_forall h)
  obtain ⟨Dm, hDm⟩ : ∃ Dm : ℕ, ∀ y ∈ A, G.distTo s y ≤ Dm := by
    obtain ⟨M, hM⟩ := (hA.image (G.distTo s)).bddAbove
    exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
  obtain ⟨Dg, hDg⟩ : ∃ Dg : ℕ, ∀ y ∈ A, G.deg y ≤ Dg := by
    obtain ⟨M, hM⟩ := (hA.image G.deg).bddAbove
    exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
  set μ : ℝ := 1 / (2 * ((Dg : ℝ) + 1)) with hμ
  have hDg1 : (0 : ℝ) < 2 * ((Dg : ℝ) + 1) := by positivity
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ, div_le_one hDg1]
    have : (0 : ℝ) ≤ Dg := Nat.cast_nonneg _
    linarith
  have hc0 : 0 < μ ^ Dm := pow_pos hμ0 _
  refine ⟨fun x => (1 - μ ^ G.distTo s x) / μ ^ Dm, fun x => ?_, fun x hx => ?_⟩
  · exact div_nonneg (sub_nonneg.2 (pow_le_one₀ hμ0.le hμ1)) hc0.le
  · have hxs : x ≠ s := fun h => hs (h ▸ hx)
    obtain ⟨i0, hi0⟩ := exists_head_distTo' G hc hxs
    obtain ⟨d', hd'⟩ : ∃ d', G.distTo s x = d' + 1 := ⟨G.distTo s x - 1, by have := distTo_pos' G hc hxs; omega⟩
    have hn : 1 ≤ G.deg x := Fin.pos i0
    have hnR : (1 : ℝ) ≤ G.deg x := by exact_mod_cast hn
    have hnD : (G.deg x : ℝ) ≤ Dg := by exact_mod_cast hDg x hx
    set M : ℝ := ∑ i : Fin (G.deg x), μ ^ G.distTo s (G.head x i) with hM
    have hM1 : μ ^ d' ≤ M := by
      have : μ ^ G.distTo s (G.head x i0) ≤ M :=
        Finset.single_le_sum (f := fun i => μ ^ G.distTo s (G.head x i)) (fun i _ => (pow_pos hμ0 _).le)
          (Finset.mem_univ i0)
      have h2 : G.distTo s (G.head x i0) = d' := by omega
      rwa [h2] at this
    -- `2 μ ≤ 1 / deg x`
    have h2μ : 2 * μ ≤ 1 / (G.deg x : ℝ) := by
      rw [hμ, le_div_iff₀ (by positivity)]
      have : (G.deg x : ℝ) * (2 * (1 / (2 * ((Dg : ℝ) + 1)))) ≤ 1 := by
        rw [show (G.deg x : ℝ) * (2 * (1 / (2 * ((Dg : ℝ) + 1)))) = (G.deg x : ℝ) / ((Dg : ℝ) + 1) by field_simp]
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hcd : μ ^ Dm ≤ μ ^ (d' + 1) := by
      have : d' + 1 ≤ Dm := hd' ▸ hDm x hx
      exact pow_le_pow_of_le_one hμ0.le hμ1 this
    have key : μ ^ Dm + μ ^ G.distTo s x ≤ M / G.deg x := by
      rw [hd']
      have h1 : μ ^ (d' + 1) = μ ^ d' * μ := pow_succ _ _
      have h3 : 2 * μ ^ (d' + 1) ≤ μ ^ d' / G.deg x := by
        rw [h1, div_eq_mul_one_div, mul_comm (μ ^ d') (1 / (G.deg x : ℝ)), mul_comm 2 (μ ^ d' * μ)]
        calc μ ^ d' * μ * 2 = μ ^ d' * (2 * μ) := by ring
          _ ≤ μ ^ d' * (1 / (G.deg x : ℝ)) := mul_le_mul_of_nonneg_left h2μ (pow_pos hμ0 _).le
          _ = 1 / (G.deg x : ℝ) * μ ^ d' := by ring
      calc μ ^ Dm + μ ^ (d' + 1) ≤ 2 * μ ^ (d' + 1) := by linarith
        _ ≤ μ ^ d' / G.deg x := h3
        _ ≤ M / G.deg x := div_le_div_of_nonneg_right hM1 (by positivity)
    have hsum : ∑ i : Fin (G.deg x), (1 - μ ^ G.distTo s (G.head x i)) / μ ^ Dm = (G.deg x - M) / μ ^ Dm := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    show 1 + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), (1 - μ ^ G.distTo s (G.head x i)) / μ ^ Dm ≤
      (1 - μ ^ G.distTo s x) / μ ^ Dm
    rw [hsum]
    have hdiff : (1 - μ ^ G.distTo s x) / μ ^ Dm - (1 + (G.deg x : ℝ)⁻¹ * ((G.deg x - M) / μ ^ Dm)) =
        (M / G.deg x - μ ^ G.distTo s x - μ ^ Dm) / μ ^ Dm := by
      field_simp
      ring
    have : 0 ≤ (M / G.deg x - μ ^ G.distTo s x - μ ^ Dm) / μ ^ Dm :=
      div_nonneg (by linarith) hc0.le
    linarith

/-- The expected exit time from a finite proper set is finite. -/
theorem expHitTime_compl_ne_top (hc : G.IsStronglyConnected) [Nontrivial V] (A : Set V) (hA : A.Finite)
    (hAu : A ≠ Set.univ) (x : V) : G.expHitTime Aᶜ x ≠ ⊤ := by
  have hdeg : ∀ v, 1 ≤ G.deg v := one_le_deg_of_isStronglyConnected G hc
  obtain ⟨φ, hφ0, hφ⟩ := exists_supersolution G hc A hA hAu
  have hle : ∀ (n : ℕ) (y : V), Digraph.truncHitTime G Aᶜ n y ≤ ENNReal.ofReal (φ y) := by
    intro n
    induction n with
    | zero => intro y; rw [truncExit_zero]; exact zero_le
    | succ n ih =>
      intro y
      by_cases hy : y ∈ A
      · rw [truncExit_succ G hdeg Aᶜ n y (by simpa using hy)]
        have hdy : (0 : ℝ) < G.deg y := by exact_mod_cast hdeg y
        calc 1 + (G.deg y : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg y), Digraph.truncHitTime G Aᶜ n (G.head y i)
            ≤ 1 + (G.deg y : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg y), ENNReal.ofReal (φ (G.head y i)) := by
              gcongr with i _
              exact ih _
          _ = ENNReal.ofReal (1 + (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), φ (G.head y i)) := by
              rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (inv_nonneg.2 hdy.le)
                (Finset.sum_nonneg fun i _ => hφ0 _)), ENNReal.ofReal_one,
                ENNReal.ofReal_mul (inv_nonneg.2 hdy.le), ENNReal.ofReal_sum_of_nonneg fun i _ => hφ0 _,
                ENNReal.ofReal_inv_of_pos hdy, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (φ y) := ENNReal.ofReal_le_ofReal (hφ y hy)
      · rw [truncExit_of_mem G Aᶜ _ y (by simpa using hy)]
        exact zero_le
  rw [Digraph.expHitTime_eq_iSup]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n => hle n x)

/-! ### Admissible stopping times and their payoffs -/

/-- `T` is a path stopping time with `T ≤ τ_{K^c}` on every path. -/
def Admissible {V : Type*} (K : Set V) (T : (ℕ → V) → ℕ) : Prop :=
  IsPathStoppingTime T ∧ ∀ p, (T p : ℕ∞) ≤ hitTime Kᶜ p

theorem isPathStoppingTime_min {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) (n : ℕ) :
    IsPathStoppingTime fun p => min (T p) n := by
  intro p p' k hk hpp
  by_cases h : T p ≤ n
  · have hk' : T p = k := by simpa [min_eq_left h] using hk
    have h2 := hT p p' k hk' hpp
    show min (T p') n = k
    rw [h2]
    exact min_eq_left (hk' ▸ h)
  · push Not at h
    have hk' : k = n := by simpa [min_eq_right h.le] using hk.symm
    subst hk'
    have h' : k < T p' := by
      by_contra h2
      push Not at h2
      have := hT p' p (T p') rfl (fun j hj => (hpp j (hj.trans h2)).symm)
      omega
    simp [min_eq_right h'.le]

theorem admissible_min {K : Set V} {T : (ℕ → V) → ℕ} (hT : Admissible K T) (n : ℕ) :
    Admissible K fun p => min (T p) n :=
  ⟨isPathStoppingTime_min hT.1 n, fun p => (Nat.cast_le.2 (min_le_left _ _)).trans (hT.2 p)⟩

theorem admissible_zero (K : Set V) : Admissible K fun _ => 0 :=
  ⟨fun p p' k h _ => h, fun p => by simp⟩

section Payoff

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] in
theorem measurable_payoff (ζ : V → ℝ) {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) :
    Measurable (rwRepPayoff ζ T) := by
  have hTm := rwRep_measurable_stopping hT
  have hg : Measurable fun q : ℕ × (ℕ → V) => ∑ k ∈ Finset.range q.1, ζ (q.2 k) :=
    measurable_from_prod_countable_right fun n => by
      show Measurable fun y : ℕ → V => ∑ k ∈ Finset.range n, ζ (y k)
      exact Finset.measurable_sum _ fun k _ => (measurable_of_countable ζ).comp (measurable_pi_apply k)
  exact hg.comp (hTm.prodMk measurable_id)

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem abs_payoff_le (ζ : V → ℝ) {K : Set V} {C : ℝ} (hC : ∀ v ∈ K, |ζ v| ≤ C) {T : (ℕ → V) → ℕ}
    (hT : ∀ p, (T p : ℕ∞) ≤ hitTime Kᶜ p) (p : ℕ → V) : |rwRepPayoff ζ T p| ≤ C * T p := by
  unfold rwRepPayoff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun k hk => hC _ ?_).trans ?_
  · by_contra hpk
    have h1 := hitT_le_of_mem Kᶜ p k hpk
    have hk' : (k : ℕ∞) < T p := by exact_mod_cast Finset.mem_range.1 hk
    exact absurd (lt_of_lt_of_le hk' (hT p)) (not_lt_of_ge h1)
  · rw [Finset.card_range, nsmul_eq_mul, mul_comm]

variable [Nontrivial V]

omit [DecidableEq V] in
theorem integrable_exitTime (hc : G.IsStronglyConnected) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ) (x : V) :
    Integrable (fun ω => ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞).toReal) driverLaw :=
  integrable_toReal_of_lintegral_ne_top
    ((measurable_of_countable (ENat.toENNReal)).comp ((measurable_hitTime Kᶜ).comp (measurable_walkPath G x))).aemeasurable
    (by simpa [Digraph.expHitTime] using expHitTime_compl_ne_top G hc K hK hKu x)

omit [DecidableEq V] in
theorem ae_exitTime_lt_top (hc : G.IsStronglyConnected) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ) (x : V) :
    ∀ᵐ ω ∂driverLaw, ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) < ⊤ :=
  ae_lt_top ((measurable_of_countable (ENat.toENNReal)).comp ((measurable_hitTime Kᶜ).comp (measurable_walkPath G x)))
    (by simpa [Digraph.expHitTime] using expHitTime_compl_ne_top G hc K hK hKu x)

omit [DecidableEq V] in
theorem ae_abs_payoff_le (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {T : (ℕ → V) → ℕ} (hT : Admissible K T) (x : V) :
    ∀ᵐ ω ∂driverLaw, ‖rwRepPayoff ζ T (G.walkPath x ω)‖ ≤
      C * ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞).toReal := by
  filter_upwards [ae_exitTime_lt_top G hc hK hKu x] with ω hω
  rw [Real.norm_eq_abs]
  refine (abs_payoff_le ζ hC hT.2 _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h1 : ((T (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) ≤ ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) :=
    ENat.toENNReal_le.2 (hT.2 _)
  have := ENNReal.toReal_mono hω.ne h1
  simpa using this

omit [DecidableEq V] in
theorem abs_walkExp_le (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {T : (ℕ → V) → ℕ} (hT : Admissible K T) (x : V) :
    |G.walkExp x (rwRepPayoff ζ T)| ≤ C * (G.expHitTime Kᶜ x).toReal := by
  have hint := integrable_exitTime G hc hK hKu x
  have h := norm_integral_le_of_norm_le (hint.const_mul C) (ae_abs_payoff_le G hc ζ hK hKu hC0 hC hT x)
  rw [integral_const_mul] at h
  have hI : ∫ ω, ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞).toReal ∂driverLaw = (G.expHitTime Kᶜ x).toReal := by
    exact integral_toReal (f := fun ω : ℕ → ℝ => ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞)) (μ := driverLaw)
      ((measurable_of_countable (ENat.toENNReal)).comp
        ((measurable_hitTime Kᶜ).comp (measurable_walkPath G x))).aemeasurable (ae_exitTime_lt_top G hc hK hKu x)
  rw [hI] at h
  simpa [Digraph.walkExp, Real.norm_eq_abs] using h

omit [DecidableEq V] in
theorem tendsto_walkExp_trunc (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {T : (ℕ → V) → ℕ} (hT : Admissible K T) (x : V) :
    Filter.Tendsto (fun n : ℕ => G.walkExp x (rwRepPayoff ζ fun p => min (T p) n)) Filter.atTop
      (nhds (G.walkExp x (rwRepPayoff ζ T))) := by
  unfold Digraph.walkExp
  refine tendsto_integral_of_dominated_convergence
    (fun ω => C * ((hitTime Kᶜ (G.walkPath x ω) : ℕ∞) : ℝ≥0∞).toReal) (fun n => ?_)
    ((integrable_exitTime G hc hK hKu x).const_mul C)
    (fun n => ae_abs_payoff_le G hc ζ hK hKu hC0 hC (admissible_min hT n) x) (ae_of_all _ fun ω => ?_)
  · exact ((measurable_payoff ζ (isPathStoppingTime_min hT.1 n)).comp (measurable_walkPath G x)).aestronglyMeasurable
  · refine tendsto_atTop_of_eventually_const (i₀ := T (G.walkPath x ω)) fun n hn => ?_
    simp only [rwRepPayoff, min_eq_left hn]

/-- `w_K(x) = sup_{T ≤ τ_{K^c}} E_x[B_T]` as a real number. -/
noncomputable def Wval (ζ : V → ℝ) (K : Set V) (x : V) : ℝ :=
  sSup {r | ∃ T, Admissible K T ∧ G.walkExp x (rwRepPayoff ζ T) = r}

omit [DecidableEq V] in
theorem Wval_bddAbove (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) (x : V) :
    BddAbove {r | ∃ T, Admissible K T ∧ G.walkExp x (rwRepPayoff ζ T) = r} :=
  ⟨C * (G.expHitTime Kᶜ x).toReal, by
    rintro r ⟨T, hT, rfl⟩
    exact (le_abs_self _).trans (abs_walkExp_le G hc ζ hK hKu hC0 hC hT x)⟩

omit [DecidableEq V] in
theorem le_Wval (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {T : (ℕ → V) → ℕ} (hT : Admissible K T) (x : V) :
    G.walkExp x (rwRepPayoff ζ T) ≤ Wval G ζ K x :=
  le_csSup (Wval_bddAbove G hc ζ hK hKu hC0 hC x) ⟨T, hT, rfl⟩

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem walkExp_zero (ζ : V → ℝ) (x : V) : G.walkExp x (rwRepPayoff ζ fun _ => 0) = 0 := by
  simp [Digraph.walkExp, rwRepPayoff]

omit [DecidableEq V] in
theorem Wval_nonneg (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) (x : V) : 0 ≤ Wval G ζ K x := by
  have := le_Wval G hc ζ hK hKu hC0 hC (admissible_zero K) x
  rwa [walkExp_zero] at this

omit [DecidableEq V] in
theorem Wval_of_notMem (ζ : V → ℝ) {K : Set V} (hc : G.IsStronglyConnected) (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) (x : V) (hx : x ∉ K) : Wval G ζ K x = 0 := by
  refine le_antisymm (csSup_le ⟨0, ⟨fun _ => 0, admissible_zero K, walkExp_zero G ζ x⟩⟩ ?_)
    (Wval_nonneg G hc ζ hK hKu hC0 hC x)
  rintro r ⟨T, hT, rfl⟩
  have hq : ∀ ω, T (G.walkPath x ω) = 0 := fun ω => by
    have h1 := hT.2 (G.walkPath x ω)
    rw [hitTime_of_mem Kᶜ _ (show G.walkPath x ω 0 ∈ Kᶜ from hx)] at h1
    exact_mod_cast le_antisymm h1 zero_le
  have : rwRepPayoff ζ T ∘ G.walkPath x = fun _ => 0 := by
    funext ω
    simp [rwRepPayoff, hq ω]
  have h2 : (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) = fun _ => 0 := this
  simp [Digraph.walkExp, h2]

/-! ### The Bellman inequality `eq:bellmanvK` -/

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem admissible_tail {K : Set V} {T : (ℕ → V) → ℕ} (hT : Admissible K T) (x : V) (hx : x ∈ K)
    (hx0 : ∀ p, T (seqCons x p) ≠ 0) : Admissible K fun p => T (seqCons x p) - 1 := by
  refine ⟨rwRep_isPathStoppingTime_tail hT.1 x hx0, fun p => ?_⟩
  have h1 := hT.2 (seqCons x p)
  rw [hitTime_seqCons_of_not_mem Kᶜ x p (by simpa using hx)] at h1
  obtain ⟨m, hm⟩ : ∃ m, T (seqCons x p) = m + 1 := ⟨T (seqCons x p) - 1, by have := hx0 p; omega⟩
  rw [hm] at h1
  show ((T (seqCons x p) - 1 : ℕ) : ℕ∞) ≤ _
  rw [hm, Nat.add_sub_cancel]
  have h2 : (m : ℕ∞) + 1 ≤ hitTime Kᶜ p + 1 := by exact_mod_cast h1
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h2

omit [DecidableEq V] in
theorem bellman_bounded (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {x : V} (hx : x ∈ K) {T : (ℕ → V) → ℕ} (hT : Admissible K T)
    {n : ℕ} (hTn : ∀ p, T p ≤ n + 1) :
    G.walkExp x (rwRepPayoff ζ T) ≤ max 0 (ζ x + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G ζ K (G.head x i)) := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  by_cases h0 : T (seqCons x fun _ => x) = 0
  · have hq : ∀ ω, T (G.walkPath x ω) = 0 := fun ω =>
      hT.1 _ _ 0 h0 fun j hj => by
        have : j = 0 := by omega
        subst this
        rfl
    have h2 : (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) = fun _ => 0 := by
      funext ω
      simp [rwRepPayoff, hq ω]
    simp [Digraph.walkExp, h2]
  · have hx0 : ∀ p, T (seqCons x p) ≠ 0 := fun p hp =>
      h0 (hT.1 _ _ 0 hp fun j hj => by
        have : j = 0 := by omega
        subst this
        rfl)
    rw [G.rwRep_walkExp_step hdeg ζ hT.1 hTn x hx0]
    refine le_trans ?_ (le_max_right _ _)
    have hsum : ∑ i : Fin (G.deg x), G.walkExp (G.head x i) (rwRepPayoff ζ fun p => T (seqCons x p) - 1) ≤
        ∑ i : Fin (G.deg x), Wval G ζ K (G.head x i) :=
      Finset.sum_le_sum fun i _ => le_Wval G hc ζ hK hKu hC0 hC (admissible_tail hT x hx hx0) (G.head x i)
    have h3 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg (G.deg x) : (0 : ℝ) ≤ G.deg x))
    linarith

omit [DecidableEq V] in
theorem bellman (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {x : V} (hx : x ∈ K) {T : (ℕ → V) → ℕ} (hT : Admissible K T) :
    G.walkExp x (rwRepPayoff ζ T) ≤ max 0 (ζ x + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G ζ K (G.head x i)) := by
  refine le_of_tendsto (tendsto_walkExp_trunc G hc ζ hK hKu hC0 hC hT x) (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact bellman_bounded G hc ζ hK hKu hC0 hC hx (admissible_min hT (m + 1)) (fun p => min_le_right _ _)

omit [DecidableEq V] in
/-- `eq:bellmanvK`. -/
theorem Wval_le_bellman (hc : G.IsStronglyConnected) (ζ : V → ℝ) {K : Set V} (hK : K.Finite) (hKu : K ≠ Set.univ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |ζ v| ≤ C) {x : V} (hx : x ∈ K) :
    Wval G ζ K x ≤ max 0 (ζ x + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G ζ K (G.head x i)) :=
  csSup_le ⟨0, ⟨fun _ => 0, admissible_zero K, walkExp_zero G ζ x⟩⟩ fun _ ⟨_, hT, hr⟩ =>
    hr ▸ bellman G hc ζ hK hKu hC0 hC hx hT

end Payoff

end FiniteVolume
end LaplacianGrowth
