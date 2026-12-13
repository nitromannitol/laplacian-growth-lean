import LaplacianGrowth.Walk.FirstStepIntegral
import LaplacianGrowth.Divisible.Parallel
import LaplacianGrowth.Divisible.OdometerSup

/-!
# The random walk representation of the odometer (`t.rwrep`, `c.rwrep-infinite`)

`chapter-divisible-sandpile.tex`, lines 687-782: `l.recursion` (686-715), `t.rwrep` (statement 719-729, proof 731-762)
and `c.rwrep-infinite` (766-781).

The payoff of a path stopping time `T` is `B_T = ∑_{k < T} ζ(X_k)` with `ζ = (σ - 1) / deg`. Since `V` may be infinite and
`ζ` unbounded, the first-step identity is applied to the functional with `ζ` replaced by `ζ · 1_S`, where `S` is the finite
set of vertices within `n + 1` steps of the start, which a walk path does not leave before time `n + 1`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The payoff `B_T = ∑_{k < T} ζ(X_k)` of a path `p` stopped at `T p` (book `eq:walkpayoff`). -/
noncomputable def rwRepPayoff (ζ : V → ℝ) (T : (ℕ → V) → ℕ) (p : ℕ → V) : ℝ :=
  ∑ k ∈ Finset.range (T p), ζ (p k)

omit [DecidableEq V] in
theorem rwRep_ball_finite (x : V) (N : ℕ) : (G.ballOut x N).Finite := by
  refine ((Set.finite_Iic N).biUnion fun k _ => G.divThor_finite_reachesIn k x).subset ?_
  intro y ⟨k, hk, hy⟩
  exact Set.mem_biUnion (x := k) hk hy


omit [DecidableEq V] in
theorem rwRep_ball_mono {x y : V} (h : G.Adj x y) (n : ℕ) : G.ballOut y n ⊆ G.ballOut x (n + 1) := by
  rintro z ⟨k, hk, hz⟩
  exact ⟨k + 1, Nat.succ_le_succ hk, Digraph.ReachesIn.step h hz⟩

omit [DecidableEq V] in
/-- A walk path from `x` is at time `k` reachable from `x` in `k` steps (when no vertex is a sink). -/
theorem rwRep_reachesIn_walkPath (hdeg : ∀ v, 1 ≤ G.deg v) :
    ∀ (k : ℕ) (x : V) (ω : ℕ → ℝ), G.ReachesIn k x (G.walkPath x ω k) := by
  intro k
  induction k with
  | zero => intro x ω; exact Digraph.ReachesIn.refl x
  | succ k ih =>
    intro x ω
    have h : 0 < G.deg x := hdeg x
    rw [G.walk1_walkPath_eq x h ω]
    exact Digraph.ReachesIn.step ⟨_, rfl⟩ (ih _ _)

omit [DecidableEq V] in
theorem rwRep_walkPath_mem_ball (hdeg : ∀ v, 1 ≤ G.deg v) (x : V) (ω : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    G.walkPath x ω k ∈ G.ballOut x N :=
  ⟨k, hk, G.rwRep_reachesIn_walkPath hdeg k x ω⟩

section Measurability

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] in
/-- A path stopping time is measurable on the (discrete) path space. -/
theorem rwRep_measurable_stopping {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) : Measurable T := by
  refine measurable_to_countable' fun k => ?_
  have hcyl : ∀ q : Fin (k + 1) → V, MeasurableSet {p : ℕ → V | ∀ j : Fin (k + 1), p j = q j} := by
    intro q
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurable_pi_apply _ (measurableSet_singleton _)
  have : T ⁻¹' {k} = ⋃ q : Fin (k + 1) → V, ⋃ (_ : ∃ p, T p = k ∧ ∀ j : Fin (k + 1), p j = q j),
      {p : ℕ → V | ∀ j : Fin (k + 1), p j = q j} := by
    ext p'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨fun j => p' j, ⟨p', h, fun j => rfl⟩, fun j => rfl⟩
    · rintro ⟨q, ⟨p, hp, hpq⟩, hp'⟩
      refine hT p p' k hp fun j hj => ?_
      have h1 := hpq ⟨j, Nat.lt_succ_of_le hj⟩
      have h2 := hp' ⟨j, Nat.lt_succ_of_le hj⟩
      simp only at h1 h2
      rw [h1, h2]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hcyl q

omit [DecidableEq V] in
theorem rwRep_measurable_payoff (ζ : V → ℝ) {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) {N : ℕ}
    (hTN : ∀ p, T p ≤ N) : Measurable (rwRepPayoff ζ T) := by
  have hTm := rwRep_measurable_stopping hT
  have heq : rwRepPayoff ζ T = fun p => ∑ k ∈ Finset.range N, if k < T p then ζ (p k) else 0 := by
    funext p
    rw [← Finset.sum_filter]
    unfold rwRepPayoff
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    have := hTN p
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [heq]
  refine Finset.measurable_sum _ fun k _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const hTm)
    ((measurable_of_countable ζ).comp (measurable_pi_apply k)) measurable_const

end Measurability

omit [DecidableEq V] in
theorem rwRep_payoff_bound (ζ : V → ℝ) {C : ℝ} (hC : ∀ v, |ζ v| ≤ C) (T : (ℕ → V) → ℕ) {N : ℕ}
    (hTN : ∀ p, T p ≤ N) (p : ℕ → V) : |rwRepPayoff ζ T p| ≤ N * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (p 0))
  unfold rwRepPayoff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ C fun k _ => hC _).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTN p) hC0

section Integral

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] in
/-- FILL (`t.rwrep`, the Markov property at `65beea4` lines 736-744 and 754-760 needs an integrable payoff): truncating
`ζ` to a finite set `S` that the walk from `x` does not leave before time `N` does not change the payoff
of a stopping time bounded by `N`, and the payoff is bounded and measurable. -/
theorem rwRep_payoff_trunc (ζ : V → ℝ) {S : Set V} (hS : S.Finite) {T : (ℕ → V) → ℕ}
    (hT : IsPathStoppingTime T) {N : ℕ} (hTN : ∀ p, T p ≤ N) (x : V)
    (hx : ∀ ω k, k < N → G.walkPath x ω k ∈ S) :
    (∀ ω, rwRepPayoff ζ T (G.walkPath x ω) = rwRepPayoff (S.indicator ζ) T (G.walkPath x ω)) ∧
    Integrable (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) driverLaw := by
  have hpt : ∀ ω, rwRepPayoff ζ T (G.walkPath x ω) = rwRepPayoff (S.indicator ζ) T (G.walkPath x ω) := by
    intro ω
    unfold rwRepPayoff
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (Set.indicator_of_mem (hx ω k (lt_of_lt_of_le (Finset.mem_range.1 hk) (hTN _))) ζ).symm
  refine ⟨hpt, ?_⟩
  have hC : ∀ v, |S.indicator ζ v| ≤ ∑ z ∈ hS.toFinset, |ζ z| := by
    intro v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      exact Finset.single_le_sum (f := fun z => |ζ z|) (fun z _ => abs_nonneg _) (hS.mem_toFinset.2 hv)
    · rw [Set.indicator_of_notMem hv, abs_zero]
      exact Finset.sum_nonneg fun z _ => abs_nonneg _
  have hm : Measurable fun ω => rwRepPayoff (S.indicator ζ) T (G.walkPath x ω) :=
    (rwRep_measurable_payoff _ hT hTN).comp (measurable_walkPath G x)
  have hint : Integrable (fun ω => rwRepPayoff (S.indicator ζ) T (G.walkPath x ω)) driverLaw :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact rwRep_payoff_bound _ hC T hTN _)
  exact hint.congr (ae_of_all _ fun ω => (hpt ω).symm)

end Integral

section Step

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem rwRep_walkExp_const_add (y : V) (c : ℝ) (F : (ℕ → V) → ℝ)
    (hF : Integrable (fun ω => F (G.walkPath y ω)) driverLaw) :
    G.walkExp y (fun p => c + F p) = c + G.walkExp y F := by
  unfold walkExp
  rw [integral_add (integrable_const c) hF]
  simp

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The stopping time left after the first step. -/
theorem rwRep_isPathStoppingTime_tail {T : (ℕ → V) → ℕ} (hT : IsPathStoppingTime T) (x : V)
    (hx0 : ∀ p, T (seqCons x p) ≠ 0) : IsPathStoppingTime fun p => T (seqCons x p) - 1 := by
  intro p p' k hk hpp
  have hk0 : T (seqCons x p) - 1 = k := hk
  have hk' : T (seqCons x p) = k + 1 := by have := hx0 p; omega
  have h' : T (seqCons x p') = k + 1 := by
    refine hT _ _ (k + 1) hk' fun j hj => ?_
    cases j with
    | zero => rfl
    | succ j => exact hpp j (Nat.le_of_succ_le_succ hj)
  show T (seqCons x p') - 1 = k
  omega

omit [DecidableEq V] in
/-- `t.rwrep`, the Markov property at the first step (`65beea4` lines 736-744, 754-760): the first-step identity for the
payoff of a stopping time `T ≤ n + 1` that does not stop at the first step. FILL: `ζ` is first replaced by `ζ · 1_S` on
the finite set `S` of vertices within `n + 1` steps of `x` (`rwRep_payoff_trunc`), which does not change the payoff and
makes it bounded. -/
theorem rwRep_walkExp_step (hdeg : ∀ v, 1 ≤ G.deg v) (ζ : V → ℝ) {T : (ℕ → V) → ℕ}
    (hT : IsPathStoppingTime T) {n : ℕ} (hTn : ∀ p, T p ≤ n + 1) (x : V)
    (hx0 : ∀ p, T (seqCons x p) ≠ 0) :
    G.walkExp x (rwRepPayoff ζ T) = ζ x + (G.deg x : ℝ)⁻¹ *
      ∑ i : Fin (G.deg x), G.walkExp (G.head x i) (rwRepPayoff ζ fun p => T (seqCons x p) - 1) := by
  have hd : 0 < G.deg x := hdeg x
  have hT' := rwRep_isPathStoppingTime_tail hT x hx0
  have hT'n : ∀ p, T (seqCons x p) - 1 ≤ n := fun p => by have := hTn (seqCons x p); omega
  set S : Set V := G.ballOut x (n + 1) with hSdef
  have hS : S.Finite := G.rwRep_ball_finite x (n + 1)
  have hxS : ∀ ω k, k < n + 1 → G.walkPath x ω k ∈ S := fun ω k hk =>
    G.rwRep_walkPath_mem_ball hdeg x ω hk.le
  obtain ⟨hpt, -⟩ := G.rwRep_payoff_trunc ζ hS hT hTn x hxS
  have hF : Measurable (rwRepPayoff (S.indicator ζ) T) := rwRep_measurable_payoff _ hT hTn
  have hC : ∀ v, |S.indicator ζ v| ≤ ∑ z ∈ hS.toFinset, |ζ z| := by
    intro v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      exact Finset.single_le_sum (f := fun z => |ζ z|) (fun z _ => abs_nonneg _) (hS.mem_toFinset.2 hv)
    · rw [Set.indicator_of_notMem hv, abs_zero]
      exact Finset.sum_nonneg fun z _ => abs_nonneg _
  have h1 : G.walkExp x (rwRepPayoff ζ T) = G.walkExp x (rwRepPayoff (S.indicator ζ) T) := by
    unfold walkExp
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [h1, G.walkExp_firstStep x hd _ hF _ (rwRep_payoff_bound _ hC T hTn)]
  have h2 : ∀ i : Fin (G.deg x), G.walkExp (G.head x i) (fun p => rwRepPayoff (S.indicator ζ) T (seqCons x p)) =
      ζ x + G.walkExp (G.head x i) (rwRepPayoff ζ fun p => T (seqCons x p) - 1) := by
    intro i
    set y := G.head x i with hy
    have hyS : G.ballOut y n ⊆ S := G.rwRep_ball_mono ⟨i, rfl⟩ n
    obtain ⟨hpt', hint'⟩ := G.rwRep_payoff_trunc ζ (G.rwRep_ball_finite y n) hT' hT'n y
      (fun ω k hk => G.rwRep_walkPath_mem_ball hdeg y ω hk.le)
    rw [← rwRep_walkExp_const_add G y (ζ x) _ hint']
    unfold walkExp
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    set q := G.walkPath y ω with hq
    obtain ⟨m, hm⟩ : ∃ m, T (seqCons x q) = m + 1 := ⟨T (seqCons x q) - 1, by have := hx0 q; omega⟩
    simp only [rwRepPayoff]
    rw [hm, Finset.sum_range_succ', Nat.add_sub_cancel]
    have hxS' : x ∈ S := G.rwRep_mem_ball_self x _
    have h0 : seqCons x q 0 = x := rfl
    rw [h0, Set.indicator_of_mem hxS', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := lt_of_lt_of_le (Finset.mem_range.1 hk) (by have := hT'n q; simp only [hm, Nat.add_sub_cancel] at this; exact this)
    exact Set.indicator_of_mem (hyS (G.rwRep_walkPath_mem_ball hdeg y ω hk'.le)) ζ
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul]

end Step

section Main

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] in
/-- `t.rwrep`, induction step, the upper bound (book lines 736-749): a stopping time `T ≤ n + 1` either is `0` or, given `X_1`,
leaves a stopping time bounded by `n`; by the Markov property and the inductive hypothesis,
`E_x[𝖡_T] ≤ (ζ(x) + (1/deg x) ∑_{y∼x} w_n(y))_+ = U_{n+1}(x)` (`l.recursion`). -/
theorem rwRep_succ_le (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ)
    (ih : ∀ y : V, ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
      G.walkExp y (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) ≤ G.parallelOdometer σ n y)
    (x : V) (T : (ℕ → V) → ℕ) (hT : IsPathStoppingTime T) (hTn : ∀ p, T p ≤ n + 1) :
    G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) ≤ G.parallelOdometer σ (n + 1) x := by
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  have hd : 0 < G.deg x := hdeg x
  have hrec := G.parallelOdometer_succ_eq_posPart hdeg σ n x
  set a : ℝ := (∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i)) / G.deg x + (σ x - 1) / G.deg x
    with ha
  have hnn := G.parallelOdometer_nonneg σ (n + 1) x
  by_cases h0 : T (seqCons x fun _ => x) = 0
  · have hq : ∀ ω, T (G.walkPath x ω) = 0 := fun ω =>
      hT _ _ 0 h0 fun j hj => by
        have : j = 0 := by omega
        subst this
        rfl
    have : rwRepPayoff ζ T ∘ G.walkPath x = fun _ => 0 := by
      funext ω
      simp [rwRepPayoff, hq ω]
    unfold walkExp
    have h2 : (fun ω => rwRepPayoff ζ T (G.walkPath x ω)) = fun _ => 0 := this
    rw [h2]
    simpa using hnn
  · have hx0 : ∀ p, T (seqCons x p) ≠ 0 := fun p hp =>
      h0 (hT _ _ 0 hp fun j hj => by
        have : j = 0 := by omega
        subst this
        rfl)
    rw [G.rwRep_walkExp_step hdeg ζ hT hTn x hx0, hrec]
    refine le_trans ?_ (le_max_left _ _)
    have hsum : (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x),
        G.walkExp (G.head x i) (rwRepPayoff ζ fun p => T (seqCons x p) - 1) ≤
        (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        ih (G.head x i) _ (rwRep_isPathStoppingTime_tail hT x hx0)
          (fun p => by have := hTn (seqCons x p); show T (seqCons x p) - 1 ≤ n; omega))
        (by positivity)
    have heq : ζ x + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i) = a := by
      rw [ha, div_eq_inv_mul, add_comm]
    linarith


omit [DecidableEq V] in
/-- `t.rwrep`, induction step, the reverse inequality (book lines 751-761): if `U_{n+1}(x) = 0`, `T = 0` attains it; otherwise the
rule that takes one step and then follows an optimal `T_y ≤ n` from `X_1 = y` has expected payoff
`ζ(x) + (1/deg x) ∑_{y∼x} w_n(y) = U_{n+1}(x)` by the Markov property. -/
theorem rwRep_succ_attain (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ)
    (ih : ∀ y : V, ∃ T : (ℕ → V) → ℕ, IsPathStoppingTime T ∧ (∀ p, T p ≤ n) ∧
      G.walkExp y (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) = G.parallelOdometer σ n y) (x : V) :
    ∃ T : (ℕ → V) → ℕ, IsPathStoppingTime T ∧ (∀ p, T p ≤ n + 1) ∧
      G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) = G.parallelOdometer σ (n + 1) x := by
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  have hd : 0 < G.deg x := hdeg x
  have hrec := G.parallelOdometer_succ_eq_posPart hdeg σ n x
  set a : ℝ := (∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i)) / G.deg x + (σ x - 1) / G.deg x
    with ha
  choose Ts hTs_stop hTs_le hTs_eq using ih
  by_cases hneg : a ≤ 0
  · refine ⟨fun _ => 0, fun p p' k h _ => h, fun _ => Nat.zero_le _, ?_⟩
    have : rwRepPayoff ζ (fun _ => 0) = fun _ => 0 := by
      funext p
      simp [rwRepPayoff]
    rw [this, hrec, max_eq_right hneg]
    simp [walkExp]
  · push Not at hneg
    let T : (ℕ → V) → ℕ := fun p => 1 + Ts (p 1) (fun k => p (k + 1))
    have hTstop : IsPathStoppingTime T := by
      intro p p' k hk hpp
      have hk1 : 1 ≤ k := by
        have : T p = 1 + Ts (p 1) (fun k => p (k + 1)) := rfl
        omega
      have hp1 : p 1 = p' 1 := hpp 1 hk1
      have hTs : Ts (p 1) (fun k => p (k + 1)) = k - 1 := by
        have : T p = 1 + Ts (p 1) (fun k => p (k + 1)) := rfl
        omega
      have h2 := hTs_stop (p 1) _ _ (k - 1) hTs (fun j hj => hpp (j + 1) (by omega))
      show 1 + Ts (p' 1) (fun k => p' (k + 1)) = k
      rw [← hp1, h2]
      omega
    have hTle : ∀ p, T p ≤ n + 1 := fun p => by
      have := hTs_le (p 1) (fun k => p (k + 1))
      show 1 + Ts (p 1) (fun k => p (k + 1)) ≤ n + 1
      omega
    have hx0 : ∀ p, T (seqCons x p) ≠ 0 := fun p => by
      show 1 + Ts (seqCons x p 1) (fun k => seqCons x p (k + 1)) ≠ 0
      omega
    refine ⟨T, hTstop, hTle, ?_⟩
    rw [G.rwRep_walkExp_step hdeg ζ hTstop hTle x hx0, hrec, max_eq_left hneg.le, ha]
    have hT' : (fun p => T (seqCons x p) - 1) = fun p => Ts (p 0) p := by
      funext p
      show 1 + Ts (seqCons x p 1) (fun k => seqCons x p (k + 1)) - 1 = Ts (p 0) p
      simp only [Nat.add_sub_cancel_left]
      rfl
    have hw : ∀ i : Fin (G.deg x), G.walkExp (G.head x i) (rwRepPayoff ζ fun p => T (seqCons x p) - 1) =
        G.parallelOdometer σ n (G.head x i) := by
      intro i
      rw [← hTs_eq (G.head x i), hT']
      unfold walkExp
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [rwRepPayoff]
      rfl
    simp only [hw]
    rw [div_eq_inv_mul, add_comm]

omit [DecidableEq V] in
/-- `t.rwrep` for a digraph without sinks, once `V` carries the discrete measurable space. Induction on `n` (book lines 732-761):
the case `n = 0` with `T = 0` (line 734); the induction step, the upper bound (`rwRep_succ_le`, lines 736-749) and the
attained reverse inequality (`rwRep_succ_attain`, lines 751-761). -/
theorem rwRep_main (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ) : ∀ x : V,
    (∃ T : (ℕ → V) → ℕ, IsPathStoppingTime T ∧ (∀ p, T p ≤ n) ∧
      G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) = G.parallelOdometer σ n x) ∧
    ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
      G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) ≤ G.parallelOdometer σ n x := by
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  induction n with
  | zero =>
    intro x
    have hzero : ∀ T : (ℕ → V) → ℕ, (∀ p, T p ≤ 0) →
        G.walkExp x (rwRepPayoff ζ T) = G.parallelOdometer σ 0 x := by
      intro T hT
      have : rwRepPayoff ζ T = fun _ => 0 := by
        funext p
        simp [rwRepPayoff, Nat.le_zero.1 (hT p)]
      rw [this]
      simp [walkExp, parallelOdometer]
    refine ⟨⟨fun _ => 0, fun p p' k h _ => h, fun _ => le_rfl, hzero _ fun _ => le_rfl⟩, ?_⟩
    intro T _ hT
    exact (hzero T hT).le
  | succ n ih =>
    intro x
    exact ⟨rwRep_succ_attain G hdeg σ n (fun y => (ih y).1) x,
      fun T hT hTn => rwRep_succ_le G hdeg σ n (fun y => (ih y).2) x T hT hTn⟩

end Main

omit [DecidableEq V] in
/-- `t.rwrep` (line 719). -/
theorem parallelOdometer_eq_max_walkExp (hc : G.IsStronglyConnected)
    [Nontrivial V] (σ : V → ℝ) (x : V) (n : ℕ) :
    (∃ T : (ℕ → V) → ℕ, IsPathStoppingTime T ∧ (∀ p, T p ≤ n) ∧
      G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) = G.parallelOdometer σ n x) ∧
    ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
      G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) ≤ G.parallelOdometer σ n x := by
  -- the representation uses neither simplicity nor symmetry
  have hdeg : ∀ v, 1 ≤ G.deg v := one_le_deg_of_isStronglyConnected G hc
  haveI := countable_of_isStronglyConnected G hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact G.rwRep_main hdeg σ n x

omit [DecidableEq V] in
/-- `c.rwrep-infinite` (line 767). -/
theorem divOdometerInf_eq_iSup_walkExp (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Nontrivial V] (σ : V → ℝ) (x : V) :
    G.divOdometerInf σ x =
      ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T) (_ : ∃ n, ∀ p, T p ≤ n),
        ENNReal.ofReal (G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k))) := by
  rw [← G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ x, G.procOdometer_parallelProc]
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun T => iSup_le fun hT => iSup_le fun hb => ?_)
  · obtain ⟨T, hT, hTn, heq⟩ := (G.parallelOdometer_eq_max_walkExp hc σ x n).1
    exact le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le ⟨n, hTn⟩ (by rw [heq])))
  · obtain ⟨n, hn⟩ := hb
    exact (ENNReal.ofReal_le_ofReal ((G.parallelOdometer_eq_max_walkExp hc σ x n).2 T hT hn)).trans
      (le_iSup (fun k => ENNReal.ofReal (G.parallelOdometer σ k x)) n)

end LaplacianGrowth.Digraph
