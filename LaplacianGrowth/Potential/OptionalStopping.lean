import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Doob's optional stopping theorem (`t.DOST`)

`chapter-discrete-potential-theory.tex`, statement lines 200-217, proof lines 220-232 (setting from line 150; the
recalled identity `E[M_{T∧n}] = E[M_0]` is the display at lines 188-192): `E[M_{T∧n}] = E[M_0]` for every `n`
(bounded optional stopping), then dominated convergence under (a), and under (b) dominated convergence for
`M_{T∧n} - M_0` with the bound `|M_{T∧n} - M_0| ≤ ∑_{k=1}^{T∧n} |M_k - M_{k-1}| ≤ KT` (lines 222-231).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth

section DOST

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} {T : Ω → ℕ∞}

/-- Book line 184, the increment identity: `M_{T∧(n+1)} - M_{T∧n} = (M_{n+1} - M_n) 1{T>n}`, pointwise, by cases on
`T ω ≤ n`. -/
theorem stoppedProcess_succ_sub (M : ℕ → Ω → ℝ) (T : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    stoppedProcess M T (n + 1) ω - stoppedProcess M T n ω =
      {ω | ((n : ℕ) : ℕ∞) < T ω}.indicator (M (n + 1) - M n) ω := by
  by_cases h : T ω ≤ (n : ℕ∞)
  · have h' : T ω ≤ ((n + 1 : ℕ) : ℕ∞) := h.trans (by exact_mod_cast Nat.le_succ n)
    rw [stoppedProcess_eq_of_ge h', stoppedProcess_eq_of_ge h, sub_self,
      Set.indicator_of_notMem (by simpa using h)]
  · rw [not_le] at h
    have h' : ((n + 1 : ℕ) : ℕ∞) ≤ T ω := by
      rw [Nat.cast_succ]
      exact Order.add_one_le_of_lt h
    rw [stoppedProcess_eq_of_le h', stoppedProcess_eq_of_le h.le,
      Set.indicator_of_mem (s := {ω | ((n : ℕ) : ℕ∞) < T ω}) h]
    rfl

/-- FILL (book line 182, the stopped process at time `0`): `M_{T∧0} = M_0`. -/
theorem stoppedProcess_zero_eq (M : ℕ → Ω → ℝ) (T : Ω → ℕ∞) : stoppedProcess M T 0 = M 0 :=
  funext fun _ => stoppedProcess_eq_of_le (by simp)

/-- Book lines 182-186: "If `(M_n)_{n≥0}` is a supermartingale and `T` is a stopping time, then `(M_{T∧n})_{n≥0}` is
also a supermartingale, because `M_{T∧(n+1)} - M_{T∧n} = (M_{n+1} - M_n) 1{T>n}` and the event `{T>n} = {T≤n}^c` is
`𝓕_n`-measurable." The increment identity is `stoppedProcess_succ_sub`; `{T > n} ∈ 𝓕_n` is
`IsStoppingTime.measurableSet_gt`; then `E[(M_{n+1} - M_n) 1{T>n} | 𝓕_n] = 1{T>n} E[M_{n+1} - M_n | 𝓕_n] ≤ 0` (the
`𝓕_n`-measurable indicator is pulled out, `condExp_indicator`). FILL: adaptedness and integrability of `M_{T∧n}`, by
induction on `n` with the same identity (`M_{T∧0} = M_0`, a sum of two such terms). -/
theorem supermartingale_stoppedProcess_of_increment (hM : Supermartingale M ℱ μ) (hT : IsStoppingTime ℱ T) :
    Supermartingale (stoppedProcess M T) ℱ μ := by
  have hrec : ∀ n : ℕ, stoppedProcess M T (n + 1) =
      stoppedProcess M T n + {ω | ((n : ℕ) : ℕ∞) < T ω}.indicator (M (n + 1) - M n) := fun n =>
    funext fun ω => by rw [Pi.add_apply, ← stoppedProcess_succ_sub]; ring
  have hint : ∀ n : ℕ, Integrable (M (n + 1) - M n) μ := fun n => (hM.2.2 _).sub (hM.2.2 _)
  have hS : ∀ n : ℕ, StronglyMeasurable[ℱ n] (stoppedProcess M T n) ∧ Integrable (stoppedProcess M T n) μ := by
    intro n
    induction n with
    | zero => rw [stoppedProcess_zero_eq]; exact ⟨hM.1 0, hM.2.2 0⟩
    | succ n ih =>
      rw [hrec n]
      have hs : MeasurableSet[ℱ (n + 1)] {ω | ((n : ℕ) : ℕ∞) < T ω} := ℱ.mono n.le_succ _ (hT.measurableSet_gt n)
      exact ⟨(ih.1.mono (ℱ.mono n.le_succ)).add
          (((hM.1 (n + 1)).sub ((hM.1 n).mono (ℱ.mono n.le_succ))).indicator hs),
        ih.2.add ((hint n).indicator (ℱ.le (n + 1) _ hs))⟩
  refine supermartingale_nat (fun n => (hS n).1) (fun n => (hS n).2) fun n => ?_
  have hs := hT.measurableSet_gt n
  rw [hrec n]
  filter_upwards [condExp_add (hS n).2 ((hint n).indicator (ℱ.le n _ hs)) (ℱ n), condExp_indicator (hint n) hs,
    condExp_sub (hM.2.2 (n + 1)) (hM.2.2 n) (ℱ n), hM.2.1 n (n + 1) n.le_succ] with ω h1 h2 h3 h4
  refine h1.le.trans ?_
  rw [Pi.add_apply, h2, condExp_of_stronglyMeasurable (ℱ.le n) (hS n).1 (hS n).2]
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  split_ifs
  · rw [h3, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le n) (hM.1 n) (hM.2.2 n)]
    linarith
  · rw [add_zero]

/-- Bounded optional stopping, the display of book lines 188-192: `E[M_{T∧n}] = E[M_0]` for every `n`, as printed at
lines 186-189: "If `(M_n)` is a martingale, then both `(M_n)` and `(-M_n)` are supermartingales, and hence" the display.
The stopped processes of `M` and `-M` are supermartingales (`supermartingale_stoppedProcess_of_increment`, lines
182-186), so `E[M_{T∧n}] ≤ E[M_{T∧0}] = E[M_0]` and `E[-M_{T∧n}] ≤ E[-M_0]`. -/
theorem dost_expectation_stopped (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫ ω, stoppedProcess M T n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have h1 := (supermartingale_stoppedProcess_of_increment hM.supermartingale hT).setIntegral_le
    (Nat.zero_le n) MeasurableSet.univ
  have h2 := (supermartingale_stoppedProcess_of_increment hM.neg.supermartingale hT).setIntegral_le
    (Nat.zero_le n) MeasurableSet.univ
  have e : stoppedProcess (-M) T = -stoppedProcess M T := rfl
  rw [e] at h2
  simp only [setIntegral_univ, Pi.neg_apply, integral_neg, stoppedProcess_zero_eq] at h1 h2
  linarith

omit [IsProbabilityMeasure μ] in
/-- FILL: `M_{T∧n}` is integrable (a martingale stopped at a bounded time). -/
theorem dost_integrable_stoppedProcess (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    Integrable (stoppedProcess M T n) μ :=
  hM.submartingale.integrable_stoppedValue ((isStoppingTime_const ℱ n).min hT)
    (N := n) fun _ => min_le_left _ _

theorem dost_tendsto_stopped {ω : Ω} (h : T ω ≠ ⊤) :
    Tendsto (fun n : ℕ => stoppedProcess M T n ω) atTop (𝓝 (stoppedValue M T ω)) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
  refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
  rw [stoppedProcess, stoppedValue, ← hk]
  rw [min_eq_right (WithTop.coe_le_coe.2 hn)]

/-- Case (a) of `t.DOST` (`chapter-discrete-potential-theory.tex` lines 220-222): dominated convergence with the
integrable bound `B` in `E[M_{T∧n}] = E[M_0]` (display 188-192) gives `E[M_T] = E[M_0]`. FILL: `M_T` is integrable,
since `|M_T| ≤ B` almost surely as the limit of `|M_{T∧n}|`. -/
theorem dost_of_bound (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T) (hfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (B : Ω → ℝ) (hB : Integrable B μ) (hbd : ∀ n, ∀ᵐ ω ∂μ, |stoppedProcess M T n ω| ≤ B ω) :
    Integrable (stoppedValue M T) μ ∧ ∫ ω, stoppedValue M T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have hint := dost_integrable_stoppedProcess hM hT
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => stoppedProcess M T n ω) atTop
      (𝓝 (stoppedValue M T ω)) := hfin.mono fun ω h => dost_tendsto_stopped h
  have hmeas : AEStronglyMeasurable (stoppedValue M T) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable) hlim
  have hle : ∀ᵐ ω ∂μ, |stoppedValue M T ω| ≤ B ω := by
    filter_upwards [ae_all_iff.2 hbd, hlim] with ω h1 h2
    exact le_of_tendsto h2.abs (Eventually.of_forall h1)
  refine ⟨hB.mono' hmeas (by simpa [Real.norm_eq_abs] using hle), ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence B (fun n => (hint n).aestronglyMeasurable)
    hB (fun n => (hbd n).mono fun ω h => by simpa [Real.norm_eq_abs] using h) hlim
  have hconst : (fun n : ℕ => ∫ ω, stoppedProcess M T n ω ∂μ) = fun _ => ∫ ω, M 0 ω ∂μ :=
    funext (dost_expectation_stopped hM hT)
  rw [hconst] at hconv
  exact tendsto_nhds_unique hconv tendsto_const_nhds

/-- Case (b), dominated convergence "used again" (book lines 221 and 230-231): if `|M_{T∧n} - M_0| ≤ B` with `B`
integrable, then `n → ∞` in `E[M_{T∧n} - M_0] = 0` (dominated convergence) gives `E[M_T - M_0] = 0`; `M_T` is
integrable as `M_0 + (M_T - M_0)` (FILL). -/
theorem dost_of_bound_sub (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T) (hfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (B : Ω → ℝ) (hB : Integrable B μ) (hbd : ∀ n, ∀ᵐ ω ∂μ, |stoppedProcess M T n ω - M 0 ω| ≤ B ω) :
    Integrable (stoppedValue M T) μ ∧ ∫ ω, stoppedValue M T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  have hM0 : Integrable (M 0) μ := hM.integrable 0
  have hint : ∀ n, Integrable (fun ω => stoppedProcess M T n ω - M 0 ω) μ :=
    fun n => (dost_integrable_stoppedProcess hM hT n).sub hM0
  -- `M_{T∧n} - M_0 → M_T - M_0` almost surely
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => stoppedProcess M T n ω - M 0 ω) atTop
      (𝓝 (stoppedValue M T ω - M 0 ω)) :=
    hfin.mono fun ω h => (dost_tendsto_stopped h).sub_const _
  have hmeas : AEStronglyMeasurable (fun ω => stoppedValue M T ω - M 0 ω) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hint n).aestronglyMeasurable) hlim
  have hle : ∀ᵐ ω ∂μ, |stoppedValue M T ω - M 0 ω| ≤ B ω := by
    filter_upwards [ae_all_iff.2 hbd, hlim] with ω h1 h2
    exact le_of_tendsto h2.abs (Eventually.of_forall h1)
  have hD : Integrable (fun ω => stoppedValue M T ω - M 0 ω) μ :=
    hB.mono' hmeas (by simpa [Real.norm_eq_abs] using hle)
  -- `E[M_{T∧n} - M_0] = 0` and dominated convergence
  have hconv := tendsto_integral_of_dominated_convergence B (fun n => (hint n).aestronglyMeasurable)
    hB (fun n => (hbd n).mono fun ω h => by simpa [Real.norm_eq_abs] using h) hlim
  have hzero : (fun n : ℕ => ∫ ω, (stoppedProcess M T n ω - M 0 ω) ∂μ) = fun _ => (0 : ℝ) := by
    funext n
    rw [integral_sub (dost_integrable_stoppedProcess hM hT n) hM0, dost_expectation_stopped hM hT n, sub_self]
  rw [hzero] at hconv
  have hT0 : ∫ ω, (stoppedValue M T ω - M 0 ω) ∂μ = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
  have hMT : Integrable (stoppedValue M T) μ := by
    have e : stoppedValue M T = fun ω => (stoppedValue M T ω - M 0 ω) + M 0 ω := by funext ω; ring
    rw [e]
    exact hD.add hM0
  refine ⟨hMT, ?_⟩
  rw [integral_sub hMT hM0] at hT0
  linarith

/-- The first inequality of the display at book lines 224-228: `|M_k - M_0| ≤ ∑_{j=1}^{k} |M_j - M_{j-1}|`
(telescoping and the triangle inequality). -/
theorem dost_sub_le_sum {ω : Ω} (k : ℕ) :
    |M k ω - M 0 ω| ≤ ∑ j ∈ Finset.Icc 1 k, |M j ω - M (j - 1) ω| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
    calc |M (k + 1) ω - M 0 ω| = |(M k ω - M 0 ω) + (M (k + 1) ω - M k ω)| := by ring_nf
      _ ≤ |M k ω - M 0 ω| + |M (k + 1) ω - M k ω| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- The second inequality of the display at book lines 224-228, before `T ∧ n ≤ T`: each of the `k` increments is at
most `K`, so `∑_{j=1}^{k} |M_j - M_{j-1}| ≤ K k`. -/
theorem dost_sum_le {K : ℝ} {ω : Ω} (hK : ∀ n, 1 ≤ n → |M n ω - M (n - 1) ω| ≤ K) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, |M j ω - M (j - 1) ω| ≤ K * k := by
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 k) (fun j => |M j ω - M (j - 1) ω|) K
    fun j hj => hK j (Finset.mem_Icc.1 hj).1
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  linarith

end DOST

/-- `t.DOST` (book statement lines 200-217, proof lines 220-232). "Recall that $\EE[M_{T\wedge n}-M_0]=0$"
(display 188-192, `dost_expectation_stopped`). Case (a) (221-222): dominated convergence with the bound `Z`
(`dost_of_bound`). Case (b) (222-231): `|M_{T∧n} - M_0| ≤ ∑_{k=1}^{T∧n} |M_k - M_{k-1}| ≤ KT` (`dost_sub_le_sum`,
`dost_sum_le`, then `T ∧ n ≤ T` and `K > 0`); `KT` is integrable (FILL: `T` is measurable and `E[T] < ∞`), and
dominated convergence is used again (`dost_of_bound_sub`). -/
theorem martingale_optionalStopping {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) (T : Ω → ℕ∞) (hM : Martingale M ℱ μ) (hT : IsStoppingTime ℱ T)
    (hfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hcond : (∃ Z : Ω → ℝ, Integrable Z μ ∧ ∀ n, ∀ᵐ ω ∂μ, |stoppedProcess M T n ω| ≤ Z ω) ∨
      ((∫⁻ ω, (T ω : ENNReal) ∂μ) < ⊤ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → |M n ω - M (n - 1) ω| ≤ K)) :
    Integrable (stoppedValue M T) μ ∧ ∫ ω, stoppedValue M T ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  rcases hcond with ⟨Z, hZ, hbd⟩ | ⟨hlt, K, hK0, hK⟩
  · -- case (a): dominated convergence
    exact dost_of_bound hM hT hfin Z hZ hbd
  · -- case (b): `KT` is integrable
    have hTm0 : Measurable T :=
      ENat.measurable_iff.2 fun n => (measurableSet_singleton (n : WithTop ℕ)).preimage hT.measurable'
    have hTm : AEMeasurable (fun ω => (T ω : ENNReal)) μ :=
      ((Measurable.of_discrete (f := fun x : ℕ∞ => (x : ENNReal))).comp hTm0).aemeasurable
    have hTi : Integrable (fun ω => ENNReal.toReal (T ω : ENNReal)) μ :=
      integrable_toReal_of_lintegral_ne_top hTm hlt.ne
    -- dominated convergence again, for `M_{T∧n} - M_0` with the bound `KT`
    refine dost_of_bound_sub hM hT hfin (fun ω => K * ENNReal.toReal (T ω : ENNReal)) (hTi.const_mul K)
      fun n => ?_
    filter_upwards [hfin, hK] with ω hω hKω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    have h1 : stoppedProcess M T n ω = M (min n t) ω := by
      rw [stoppedProcess, ← ht]
      rw [← WithTop.coe_min]
      rfl
    have h3 : ((min n t : ℕ) : ℝ) ≤ t := by exact_mod_cast min_le_right n t
    have h4 : ENNReal.toReal (T ω : ENNReal) = t := by
      rw [← ht]
      have : ((t : ℕ∞) : ENNReal).toReal = t := by simp
      exact this
    rw [h1, h4]
    -- `|M_{T∧n} - M_0| ≤ ∑_{k=1}^{T∧n} |M_k - M_{k-1}| ≤ K (T ∧ n) ≤ KT`
    calc |M (min n t) ω - M 0 ω| ≤ ∑ j ∈ Finset.Icc 1 (min n t), |M j ω - M (j - 1) ω| := dost_sub_le_sum _
      _ ≤ K * ((min n t : ℕ) : ℝ) := dost_sum_le hKω _
      _ ≤ K * t := mul_le_mul_of_nonneg_left h3 hK0.le

end LaplacianGrowth
