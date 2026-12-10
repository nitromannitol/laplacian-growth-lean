import LaplacianGrowth.Growth.ExternalDLA.HighDimAncestral
import LaplacianGrowth.Growth.ExternalDLA.HighDimCapacity
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Conditional expectations, the count N_m, the sites x_0, ..., x_r and the conditional law of the new site (lines 921-1001)

The first sections of `HighDimSkeletonPotential`, moved unchanged; `LaplacianGrowth.Growth.ExternalDLA.HighDimSkeletonPotential` imports this module.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory ENNReal

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

namespace HighDimSkeletonPotential

open HighDimAncestral

/-! ### Conditional expectations: two facts the proof uses without comment -/

/-- FILL (lines 1004-1005, "to get `E[Y_{T_{2r}} | 𝓕_{T_r}] ≤ 1`"): a conditional expectation is at most a constant `c` as soon
as the integral of `f` over every event `s` of the sub-σ-algebra is at most `c P(s)`. -/
theorem condExp_le_const_of_setIntegral_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ)
    (h : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂μ ≤ c * μ.real s) : μ[f | m] ≤ᵐ[μ] fun _ => c := by
  have hsm : StronglyMeasurable[m] ((fun _ => c) - μ[f | m]) :=
    stronglyMeasurable_const.sub stronglyMeasurable_condExp
  have H : 0 ≤ᵐ[μ.trim hm] (fun _ => c) - μ[f | m] := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (((integrable_const c).sub integrable_condExp).trim hm hsm)
      fun s hs _ => ?_
    rw [← setIntegral_trim hm hsm hs, integral_sub' (integrable_const c).integrableOn integrable_condExp.integrableOn,
      sub_nonneg, setIntegral_condExp hm hf hs, setIntegral_const, smul_eq_mul, mul_comm]
    exact h s hs
  filter_upwards [ae_le_of_ae_le_trim H] with ω hω
  simpa [sub_nonneg] using hω

/-- FILL (lines 1002-1005, "we may sum the increments `Y_{m+1} - Y_m` over `T_r ≤ m < T_{2r}`, each of which has
conditional mean at most zero given `𝓕_m`"): let `τ, π` be stopping times with `π ≤ M`, and `(Y_m)` integrable with
`E[Y_{m+1} | 𝓕_m] ≤ Y_m` and `Y_m = 1` for `m ≤ τ`. Then `∫_s Y_π ≤ P(s)` for every event `s` of `𝓕_τ`: on `s`,
`Y_π = 1 + ∑_{m < M} 1{τ ≤ m < π} (Y_{m+1} - Y_m)`, and `s ∩ {τ ≤ m < π}` is an event of `𝓕_m`. -/
theorem setIntegral_stoppedValue_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {τ π : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (hπ : IsStoppingTime ℱ π)
    {Y : ℕ → Ω → ℝ} (hYi : ∀ m, Integrable (Y m) μ) (hsup : ∀ m, μ[Y (m + 1) | ℱ m] ≤ᵐ[μ] Y m)
    (h1 : ∀ (m : ℕ) ω, (m : ℕ∞) ≤ τ ω → Y m ω = 1) {M : ℕ} (hM : ∀ ω, π ω ≤ M) {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    ∫ ω in s, Y (π ω).toNat ω ∂μ ≤ μ.real s := by
  set B : ℕ → Set Ω := fun m => {ω | τ ω ≤ m} ∩ {ω | π ω ≤ m}ᶜ with hB
  have hBm : ∀ m, MeasurableSet[ℱ m] (s ∩ B m) := by
    intro m
    rw [hB, ← Set.inter_assoc]
    exact (hs.2 m).inter (hπ m).compl
  have hpt : ∀ ω, Y (π ω).toNat ω =
      1 + ∑ m ∈ Finset.range M, (B m).indicator (fun ω => Y (m + 1) ω - Y m ω) ω := by
    intro ω
    have hπfin : π ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top M) (hM ω)
    have hπp : π ω = ((π ω).toNat : ℕ∞) := (ENat.coe_toNat hπfin).symm
    have hpM : (π ω).toNat ≤ M := by
      have := hM ω
      rw [hπp] at this
      exact_mod_cast this
    have hterm : ∀ m ∈ Finset.range M, (B m).indicator (fun ω => Y (m + 1) ω - Y m ω) ω =
        if m < (π ω).toNat then Y (m + 1) ω - Y m ω else 0 := by
      intro m _
      by_cases hmp : m < (π ω).toNat
      · rw [if_pos hmp]
        by_cases hτm : τ ω ≤ m
        · refine Set.indicator_of_mem (show ω ∈ B m from ⟨hτm, fun hπm => ?_⟩) _
          have hπm' : π ω ≤ m := hπm
          rw [hπp] at hπm'
          have : (π ω).toNat ≤ m := by exact_mod_cast hπm'
          omega
        · rw [Set.indicator_of_notMem fun hmem => hτm hmem.1]
          have hlt : (m : ℕ∞) < τ ω := lt_of_not_ge hτm
          have hle : ((m + 1 : ℕ) : ℕ∞) ≤ τ ω := by
            push_cast
            exact Order.add_one_le_of_lt hlt
          rw [h1 m ω hlt.le, h1 (m + 1) ω hle, sub_self]
      · rw [if_neg hmp, Set.indicator_of_notMem]
        intro hmem
        apply hmem.2
        show π ω ≤ m
        rw [hπp]
        exact_mod_cast not_lt.1 hmp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (Finset.range M).filter (· < (π ω).toNat) = Finset.range (π ω).toNat by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range]
        omega,
      Finset.sum_range_sub (fun m => Y m ω), h1 0 ω (by simp)]
    ring
  have hfun : (fun ω => Y (π ω).toNat ω) =
      fun ω => 1 + ∑ m ∈ Finset.range M, (B m).indicator (fun ω => Y (m + 1) ω - Y m ω) ω := funext hpt
  have hBmeas : ∀ m, MeasurableSet (B m) := fun m =>
    (ℱ.le m _ (hτ m)).inter (ℱ.le m _ (hπ m)).compl
  have hint : ∀ m ∈ Finset.range M, Integrable (fun ω => (B m).indicator (fun ω => Y (m + 1) ω - Y m ω) ω)
      (μ.restrict s) := fun m _ => (((hYi (m + 1)).sub (hYi m)).indicator (hBmeas m)).restrict
  rw [hfun, integral_add (integrable_const 1) (integrable_finsetSum _ hint), integral_finsetSum _ hint,
    setIntegral_const, smul_eq_mul, mul_one]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun m _ => ?_)
  rw [setIntegral_indicator (hBmeas m), integral_sub (hYi (m + 1)).integrableOn (hYi m).integrableOn, sub_nonpos,
    ← setIntegral_condExp (ℱ.le m) (hYi (m + 1)) (hBm m)]
  exact setIntegral_mono_ae integrable_condExp.integrableOn (hYi m).integrableOn (hsup m)

/-! ### The count `N_m` and the process `Y_m` (lines 979-983 and 1001), pathwise -/

/-- The book's `N_m` (lines 979-983) along a sequence of sites `z` (the sites `Z_m` of one outcome), for a path
`v = (v_0, …, v_r)` and the time `T = T_r`: `N_m = 0` for `m ≤ T_r`, and for `m ≥ T_r`, `N_{m+1} = N_m + 1` if
`N_m < r` and `z_{m+1} = v_{N_m + 1}`, `N_{m+1} = N_m` otherwise. So `N_m` counts how many of the sites
`v_1, v_2, …` have been added, in this order, by time `m`. -/
noncomputable def orderedCount (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ) (T : ℕ∞) (z : ℕ → Fin d → ℤ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if T ≤ m ∧ orderedCount r v T z m < r ∧ z (m + 1) = v (Fin.ofNat (r + 1) (orderedCount r v T z m + 1)) then
      orderedCount r v T z m + 1
    else orderedCount r v T z m

/-- The book's `Y_m = exp(λ N_m - θ Ψ_m)` (line 1001) along a sequence of clusters `A` and sites `z` (one outcome),
with `N_m` the count `orderedCount` for `T = T_r` and `Ψ_m` the potential `skeletonPotential`. -/
noncomputable def skeletonY (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ) (lam θ : ℝ) (A : ℕ → Finset (Fin d → ℤ))
    (z : ℕ → Fin d → ℤ) (m : ℕ) : ℝ :=
  Real.exp (lam * orderedCount r v (maxNormTime A r) z m - θ * skeletonPotential A r m)

/-- The factor `e^{λ(N_{m+1} - N_m)}` (line 985) as a function of the new site `w = z_{m+1}`: `e^λ` if `T_r ≤ m`,
`N_m < r` and `w = v_{N_m + 1}`, and `1` otherwise. -/
noncomputable def countFactor (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ) (lam : ℝ) (A : ℕ → Finset (Fin d → ℤ))
    (z : ℕ → Fin d → ℤ) (m : ℕ) (w : Fin d → ℤ) : ℝ :=
  if maxNormTime A r ≤ m ∧ orderedCount r v (maxNormTime A r) z m < r ∧
      w = v (Fin.ofNat (r + 1) (orderedCount r v (maxNormTime A r) z m + 1)) then Real.exp lam
  else 1

/-- The increment `ξ_m = 2d ∑_i 𝒢(x_i - Z_{m+1})` of `Ψ` (lines 964-965) as a function of the new site `w`: for `m ≥ T_r`,
`2d ∑_{i=0}^r 𝒢(x_i - w)` with `x_0, …, x_r` the sites `zdSkeleton` of `𝒳_{T_r}`, and `0` for `m < T_r`. -/
noncomputable def skeletonIncrement (r : ℕ) (A : ℕ → Finset (Fin d → ℤ)) (m : ℕ) (w : Fin d → ℤ) : ℝ :=
  if maxNormTime A r ≤ m then
    2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (zdSkeleton (A (maxNormTime A r).toNat : Set (Fin d → ℤ)) r i - w)
  else 0

section Pathwise

variable {r : ℕ} {v : Fin (r + 1) → Fin d → ℤ} {T : ℕ∞} {z : ℕ → Fin d → ℤ}

theorem orderedCount_succ (m : ℕ) : orderedCount r v T z (m + 1) =
    if T ≤ m ∧ orderedCount r v T z m < r ∧ z (m + 1) = v (Fin.ofNat (r + 1) (orderedCount r v T z m + 1)) then
      orderedCount r v T z m + 1
    else orderedCount r v T z m := rfl

/-- `N_m ≤ N_{m+1}`. -/
theorem orderedCount_le_succ (m : ℕ) : orderedCount r v T z m ≤ orderedCount r v T z (m + 1) := by
  rw [orderedCount_succ]
  split_ifs <;> omega

theorem orderedCount_mono : Monotone (orderedCount r v T z) :=
  monotone_nat_of_le_succ orderedCount_le_succ

/-- `N_m ≤ r` (lines 982-983: `N_m` counts sites among `v_1, …, v_r`). -/
theorem orderedCount_le (m : ℕ) : orderedCount r v T z m ≤ r := by
  induction m with
  | zero => exact Nat.zero_le r
  | succ m ih =>
    rw [orderedCount_succ]
    split_ifs with hc
    · exact hc.2.1
    · exact ih

/-- `N_m = 0` for `m ≤ T_r` (`N_{T_r} = 0`, line 980). -/
theorem orderedCount_eq_zero {m : ℕ} (hm : (m : ℕ∞) ≤ T) : orderedCount r v T z m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : (m : ℕ∞) < T := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hm
    rw [orderedCount_succ, if_neg fun hc => absurd hc.1 (not_le.2 hlt), ih hlt.le]

/-- `e^{λ N_{m+1}} = e^{λ N_m} e^{λ(N_{m+1} - N_m)}`, the factor read off the new site (line 985). -/
theorem exp_orderedCount_succ (lam : ℝ) (A : ℕ → Finset (Fin d → ℤ)) (m : ℕ) :
    Real.exp (lam * orderedCount r v (maxNormTime A r) z (m + 1)) =
      Real.exp (lam * orderedCount r v (maxNormTime A r) z m) * countFactor r v lam A z m (z (m + 1)) := by
  rw [orderedCount_succ, countFactor]
  split_ifs with hc
  · push_cast
    rw [mul_add, mul_one, Real.exp_add]
  · rw [mul_one]

/-- The count is determined by the times `T` up to `m - 1` and the sites `z_1, …, z_m`. -/
theorem orderedCount_congr {T' : ℕ∞} {z' : ℕ → Fin d → ℤ} {m : ℕ} (hT : ∀ k < m, (T ≤ k ↔ T' ≤ k))
    (hz : ∀ k, 1 ≤ k → k ≤ m → z k = z' k) : orderedCount r v T z m = orderedCount r v T' z' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k hk => hT k (by omega)) fun k hk1 hk2 => hz k hk1 (by omega)
    rw [orderedCount_succ, orderedCount_succ, ih', hz (m + 1) (by omega) le_rfl]
    simp only [hT m (Nat.lt_succ_self m)]

/-- Lines 1015-1016: if the sites `v_1, …, v_r` are added at times `t_1 < ⋯ < t_r` with `T_r < t_1` and `t_r ≤ T'`,
then `N_{T'} = r`. By induction, `N_{t_i} ≥ i`: at time `t_i - 1 ≥ T_r` either `N` has already reached `i`, or it equals
`i - 1` and the site added at time `t_i` is `v_i`. -/
theorem orderedCount_eq_of_times (hr : 1 ≤ r) {t : Fin r → ℕ} (ht : StrictMono t) (hTt : ∀ i, T < t i)
    (hz : ∀ i, z (t i) = v i.succ) {T' : ℕ} (htT' : ∀ i, t i ≤ T') : orderedCount r v T z T' = r := by
  have key : ∀ (k : ℕ) (hk : k < r), k + 1 ≤ orderedCount r v T z (t ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨m, hm⟩ : ∃ m, t ⟨0, hk⟩ = m + 1 := ⟨t ⟨0, hk⟩ - 1, by
        have := hTt ⟨0, hk⟩
        have h0 : (0 : ℕ∞) < t ⟨0, hk⟩ := lt_of_le_of_lt (by simp) this
        have : 0 < t ⟨0, hk⟩ := by exact_mod_cast h0
        omega⟩
      rw [hm, orderedCount_succ]
      split_ifs with hc
      · omega
      · by_contra hlt'
        apply hc
        have h0 : orderedCount r v T z m = 0 := by omega
        have hTm : T ≤ m := by
          have := hTt ⟨0, hk⟩
          rw [hm] at this
          exact Order.le_of_lt_add_one (by exact_mod_cast this)
        refine ⟨hTm, by omega, ?_⟩
        rw [h0, ← hm, hz ⟨0, hk⟩]
        congr 1
        ext
        simp [Nat.mod_eq_of_lt (show 1 < r + 1 by omega)]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : t ⟨k, by omega⟩ < t ⟨k + 1, hk⟩ := ht (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
      obtain ⟨m, hm⟩ : ∃ m, t ⟨k + 1, hk⟩ = m + 1 := ⟨t ⟨k + 1, hk⟩ - 1, by omega⟩
      have hkm : k + 1 ≤ orderedCount r v T z m :=
        hprev.trans (orderedCount_mono (show t ⟨k, by omega⟩ ≤ m by omega))
      rw [hm, orderedCount_succ]
      split_ifs with hc
      · omega
      · by_contra hlt'
        apply hc
        have heq : orderedCount r v T z m = k + 1 := by omega
        have hTm : T ≤ m := by
          have := hTt ⟨k + 1, hk⟩
          rw [hm] at this
          exact Order.le_of_lt_add_one (by exact_mod_cast this)
        refine ⟨hTm, by omega, ?_⟩
        rw [heq, ← hm, hz ⟨k + 1, hk⟩]
        congr 1
        ext
        simp [Nat.mod_eq_of_lt (show k + 1 + 1 < r + 1 by omega)]
  have hlast := key (r - 1) (by omega)
  have hle := orderedCount_le (v := v) (T := T) (z := z) T'
  have hmono := orderedCount_mono (v := v) (T := T) (z := z) (htT' ⟨r - 1, by omega⟩)
  omega

end Pathwise

/-! ### The sites `x_0, …, x_r` and the increments of `Ψ` (lines 921-931 and 964-973) -/

section Growth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- Lines 921-924: at time `T_r` the connected set `𝒳_{T_r}` contains `0` and a site `u` of maximum norm `r`, so, as in
the proof of `p.hd-capacity-diameter` (`HighDimCapacity.exists_coord_eq_of_isZdConnected`), it contains sites
`x_0, …, x_r` with `(x_i)_k = ± i` for one coordinate `k` and one sign: `k` is a coordinate with `|u_k| = r`, and the
sign is that of `u_k`. -/
theorem exists_isZdSkeleton (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) :
    ∃ x, IsZdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r x := by
  obtain ⟨⟨u, hu, hur⟩, -⟩ := exists_supNormZ_eq_maxNormTime (maxNormTime_ne_top h ω r)
  have hconn := h.isZdConnected (maxNormTime (fun n => X n ω) r).toNat ω
  have h0 := h.zero_mem (maxNormTime (fun n => X n ω) r).toNat ω
  obtain ⟨k, hk⟩ : ∃ k, |u k| = r := by
    by_contra hne
    have hne' : ∀ i, |u i| ≠ r := fun i hi => hne ⟨i, hi⟩
    have hle : Digraph.supNormZ u ≤ r - 1 := Digraph.supNormZ_le_iff.2 fun i => by
      have h1 : |u i| ≤ (r : ℤ) := Digraph.supNormZ_le_iff.1 hur.le i
      have h2 := hne' i
      have h3 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      rw [h3]
      omega
    omega
  have hsites : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i : ℕ, i ≤ r →
      ∃ y ∈ (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)), y k = s * i := by
    rcases le_or_gt 0 (u k) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hk
      refine ⟨1, Or.inl rfl, fun i hi => ?_⟩
      exact HighDimCapacity.exists_coord_eq_of_isZdConnected hconn k (Finset.mem_coe.2 h0) (Finset.mem_coe.2 hu)
        (by show (0 : ℤ) ≤ 1 * (i : ℤ); omega) (by omega)
    · rw [abs_of_neg hneg] at hk
      refine ⟨-1, Or.inr rfl, fun i hi => ?_⟩
      exact HighDimCapacity.exists_coord_eq_of_isZdConnected hconn k (Finset.mem_coe.2 hu) (Finset.mem_coe.2 h0)
        (by omega) (by show -1 * (i : ℤ) ≤ (0 : ℤ); omega)
  obtain ⟨s, hs, hex⟩ := hsites
  choose! x hxA hxk using hex
  exact ⟨x, hxA, k, s, hs, hxk⟩

/-- Lines 924-926: the fixed rule `zdSkeleton` picks sites `x_0, …, x_r` of `𝒳_{T_r}` with `(x_i)_k = ± i`. -/
theorem isZdSkeleton_zdSkeleton (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) :
    IsZdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r
      (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r) :=
  zdSkeleton_spec (exists_isZdSkeleton h ω hr)

/-- Lines 964-965: `Ψ_{m+1} = Ψ_m + ξ_m` with `ξ_m = 2d ∑_i 𝒢(x_i - Z_{m+1})` for `m ≥ T_r` (the new site `Z_{m+1}` is
not in `𝒳_m`), and `Ψ_{m+1} = Ψ_m = 0`, `ξ_m = 0` for `m < T_r` (the convention of lines 999-1000). -/
theorem skeletonPotential_succ (h : IsGrowthProcess μ X Z) (ω : Ω) (r m : ℕ) :
    skeletonPotential (fun n => X n ω) r (m + 1) =
      skeletonPotential (fun n => X n ω) r m + skeletonIncrement r (fun n => X n ω) m (Z (m + 1) ω) := by
  have hT := maxNormTime_ne_top h ω r
  by_cases hTm : maxNormTime (fun n => X n ω) r ≤ m
  · have hTm' : (maxNormTime (fun n => X n ω) r).toNat ≤ m := by
      have h1 := hTm
      rw [← ENat.coe_toNat hT] at h1
      exact_mod_cast h1
    have hnot : Z (m + 1) ω ∉ X m ω := (h.Z_mem_outerBoundary m ω).1
    have hsub : X (maxNormTime (fun n => X n ω) r).toNat ω ⊆ X m ω := h.monotone_X ω hTm'
    have hsdiff : X (m + 1) ω \ X (maxNormTime (fun n => X n ω) r).toNat ω =
        insert (Z (m + 1) ω) (X m ω \ X (maxNormTime (fun n => X n ω) r).toNat ω) := by
      rw [h.X_succ m ω, Finset.insert_sdiff_of_notMem _ fun hmem => hnot (hsub hmem)]
    have hnot' : Z (m + 1) ω ∉ X m ω \ X (maxNormTime (fun n => X n ω) r).toNat ω :=
      fun hmem => hnot (Finset.mem_sdiff.1 hmem).1
    show 2 * (d : ℝ) * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ X (m + 1) ω \ X (maxNormTime (fun n => X n ω) r).toNat ω,
        zdGreen d (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r i - y) =
      2 * (d : ℝ) * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ X m ω \ X (maxNormTime (fun n => X n ω) r).toNat ω,
        zdGreen d (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r i - y) +
      skeletonIncrement r (fun n => X n ω) m (Z (m + 1) ω)
    rw [skeletonIncrement, if_pos hTm, hsdiff, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_insert hnot').trans (add_comm _ _)
  · have hlt : (m : ℕ∞) < maxNormTime (fun n => X n ω) r := not_le.1 hTm
    have hle : m + 1 ≤ (maxNormTime (fun n => X n ω) r).toNat := by
      rw [← ENat.coe_toNat hT] at hlt
      have : m < (maxNormTime (fun n => X n ω) r).toNat := by exact_mod_cast hlt
      omega
    rw [skeletonPotential_eq_zero (h.monotone_X ω) hle, skeletonPotential_eq_zero (h.monotone_X ω) (by omega),
      skeletonIncrement, if_neg hTm, add_zero]

/-- `Ψ_m ≥ 0`, since `𝒢 ≥ 0`. -/
theorem skeletonPotential_nonneg (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) (A : ℕ → Finset (Fin d → ℤ)) (r m : ℕ) :
    0 ≤ skeletonPotential A r m := by
  unfold skeletonPotential
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ => hG _)

/-- Line 968, `0 ≤ ξ_m`, since `𝒢 ≥ 0`. -/
theorem skeletonIncrement_nonneg (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) (r : ℕ) (A : ℕ → Finset (Fin d → ℤ))
    (m : ℕ) (w : Fin d → ℤ) : 0 ≤ skeletonIncrement r A m w := by
  unfold skeletonIncrement
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hG _)
  · exact le_rfl

/-- Line 968, `ξ_m ≤ C_1`, by `eq:hd-skeleton-sum` (the hypothesis `hsum`, the conclusion of `hd_skeleton_sum` for
`d ≥ 4`) at the sites `x_0, …, x_r` of `isZdSkeleton_zdSkeleton`. -/
theorem skeletonIncrement_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁)
    (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (w : Fin d → ℤ) :
    skeletonIncrement r (fun n => X n ω) m w ≤ C₁ := by
  unfold skeletonIncrement
  split_ifs
  · obtain ⟨-, k, s, hs, hk⟩ := isZdSkeleton_zdSkeleton h ω hr
    exact hsum r _ k 0 s hs (fun i hi => by rw [hk i hi, zero_add]) w
  · exact hC₁

/-! ### Functions of `𝒳_0, …, 𝒳_m` are `𝓕_m`-measurable (FILL) -/

omit [MeasurableSpace Ω] in
/-- FILL: a function of the outcome that depends only on `𝒳_0, …, 𝒳_m` is `𝓕_m`-measurable. It factors through the map
`ω ↦ (𝒳_0, …, 𝒳_m)` into a countable space, which is `𝓕_m`-measurable. -/
theorem measurable_growthSigma_of_agree {β : Type*} [MeasurableSpace β] (X : ℕ → Ω → Finset (Fin d → ℤ)) {m : ℕ}
    {f : Ω → β} (hf : ∀ ω ω', (∀ k ≤ m, X k ω = X k ω') → f ω = f ω') : Measurable[growthSigma X m] f := by
  set Φ : Ω → Fin (m + 1) → Finset (Fin d → ℤ) := fun ω k => X k ω with hΦ
  have hΦm : Measurable[growthSigma X m] Φ :=
    @measurable_pi_lambda _ _ _ (growthSigma X m) _ Φ fun k => measurable_growthSigma X (Nat.lt_succ_iff.1 k.2)
  intro s _
  have hpre : f ⁻¹' s = Φ ⁻¹' (Φ '' (f ⁻¹' s)) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', hΦω⟩
    have heq : f ω' = f ω := hf ω' ω fun k hk => congrFun hΦω ⟨k, Nat.lt_succ_of_le hk⟩
    show f ω ∈ s
    rw [← heq]
    exact hω'
  rw [hpre]
  exact hΦm (Set.to_countable _).measurableSet

/-- `T_r ≤ k` exactly when one of `𝒳_0, …, 𝒳_k` contains a site of maximum norm `r` (lines 873-874). -/
theorem maxNormTime_le_iff {A : ℕ → Finset (Fin d → ℤ)} {r k : ℕ} :
    maxNormTime A r ≤ k ↔ ∃ j ≤ k, ∃ x ∈ A j, Digraph.supNormZ x = r := by
  constructor
  · intro hle
    have hne : maxNormTime A r ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top k) hle
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain {B : Finset (Fin d → ℤ) | ∃ x ∈ B, Digraph.supNormZ x = r} A hne
    refine ⟨j, ?_, hj⟩
    have : (j : ℕ∞) ≤ k := by rw [← hjeq]; exact hle
    exact_mod_cast this
  · rintro ⟨j, hj, hmem⟩
    exact (maxNormTime_le hmem).trans (by exact_mod_cast hj)

section Agree

variable {m : ℕ} {ω ω' : Ω}

/-- The site added at time `k ≥ 1` is the site of `𝒳_k` outside `𝒳_{k-1}`, so it is determined by `𝒳_{k-1}`, `𝒳_k`. -/
theorem Z_eq_of_agree (h : IsGrowthProcess μ X Z) (hag : ∀ k ≤ m, X k ω = X k ω') {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) : Z k ω = Z k ω' := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : Z (j + 1) ω ∈ X (j + 1) ω' := by
    rw [← hag (j + 1) hkm]
    exact Z_succ_mem_X h j ω
  rw [h.X_succ j ω', Finset.mem_insert] at h1
  rcases h1 with h1 | h1
  · exact h1
  · have h2 : Z (j + 1) ω ∈ X j ω := by
      rw [hag j (by omega)]
      exact h1
    exact absurd h2 (h.Z_mem_outerBoundary j ω).1

omit [MeasurableSpace Ω] in
/-- The event `{T_r ≤ k}` is determined by `𝒳_0, …, 𝒳_k`. -/
theorem maxNormTime_le_iff_of_agree (hag : ∀ k ≤ m, X k ω = X k ω') (r : ℕ) {k : ℕ} (hk : k ≤ m) :
    maxNormTime (fun n => X n ω) r ≤ k ↔ maxNormTime (fun n => X n ω') r ≤ k := by
  rw [maxNormTime_le_iff, maxNormTime_le_iff]
  constructor
  · rintro ⟨j, hj, x, hx, hxr⟩
    have hx' : x ∈ X j ω' := by
      rw [← hag j (hj.trans hk)]
      exact hx
    exact ⟨j, hj, x, hx', hxr⟩
  · rintro ⟨j, hj, x, hx, hxr⟩
    have hx' : x ∈ X j ω := by
      rw [hag j (hj.trans hk)]
      exact hx
    exact ⟨j, hj, x, hx', hxr⟩

omit [MeasurableSpace Ω] in
/-- On `{T_r ≤ m}` the time `T_r` is determined by `𝒳_0, …, 𝒳_m`. -/
theorem maxNormTime_eq_of_agree (hag : ∀ k ≤ m, X k ω = X k ω') {r : ℕ}
    (hT : maxNormTime (fun n => X n ω) r ≤ m) :
    maxNormTime (fun n => X n ω') r = maxNormTime (fun n => X n ω) r := by
  have hne : maxNormTime (fun n => X n ω) r ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top m) hT
  obtain ⟨j, -, hjeq⟩ :=
    Digraph.hitT_attain {B : Finset (Fin d → ℤ) | ∃ x ∈ B, Digraph.supNormZ x = r} (fun n => X n ω) hne
  have hjeq' : maxNormTime (fun n => X n ω) r = j := hjeq
  have hjm : j ≤ m := by
    rw [hjeq'] at hT
    exact_mod_cast hT
  have h' := (Digraph.hitT_eq_nat_iff _ (fun n => X n ω) j).1 hjeq
  rw [hjeq']
  refine (Digraph.hitT_eq_nat_iff _ (fun n => X n ω') j).2 ⟨?_, fun i hi => ?_⟩
  · show X j ω' ∈ {B : Finset (Fin d → ℤ) | ∃ x ∈ B, Digraph.supNormZ x = r}
    rw [← hag j hjm]
    exact h'.1
  · show X i ω' ∉ {B : Finset (Fin d → ℤ) | ∃ x ∈ B, Digraph.supNormZ x = r}
    rw [← hag i (by omega)]
    exact h'.2 i hi

/-- `N_k`, `k ≤ m`, is determined by `𝒳_0, …, 𝒳_m`. -/
theorem orderedCount_eq_of_agree (h : IsGrowthProcess μ X Z) (hag : ∀ k ≤ m, X k ω = X k ω') (r : ℕ)
    (v : Fin (r + 1) → Fin d → ℤ) {k : ℕ} (hk : k ≤ m) :
    orderedCount r v (maxNormTime (fun n => X n ω) r) (fun n => Z n ω) k =
      orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω') k :=
  orderedCount_congr (fun j hj => maxNormTime_le_iff_of_agree hag r (by omega))
    fun j hj1 hjk => Z_eq_of_agree h hag hj1 (hjk.trans hk)

/-- The factor `e^{λ(N_{m+1} - N_m)}`, as a function of the new site, is determined by `𝒳_0, …, 𝒳_m`. -/
theorem countFactor_eq_of_agree (h : IsGrowthProcess μ X Z) (hag : ∀ k ≤ m, X k ω = X k ω') (r : ℕ)
    (v : Fin (r + 1) → Fin d → ℤ) (lam : ℝ) (w : Fin d → ℤ) :
    countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w =
      countFactor r v lam (fun n => X n ω') (fun n => Z n ω') m w := by
  unfold countFactor
  rw [orderedCount_eq_of_agree h hag r v le_rfl]
  simp only [maxNormTime_le_iff_of_agree hag r le_rfl]

omit [MeasurableSpace Ω] in
/-- The increment `ξ_m`, as a function of the new site, is determined by `𝒳_0, …, 𝒳_m`: so are the event
`{T_r ≤ m}` and, on it, `𝒳_{T_r}` and the sites `x_i` (lines 924-926). -/
theorem skeletonIncrement_eq_of_agree (hag : ∀ k ≤ m, X k ω = X k ω') (r : ℕ) (w : Fin d → ℤ) :
    skeletonIncrement r (fun n => X n ω) m w = skeletonIncrement r (fun n => X n ω') m w := by
  unfold skeletonIncrement
  by_cases hT : maxNormTime (fun n => X n ω) r ≤ m
  · have hT' := (maxNormTime_le_iff_of_agree hag r le_rfl).1 hT
    have heq := maxNormTime_eq_of_agree hag hT
    have hne : maxNormTime (fun n => X n ω) r ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top m) hT
    have hle : (maxNormTime (fun n => X n ω) r).toNat ≤ m := by
      have h1 := hT
      rw [← ENat.coe_toNat hne] at h1
      exact_mod_cast h1
    rw [if_pos hT, if_pos hT', heq]
    show 2 * (d : ℝ) * ∑ i ∈ Finset.range (r + 1),
        zdGreen d (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r i - w) =
      2 * (d : ℝ) * ∑ i ∈ Finset.range (r + 1),
        zdGreen d (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω' : Set (Fin d → ℤ)) r i - w)
    rw [hag _ hle]
  · have hT' : ¬ maxNormTime (fun n => X n ω') r ≤ m := fun h' =>
      hT ((maxNormTime_le_iff_of_agree hag r le_rfl).2 h')
    rw [if_neg hT, if_neg hT']

/-- `Ψ_m` is determined by `𝒳_0, …, 𝒳_m`: it is the sum of the increments `ξ_k`, `k < m`. -/
theorem skeletonPotential_eq_of_agree (h : IsGrowthProcess μ X Z) (r : ℕ) :
    ∀ {m : ℕ}, (∀ k ≤ m, X k ω = X k ω') →
      skeletonPotential (fun n => X n ω) r m = skeletonPotential (fun n => X n ω') r m
  | 0, _ => by
    rw [skeletonPotential_eq_zero (h.monotone_X ω) (Nat.zero_le _),
      skeletonPotential_eq_zero (h.monotone_X ω') (Nat.zero_le _)]
  | m + 1, hag => by
    have hag' : ∀ k ≤ m, X k ω = X k ω' := fun k hk => hag k (Nat.le_succ_of_le hk)
    rw [skeletonPotential_succ h ω r m, skeletonPotential_succ h ω' r m, skeletonPotential_eq_of_agree h r hag',
      skeletonIncrement_eq_of_agree hag' r, Z_eq_of_agree h hag (Nat.succ_le_succ (Nat.zero_le m)) le_rfl]

/-- `Y_m` is determined by `𝒳_0, …, 𝒳_m`. -/
theorem skeletonY_eq_of_agree (h : IsGrowthProcess μ X Z) (hag : ∀ k ≤ m, X k ω = X k ω') (r : ℕ)
    (v : Fin (r + 1) → Fin d → ℤ) (lam θ : ℝ) :
    skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m =
      skeletonY r v lam θ (fun n => X n ω') (fun n => Z n ω') m := by
  unfold skeletonY
  rw [orderedCount_eq_of_agree h hag r v le_rfl, skeletonPotential_eq_of_agree h r hag]

end Agree

/-! ### The conditional law of the new site given `𝓕_m` (FILL) -/

/-- FILL (how the conditional expectations of lines 970, 985 and 992 are computed): the new site `Z_{m+1}` lies in the
cube `{|w|_∞ ≤ m + 1}`, so for a function `F(ω, w)` that is, for each site `w`, bounded and `𝓕_m`-measurable in `ω`,
`E[F(·, Z_{m+1}) | 𝓕_m] = ∑_w F(·, w) P{Z_{m+1} = w | 𝓕_m}`, the sum over the sites of the cube. -/
theorem condExp_comp_Z_succ (h : IsGrowthProcess μ X Z) (m : ℕ) {F : Ω → (Fin d → ℤ) → ℝ}
    (hF : ∀ w, Measurable[growthSigma X m] fun ω => F ω w) (hB : ∀ w, ∃ B : ℝ, ∀ ω, |F ω w| ≤ B) :
    μ[fun ω => F ω (Z (m + 1) ω) | growthSigma X m] =ᵐ[μ]
      fun ω => ∑ w ∈ zdCube d 0 (m + 1), F ω w * (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω := by
  haveI := h.isProbabilityMeasure
  have hm := growthSigma_le h.measurable_X m
  have hZB : ∀ ω, Z (m + 1) ω ∈ zdCube d 0 (m + 1) := fun ω =>
    mem_zdCube_zero_iff.2 (supNormZ_le_of_mem h (Z_succ_mem_X h m ω))
  have hfun : (fun ω => F ω (Z (m + 1) ω)) =
      ∑ w ∈ zdCube d 0 (m + 1), (fun ω => F ω w) * (Z (m + 1) ⁻¹' {w}).indicator fun _ => (1 : ℝ) := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (Z (m + 1) ω)]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro hnot
      exact absurd (hZB ω) hnot
  have hind : ∀ w, Integrable ((Z (m + 1) ⁻¹' {w}).indicator fun _ => (1 : ℝ)) μ := fun w =>
    (integrable_const (1 : ℝ)).indicator (h.measurable_Z m (measurableSet_singleton w))
  have hsm : ∀ w, StronglyMeasurable[growthSigma X m] fun ω => F ω w := fun w => (hF w).stronglyMeasurable
  have hint : ∀ w ∈ zdCube d 0 (m + 1),
      Integrable ((fun ω => F ω w) * (Z (m + 1) ⁻¹' {w}).indicator fun _ => (1 : ℝ)) μ := by
    intro w _
    obtain ⟨B, hBw⟩ := hB w
    exact (hind w).bdd_mul ((hsm w).mono hm).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBw ω)
  have hpull : ∀ w, μ[(fun ω => F ω w) * (Z (m + 1) ⁻¹' {w}).indicator (fun _ => (1 : ℝ)) | growthSigma X m] =ᵐ[μ]
      (fun ω => F ω w) * μ[(Z (m + 1) ⁻¹' {w}).indicator (fun _ => (1 : ℝ)) | growthSigma X m] := by
    intro w
    obtain ⟨B, hBw⟩ := hB w
    exact condExp_stronglyMeasurable_mul_of_bound hm (hsm w) (hind w) B
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hBw ω)
  filter_upwards [condExp_finsetSum hint (growthSigma X m), ae_all_iff.2 hpull] with ω h1 h2
  rw [hfun, h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h2 w]
  rfl

end Growth
end HighDimSkeletonPotential
end LaplacianGrowth.ExternalDLA
