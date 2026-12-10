import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Potential.Polya

/-!
# The killed Green function of `ℤ² ∖ {0}` and its consequences

`chapter-discrete-potential-theory.tex`, lines 875-967: `l.potential-killed-green`, `c.potential-subadditive`, `l.crude-potential`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.KilledGreen

open BallExit Digraph

variable {d : ℕ}

/-! ### The martingale `g(X_n) - (2d)⁻¹ ∑_{k<n} Δg(X_k)` for a bounded function `g` (book line 892) -/

section Martingale

theorem laplacian_zd_eq (g : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) :
    (zd d).laplacian g z = ∑ k : Fin (2 * d), g ((zd d).head z k) - 2 * d * g z := by
  show ∑ k : Fin (2 * d), (g ((zd d).head z k) - g z) = _
  rw [Finset.sum_sub_distrib]
  simp

theorem abs_laplacian_le (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (z : Fin d → ℤ) :
    |(zd d).laplacian g z| ≤ 2 * d * (2 * C) := by
  show |∑ k : Fin (2 * d), (g ((zd d).head z k) - g z)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin (2 * d), |g ((zd d).head z k) - g z| ≤ ∑ _k : Fin (2 * d), 2 * C :=
        Finset.sum_le_sum fun k _ => (abs_sub _ _).trans (by linarith [hC ((zd d).head z k), hC z])
    _ = _ := by simp

/-- `∫_s g(X_{n+1}) = ∫_s (g(X_n) + (2d)⁻¹ Δg(X_n))` for events `s` determined by the first `n` instructions. -/
theorem setIntegral_succ (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (x : Fin d → ℤ) (n : ℕ)
    (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, g ((zd d).walkPath x ω (n + 1)) ∂driverLaw =
      ∫ ω in s, (g ((zd d).walkPath x ω n) + ((2 * d : ℝ))⁻¹ * (zd d).laplacian g ((zd d).walkPath x ω n)) ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hXm : Measurable[driverSigma n] fun ω => (zd d).walkPath x ω n :=
    Digraph.measurable_walkPath_driverSigma (zd d) x n
  set f : Fin (2 * d) → (ℕ → ℝ) → ℝ := fun k ω => g ((zd d).head ((zd d).walkPath x ω n) k) with hf
  have hfm : ∀ k, Measurable[driverSigma n] (f k) := fun k =>
    (measurable_of_countable (fun y => g ((zd d).head y k))).comp hXm
  have hfm' : ∀ k, Measurable (f k) := fun k => (hfm k).mono (walkSM_driverSigma_le n) le_rfl
  have hint : ∀ k, Integrable (f k) driverLaw := fun k =>
    Integrable.of_bound (hfm' k).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hC _)
  have hsel : ∀ k ω, |sel hd n k ω| ≤ 1 := fun k ω => by
    unfold sel; by_cases h : ω n ∈ {u : ℝ | idx hd u = k} <;> simp [Set.indicator, h]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint2 : ∀ k, Integrable (fun ω => f k ω * sel hd n k ω) driverLaw := fun k =>
    Integrable.of_bound ((hfm' k).mul (measurable_sel hd n k)).aestronglyMeasurable C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f k ω| * |sel hd n k ω| ≤ C * 1 := mul_le_mul (hC _) (hsel k ω) (abs_nonneg _) hC0
        _ = C := mul_one _)
  have hdec : ∀ ω, g ((zd d).walkPath x ω (n + 1)) = ∑ k, f k ω * sel hd n k ω := by
    intro ω
    rw [walkPath_succ_zd hd]
    rw [Finset.sum_eq_single (idx hd (ω n))]
    · simp [sel, f]
    · intro k _ hk
      have : sel hd n k ω = 0 := by
        unfold sel
        have : ω n ∉ {u : ℝ | idx hd u = k} := fun h => hk (h.symm)
        simp [Set.indicator_of_notMem this]
      simp [this]
    · simp
  have hd0 : (2 * d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hpt : ∀ ω, ((2 * d : ℝ))⁻¹ * ∑ k, f k ω =
      g ((zd d).walkPath x ω n) + ((2 * d : ℝ))⁻¹ * (zd d).laplacian g ((zd d).walkPath x ω n) := by
    intro ω
    rw [laplacian_zd_eq]
    simp only [f]
    field_simp
    ring
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k _ => (hint2 k).integrableOn)]
  simp_rw [setIntegral_sel_mul hd n _ _ (hfm _) s hs]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => (hint k).integrableOn), ← integral_const_mul]
  exact setIntegral_congr_fun (walkSM_driverSigma_le n _ hs) fun ω _ => hpt ω

/-- The process `M_n = g(X_n) - (2d)⁻¹ ∑_{k<n} Δg(X_k)`. -/
noncomputable def Mg (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  g ((zd d).walkPath x ω n) - ((2 * d : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (zd d).laplacian g ((zd d).walkPath x ω k)

theorem measurable_Mg (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (n : ℕ) : Measurable[driverSigma n] (Mg g x n) := by
  unfold Mg
  refine (measurable_of_countable g |>.comp (Digraph.measurable_walkPath_driverSigma (zd d) x n)).sub
    (Measurable.const_mul (Finset.measurable_sum _ fun k hk => ?_) _)
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk |>.trans (Nat.lt_succ_self n))
  exact ((measurable_of_countable ((zd d).laplacian g)).comp (Digraph.measurable_walkPath_driverSigma (zd d) x k)).mono
    (Digraph.schr_driverSigma_mono hkn) le_rfl

theorem integrable_Mg (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (x : Fin d → ℤ) (n : ℕ) :
    Integrable (Mg g x n) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Integrable.of_bound ((measurable_Mg g x n).mono (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable
    (C + ((2 * d : ℝ))⁻¹ * (n * (2 * d * (2 * C)))) (ae_of_all _ fun ω => ?_)
  unfold Mg
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add (hC _) ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * d : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  calc ∑ k ∈ Finset.range n, |(zd d).laplacian g ((zd d).walkPath x ω k)| ≤ ∑ _k ∈ Finset.range n, 2 * d * (2 * C) :=
        Finset.sum_le_sum fun k _ => abs_laplacian_le g hC _
    _ = _ := by simp

theorem martingale_Mg (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (x : Fin d → ℤ) :
    Martingale (Mg g x) driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine martingale_of_setIntegral_eq_succ (fun n => (measurable_Mg g x n).stronglyMeasurable) (integrable_Mg g hC x) (fun n s hs => ?_)
  have hs' : MeasurableSet[driverSigma n] s := hs
  set c : ℝ := ((2 * d : ℝ))⁻¹ with hc
  have hgn : Integrable (fun ω => g ((zd d).walkPath x ω n)) driverLaw :=
    Integrable.of_bound (((measurable_of_countable g).comp (Digraph.measurable_walkPath_driverSigma (zd d) x n)).mono
      (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hgn1 : Integrable (fun ω => g ((zd d).walkPath x ω (n + 1))) driverLaw :=
    Integrable.of_bound (((measurable_of_countable g).comp (Digraph.measurable_walkPath_driverSigma (zd d) x (n + 1))).mono
      (walkSM_driverSigma_le (n + 1)) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hL : Integrable (fun ω => (zd d).laplacian g ((zd d).walkPath x ω n)) driverLaw :=
    Integrable.of_bound (((measurable_of_countable ((zd d).laplacian g)).comp (Digraph.measurable_walkPath_driverSigma (zd d) x n)).mono
      (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable (2 * d * (2 * C)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_laplacian_le g hC _)
  have hM : Integrable (Mg g x n) driverLaw := integrable_Mg g hC x n
  have e : ∀ ω, Mg g x (n + 1) ω = Mg g x n ω + (g ((zd d).walkPath x ω (n + 1)) -
      (g ((zd d).walkPath x ω n) + c * (zd d).laplacian g ((zd d).walkPath x ω n))) := by
    intro ω
    unfold Mg
    rw [Finset.sum_range_succ]
    ring
  have hsum : Integrable (fun ω => g ((zd d).walkPath x ω n) + c * (zd d).laplacian g ((zd d).walkPath x ω n)) driverLaw :=
    hgn.add (hL.const_mul c)
  have hdiff : Integrable (fun ω => g ((zd d).walkPath x ω (n + 1)) -
      (g ((zd d).walkPath x ω n) + c * (zd d).laplacian g ((zd d).walkPath x ω n))) driverLaw := hgn1.sub hsum
  simp_rw [e]
  rw [integral_add hM.integrableOn hdiff.integrableOn,
    integral_sub hgn1.integrableOn hsum.integrableOn, setIntegral_succ hd g hC x n s hs']
  ring

end Martingale

/-! ### Stopping at the hitting time of the origin (book lines 893-899) -/

section Stopped

/-- The hitting time of the origin by the walk from `x`. -/
noncomputable def T0 (d : ℕ) (x : Fin d → ℤ) (ω : ℕ → ℝ) : ℕ∞ := Digraph.hitTime ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)

/-- The bounded stopping time `τ ∧ n`. -/
noncomputable def tauN (d : ℕ) (x : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ℕ := (min (n : ℕ∞) (T0 d x ω)).toNat

theorem tauN_cast (x : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ((tauN d x n ω : ℕ) : ℕ∞) = min (n : ℕ∞) (T0 d x ω) :=
  ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _))

theorem tauN_le (x : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) : tauN d x n ω ≤ n := by
  have := (tauN_cast x n ω).le.trans (min_le_left _ _)
  exact_mod_cast this

theorem lt_T0_of_lt_tauN (x : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) {k : ℕ} (h : k < tauN d x n ω) : (k : ℕ∞) < T0 d x ω :=
  lt_of_lt_of_le (by exact_mod_cast h) ((tauN_cast x n ω).le.trans (min_le_right _ _))

theorem walk_ne_zero_of_lt (x : Fin d → ℤ) (ω : ℕ → ℝ) {k : ℕ} (h : (k : ℕ∞) < T0 d x ω) : (zd d).walkPath x ω k ≠ 0 := fun hk =>
  absurd (Digraph.hitT_le_of_mem ({0} : Set (Fin d → ℤ)) _ k hk) (not_le.2 h)

/-- The indicator count `∑_{k<n} 1{X_k = y, k < τ_0}`. -/
noncomputable def Sn (d : ℕ) (x y : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, if (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω then 1 else 0

theorem Sn_eq (x y : Fin d → ℤ) (n : ℕ) (ω : ℕ → ℝ) :
    Sn d x y n ω = ∑ k ∈ Finset.range (tauN d x n ω), if (zd d).walkPath x ω k = y then 1 else 0 := by
  unfold Sn
  have hsub : Finset.range (tauN d x n ω) ⊆ Finset.range n := Finset.range_subset_range.2 (tauN_le x n ω)
  rw [← Finset.sum_subset hsub (f := fun k => if (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω then (1 : ℝ) else 0)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := lt_T0_of_lt_tauN x n ω (Finset.mem_range.1 hk)
    simp [this]
  · intro k hkn hk
    have hkn' := Finset.mem_range.1 hkn
    have hk' : ¬ k < tauN d x n ω := fun h => hk (Finset.mem_range.2 h)
    have : ¬ (k : ℕ∞) < T0 d x ω := by
      intro h
      apply hk'
      have h1 : ((k : ℕ) : ℕ∞) < ((tauN d x n ω : ℕ) : ℕ∞) := by
        rw [tauN_cast]
        exact lt_min (by exact_mod_cast hkn') h
      exact_mod_cast h1
    simp [this]

theorem measurable_Sn (x y : Fin d → ℤ) (n : ℕ) : Measurable (Sn d x y n) := by
  unfold Sn
  refine Finset.measurable_sum _ fun k _ => ?_
  have h1 : MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath x ω k = y} :=
    (Digraph.measurable_walkPath_apply (zd d) x k) (measurableSet_singleton y)
  have hT0 : Measurable (T0 d x) := (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)
  have h2 : MeasurableSet {ω : ℕ → ℝ | (k : ℕ∞) < T0 d x ω} := hT0 (Set.to_countable {t : ℕ∞ | (k : ℕ∞) < t}).measurableSet
  exact Measurable.ite (h1.inter h2) measurable_const measurable_const

/-- The expectation of the stopped martingale: `E[g(X_{τ∧n})] + (2d)⁻¹ E[∑_{k<τ∧n} (-Δg)(X_k)] = g(x)`. -/
theorem stopped_identity (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (x : Fin d → ℤ) (n : ℕ) :
    Integrable (fun ω => Mg g x (tauN d x n ω) ω) driverLaw ∧ ∫ ω, Mg g x (tauN d x n ω) ω ∂driverLaw = g x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hM := martingale_Mg hd g hC x
  have hT : IsStoppingTime driverFiltration (T0 d x) := isStoppingTime_hitTime x {0}
  have h1 := dost_expectation_stopped hM hT n
  have h2 := dost_integrable_stoppedProcess hM hT n
  have e : ∀ ω, stoppedProcess (Mg g x) (T0 d x) n ω = Mg g x (tauN d x n ω) ω := fun ω => stoppedProcess_eq_toNat _ _ n ω
  have h0 : ∫ ω, Mg g x 0 ω ∂driverLaw = g x := by
    have : ∀ ω, Mg g x 0 ω = g x := fun ω => by simp [Mg, Digraph.walkPath]
    simp [this]
  have hf : stoppedProcess (Mg g x) (T0 d x) n = fun ω => Mg g x (tauN d x n ω) ω := funext e
  rw [hf] at h2
  simp only [e] at h1
  exact ⟨h2, h1.trans h0⟩

end Stopped

section Limit

/-- The event `{X_k = y, k < τ_0}`. -/
def Ek (d : ℕ) (x y : Fin d → ℤ) (k : ℕ) : Set (ℕ → ℝ) := {ω | (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω}

theorem integral_Sn (x y : Fin d → ℤ) (n : ℕ) :
    ∫ ω, Sn d x y n ω ∂driverLaw = ∑ k ∈ Finset.range n, (driverLaw (Ek d x y k)).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hT0 : Measurable (T0 d x) := (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)
  have hm : ∀ k, MeasurableSet (Ek d x y k) := fun k =>
    ((Digraph.measurable_walkPath_apply (zd d) x k) (measurableSet_singleton y)).inter
      (hT0 (Set.to_countable {t : ℕ∞ | (k : ℕ∞) < t}).measurableSet)
  unfold Sn
  rw [integral_finsetSum _ (fun k _ => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have : (fun ω => if (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω then (1 : ℝ) else 0) = (Ek d x y k).indicator 1 := by
      funext ω
      simp [Ek, Set.indicator]
    rw [this, integral_indicator_one (hm k)]
    rfl
  · have : (fun ω => if (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω then (1 : ℝ) else 0) = (Ek d x y k).indicator 1 := by
      funext ω
      simp [Ek, Set.indicator]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator (hm k)

/-- If `g(0) = 0`, `Δg = -δ_y` off the origin, and `g` is bounded, then `E g(X_{τ∧n}) + (2d)⁻¹ ∑_{k<n} P{X_k = y, k < τ_0} = g(x)`. -/
theorem identity_Sn (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (y : Fin d → ℤ)
    (hΔ : ∀ z, z ≠ 0 → (zd d).laplacian g z = -(if z = y then 1 else 0)) (x : Fin d → ℤ) (n : ℕ) :
    Integrable (fun ω => g ((zd d).walkPath x ω (tauN d x n ω))) driverLaw ∧
      ∫ ω, g ((zd d).walkPath x ω (tauN d x n ω)) ∂driverLaw +
        ((2 * d : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (driverLaw (Ek d x y k)).toReal = g x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨hint, hid⟩ := stopped_identity hd g hC x n
  have hSn : Integrable (Sn d x y n) driverLaw := by
    refine Integrable.of_bound (measurable_Sn x y n).aestronglyMeasurable n (ae_of_all _ fun ω => ?_)
    unfold Sn
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range n, |(if (zd d).walkPath x ω k = y ∧ (k : ℕ∞) < T0 d x ω then (1 : ℝ) else 0)| ≤
          ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      _ = n := by simp
  have hpt : ∀ ω, Mg g x (tauN d x n ω) ω = g ((zd d).walkPath x ω (tauN d x n ω)) + ((2 * d : ℝ))⁻¹ * Sn d x y n ω := by
    intro ω
    unfold Mg
    rw [Sn_eq]
    have : ∑ k ∈ Finset.range (tauN d x n ω), (zd d).laplacian g ((zd d).walkPath x ω k) =
        -∑ k ∈ Finset.range (tauN d x n ω), (if (zd d).walkPath x ω k = y then (1 : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hΔ _ (walk_ne_zero_of_lt x ω (lt_T0_of_lt_tauN x n ω (Finset.mem_range.1 hk)))
    rw [this]
    ring
  have hgτ : Integrable (fun ω => g ((zd d).walkPath x ω (tauN d x n ω))) driverLaw := by
    refine (hint.sub (hSn.const_mul ((2 * d : ℝ))⁻¹)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply]
    rw [hpt ω]
    ring
  refine ⟨hgτ, ?_⟩
  have h2 : ∫ ω, Mg g x (tauN d x n ω) ω ∂driverLaw =
      ∫ ω, g ((zd d).walkPath x ω (tauN d x n ω)) ∂driverLaw + ((2 * d : ℝ))⁻¹ * ∫ ω, Sn d x y n ω ∂driverLaw := by
    simp_rw [hpt]
    rw [integral_add hgτ (hSn.const_mul _), integral_const_mul]
  rw [integral_Sn] at h2
  linarith

end Limit

section Final

/-- `∑_k P{X_k = y, k < τ_0} = 2d g(x)` for a bounded `g` with `g(0) = 0` and `Δg = -δ_y` off the origin, when the walk hits `0` almost surely
(book lines 893-899: bounded convergence for `E g(X_{τ∧n})`, monotone convergence for the visits). -/
theorem hasSum_visits (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (hg0 : g 0 = 0) (y : Fin d → ℤ)
    (hΔ : ∀ z, z ≠ 0 → (zd d).laplacian g z = -(if z = y then 1 else 0)) (x : Fin d → ℤ)
    (hT : ∀ᵐ ω ∂driverLaw, T0 d x ω ≠ ⊤) :
    HasSum (fun k => (driverLaw (Ek d x y k)).toReal) (2 * d * g x) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hid := fun n => identity_Sn hd g hC y hΔ x n
  have hlim : Tendsto (fun n : ℕ => ∫ ω, g ((zd d).walkPath x ω (tauN d x n ω)) ∂driverLaw) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := driverLaw) (fun _ => C)
      (F := fun (n : ℕ) ω => g ((zd d).walkPath x ω (tauN d x n ω))) (f := fun _ => (0 : ℝ))
      (fun n => (hid n).1.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
      (hT.mono fun ω hω => ?_)
    · simpa using this
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with n hn
      have h1 : ((tauN d x n ω : ℕ) : ℕ∞) = (j : ℕ∞) := by
        rw [tauN_cast]
        have : T0 d x ω = (j : ℕ∞) := hjeq
        rw [this]
        exact min_eq_right (by exact_mod_cast hn)
      have h2 : tauN d x n ω = j := by exact_mod_cast h1
      rw [h2]
      have : (zd d).walkPath x ω j = 0 := hj
      rw [this, hg0]
  have hp : ∀ k, 0 ≤ (driverLaw (Ek d x y k)).toReal := fun k => ENNReal.toReal_nonneg
  rw [hasSum_iff_tendsto_nat_of_nonneg hp]
  have hd0 : (2 * d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have : ∀ n : ℕ, ∑ k ∈ Finset.range n, (driverLaw (Ek d x y k)).toReal =
      2 * d * (g x - ∫ ω, g ((zd d).walkPath x ω (tauN d x n ω)) ∂driverLaw) := by
    intro n
    have h1 := (hid n).2
    have h3 : (2 * d : ℝ) * (((2 * d : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (driverLaw (Ek d x y k)).toReal) =
        ∑ k ∈ Finset.range n, (driverLaw (Ek d x y k)).toReal := by field_simp
    rw [← h3]
    congr 1
    linarith
  simp_rw [this]
  have h2 := (tendsto_const_nhds (x := g x)).sub hlim
  simpa using h2.const_mul (2 * d : ℝ)

/-- The killed Green function of `ℤ^d ∖ {0}` at `(x, y)` is `g(x)` (book lines 899-903). -/
theorem killedGreen_eq (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C) (hg0 : g 0 = 0) (y : Fin d → ℤ)
    (hΔ : ∀ z, z ≠ 0 → (zd d).laplacian g z = -(if z = y then 1 else 0)) (x : Fin d → ℤ)
    (hT : ∀ᵐ ω ∂driverLaw, T0 d x ω ≠ ⊤) :
    zdKilledGreen d {0}ᶜ x y < ⊤ ∧ (zdKilledGreen d {0}ᶜ x y).toReal = g x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hs := hasSum_visits hd g hC hg0 y hΔ x hT
  have hp : ∀ k, 0 ≤ (driverLaw (Ek d x y k)).toReal := fun k => ENNReal.toReal_nonneg
  have hd0 : (2 * d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hnn : 0 ≤ 2 * (d : ℝ) * g x := hs.nonneg hp
  have e : zdKilledGreen d {0}ᶜ x y = (2 * d : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ENNReal.ofReal ((driverLaw (Ek d x y n)).toReal) := by
    unfold zdKilledGreen
    congr 1
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp [Ek, T0, compl_compl]
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((driverLaw (Ek d x y n)).toReal) = ENNReal.ofReal (2 * d * g x) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq]
  rw [e, hsum]
  have h2d : (2 * d : ℝ≥0∞) ≠ 0 := by
    have : (2 * d : ℝ≥0∞) = ((2 * d : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [this]; exact_mod_cast (by omega : 2 * d ≠ 0)
  refine ⟨ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity)) ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ENNReal.toReal_inv]
  have : (2 * d : ℝ≥0∞).toReal = 2 * d := by simp
  rw [this]
  field_simp

end Final

/-! ### `l.potential-killed-green` (book lines 875-903) -/

section Plane

open PotentialKernel

theorem zdNorm_add_le (u v : Fin 2 → ℤ) : zdNorm (u + v) ≤ zdNorm u + zdNorm v := by
  have hu := PotentialKernel.zdNorm_sq u
  have hv := PotentialKernel.zdNorm_sq v
  have huv := PotentialKernel.zdNorm_sq (u + v)
  have hu0 := PotentialKernel.zdNorm_nonneg' u
  have hv0 := PotentialKernel.zdNorm_nonneg' v
  have cs : (((u 0 : ℤ) : ℝ) * (v 0 : ℤ) + ((u 1 : ℤ) : ℝ) * (v 1 : ℤ)) ^ 2 ≤ (zdNorm u * zdNorm v) ^ 2 := by
    rw [mul_pow, hu, hv]
    nlinarith [sq_nonneg (((u 0 : ℤ) : ℝ) * (v 1 : ℤ) - ((u 1 : ℤ) : ℝ) * (v 0 : ℤ))]
  have hle := (abs_le_of_sq_le_sq' cs (mul_nonneg hu0 hv0)).2
  rw [← sq_le_sq₀ (PotentialKernel.zdNorm_nonneg' _) (by linarith)]
  rw [huv]
  push_cast [Pi.add_apply]
  nlinarith

theorem zdNorm_neg (u : Fin 2 → ℤ) : zdNorm (-u) = zdNorm u := by
  unfold zdNorm
  simp

theorem zdNorm_sub_le (u v : Fin 2 → ℤ) : zdNorm (u - v) ≤ zdNorm u + zdNorm v := by
  rw [sub_eq_add_neg]
  simpa [zdNorm_neg] using zdNorm_add_le u (-v)

/-- `g_y(x) = a(x) + a(y) - a(x - y)` is bounded (book line 887: `log(1+|x|) - log(1+|x-y|)` is bounded for fixed `y`). -/
theorem bounded_g (y : Fin 2 → ℤ) :
    ∃ C : ℝ, ∀ z : Fin 2 → ℤ, |potentialKernel 2 z + potentialKernel 2 y - potentialKernel 2 (z - y)| ≤ C := by
  obtain ⟨C0, hC0⟩ := PotentialKernel.log_bound
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  refine ⟨2 * C0 + (1 / (2 * Real.pi)) * Real.log (1 + zdNorm y) + |potentialKernel 2 y|, fun z => ?_⟩
  have h1 := hC0 z
  have h2 := hC0 (z - y)
  have n1 : zdNorm z ≤ zdNorm (z - y) + zdNorm y := by
    simpa using zdNorm_add_le (z - y) y
  have n2 : zdNorm (z - y) ≤ zdNorm z + zdNorm y := zdNorm_sub_le z y
  have hz := PotentialKernel.zdNorm_nonneg' z
  have hzy := PotentialKernel.zdNorm_nonneg' (z - y)
  have hy := PotentialKernel.zdNorm_nonneg' y
  have l1 : Real.log (1 + zdNorm z) ≤ Real.log (1 + zdNorm y) + Real.log (1 + zdNorm (z - y)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have l2 : Real.log (1 + zdNorm (z - y)) ≤ Real.log (1 + zdNorm y) + Real.log (1 + zdNorm z) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left l1 hc.le
  have m2 := mul_le_mul_of_nonneg_left l2 hc.le
  have ay := le_abs_self (potentialKernel 2 y)
  have ay' := neg_abs_le (potentialKernel 2 y)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem laplacian_shift (f : (Fin 2 → ℤ) → ℝ) (y z : Fin 2 → ℤ) :
    (zd 2).laplacian (fun w => f (w - y)) z = (zd 2).laplacian f (z - y) := by
  rw [zd_laplacian_apply, zd_laplacian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_sub_right_comm, sub_right_comm]

theorem laplacian_g (y z : Fin 2 → ℤ) :
    (zd 2).laplacian (fun w => potentialKernel 2 w + potentialKernel 2 y - potentialKernel 2 (w - y)) z =
      (if z = 0 then 1 else 0) - (if z - y = 0 then 1 else 0) := by
  have h1 := laplacian_potentialKernel z
  have h2 := laplacian_potentialKernel (z - y)
  rw [← laplacian_shift] at h2
  rw [zd_laplacian_apply] at h1 h2 ⊢
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem T0_ne_top_ae (x : Fin 2 → ℤ) : ∀ᵐ ω ∂driverLaw, T0 2 x ω ≠ ⊤ := by
  filter_upwards [Polya.ae_infinite_visits_zd (d := 2) (by norm_num) (by norm_num) x 0] with ω hω
  obtain ⟨k, hk⟩ := hω.nonempty
  intro htop
  have h : T0 2 x ω ≤ (k : ℕ∞) := Digraph.hitT_le_of_mem ({0} : Set (Fin 2 → ℤ)) ((zd 2).walkPath x ω) k hk
  rw [htop] at h
  exact ENat.coe_ne_top k (top_le_iff.1 h)

/-- `l.potential-killed-green` (book lines 875-903). -/
theorem potential_killed_green :
    ∀ x y : Fin 2 → ℤ, x ≠ 0 → y ≠ 0 →
      zdKilledGreen 2 {0}ᶜ x y < ⊤ ∧
        (zdKilledGreen 2 {0}ᶜ x y).toReal = potentialKernel 2 x + potentialKernel 2 y - potentialKernel 2 (x - y) := by
  intro x y _ hy
  obtain ⟨C, hC⟩ := bounded_g y
  have hg0 : potentialKernel 2 0 + potentialKernel 2 y - potentialKernel 2 (0 - y) = 0 := by
    rw [potentialKernel_zero, zero_sub, potentialKernel_neg]; ring
  refine killedGreen_eq (d := 2) (by norm_num) (fun w => potentialKernel 2 w + potentialKernel 2 y - potentialKernel 2 (w - y)) hC hg0 y
    (fun z hz => ?_) x (T0_ne_top_ae x)
  rw [laplacian_g, if_neg hz, zero_sub]
  by_cases h : z = y
  · simp [h]
  · have : z - y ≠ 0 := fun h' => h (sub_eq_zero.1 h')
    simp [h, this]

end Plane

/-! ### `c.potential-subadditive` (book lines 929-948) -/

section Subadditive

open PotentialKernel

/-- `a(u + v) ≤ a(u) + a(v)`: the killed Green function at `(u, -v)` is nonnegative (book lines 934-940). -/
theorem potential_add_le (u v : Fin 2 → ℤ) : potentialKernel 2 (u + v) ≤ potentialKernel 2 u + potentialKernel 2 v := by
  by_cases hu : u = 0
  · subst hu; simp [potentialKernel_zero]
  by_cases hv : v = 0
  · subst hv; simp [potentialKernel_zero]
  have hv' : -v ≠ 0 := neg_ne_zero.2 hv
  obtain ⟨-, h⟩ := potential_killed_green u (-v) hu hv'
  have h0 := ENNReal.toReal_nonneg (a := zdKilledGreen 2 {0}ᶜ u (-v))
  rw [h, potentialKernel_neg, sub_neg_eq_add] at h0
  linarith

theorem potential_single (i : Fin 2) (c : ℤ) (hc : c = 1 ∨ c = -1) : potentialKernel 2 (Pi.single i c) = 1 / 4 := by
  have h0 : potentialKernel 2 (Pi.single 0 1) = 1 / 4 := by
    have e : (![1, 0] : Fin 2 → ℤ) = Pi.single 0 1 := by
      ext j
      fin_cases j <;> simp
    rw [← e]; exact potentialKernel_basis
  have h1 : potentialKernel 2 (Pi.single 1 1) = 1 / 4 := by rw [← potentialKernel_swap]; exact h0
  rcases hc with rfl | rfl
  · fin_cases i
    · exact h0
    · exact h1
  · have : (Pi.single i (-1 : ℤ) : Fin 2 → ℤ) = -Pi.single i 1 := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [this, potentialKernel_neg]
    fin_cases i
    · exact h0
    · exact h1

theorem potential_step (y : Fin 2 → ℤ) (i : Fin 2) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    potentialKernel 2 y ≤ potentialKernel 2 (y - Pi.single i c) + 1 / 4 := by
  have := potential_add_le (y - Pi.single i c) (Pi.single i c)
  rw [sub_add_cancel, potential_single i c hc] at this
  exact this

/-- `a(y) ≤ (|y₁| + |y₂|)/4` along a path of unit steps from the origin to `y` (book line 946). -/
theorem potential_le_norm1 : ∀ (N : ℕ) (y : Fin 2 → ℤ), (y 0).natAbs + (y 1).natAbs = N → potentialKernel 2 y ≤ N / 4 := by
  intro N
  induction N with
  | zero =>
    intro y hy
    have : y = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    subst this; simp [potentialKernel_zero]
  | succ N ih =>
    intro y hy
    have key : ∀ (i : Fin 2) (c : ℤ), (c = 1 ∨ c = -1) → ((y - (Pi.single i c : Fin 2 → ℤ)) 0).natAbs + ((y - (Pi.single i c : Fin 2 → ℤ)) 1).natAbs = N →
        potentialKernel 2 y ≤ ((N + 1 : ℕ) : ℝ) / 4 := by
      intro i c hc hN
      have := potential_step y i c hc
      have := ih _ hN
      push_cast
      linarith
    by_cases h0 : 0 < y 0
    · exact key 0 1 (Or.inl rfl) (by simp; omega)
    by_cases h0' : y 0 < 0
    · exact key 0 (-1) (Or.inr rfl) (by simp; omega)
    by_cases h1 : 0 < y 1
    · exact key 1 1 (Or.inl rfl) (by simp; omega)
    · have h1' : y 1 < 0 := by omega
      exact key 1 (-1) (Or.inr rfl) (by simp; omega)

/-- `c.potential-subadditive` (book lines 929-948). -/
theorem potential_subadditive :
    (∀ u v : Fin 2 → ℤ, potentialKernel 2 (u + v) ≤ potentialKernel 2 u + potentialKernel 2 v) ∧
    ∀ x y : Fin 2 → ℤ, |potentialKernel 2 x - potentialKernel 2 (x - y)| ≤ potentialKernel 2 y ∧
      potentialKernel 2 y ≤ (|(y 0 : ℝ)| + |(y 1 : ℝ)|) / 4 := by
  refine ⟨potential_add_le, fun x y => ⟨?_, ?_⟩⟩
  · have h1 := potential_add_le (x - y) y
    have h2 := potential_add_le x (-y)
    rw [sub_add_cancel] at h1
    rw [← sub_eq_add_neg, potentialKernel_neg] at h2
    rw [abs_le]
    constructor <;> linarith
  · have := potential_le_norm1 _ y rfl
    refine this.trans (le_of_eq ?_)
    push_cast
    simp only [Nat.cast_natAbs, Int.cast_abs]

end Subadditive

/-! ### `l.crude-potential` (book lines 953-967) -/

section Crude

open Polya

variable {d : ℕ}

theorem green_term (hd : 1 ≤ d) (k : ℕ) (x : Fin d → ℤ) :
    (driverLaw {ω | (zd d).walkPath 0 ω k = x}).toReal = Fker d k x := by
  have h : driverLaw {ω | (zd d).walkPath 0 ω k = x} = DiracPlusOne.pj (zd d) k 0 x := rfl
  rw [h, pj_zd_Fker hd, ENNReal.toReal_ofReal (Fker_nonneg _ _), sub_zero]

theorem zdGreenN_eq (hd : 1 ≤ d) (n : ℕ) (x : Fin d → ℤ) :
    zdGreenN d n x = (1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (n + 1), Fker d k x := by
  unfold zdGreenN
  simp only [green_term hd]

/-- The sum of the `ℓ¹` norms of the coordinates. -/
def norm1 (x : Fin d → ℤ) : ℕ := ∑ i, (x i).natAbs

theorem norm1_le_add_one (x : Fin d → ℤ) (i : Fin d) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    norm1 x ≤ norm1 (x + (Pi.single i c : Fin d → ℤ)) + 1 := by
  unfold norm1
  have : ∀ j, (x j).natAbs ≤ ((x + (Pi.single i c : Fin d → ℤ)) j).natAbs + if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h; simp; omega
    · simp [h]
  calc ∑ j, (x j).natAbs ≤ ∑ j, (((x + (Pi.single i c : Fin d → ℤ)) j).natAbs + if j = i then 1 else 0) := Finset.sum_le_sum fun j _ => this j
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The walk cannot reach `x` before time `|x|₁` (book line 964: "the walk is not at `x` before time `N + 1`"). -/
theorem Fker_eq_zero : ∀ (n : ℕ) (x : Fin d → ℤ), n < norm1 x → Fker d n x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Fker_zero, if_neg]
    rintro rfl
    simp [norm1] at hx
  | succ n ih =>
    intro x hx
    rw [Fker_succ]
    have : ∀ i : Fin d, Fker d n (x + Pi.single i 1) = 0 ∧ Fker d n (x - Pi.single i 1) = 0 := by
      intro i
      refine ⟨ih _ ?_, ih _ ?_⟩
      · have := norm1_le_add_one x i 1 (Or.inl rfl)
        omega
      · have := norm1_le_add_one x i (-1) (Or.inr rfl)
        rw [sub_eq_add_neg, ← Pi.single_neg]
        omega
    simp [this]

/-- Summability of the Green series for `d ≥ 3` through `eq:point-mass-bound`, with a bound uniform in `x` (book lines 957-959). -/
theorem green_summable (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x : Fin d → ℤ, Fker d k x ≤ C * (k : ℝ) ^ (-(d : ℝ) / 2) + (if k = 0 then 1 else 0) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC0, hC⟩ := Fker_le hd1
  refine ⟨C, hC0.le, fun k x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Fker_zero]
    simp only [if_true]
    have : 0 ≤ C * ((0 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) := by positivity
    split_ifs <;> linarith
  · rw [if_neg (by omega), add_zero]
    exact hC k hk x

theorem summable_bound (hd : 3 ≤ d) (C : ℝ) :
    Summable (fun k : ℕ => C * (k : ℝ) ^ (-(d : ℝ) / 2) + (if k = 0 then (1 : ℝ) else 0)) := by
  have hp : -(d : ℝ) / 2 < -1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact ((Real.summable_nat_rpow.2 hp).mul_left C).add (hasSum_ite_eq 0 (1 : ℝ)).summable

theorem summable_Fker (hd : 3 ≤ d) (x : Fin d → ℤ) : Summable (fun k => Fker d k x) := by
  obtain ⟨C, hC0, hC⟩ := green_summable hd
  exact Summable.of_nonneg_of_le (fun k => Fker_nonneg k x) (fun k => hC k x) (summable_bound hd C)

theorem tendsto_zdGreenN (hd : 3 ≤ d) (x : Fin d → ℤ) :
    Tendsto (fun n => zdGreenN d n x) atTop (𝓝 ((1 / (2 * (d : ℝ))) * ∑' k, Fker d k x)) := by
  have hd1 : 1 ≤ d := by omega
  have h := ((summable_Fker hd x).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  simp_rw [zdGreenN_eq hd1]
  exact h.const_mul _

theorem zdGreen_eq (hd : 3 ≤ d) (x : Fin d → ℤ) : zdGreen d x = (1 / (2 * (d : ℝ))) * ∑' k, Fker d k x := by
  unfold zdGreen
  rw [if_neg (by omega)]
  exact (tendsto_zdGreenN hd x).limUnder_eq

theorem Fker_pos_exists (hd : 1 ≤ d) (x : Fin d → ℤ) : ∃ n, 0 < Fker d n x := by
  have hdeg : ∀ y : Fin d → ℤ, 0 < (zd d).deg y := fun y => by show 0 < 2 * d; omega
  obtain ⟨n, hn⟩ := DiracPlusOne.exists_pj_ne_zero (zd d) hdeg (zd_isStronglyConnected d) 0 x
  refine ⟨n, ?_⟩
  rw [pj_zd_Fker hd, sub_zero] at hn
  by_contra h
  exact hn (ENNReal.ofReal_eq_zero.2 (not_lt.1 h))

theorem finite_norm1_le (N : ℕ) : {x : Fin d → ℤ | norm1 x ≤ N}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -(N : ℤ)) (fun _ => (N : ℤ))).subset fun x hx => ?_
  have hx' : ∀ i, (x i).natAbs ≤ N := fun i =>
    (Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx
  exact ⟨fun i => by have := hx' i; show -(N : ℤ) ≤ x i; omega, fun i => by have := hx' i; show x i ≤ (N : ℤ); omega⟩

/-- `l.crude-potential` (book lines 953-967). -/
theorem crude_potential :
    ∀ d : ℕ, 3 ≤ d → (∀ x : Fin d → ℤ, 0 < zdGreen d x) ∧ (∃ C : ℝ, ∀ x : Fin d → ℤ, zdGreen d x ≤ C) ∧
      Tendsto (zdGreen d) cofinite (𝓝 0) := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < 2 * d := by positivity
  obtain ⟨C, hC0, hC⟩ := green_summable hd
  have hb := summable_bound hd C
  refine ⟨fun x => ?_, ⟨(1 / (2 * (d : ℝ))) * ∑' k : ℕ, (C * (k : ℝ) ^ (-(d : ℝ) / 2) + (if k = 0 then (1 : ℝ) else 0)), fun x => ?_⟩, ?_⟩
  · rw [zdGreen_eq hd]
    obtain ⟨n, hn⟩ := Fker_pos_exists hd1 x
    have := (summable_Fker hd x).le_tsum n (fun k _ => Fker_nonneg k x)
    exact mul_pos (by positivity) (lt_of_lt_of_le hn this)
  · rw [zdGreen_eq hd]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_Fker hd x).tsum_le_tsum (fun k => hC k x) hb
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    have hlim := _root_.tendsto_sum_nat_add (fun k : ℕ => C * (k : ℝ) ^ (-(d : ℝ) / 2) + (if k = 0 then (1 : ℝ) else 0))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (2 * d * ε) (by positivity)
    refine (finite_norm1_le N).subset fun x hx => ?_
    by_contra hlt
    apply hx
    simp only [Set.mem_setOf_eq, not_le] at hlt ⊢
    rw [Real.dist_eq, sub_zero, zdGreen_eq hd]
    have hz : ∑ k ∈ Finset.range (N + 1), Fker d k x = 0 :=
      Finset.sum_eq_zero fun k hk => Fker_eq_zero k x (by have := Finset.mem_range.1 hk; omega)
    have hsplit := (summable_Fker hd x).sum_add_tsum_nat_add (N + 1)
    rw [hz, zero_add] at hsplit
    have htail : ∑' k, Fker d (k + (N + 1)) x ≤ ∑' k, (C * ((k + (N + 1) : ℕ) : ℝ) ^ (-(d : ℝ) / 2) + (if k + (N + 1) = 0 then (1 : ℝ) else 0)) :=
      ((summable_Fker hd x).comp_injective (add_left_injective (N + 1))).tsum_le_tsum (fun k => hC _ x) (hb.comp_injective (add_left_injective (N + 1)))
    have hlt2 := hN (N + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at hlt2
    have hup := (abs_lt.1 hlt2).2
    have hSnn : 0 ≤ ∑' k, Fker d k x := tsum_nonneg fun k => Fker_nonneg k x
    rw [abs_of_nonneg (by positivity)]
    calc (1 / (2 * (d : ℝ))) * ∑' k, Fker d k x < (1 / (2 * (d : ℝ))) * (2 * d * ε) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by field_simp
/-! #### `eq:laplacianofgreen`, `ΔG = -δ_0` for `d ≥ 3` (book line 548) -/

theorem laplacian_Fker (hd : 1 ≤ d) (k : ℕ) (x : Fin d → ℤ) :
    (zd d).laplacian (Fker d k) x = 2 * d * (Fker d (k + 1) x - Fker d k x) := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  rw [zd_laplacian_apply, Fker_succ]
  have : ∑ i : Fin d, (Fker d k (x + Pi.single i 1) + Fker d k (x - Pi.single i 1) - 2 * Fker d k x) =
      ∑ i : Fin d, (Fker d k (x + Pi.single i 1) + Fker d k (x - Pi.single i 1)) - 2 * d * Fker d k x := by
    rw [Finset.sum_sub_distrib]; simp; ring
  rw [this]
  field_simp

theorem laplacian_sum (s : Finset ℕ) (F : ℕ → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, (zd d).laplacian (F k) x := by
  unfold Digraph.laplacian
  calc ∑ i, (∑ k ∈ s, F k ((zd d).head x i) - ∑ k ∈ s, F k x) = ∑ i, ∑ k ∈ s, (F k ((zd d).head x i) - F k x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_sub_distrib]
    _ = _ := Finset.sum_comm

theorem laplacian_const_mul (c : ℝ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => c * f y) x = c * (zd d).laplacian f x := by
  unfold Digraph.laplacian
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laplacian_zdGreenN (hd : 1 ≤ d) (n : ℕ) (x : Fin d → ℤ) :
    (zd d).laplacian (zdGreenN d n) x = Fker d (n + 1) x - Fker d 0 x := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have e : zdGreenN d n = fun y => (1 / (2 * (d : ℝ))) * ∑ k ∈ Finset.range (n + 1), Fker d k y := by
    funext y; exact zdGreenN_eq hd n y
  rw [e, laplacian_const_mul, laplacian_sum]
  simp_rw [laplacian_Fker hd]
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => Fker d k x)]
  field_simp

/-- `Δ𝒢 = -δ_0` for `d ≥ 3` (book line 548, `eq:laplacianofgreen`): `Δ𝒢_n = -δ_0 + P_0{X_{n+1} = ·}` and `P_0{X_{n+1} = x} → 0`. -/
theorem laplacian_zdGreen (hd : 3 ≤ d) (x : Fin d → ℤ) :
    (zd d).laplacian (zdGreen d) x = -(if x = 0 then 1 else 0) := by
  have hd1 : 1 ≤ d := by omega
  have h1 : Tendsto (fun n : ℕ => (zd d).laplacian (zdGreenN d n) x) atTop (𝓝 ((zd d).laplacian (zdGreen d) x)) := by
    have hg : ∀ y, zdGreen d y = (1 / (2 * (d : ℝ))) * ∑' k, Fker d k y := zdGreen_eq hd
    simp only [zd_laplacian_apply]
    have t := fun y => tendsto_zdGreenN hd y
    have : zdGreen d = fun y => (1 / (2 * (d : ℝ))) * ∑' k, Fker d k y := funext hg
    rw [this]
    exact tendsto_finsetSum _ (fun i _ => (((t _).add (t _))).sub (tendsto_const_nhds.mul (t x)))
  have h2 : Tendsto (fun n : ℕ => (zd d).laplacian (zdGreenN d n) x) atTop (𝓝 (0 - Fker d 0 x)) := by
    simp_rw [laplacian_zdGreenN hd1]
    have : Tendsto (fun n : ℕ => Fker d (n + 1) x) atTop (𝓝 0) :=
      ((summable_Fker hd x).tendsto_atTop_zero).comp (tendsto_add_atTop_nat 1)
    exact this.sub tendsto_const_nhds
  have := tendsto_nhds_unique h1 h2
  rw [this, Fker_zero]
  ring

end Crude

/-! ### Library facts on `𝒢_A` (book lines 835-868): finiteness for finite `A`, the first-step equation -/

section KilledLib

theorem coe_enat_eq_tsum (t : ℕ∞) : (t : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top]
    have : ∀ n : ℕ, ((n : ℕ∞) < ⊤) := fun n => ENat.coe_lt_top n
    simp only [this, if_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun n hn => if_pos (by exact_mod_cast Finset.mem_range.1 hn))]
      simp
    · intro n hn
      rw [if_neg]
      have := Finset.mem_range.not.1 hn
      exact not_lt.2 (by exact_mod_cast not_lt.1 this)

theorem lintegral_enat_eq (T : (ℕ → ℝ) → ℕ∞) (hT : Measurable T) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂driverLaw = ∑' n : ℕ, driverLaw {ω | (n : ℕ∞) < T ω} := by
  have hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < T ω} := fun n => hT (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet
  simp_rw [coe_enat_eq_tsum (T _)]
  rw [lintegral_tsum fun n => (Measurable.ite (hm n) measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  have : (fun ω => if (n : ℕ∞) < T ω then (1 : ℝ≥0∞) else 0) = {ω | (n : ℕ∞) < T ω}.indicator 1 := by
    funext ω; simp [Set.indicator]
  rw [this, lintegral_indicator_one (hm n)]

/-- The killing time `τ_{A^c}` is at most the exit time of a ball containing `A`. -/
theorem hitTime_compl_le_exit (A : Set (Fin d → ℤ)) (r : ℝ) (hA : A ⊆ zdBall d r) (x : Fin d → ℤ) (ω : ℕ → ℝ) :
    Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ≤ exitT d r x ω := by
  unfold exitT
  by_cases h : Digraph.hitTime ((zd d).outerBoundary (zdBall d r)) ((zd d).walkPath x ω) = ⊤
  · rw [h]; exact le_top
  · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ h
    rw [hjeq]
    refine Digraph.hitT_le_of_mem Aᶜ _ j ?_
    intro hjA
    exact (hj.1 (hA hjA))

/-- For finite `A` the sum defining `𝒢_A(x, y)` is finite (book lines 835-837, by `l.ballexittime`). -/
theorem killedGreen_lt_top (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) :
    zdKilledGreen d A x y < ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd0 : (2 * d : ℝ≥0∞) ≠ 0 := by
    have : (2 * d : ℝ≥0∞) = ((2 * d : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [this]; exact_mod_cast (by omega : 2 * d ≠ 0)
  unfold zdKilledGreen
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity)) ?_
  by_cases hx : x ∈ A
  · obtain ⟨M, hM⟩ := (hA.image zdNorm).bddAbove
    set r : ℝ := max M 0 + 1 with hr
    have hr0 : 0 < r := by positivity
    have hAr : A ⊆ zdBall d r := fun z hz => by
      have := hM ⟨z, hz, rfl⟩
      show zdNorm z < r
      linarith [le_max_left M 0]
    have hxr : x ∈ zdBall d r := hAr hx
    have hle : ∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} ≤
        ∑' n : ℕ, driverLaw {ω | (n : ℕ∞) < exitT d r x ω} := by
      refine ENNReal.tsum_le_tsum fun n => measure_mono fun ω hω => ?_
      exact lt_of_lt_of_le hω.2 (hitTime_compl_le_exit A r hAr x ω)
    rw [← lintegral_enat_eq _ measurable_exitT] at hle
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 (lintegral_exitT_ne_top hd hr0 hxr))
  · have : ∀ n : ℕ, {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} = ∅ := by
      intro n
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      rw [Digraph.hitTime_of_mem Aᶜ _ (by simpa [Digraph.walkPath] using hx)]
      exact zero_le
    simp [this]

/-- `P_x{X_n = y, n < τ_{A^c}}`. -/
noncomputable def kP (d : ℕ) (A : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) : ℝ≥0∞ :=
  driverLaw {ω | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}

theorem measurableSet_kP (A : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
  ((Digraph.measurable_walkPath_apply (zd d) x n) (measurableSet_singleton y)).inter
    (((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)) (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet)

theorem zdKilledGreen_eq_tsum (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    zdKilledGreen d A x y = (2 * d : ℝ≥0∞)⁻¹ * ∑' n : ℕ, kP d A n x y := rfl

theorem kP_zero (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) (hx : x ∈ A) :
    kP d A 0 x y = if x = y then 1 else 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold kP
  have hpos : ∀ ω : ℕ → ℝ, (0 : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := by
    intro ω
    by_contra h
    have h0 : Digraph.hitTime Aᶜ ((zd d).walkPath x ω) = 0 := by simpa using h
    have hne : Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ≠ ⊤ := by rw [h0]; exact ENat.coe_ne_top 0
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hne
    rw [h0] at hjeq
    have : j = 0 := by exact_mod_cast hjeq.symm
    subst this
    exact hj (by simpa [Digraph.walkPath] using hx)
  by_cases h : x = y
  · subst h
    have : {ω : ℕ → ℝ | (zd d).walkPath x ω 0 = x ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} = Set.univ := by
      ext ω; simp [Digraph.walkPath, hpos ω]
    rw [this]; simp
  · have : {ω : ℕ → ℝ | (zd d).walkPath x ω 0 = y ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} = ∅ := by
      ext ω; simp [Digraph.walkPath, h]
    rw [this]; simp [h]

theorem kP_succ (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) (hx : x ∈ A) :
    kP d A (n + 1) x y = ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d A n ((zd d).head x k) y := by
  have hdeg : 0 < (zd d).deg x := by show 0 < 2 * d; omega
  have hev : ∀ z : Fin d → ℤ, {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ => p (n + 1) = y ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p)
      (seqCons x ((zd d).walkPath z ω))} =
      {ω | (zd d).walkPath z ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath z ω)} := by
    intro z
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [Digraph.hitTime_seqCons_of_not_mem Aᶜ x _ (by simpa using hx)]
    show _ ∧ _ ↔ _ ∧ _
    have : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
    rw [this, ENat.add_lt_add_iff_right (k := 1) (by simp)]
    rfl
  have := (zd d).driverLaw_walkPath_firstStep x hdeg
    (fun p : ℕ → Fin d → ℤ => p (n + 1) = y ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p)
    (fun z => by rw [hev z]; exact measurableSet_kP A n z y)
  unfold kP
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev]
  congr 1
  show (((2 * d : ℕ) : ℝ≥0∞))⁻¹ = (2 * d : ℝ≥0∞)⁻¹
  push_cast; rfl

/-- First-step equation for the killed Green function, `x ∈ A` (book line 846: "conditioning on the first step"):
`𝒢_A(x, y) = (2d)⁻¹ 1{x = y} + (2d)⁻¹ ∑_{z ∼ x} 𝒢_A(z, y)`. -/
theorem killedGreen_firstStep (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) (hx : x ∈ A) :
    zdKilledGreen d A x y = (2 * d : ℝ≥0∞)⁻¹ * (if x = y then 1 else 0) +
      (2 * d : ℝ≥0∞)⁻¹ * ∑ k : Fin (2 * d), zdKilledGreen d A ((zd d).head x k) y := by
  have h1 : ∑' n : ℕ, kP d A n x y = kP d A 0 x y + ∑' n : ℕ, kP d A (n + 1) x y :=
    tsum_eq_zero_add' (f := fun n : ℕ => kP d A n x y) ENNReal.summable
  have h2 : ∑' n : ℕ, kP d A (n + 1) x y = ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * ∑' n : ℕ, kP d A n ((zd d).head x k) y := by
    simp_rw [kP_succ hd A _ x y hx]
    rw [Summable.tsum_finsetSum (fun k _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left
  simp only [zdKilledGreen_eq_tsum]
  rw [h1, h2, kP_zero A x y hx, mul_add, ← Finset.mul_sum]

/-- The Poisson equation in the first variable (the first-step half of `eq:discrete-killed-green-laplacian`, book lines 846-850):
for finite `A`, `x ∈ A` and every `y`, `Δ_x 𝒢_A(x, y) = -δ_y(x)`. -/
theorem killedGreen_poisson_fst (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) (hx : x ∈ A) :
    (zd d).laplacian (fun z => (zdKilledGreen d A z y).toReal) x = -(if x = y then 1 else 0) := by
  have e := congrArg ENNReal.toReal (killedGreen_firstStep hd A x y hx)
  have hfin : ∀ z, zdKilledGreen d A z y ≠ ⊤ := fun z => (killedGreen_lt_top hd A hA z y).ne
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hdne : d ≠ 0 := by omega
  have hinv0 : ((2 * d : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [hdne])
  have hinv : ((2 * d : ℝ≥0∞)⁻¹).toReal = ((2 * (d : ℝ)))⁻¹ := by simp
  have hite : ((if x = y then (1 : ℝ≥0∞) else 0)).toReal = if x = y then 1 else 0 := by split_ifs <;> simp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hinv0 (by split_ifs <;> simp))
      (ENNReal.mul_ne_top hinv0 (ENNReal.sum_ne_top.2 fun k _ => hfin _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum (fun k _ => hfin _), hinv, hite] at e
  rw [laplacian_zd_eq]
  have : ∑ k : Fin (2 * d), (zdKilledGreen d A ((zd d).head x k) y).toReal =
      2 * d * (zdKilledGreen d A x y).toReal - (if x = y then 1 else 0) := by
    rw [e]
    field_simp
    ring
  rw [this]
  ring

open scoped Classical in
/-- `1_A`. -/
noncomputable def indA (A : Set (Fin d → ℤ)) (a : Fin d → ℤ) : ℝ≥0∞ := if a ∈ A then 1 else 0

theorem kP_of_not_mem (A : Set (Fin d → ℤ)) (n : ℕ) (a b : Fin d → ℤ) (ha : a ∉ A) : kP d A n a b = 0 := by
  unfold kP
  have : {ω : ℕ → ℝ | (zd d).walkPath a ω n = b ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    rw [Digraph.hitTime_of_mem Aᶜ _ (by simpa [Digraph.walkPath] using ha)]
    exact zero_le
  rw [this]; simp

open scoped Classical in
theorem kP_zero' (A : Set (Fin d → ℤ)) (a b : Fin d → ℤ) : kP d A 0 a b = indA A a * (if a = b then 1 else 0) := by
  unfold indA
  by_cases ha : a ∈ A
  · rw [kP_zero A a b ha]; simp [ha]
  · rw [kP_of_not_mem A 0 a b ha]; simp [ha]

theorem kP_succ' (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (n : ℕ) (a b : Fin d → ℤ) :
    kP d A (n + 1) a b = indA A a * ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d A n ((zd d).head a k) b := by
  classical
  unfold indA
  by_cases ha : a ∈ A
  · rw [kP_succ hd A n a b ha]; simp [ha]
  · rw [kP_of_not_mem A _ a b ha]; simp [ha]

/-- Last-step equation `P_a{X_{n+1} = b, n + 1 < τ} = 1_A(b) ∑_{w ∼ b} (2d)⁻¹ P_a{X_n = w, n < τ}` (the counting identity behind the
symmetry of `𝒢_A`, book lines 838-841; same induction as `DiracPlusOne.pj_succ_last`). -/
theorem kP_last (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) : ∀ (n : ℕ) (a b : Fin d → ℤ),
    kP d A (n + 1) a b = indA A b * ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d A n a ((zd d).head b k) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b
    rw [kP_succ' hd A 0 a b]
    simp only [kP_zero']
    have hc : ∀ a b : Fin d → ℤ, ∑ k : Fin (2 * d), (if (zd d).head a k = b then (1 : ℝ≥0∞) else 0) = ((zd d).adj a b : ℝ≥0∞) := by
      intro a b
      unfold Digraph.adj
      rw [Finset.card_filter]
      push_cast
      rfl
    have hadj : (zd d).adj a b = (zd d).adj b a := by
      rw [Digraph.adj_eq_ite_of_simple (zd d) (zd_isSimple d), Digraph.adj_eq_ite_of_simple (zd d) (zd_isSimple d)]
      exact if_congr (zd_isSymmetric d a b) rfl rfl
    have hL : ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * (indA A ((zd d).head a k) * (if (zd d).head a k = b then 1 else 0)) =
        (2 * d : ℝ≥0∞)⁻¹ * indA A b * ((zd d).adj a b : ℝ≥0∞) := by
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : (zd d).head a k = b
      · rw [h]; simp
      · simp [h]
    have hR : ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * (indA A a * (if a = (zd d).head b k then 1 else 0)) =
        (2 * d : ℝ≥0∞)⁻¹ * indA A a * ((zd d).adj b a : ℝ≥0∞) := by
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : (zd d).head b k = a
      · rw [if_pos h.symm, if_pos h]; ring
      · rw [if_neg (Ne.symm h), if_neg h]; simp
    rw [hL, hR, hadj]
    ring
  | succ n ih =>
    intro a b
    rw [kP_succ' hd A (n + 1) a b]
    simp_rw [ih _ b]
    rw [show indA A b * ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d A (n + 1) a ((zd d).head b k) =
        indA A b * ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * (indA A a * ∑ i : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d A n ((zd d).head a i) ((zd d).head b k)) by
      simp_rw [kP_succ' hd A n a]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

/-- The killed Green function is symmetric: `𝒢_A(x, y) = 𝒢_A(y, x)` (book lines 838-841, by reversing paths, here in the equivalent form
of the first-step and last-step equations). -/
theorem kP_symm (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) : ∀ (n : ℕ) (a b : Fin d → ℤ), kP d A n a b = kP d A n b a := by
  intro n
  induction n with
  | zero =>
    intro a b
    rw [kP_zero', kP_zero']
    by_cases h : a = b
    · rw [h]
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro a b
    rw [kP_succ' hd A n a b, kP_last hd A n b a]
    simp_rw [ih _ b]

theorem killedGreen_symm (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : zdKilledGreen d A x y = zdKilledGreen d A y x := by
  simp only [zdKilledGreen_eq_tsum, kP_symm hd A _ x y]

/-- The Poisson equation `Δ_y 𝒢_A(x, y) = -δ_x(y)` for `y ∈ A` (book `eq:discrete-killed-green-laplacian`, lines 846-850), for finite `A`. -/
theorem killedGreen_poisson (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) (hy : y ∈ A) :
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y = -(if y = x then 1 else 0) := by
  have := killedGreen_poisson_fst hd A hA y x hy
  simpa [killedGreen_symm hd A x] using this

end KilledLib

/-! ### The representation `eq:killed-green-representation` (book lines 852-866) -/

section Representation

open PotentialKernel

/-- `Δ(f - g) = Δf - Δg` (used for the difference in lines 255-256). -/
theorem laplacian_sub_apply (f g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun z => f z - g z) x = (zd d).laplacian f x - (zd d).laplacian g x := by
  unfold Digraph.laplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laplacian_shift_zd (f : (Fin d → ℤ) → ℝ) (y z : Fin d → ℤ) :
    (zd d).laplacian (fun w => f (w - y)) z = (zd d).laplacian f (z - y) := by
  rw [zd_laplacian_apply, zd_laplacian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_sub_right_comm z, sub_right_comm z]

/-- `Δ𝒢 = -δ₀` on `ℤ^d` for every `d ≥ 2` (65beea4 lines 70-71): `laplacian_zdGreen` for `d ≥ 3`, and
`Δa = δ₀` (`laplacian_potentialKernel`) for `d = 2`, where `𝒢 = -a`. -/
theorem laplacian_zdGreen_all (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (zd d).laplacian (zdGreen d) x = -(if x = 0 then 1 else 0) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · have hd2 : d = 2 := by omega
    subst hd2
    have e : zdGreen 2 = fun z => (-1 : ℝ) * potentialKernel 2 z := by
      funext z; unfold zdGreen; rw [if_pos (le_refl 2)]; ring
    rw [e, laplacian_const_mul, laplacian_potentialKernel]
    ring
  · exact laplacian_zdGreen h x

theorem killedGreen_of_not_mem (A : Set (Fin d → ℤ)) (z y : Fin d → ℤ) (hz : z ∉ A) : zdKilledGreen d A z y = 0 := by
  simp [zdKilledGreen_eq_tsum, kP_of_not_mem A _ z y hz]

/-- The representation `𝒢_A(x, y) = 𝒢(x - y) - E_x 𝒢(X_τ - y)` for finite `A`, `x ∈ A` (book `eq:killed-green-representation`): the function
`𝒢(· - y) - 𝒢_A(·, y)` and `x ↦ E_x 𝒢(X_τ - y)` are both harmonic in `A` with the same boundary values `𝒢(· - y)`; they agree by the minimum
principle (uniqueness for the discrete Dirichlet problem). Any `y` is allowed (Poisson equation in the first variable). -/
theorem killedGreen_representation (hd : 2 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) (hx : x ∈ A) :
    (zdKilledGreen d A x y).toReal = zdGreen d (x - y) - zdExitExp d A (fun z => zdGreen d (z - y)) x := by
  have hd1 : 1 ≤ d := by omega
  set h₀ : (Fin d → ℤ) → ℝ := fun z => zdGreen d (z - y) with hh₀
  obtain ⟨hbd, hhar⟩ := BallExit.exitharmonic d hd1 A hA h₀ (zdExitExp d A h₀) (fun x => rfl)
  set u : (Fin d → ℤ) → ℝ := fun z => zdGreen d (z - y) - (zdKilledGreen d A z y).toReal - zdExitExp d A h₀ z with hu
  have hΔu : ∀ z ∈ A, (zd d).laplacian u z = 0 := by
    intro z hz
    have e1 : (zd d).laplacian (fun w => zdGreen d (w - y)) z = -(if z - y = 0 then 1 else 0) := by
      rw [laplacian_shift_zd, laplacian_zdGreen_all hd]
    have e2 := killedGreen_poisson_fst hd1 A hA z y hz
    have e3 := hhar z hz
    have e12 : (zd d).laplacian (fun w => zdGreen d (w - y) - (zdKilledGreen d A w y).toReal) z =
        (zd d).laplacian (fun w => zdGreen d (w - y)) z - (zd d).laplacian (fun w => (zdKilledGreen d A w y).toReal) z :=
      laplacian_sub_apply (fun w => zdGreen d (w - y)) (fun w => (zdKilledGreen d A w y).toReal) z
    have e123 : (zd d).laplacian u z = (zd d).laplacian (fun w => zdGreen d (w - y) - (zdKilledGreen d A w y).toReal) z -
        (zd d).laplacian (zdExitExp d A h₀) z :=
      laplacian_sub_apply (fun w => zdGreen d (w - y) - (zdKilledGreen d A w y).toReal) (zdExitExp d A h₀) z
    rw [e123, e12, e1, e2, e3]
    by_cases hzy : z = y
    · simp [hzy]
    · have : z - y ≠ 0 := fun h => hzy (sub_eq_zero.1 h)
      simp [hzy, this]
  have hu0 : ∀ z ∈ (zd d).outerBoundary A, u z = 0 := by
    intro z hz
    have hzA : z ∉ A := hz.1
    have := hbd z hz
    show zdGreen d (z - y) - (zdKilledGreen d A z y).toReal - zdExitExp d A h₀ z = 0
    rw [killedGreen_of_not_mem A z y hzA, this]
    simp [hh₀]
  have hne : A.Nonempty := ⟨x, hx⟩
  obtain ⟨-, h1⟩ := zd_discreteMP d hd1 A hA hne u (fun z hz => (hΔu z hz).le)
  obtain ⟨-, h2⟩ := zd_discreteMP d hd1 A hA hne (fun z => (-1 : ℝ) * u z)
    (fun z hz => by rw [laplacian_const_mul, hΔu z hz]; simp)
  obtain ⟨p, hp, hpx⟩ := h1 x (Or.inl hx)
  obtain ⟨q, hq, hqx⟩ := h2 x (Or.inl hx)
  rw [hu0 p hp] at hpx
  rw [hu0 q hq] at hqx
  have hux : u x = 0 := by linarith
  simp only [hu] at hux
  linarith

end Representation

end LaplacianGrowth.KilledGreen

/-! Moved from `Potential/DiscreteHarnackBalls.lean` (shared by several modules). -/

namespace LaplacianGrowth.DiscreteHarnack

noncomputable section

open BallExit
variable {d : ℕ}

/-- `|y| ≤ |x| + 1` for a neighbour `y` of `x` (from `|y|² ≤ (|x| + 1)²`; FILL). -/
theorem zdNorm_le_of_adj {x y : Fin d → ℤ} (h : (zd d).Adj x y) : zdNorm y ≤ zdNorm x + 1 := by
  have h1 := adj_nsq_le h
  rw [← zdNorm_sq] at h1
  have h0 := zdNorm_nonneg x
  have h2 := zdNorm_nonneg y
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith

end

end LaplacianGrowth.DiscreteHarnack

/-! Moved from `Potential/ExitDistribution.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExitDistribution

noncomputable section

open MeasureTheory
open scoped ENNReal
open BallExit KilledGreen
variable {d : ℕ}

/-- Consecutive positions of simple random walk on `ℤ^d` are neighbours. -/
theorem walkPath_adj (hd : 1 ≤ d) (x : Fin d → ℤ) (ω : ℕ → ℝ) (j : ℕ) :
    (zd d).Adj ((zd d).walkPath x ω j) ((zd d).walkPath x ω (j + 1)) := by
  rw [walkPath_succ_zd hd]
  exact ⟨_, rfl⟩

end

end LaplacianGrowth.ExitDistribution
