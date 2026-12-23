import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Potential.SlicedBall
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.ExitDistribution

/-!
The probability that the walk started at `z` survives in the ball of radius `R` for more than `q` steps.

With `s = R + 1 - |z|`, it is at most a constant times `s / √q`, and also at most `3 R s / q`. The second bound is
Markov's inequality for the exit time. The first one comes from the walk in the direction of `z`: two martingales,
stopped when this coordinate leaves an interval of length about `√q + s`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Survival

open Digraph BallExit PolynomialGrowth

variable {d : ℕ}

/-- The second bound: Markov's inequality for the exit time. -/
lemma survival_markov (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) {z : Fin d → ℤ} (hz : z ∈ zdBall d R) {q : ℕ}
    (hq : 1 ≤ q) :
    (driverLaw {ω | (q : ℕ∞) < hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω)}).toReal
      ≤ 3 * R * (R + 1 - zdNorm z) / q := by
  have hR0 : 0 < R := by linarith
  have hzR : zdNorm z < R := hz
  have hz0 : 0 ≤ zdNorm z := BallExit.zdNorm_nonneg z
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set τ : (ℕ → ℝ) → ℕ∞ := fun ω => hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω) with hτ
  have hτm : Measurable τ := (measurable_hitTime _).comp (measurable_walkPath (zd d) z)
  have hexp : (zd d).expHitTime ((zd d).outerBoundary (zdBall d R)) z = ∫⁻ ω, ((τ ω : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    unfold expHitTime
    refine lintegral_congr fun ω => ?_
    rw [ExitDistribution.hitTime_bdry_eq_compl hd _ hz]
  have hle : (q : ℝ≥0∞) * driverLaw {ω | (q : ℕ∞) < τ ω} ≤ ENNReal.ofReal (3 * R * (R + 1 - zdNorm z)) := by
    calc (q : ℝ≥0∞) * driverLaw {ω | (q : ℕ∞) < τ ω}
        ≤ (q : ℝ≥0∞) * driverLaw {ω | (q : ℝ≥0∞) ≤ ((τ ω : ℕ∞) : ℝ≥0∞)} := by
          refine mul_le_mul_right (measure_mono fun ω (hω : (q : ℕ∞) < τ ω) => ?_) _
          exact_mod_cast hω.le
      _ ≤ ∫⁻ ω, ((τ ω : ℕ∞) : ℝ≥0∞) ∂driverLaw :=
          mul_meas_ge_le_lintegral ((measurable_of_countable ENat.toENNReal).comp hτm) _
      _ ≤ ENNReal.ofReal ((R + 1) ^ 2 - zdNorm z ^ 2) := by
          rw [← hexp]
          exact (ballexittime d hd R hR0 z hz).2.le
      _ ≤ ENNReal.ofReal (3 * R * (R + 1 - zdNorm z)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (show R + 1 + zdNorm z ≤ 3 * R by linarith)
            (show 0 ≤ R + 1 - zdNorm z by linarith)
          linear_combination this
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))] at h
  rw [le_div_iff₀ hq0, mul_comm]
  exact h

/-- A unit vector in the direction of the site `z`. -/
lemma exists_direction (hd : 1 ≤ d) (z : Fin d → ℤ) : ∃ ν : EucSpace d, ‖ν‖ = 1 ∧ bd ν z = zdNorm z := by
  by_cases hz : z = 0
  · refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, ?_⟩
    simp [hz, bd, zdNorm]
  · have h0 : zdNorm z ≠ 0 := by
      intro h
      rw [← norm_zdToEuc, norm_eq_zero] at h
      refine hz (funext fun i => ?_)
      have := congrArg (fun v : EucSpace d => v i) h
      simpa [zdToEuc] using this
    have hn : ‖(zdNorm z)⁻¹ • zdToEuc d z‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (BallExit.zdNorm_nonneg z), norm_zdToEuc, inv_mul_cancel₀ h0]
    refine ⟨_, hn, ?_⟩
    rw [← inner_eq_bd, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_zdToEuc]
    field_simp

/-- The coordinate along `ν` at a time when the walk has been between `-a` and `s` at all earlier times. -/
lemma coord_range (hd : 1 ≤ d) {ν : EucSpace d} (hν : ‖ν‖ = 1) {z : Fin d → ℤ} (hνz : bd ν z = zdNorm z)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ω : ℕ → ℝ) (n : ℕ)
    (hn : ∀ j < n, -a < bd ν ((zd d).walkPath z ω j) - zdNorm z ∧ bd ν ((zd d).walkPath z ω j) - zdNorm z < s) :
    -a - 1 ≤ bd ν ((zd d).walkPath z ω n) - zdNorm z ∧ bd ν ((zd d).walkPath z ω n) - zdNorm z ≤ s + 1 := by
  cases n with
  | zero =>
    rw [show (zd d).walkPath z ω 0 = z from rfl, hνz]
    constructor <;> linarith
  | succ j =>
    have h1 := hn j (Nat.lt_succ_self j)
    have h2 := bd_head_bounds hν ((zd d).walkPath z ω j) (idx hd (ω j))
    rw [← walkPath_succ_zd hd] at h2
    constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]

/-- The first martingale: the mean of the stopped time. -/
lemma mean_time (hd : 1 ≤ d) {ν : EucSpace d} (hν : ‖ν‖ = 1) {z : Fin d → ℤ} (hνz : bd ν z = zdNorm z)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) {T : (ℕ → ℝ) → ℕ∞} (hTs : IsStoppingTime driverFiltration T) {q : ℕ}
    {k : (ℕ → ℝ) → ℕ} (hk : ∀ ω, k ω = (min (q : ℕ∞) (T ω)).toNat) (hkq : ∀ ω, k ω ≤ q)
    (hkint : Integrable (fun ω => (k ω : ℝ)) driverLaw)
    (hbefore : ∀ ω, ∀ j < k ω, -a < bd ν ((zd d).walkPath z ω j) - zdNorm z ∧
      bd ν ((zd d).walkPath z ω j) - zdNorm z < s) :
    ∫ ω, (k ω : ℝ) ∂driverLaw ≤ d * ((s + 1) * (a + 1)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set f : (Fin d → ℤ) → ℝ := fun y => (s + 1 - (bd ν y - zdNorm z)) * (a + 1 + (bd ν y - zdNorm z)) with hf
  -- the walk stays in a bounded set for `q` steps, so `f` can be cut off
  choose c hc using fun j => nsq_walkPath_bound hd z j
  have hc0 : ∀ j, 0 ≤ c j := fun j => (nsq_nonneg _).trans (hc j fun _ => 0)
  set B : ℝ := ∑ j ∈ Finset.range (q + 1), c j with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hc0 j
  have hwalk : ∀ j ≤ q, ∀ ω, nsq ((zd d).walkPath z ω j) ≤ B := fun j hj ω =>
    (hc j ω).trans (Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  set g : (Fin d → ℤ) → ℝ := fun y => if nsq y ≤ 2 * B + 2 then f y else 0 with hg
  have hgf : ∀ y, nsq y ≤ 2 * B + 2 → g y = f y := fun y hy => if_pos hy
  obtain ⟨Mb, hMb⟩ := bounded_on_nsq f (2 * B + 2)
  have hgb : ∀ y, |g y| ≤ max Mb 0 := fun y => by
    by_cases hy : nsq y ≤ 2 * B + 2
    · rw [hgf y hy]
      exact (hMb y hy).trans (le_max_left _ _)
    · rw [show g y = 0 from if_neg hy, abs_zero]
      exact le_max_right _ _
  have hΔf : ∀ y, (zd d).laplacian f y = -2 := fun y => by
    have hi : ∀ i : Fin d, f (y + Pi.single i 1) + f (y - Pi.single i 1) - 2 * f y = -2 * ν i ^ 2 := fun i => by
      simp only [hf, bd_add_single, bd_sub_single]
      ring
    rw [zd_laplacian_apply]
    simp only [hi]
    rw [← Finset.mul_sum, sum_sq_eq_one hν, mul_one]
  have hΔg : ∀ j < q, ∀ ω, (zd d).laplacian g ((zd d).walkPath z ω j) = -2 := fun j hj ω => by
    rw [← hΔf ((zd d).walkPath z ω j)]
    unfold Digraph.laplacian
    have hy := hwalk j hj.le ω
    have h0 : g ((zd d).walkPath z ω j) = f ((zd d).walkPath z ω j) := hgf _ (by linarith)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : g ((zd d).head ((zd d).walkPath z ω j) i) = f ((zd d).head ((zd d).walkPath z ω j) i) :=
      hgf _ ((nsq_head_le' _ i).trans (by linarith))
    rw [h0, h1]
  have hgz : g z = (s + 1) * (a + 1) := by
    have h0 : nsq z ≤ B := hwalk 0 (Nat.zero_le _) fun _ => 0
    rw [hgf z (by linarith)]
    simp [hf, hνz]
  have hM := KilledGreen.martingale_Mg hd g hgb z
  have hstopped : ∀ ω, stoppedProcess (KilledGreen.Mg g z) T q ω = KilledGreen.Mg g z (k ω) ω := fun ω => by
    rw [stoppedProcess_eq_toNat, hk]
  have hMint : Integrable (fun ω => KilledGreen.Mg g z (k ω) ω) driverLaw :=
    (integrable_stoppedProcess hTs hM.integrable q).congr (ae_of_all _ hstopped)
  have hMexp : ∫ ω, KilledGreen.Mg g z (k ω) ω ∂driverLaw = (s + 1) * (a + 1) := by
    have h1 := dost_expectation_stopped hM hTs q
    rw [integral_congr_ae (ae_of_all _ hstopped)] at h1
    have h0 : ∀ ω, KilledGreen.Mg g z 0 ω = (s + 1) * (a + 1) := fun ω => by
      simp [KilledGreen.Mg, show (zd d).walkPath z ω 0 = z from rfl, hgz]
    rw [h1]
    simp [h0]
  have hMge : ∀ ω, (k ω : ℝ) / d ≤ KilledGreen.Mg g z (k ω) ω := fun ω => by
    have hsum : ∑ j ∈ Finset.range (k ω), (zd d).laplacian g ((zd d).walkPath z ω j) = (k ω : ℝ) * -2 := by
      rw [Finset.sum_congr rfl fun j hj => hΔg j ((Finset.mem_range.1 hj).trans_le (hkq ω)) ω,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr := coord_range hd hν hνz ha hs ω (k ω) (hbefore ω)
    have hf0 : 0 ≤ f ((zd d).walkPath z ω (k ω)) := mul_nonneg (by linarith [hr.2]) (by linarith [hr.1])
    have hX := hwalk _ (hkq ω) ω
    rw [KilledGreen.Mg, hsum, hgf _ (by linarith)]
    have e : (2 * (d : ℝ))⁻¹ * ((k ω : ℝ) * -2) = -((k ω : ℝ) / d) := by field_simp
    rw [e]
    linarith
  have h1 := integral_mono (hkint.div_const (d : ℝ)) hMint hMge
  rw [integral_div, hMexp, div_le_iff₀ hd0] at h1
  linarith

/-- The second martingale: the stopped coordinate has mean zero. -/
lemma mean_coord (hd : 1 ≤ d) {ν : EucSpace d} {z : Fin d → ℤ} (hνz : bd ν z = zdNorm z) (s : ℝ)
    {T : (ℕ → ℝ) → ℕ∞} (hTs : IsStoppingTime driverFiltration T) {q : ℕ} {k : (ℕ → ℝ) → ℕ}
    (hk : ∀ ω, k ω = (min (q : ℕ∞) (T ω)).toNat) :
    Integrable (fun ω => s + 1 - (bd ν ((zd d).walkPath z ω (k ω)) - zdNorm z)) driverLaw ∧
      ∫ ω, (s + 1 - (bd ν ((zd d).walkPath z ω (k ω)) - zdNorm z)) ∂driverLaw = s + 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set h : (Fin d → ℤ) → ℝ := fun y => s + 1 - (bd ν y - zdNorm z) with hh
  have hΔh : ∀ y, (zd d).laplacian h y = 0 := fun y => by
    have hi : ∀ i : Fin d, h (y + Pi.single i 1) + h (y - Pi.single i 1) - 2 * h y = 0 := fun i => by
      simp only [hh, bd_add_single, bd_sub_single]
      ring
    rw [zd_laplacian_apply]
    exact Finset.sum_eq_zero fun i _ => hi i
  have hN := martingale_harmonic hd h (harmonic_of_laplacian h hΔh) z
  have hstopped : ∀ ω, stoppedProcess (fun n ω => h ((zd d).walkPath z ω n)) T q ω = h ((zd d).walkPath z ω (k ω)) :=
    fun ω => by rw [stoppedProcess_eq_toNat, hk]
  refine ⟨(integrable_stoppedProcess hTs hN.integrable q).congr (ae_of_all _ hstopped), ?_⟩
  have h1 := dost_expectation_stopped hN hTs q
  rw [integral_congr_ae (ae_of_all _ hstopped)] at h1
  have h0 : ∀ ω, h ((zd d).walkPath z ω 0) = s + 1 := fun ω => by
    simp [hh, show (zd d).walkPath z ω 0 = z from rfl, hνz]
  refine h1.trans ?_
  simp [h0]

/-- The first bound, from two martingales stopped when the coordinate along `z` leaves `(-√q, s)`. -/
lemma survival_sqrt (hd : 1 ≤ d) {R : ℝ} {z : Fin d → ℤ} (hz : z ∈ zdBall d R) {q : ℕ} (hq : 1 ≤ q) :
    (driverLaw {ω | (q : ℕ∞) < hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω)}).toReal
      ≤ (4 * d + 2) * (R + 1 - zdNorm z) / Real.sqrt q := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hzR : zdNorm z < R := hz
  set s : ℝ := R + 1 - zdNorm z with hs
  have hs1 : 1 ≤ s := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set a : ℝ := Real.sqrt q with ha
  have ha1 : 1 ≤ a := Real.one_le_sqrt.2 (by exact_mod_cast hq)
  have ha0 : 0 < a := by linarith
  have haq : a ^ 2 = q := Real.sq_sqrt hq0.le
  obtain ⟨ν, hν, hνz⟩ := exists_direction hd z
  set H : Set (Fin d → ℤ) := {y | bd ν y - zdNorm z ≤ -a ∨ s ≤ bd ν y - zdNorm z} with hH
  set T : (ℕ → ℝ) → ℕ∞ := fun ω => hitTime H ((zd d).walkPath z ω) with hT
  have hTs : IsStoppingTime driverFiltration T := isStoppingTime_hitTime z H
  have hTm : Measurable T := (measurable_hitTime _).comp (measurable_walkPath (zd d) z)
  set k : (ℕ → ℝ) → ℕ := fun ω => (min (q : ℕ∞) (T ω)).toNat with hk
  have hkcast : ∀ ω, (k ω : ℕ∞) = min (q : ℕ∞) (T ω) := fun ω =>
    ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top q) (min_le_left _ _))
  have hkq : ∀ ω, k ω ≤ q := fun ω => by
    have : (k ω : ℕ∞) ≤ q := (hkcast ω).trans_le (min_le_left _ _)
    exact_mod_cast this
  have hbefore : ∀ ω, ∀ j < k ω, -a < bd ν ((zd d).walkPath z ω j) - zdNorm z ∧
      bd ν ((zd d).walkPath z ω j) - zdNorm z < s := fun ω j hj => by
    have hjT : (j : ℕ∞) < T ω :=
      lt_of_lt_of_le (by exact_mod_cast hj) ((hkcast ω).trans_le (min_le_right _ _))
    have hmem : (zd d).walkPath z ω j ∉ H := fun hm => (hitT_le_of_mem _ _ j hm).not_gt hjT
    exact ⟨not_le.1 fun h' => hmem (Or.inl h'), not_le.1 fun h' => hmem (Or.inr h')⟩
  have hkm : Measurable fun ω => (k ω : ℝ) :=
    (measurable_of_countable fun t : ℕ∞ => (((min (q : ℕ∞) t).toNat : ℕ) : ℝ)).comp hTm
  have hkint : Integrable (fun ω => (k ω : ℝ)) driverLaw :=
    Integrable.of_bound hkm.aestronglyMeasurable q (ae_of_all _ fun ω => by
      rw [Real.norm_natCast]
      exact_mod_cast hkq ω)
  have hEk := mean_time hd hν hνz ha0.le (by linarith : 0 ≤ s) hTs (k := k) (fun _ => rfl) hkq hkint hbefore
  have hPT : driverLaw.real {ω | (q : ℕ∞) < T ω} ≤ d * ((s + 1) * (a + 1)) / q := by
    have h1 : (q : ℝ) * driverLaw.real {ω | (q : ℝ) ≤ (k ω : ℝ)} ≤ ∫ ω, (k ω : ℝ) ∂driverLaw :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => Nat.cast_nonneg _) hkint _
    have h2 : driverLaw.real {ω | (q : ℕ∞) < T ω} ≤ driverLaw.real {ω | (q : ℝ) ≤ (k ω : ℝ)} := by
      refine measureReal_mono fun ω (hω : (q : ℕ∞) < T ω) => ?_
      have h3 : (k ω : ℕ∞) = q := (hkcast ω).trans (min_eq_left hω.le)
      have h4 : k ω = q := by exact_mod_cast h3
      show (q : ℝ) ≤ (k ω : ℝ)
      rw [h4]
    rw [le_div_iff₀ hq0, mul_comm]
    exact (mul_le_mul_of_nonneg_left h2 hq0.le).trans (h1.trans hEk)
  obtain ⟨hNint, hNexp⟩ := mean_coord hd hνz s hTs (k := k) (fun _ => rfl)
  set τ : (ℕ → ℝ) → ℕ∞ := fun ω => hitTime (zdBall d R)ᶜ ((zd d).walkPath z ω) with hτ
  have hτm : Measurable τ := (measurable_hitTime _).comp (measurable_walkPath (zd d) z)
  set E : Set (ℕ → ℝ) := {ω | (q : ℕ∞) < τ ω ∧ T ω ≤ q} with hE
  have hEm : MeasurableSet E :=
    (hτm (MeasurableSet.of_discrete (s := Set.Ioi (q : ℕ∞)))).inter
      (hTm (MeasurableSet.of_discrete (s := Set.Iic (q : ℕ∞))))
  have hEh : ∀ ω, E.indicator (fun _ => s + 1 + a) ω ≤ s + 1 - (bd ν ((zd d).walkPath z ω (k ω)) - zdNorm z) :=
      fun ω => by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hqτ, hTq⟩ := hω
      have hkT : (k ω : ℕ∞) = T ω := (hkcast ω).trans (min_eq_right hTq)
      obtain ⟨j, hjH, hjT⟩ := hitT_attain H ((zd d).walkPath z ω) (ne_top_of_le_ne_top (ENat.coe_ne_top q) hTq)
      have hjk : j = k ω := by
        have : (j : ℕ∞) = k ω := hjT.symm.trans hkT.symm
        exact_mod_cast this
      rw [hjk] at hjH
      have hball : (zd d).walkPath z ω (k ω) ∈ zdBall d R := by
        by_contra hout
        have h1 : τ ω ≤ (k ω : ℕ∞) := hitT_le_of_mem _ _ _ hout
        exact (h1.trans (by exact_mod_cast hkq ω)).not_gt hqτ
      have hlt : bd ν ((zd d).walkPath z ω (k ω)) - zdNorm z < s := by
        have h1 := (abs_le.1 (abs_bd_le hν ((zd d).walkPath z ω (k ω)))).2
        have h2 : zdNorm ((zd d).walkPath z ω (k ω)) < R := hball
        linarith
      rcases hjH with h1 | h1
      · linarith
      · exact absurd hlt (not_lt.2 h1)
    · rw [Set.indicator_of_notMem hω]
      have := (coord_range hd hν hνz ha0.le (by linarith : 0 ≤ s) ω (k ω) (hbefore ω)).2
      linarith
  have hPE : driverLaw.real E ≤ (s + 1) / a := by
    have h1 := integral_mono ((integrable_const (s + 1 + a)).indicator hEm) hNint hEh
    rw [integral_indicator_const _ hEm, smul_eq_mul, hNexp] at h1
    rw [le_div_iff₀ ha0]
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
  have hsub : {ω | (q : ℕ∞) < τ ω} ⊆ {ω | (q : ℕ∞) < T ω} ∪ E := fun ω hω => by
    rcases lt_or_ge (q : ℕ∞) (T ω) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨hω, h1⟩
  have htot : driverLaw.real {ω | (q : ℕ∞) < τ ω} ≤ d * ((s + 1) * (a + 1)) / q + (s + 1) / a :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hPT hPE))
  refine htot.trans ?_
  have h1 : d * ((s + 1) * (a + 1)) / q ≤ 4 * d * s / a := by
    rw [div_le_div_iff₀ hq0 ha0, ← haq]
    have h2 : (s + 1) * (a + 1) ≤ 2 * s * (2 * a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd0.le ha0.le)
    linear_combination this
  have h3 : (s + 1) / a ≤ 2 * s / a := div_le_div_of_nonneg_right (by linarith) ha0.le
  refine (add_le_add h1 h3).trans (le_of_eq ?_)
  ring

end Survival

/-- The walk from `z` stays in the ball of radius `R` for more than `q` steps with probability at most a constant times
`(R + 1 - |z|) / √q`, and at most `3 R (R + 1 - |z|) / q`. -/
theorem logSurvival_holds : LogSurvivalStatement := fun _d hd _R hR _z hz _q hq =>
  ⟨Survival.survival_sqrt hd hz hq, Survival.survival_markov hd hR hz hq⟩

end LaplacianGrowth.IDLALog
