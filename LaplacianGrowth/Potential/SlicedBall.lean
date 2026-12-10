import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.PolynomialGrowth

/-!
# The sliced ball (`chapter-discrete-potential-theory.tex`, lines 1827-1871)

Martingales `g(X_n)` of simple random walk on `ℤ^d` for discrete harmonic `g`, and the stopped quadratic martingale of `l.slicedball`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.PolynomialGrowth

open BallExit

variable {d : ℕ}

/-- A function on `ℤ^d` is bounded on the sites of bounded squared norm. -/
theorem bounded_on_nsq (g : (Fin d → ℤ) → ℝ) (c : ℝ) : ∃ M : ℝ, ∀ y : Fin d → ℤ, nsq y ≤ c → |g y| ≤ M := by
  have hfin : {y : Fin d → ℤ | nsq y ≤ c}.Finite := by
    refine (Set.finite_Icc (fun _ : Fin d => -⌈c⌉) (fun _ => ⌈c⌉)).subset fun y hy => ?_
    have h1 : ∀ i, |((y i : ℤ) : ℝ)| ≤ c := fun i => by
      have h2 : |((y i : ℤ) : ℝ)| ≤ ((y i : ℤ) : ℝ) ^ 2 := by
        rcases eq_or_ne (y i) 0 with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ |((y i : ℤ) : ℝ)| := by
            have := Int.one_le_abs h
            exact_mod_cast this
          nlinarith [sq_abs ((y i : ℤ) : ℝ)]
      have h3 : ((y i : ℤ) : ℝ) ^ 2 ≤ nsq y :=
        Finset.single_le_sum (f := fun j => ((y j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact h2.trans (h3.trans hy)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.1 (h1 i)).1
      have h2 := Int.le_ceil c
      have : (-(⌈c⌉ : ℤ) : ℝ) ≤ y i := by linarith
      exact_mod_cast this
    · have := (abs_le.1 (h1 i)).2
      have h2 := Int.le_ceil c
      have : (y i : ℝ) ≤ ((⌈c⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  obtain ⟨M, hM⟩ := (hfin.image fun y => |g y|).bddAbove
  exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩

theorem walk_bounded (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (n : ℕ) : ∃ C : ℝ, ∀ ω, |g ((zd d).walkPath x ω n)| ≤ C := by
  obtain ⟨c, hc⟩ := nsq_walkPath_bound hd x n
  obtain ⟨M, hM⟩ := bounded_on_nsq g c
  exact ⟨M, fun ω => hM _ (hc ω)⟩

/-- `∫_s g(X_{n+1}) = ∫_s g(X_n)` for harmonic `g` and events `s` determined by the first `n` instructions. -/
theorem setIntegral_harmonic_succ (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (hg : ∀ y, ∑ k : Fin (2 * d), g ((zd d).head y k) = 2 * d * g y)
    (x : Fin d → ℤ) (n : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, g ((zd d).walkPath x ω (n + 1)) ∂driverLaw = ∫ ω in s, g ((zd d).walkPath x ω n) ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨c, hc⟩ := nsq_walkPath_bound hd x n
  obtain ⟨M, hM⟩ := bounded_on_nsq g (2 * c + 2)
  have hXm : Measurable[driverSigma n] fun ω => (zd d).walkPath x ω n :=
    Digraph.measurable_walkPath_driverSigma (zd d) x n
  set f : Fin (2 * d) → (ℕ → ℝ) → ℝ := fun k ω => g ((zd d).head ((zd d).walkPath x ω n) k) with hf
  have hfm : ∀ k, Measurable[driverSigma n] (f k) := fun k =>
    (measurable_of_countable (fun y => g ((zd d).head y k))).comp hXm
  have hfm' : ∀ k, Measurable (f k) := fun k => (hfm k).mono (walkSM_driverSigma_le n) le_rfl
  have hfb : ∀ k ω, |f k ω| ≤ M := fun k ω => hM _ (by
    have := nsq_head_le' ((zd d).walkPath x ω n) k
    linarith [hc ω])
  have hint : ∀ k, Integrable (f k) driverLaw := fun k =>
    Integrable.of_bound (hfm' k).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hfb k ω)
  have hsel : ∀ k ω, |sel hd n k ω| ≤ 1 := fun k ω => by
    unfold sel; by_cases h : ω n ∈ {u : ℝ | idx hd u = k} <;> simp [Set.indicator, h]
  have hint2 : ∀ k, Integrable (fun ω => f k ω * sel hd n k ω) driverLaw := fun k =>
    Integrable.of_bound ((hfm' k).mul (measurable_sel hd n k)).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |f k ω| * |sel hd n k ω| ≤ M * 1 :=
            mul_le_mul (hfb k ω) (hsel k ω) (abs_nonneg _) (le_trans (abs_nonneg _) (hfb k ω))
        _ = M := mul_one _)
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
  have hsum : ∀ ω, ∑ k, f k ω = 2 * d * g ((zd d).walkPath x ω n) := fun ω => hg _
  have hd0 : (2 * d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k _ => (hint2 k).integrableOn)]
  simp_rw [setIntegral_sel_mul hd n _ _ (hfm _) s hs]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => (hint k).integrableOn)]
  simp_rw [hsum]
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]

theorem integrable_walk (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (n : ℕ) :
    Integrable (fun ω => g ((zd d).walkPath x ω n)) driverLaw := by
  obtain ⟨C, hC⟩ := walk_bounded hd g x n
  exact Integrable.of_bound (((measurable_of_countable g).comp (Digraph.measurable_walkPath_driverSigma (zd d) x n)).mono
    (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

/-- `g(X_n)` is a martingale for harmonic `g`. -/
theorem martingale_harmonic (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (hg : ∀ y, ∑ k : Fin (2 * d), g ((zd d).head y k) = 2 * d * g y)
    (x : Fin d → ℤ) : Martingale (fun n ω => g ((zd d).walkPath x ω n)) driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) (fun n => integrable_walk hd g x n) (fun n s hs => ?_)
  · exact ((measurable_of_countable g).comp (Digraph.measurable_walkPath_driverSigma (zd d) x n)).stronglyMeasurable
  · exact (setIntegral_harmonic_succ hd g hg x n s hs).symm

/-! ### The quadratic martingale of the sliced ball (book line 1840) -/

/-- `b · x` for `b ∈ ℝ^d` and a site `x ∈ ℤ^d`. -/
noncomputable def bd (b : EucSpace d) (y : Fin d → ℤ) : ℝ := ∑ i, b i * ((y i : ℤ) : ℝ)

theorem inner_eq_bd (b : EucSpace d) (y : Fin d → ℤ) : inner ℝ b (zdToEuc d y) = bd b y := by
  simp [bd, zdToEuc, PiLp.inner_apply, mul_comm]

theorem bd_add_single (b : EucSpace d) (y : Fin d → ℤ) (i : Fin d) : bd b (y + Pi.single i 1) = bd b y + b i := by
  simp [bd, Pi.single_apply, mul_add, Finset.sum_add_distrib]

theorem bd_sub_single (b : EucSpace d) (y : Fin d → ℤ) (i : Fin d) : bd b (y - Pi.single i 1) = bd b y - b i := by
  simp [bd, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

theorem sum_sq_eq_one {b : EucSpace d} (hb : ‖b‖ = 1) : ∑ i, b i ^ 2 = 1 := by
  have := EuclideanSpace.norm_sq_eq b
  simp only [Real.norm_eq_abs, sq_abs] at this
  rw [← this, hb]; norm_num

/-- The function `x ↦ (r + 1 - b·x)(R + 1 + b·x) + |x|²/d`. -/
noncomputable def qf (d : ℕ) (b : EucSpace d) (r R : ℝ) (y : Fin d → ℤ) : ℝ :=
  (r + 1 - bd b y) * (R + 1 + bd b y) + nsq y / d

theorem laplacian_qf (hd : 1 ≤ d) {b : EucSpace d} (hb : ‖b‖ = 1) (r R : ℝ) (y : Fin d → ℤ) :
    (zd d).laplacian (qf d b r R) y = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               positivity
  rw [zd_laplacian_apply]
  have hi : ∀ i : Fin d, qf d b r R (y + Pi.single i 1) + qf d b r R (y - Pi.single i 1) - 2 * qf d b r R y = -2 * b i ^ 2 + 2 / d := by
    intro i
    unfold qf
    rw [bd_add_single, bd_sub_single, nsq_add_single, nsq_sub_single]
    field_simp
    ring
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_eq_one hb]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem harmonic_of_laplacian (g : (Fin d → ℤ) → ℝ) (hg : ∀ y, (zd d).laplacian g y = 0) (y : Fin d → ℤ) :
    ∑ k : Fin (2 * d), g ((zd d).head y k) = 2 * d * g y := by
  have h := hg y
  unfold Digraph.laplacian at h
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h3 : (((zd d).deg y : ℕ) : ℝ) = 2 * d := by
    have h2 : (zd d).deg y = 2 * d := rfl
    rw [h2]; push_cast; ring
  rw [h3] at h
  have h' : ∑ k : Fin (2 * d), g ((zd d).head y k) - 2 * d * g y = 0 := h
  linarith

/-! ### The stopping time `T = T_H ∧ T_R` -/

/-- The half-space complement `{x : ¬ b·x ≤ r}`. -/
def Hout (d : ℕ) (b : EucSpace d) (r : ℝ) : Set (Fin d → ℤ) := {y | ¬ (inner ℝ b (zdToEuc d y) ≤ r)}

/-- `T = T_R ∧ T_ℍ`. -/
noncomputable def stopT (d : ℕ) (b : EucSpace d) (r R : ℝ) (ω : ℕ → ℝ) : ℕ∞ :=
  min (Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω)) (Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω))

theorem isStoppingTime_stopT (b : EucSpace d) (r R : ℝ) : IsStoppingTime driverFiltration (stopT d b r R) :=
  (isStoppingTime_hitTime 0 _).min (isStoppingTime_hitTime 0 _)

theorem before_stopT {b : EucSpace d} {r R : ℝ} {ω : ℕ → ℝ} {j : ℕ} (h : (j : ℕ∞) < stopT d b r R ω) :
    zdNorm ((zd d).walkPath 0 ω j) < R ∧ bd b ((zd d).walkPath 0 ω j) ≤ r := by
  rw [stopT, lt_min_iff] at h
  constructor
  · by_contra hc
    exact absurd (Digraph.hitT_le_of_mem _ _ j (show (zd d).walkPath 0 ω j ∈ (zdBall d R)ᶜ from hc)) (not_le.2 h.1)
  · by_contra hc
    rw [← inner_eq_bd] at hc
    exact absurd (Digraph.hitT_le_of_mem _ _ j (show (zd d).walkPath 0 ω j ∈ Hout d b r from hc)) (not_le.2 h.2)

theorem one_le_stopT {b : EucSpace d} {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (ω : ℕ → ℝ) : (1 : ℕ∞) ≤ stopT d b r R ω := by
  refine le_min (Digraph.hitT_ge_of_forall _ _ 1 fun j hj => ?_) (Digraph.hitT_ge_of_forall _ _ 1 fun j hj => ?_)
  · by_contra h
    have : j = 0 := by omega
    subst this
    have h0 : (zd d).walkPath 0 ω 0 = 0 := rfl
    apply hj
    show zdNorm ((zd d).walkPath 0 ω 0) < R
    rw [h0]
    simpa [zdNorm] using hR
  · by_contra h
    have : j = 0 := by omega
    subst this
    have h0 : (zd d).walkPath 0 ω 0 = 0 := rfl
    apply hj
    rw [h0, inner_eq_bd]
    simpa [bd] using hr

theorem norm_zdToEuc (y : Fin d → ℤ) : ‖zdToEuc d y‖ = zdNorm y := by
  rw [EuclideanSpace.norm_eq]
  simp [zdToEuc, zdNorm, Real.norm_eq_abs, sq_abs]

theorem abs_bd_le {b : EucSpace d} (hb : ‖b‖ = 1) (y : Fin d → ℤ) : |bd b y| ≤ zdNorm y := by
  rw [← inner_eq_bd, ← norm_zdToEuc]
  simpa [hb] using abs_real_inner_le_norm b (zdToEuc d y)

theorem abs_coord_le_one {b : EucSpace d} (hb : ‖b‖ = 1) (i : Fin d) : |b i| ≤ 1 := by
  have h1 := sum_sq_eq_one hb
  have h2 : b i ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => b j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have : |b i| ^ 2 ≤ 1 := by rwa [sq_abs]
  nlinarith [abs_nonneg (b i)]

theorem bd_head_bounds {b : EucSpace d} (hb : ‖b‖ = 1) (y : Fin d → ℤ) (k : Fin (2 * d)) :
    bd b y - 1 ≤ bd b ((zd d).head y k) ∧ bd b ((zd d).head y k) ≤ bd b y + 1 := by
  obtain ⟨i, h | h⟩ := head_cases y k
  · rw [h, bd_add_single]
    have := abs_le.1 (abs_coord_le_one hb i)
    constructor <;> linarith
  · rw [h, bd_sub_single]
    have := abs_le.1 (abs_coord_le_one hb i)
    constructor <;> linarith

/-! ### `l.slicedball` -/

theorem stopT_ae_ne_top (hd : 1 ≤ d) (b : EucSpace d) (r : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂driverLaw, stopT d b r R ω ≠ ⊤ := by
  have hx : (0 : Fin d → ℤ) ∈ zdBall d R := by
    show zdNorm (0 : Fin d → ℤ) < R
    simpa [zdNorm] using hR
  filter_upwards [exitT_ae_ne_top hd hR hx] with ω hω
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
  have : stopT d b r R ω ≤ (j : ℕ∞) :=
    (min_le_left _ _).trans (Digraph.hitT_le_of_mem _ _ j (fun h => hj.1 h))
  exact ne_top_of_le_ne_top (ENat.coe_ne_top j) this

/-- At the stopping time the quadratic function is nonnegative, and at least `R²/d` if the walk left the ball first. -/
theorem qf_stopped_lower (hd : 1 ≤ d) {b : EucSpace d} (hb : ‖b‖ = 1) {r R : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (ω : ℕ → ℝ)
    (hT : stopT d b r R ω ≠ ⊤) :
    Set.indicator {ω | Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) ≤ Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω)}
        (fun _ => R ^ 2 / d) ω ≤ qf d b r R ((zd d).walkPath 0 ω (stopT d b r R ω).toNat) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hT
  have h1 := one_le_stopT (b := b) hR hr ω
  rw [← ht] at h1
  have ht1 : 1 ≤ t := by exact_mod_cast h1
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hjT : ((j : ℕ) : ℕ∞) < stopT d b r R ω := by
    rw [← ht]; exact_mod_cast Nat.lt_succ_self j
  obtain ⟨hn, hbd⟩ := before_stopT hjT
  have hstep := walkPath_succ_zd hd (0 : Fin d → ℤ) ω j
  set y := (zd d).walkPath 0 ω j with hy
  set y' := (zd d).walkPath 0 ω (j + 1) with hy'
  obtain ⟨hb1, hb2⟩ := bd_head_bounds hb y (idx hd (ω j))
  rw [← hstep] at hb1 hb2
  have habs := abs_le.1 (abs_bd_le hb y)
  have hfac1 : 0 ≤ r + 1 - bd b y' := by linarith
  have hfac2 : 0 ≤ R + 1 + bd b y' := by linarith
  have hprod : 0 ≤ (r + 1 - bd b y') * (R + 1 + bd b y') := mul_nonneg hfac1 hfac2
  have hn0 : 0 ≤ nsq y' / d := div_nonneg (nsq_nonneg _) hd0.le
  have htt : (stopT d b r R ω).toNat = j + 1 := by rw [← ht]; simp
  rw [htt]
  by_cases hE : ω ∈ {ω | Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) ≤ Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω)}
  · rw [Set.indicator_of_mem hE]
    have hTR : stopT d b r R ω = Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) := min_eq_left hE
    obtain ⟨j', hj', hj'eq⟩ := Digraph.hitT_attain _ _ (hTR ▸ hT)
    have : j' = j + 1 := by
      rw [hTR] at ht
      have := ht.trans hj'eq
      exact_mod_cast this.symm
    subst this
    have hge : R ≤ zdNorm y' := not_lt.1 hj'
    have : R ^ 2 ≤ nsq y' := by rw [← zdNorm_sq]; nlinarith
    unfold qf
    have : R ^ 2 / d ≤ nsq y' / d := div_le_div_of_nonneg_right this hd0.le
    linarith
  · rw [Set.indicator_of_notMem hE]
    unfold qf
    linarith

theorem slicedball (hd : 1 ≤ d) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) {b : EucSpace d} (hb : ‖b‖ = 1) :
    (driverLaw {ω | Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) ≤ Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω)}).toReal ≤
      d * (r + 1) * (R + 1) / R ^ 2 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set E : Set (ℕ → ℝ) := {ω | Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) ≤ Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω)} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω)) :=
      (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) 0)
    have h2 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime (Hout d b r) ((zd d).walkPath 0 ω)) :=
      (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) 0)
    exact (h1.prodMk h2) (Set.to_countable {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2}).measurableSet
  have hM := martingale_harmonic hd (qf d b r R) (harmonic_of_laplacian _ (laplacian_qf hd hb r R)) 0
  have hTs := isStoppingTime_stopT (d := d) b r R
  have hfin := stopT_ae_ne_top hd b r hR
  have hq0 : qf d b r R 0 = (r + 1) * (R + 1) := by simp [qf, bd, nsq]
  have hEx : ∀ n : ℕ, ∫ ω, qf d b r R ((zd d).walkPath 0 ω (min (n : ℕ∞) (stopT d b r R ω)).toNat) ∂driverLaw = (r + 1) * (R + 1) := by
    intro n
    have := dost_expectation_stopped hM hTs n
    simp only [stoppedProcess_eq_toNat] at this
    rw [this]
    simp [hq0, Digraph.walkPath]
  -- boundedness of the stopped values
  obtain ⟨Mb, hMb⟩ := bounded_on_nsq (qf d b r R) ((R + 1) ^ 2)
  have hnsq : ∀ (n : ℕ) ω, nsq ((zd d).walkPath 0 ω (min (n : ℕ∞) (stopT d b r R ω)).toNat) ≤ (R + 1) ^ 2 := by
    intro n ω
    set t := (min (n : ℕ∞) (stopT d b r R ω)).toNat with ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]
      have : (zd d).walkPath (0 : Fin d → ℤ) ω 0 = 0 := rfl
      rw [this]; simp [nsq]; positivity
    · obtain ⟨j, hj⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      have hcast : ((t : ℕ) : ℕ∞) = min (n : ℕ∞) (stopT d b r R ω) :=
        ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _))
      have hjT : ((j : ℕ) : ℕ∞) < stopT d b r R ω := by
        have : ((j + 1 : ℕ) : ℕ∞) ≤ stopT d b r R ω := by rw [← hj, hcast]; exact min_le_right _ _
        exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) this
      obtain ⟨hn, -⟩ := before_stopT hjT
      rw [hj, walkPath_succ_zd hd]
      refine (nsq_head_le _ _).trans ?_
      have := BallExit.zdNorm_nonneg ((zd d).walkPath (0 : Fin d → ℤ) ω j)
      nlinarith
  have hbnd : ∀ n : ℕ, ∀ᵐ ω ∂driverLaw, ‖qf d b r R ((zd d).walkPath 0 ω (min (n : ℕ∞) (stopT d b r R ω)).toNat)‖ ≤ Mb :=
    fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hMb _ (hnsq n ω)
  have hSint : ∀ n : ℕ, Integrable (fun ω => qf d b r R ((zd d).walkPath 0 ω (min (n : ℕ∞) (stopT d b r R ω)).toNat)) driverLaw := by
    intro n
    exact (dost_integrable_stoppedProcess hM hTs n).congr (ae_of_all _ fun ω => stoppedProcess_eq_toNat _ _ n ω)
  have hlim : ∀ᵐ ω ∂driverLaw, Tendsto (fun n : ℕ => qf d b r R ((zd d).walkPath 0 ω (min (n : ℕ∞) (stopT d b r R ω)).toNat)) atTop
      (𝓝 (qf d b r R ((zd d).walkPath 0 ω (stopT d b r R ω).toNat))) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hω
    refine tendsto_atTop_of_eventually_const (i₀ := j) fun n hn => ?_
    rw [← hj, min_eq_right (by exact_mod_cast hn)]
  have hDC := tendsto_integral_of_dominated_convergence (fun _ => Mb) (fun n => (hSint n).aestronglyMeasurable)
    (integrable_const _) hbnd hlim
  have hEq : ∫ ω, qf d b r R ((zd d).walkPath 0 ω (stopT d b r R ω).toNat) ∂driverLaw = (r + 1) * (R + 1) := by
    have hDC' := hDC.congr hEx
    exact tendsto_nhds_unique hDC' tendsto_const_nhds
  -- integrability of the limit and the lower bound
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hSint n).aestronglyMeasurable) hlim
  have hInt : Integrable (fun ω => qf d b r R ((zd d).walkPath 0 ω (stopT d b r R ω).toNat)) driverLaw := by
    refine (integrable_const Mb).mono' hmeas ?_
    filter_upwards [hlim] with ω hω
    exact le_of_tendsto hω.norm (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]; exact hMb _ (hnsq n ω))
  have hlow : ∫ ω, E.indicator (fun _ => R ^ 2 / d) ω ∂driverLaw ≤ (r + 1) * (R + 1) := by
    rw [← hEq]
    refine integral_mono_ae ((integrable_const _).indicator hEm) hInt ?_
    filter_upwards [hfin] with ω hω
    exact qf_stopped_lower hd hb hR hr ω hω
  rw [integral_indicator_const _ hEm, smul_eq_mul, Measure.real] at hlow
  rw [le_div_iff₀ (by positivity)]
  have : (driverLaw E).toReal * (R ^ 2 / d) ≤ (r + 1) * (R + 1) := hlow
  rw [mul_div_assoc'] at this
  rw [div_le_iff₀ hd0] at this
  nlinarith

end LaplacianGrowth.PolynomialGrowth
