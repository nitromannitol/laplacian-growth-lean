import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.StackWalkRestart
import LaplacianGrowth.Growth.IDLA.InnerBound
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.ExitDistribution

/-!
# Internal DLA: the inner bound

The ball `zdBall d (r - ρ)` is contained in the cluster of internal DLA paused outside `D ⊇ zdBall d r` except on an
event of probability at most `C r^d exp(-c ρ² / ℓ(r))` (`logInner_of`), given the bound for the product over the
settling sites, the estimates of the killed Green function of a ball and the gap lemma.

For a site `y` of the smaller ball one takes `f = 1 - λ 𝒢(·, y)`. On the event that `y` is vacant the product over the
settling sites is bounded below by a number that does not depend on the walks, and its mean is at most `1`.
-/

namespace LaplacianGrowth.IDLALog

open MeasureTheory Digraph
open scoped ENNReal

namespace Inner

theorem log_one_sub_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -t - t ^ 2 ≤ Real.log (1 - t) := by
  rw [Real.le_log_iff_exp_le (by linarith), show -t - t ^ 2 = -(t + t ^ 2) by ring, Real.exp_neg]
  have hu : 0 ≤ t + t ^ 2 := add_nonneg h0 (sq_nonneg _)
  have h := Real.quadratic_le_exp_of_nonneg hu
  have hq : 0 < 1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2 := by positivity
  refine (inv_anti₀ hq h).trans ?_
  rw [inv_le_iff_one_le_mul₀ hq]
  have h2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have h3 : t ^ 3 ≤ 1 / 8 := by nlinarith [mul_le_mul h2 h1 h0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h4 : 0 ≤ t ^ 2 * (1 - t - t ^ 2 - t ^ 3) := mul_nonneg (sq_nonneg _) (by linarith)
  linear_combination (1 / 2) * h4

/-- Almost surely every walk leaves every finite set. -/
theorem ae_exits {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ ω ∂walksLaw, ∀ (i : ℕ) (A : Finset (Fin d → ℤ)),
    Digraph.hitTime (A : Set (Fin d → ℤ))ᶜ ((zd d).walkPath 0 (ω i)) ≠ ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine ae_all_iff.2 fun i => ?_
  have one : ∀ᵐ u ∂driverLaw, ∀ A : Finset (Fin d → ℤ),
      Digraph.hitTime (A : Set (Fin d → ℤ))ᶜ ((zd d).walkPath 0 u) ≠ ⊤ := by
    refine ae_all_iff.2 fun A => ?_
    by_cases h0 : (0 : Fin d → ℤ) ∈ (A : Set (Fin d → ℤ))
    · filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd _ A.finite_toSet 0 (Or.inl h0)] with u hu
      rwa [← ExitDistribution.hitTime_bdry_eq_compl hd _ h0 u]
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [Digraph.hitTime_of_mem _ _ (show (zd d).walkPath 0 u 0 ∈ (A : Set (Fin d → ℤ))ᶜ from h0)]
      exact ENat.zero_ne_top
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => driverLaw) i).quasiMeasurePreserving.ae one

/-- A function with values in `(0, 1]` which is `1` off `B`: its product over the sites where particles settle or pause
is at least its product over `B`. -/
theorem prod_le_prod_exit {d : ℕ} {B D : Finset (Fin d → ℤ)} (hBD : B ⊆ D) {f : (Fin d → ℤ) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfB : ∀ x ∉ B, f x = 1) {ω : ℕ → ℕ → ℝ}
    (hω : ∀ (i : ℕ) (A : Finset (Fin d → ℤ)), Digraph.hitTime (A : Set (Fin d → ℤ))ᶜ ((zd d).walkPath 0 (ω i)) ≠ ⊤)
    (n : ℕ) : ∏ x ∈ B, f x ≤ ∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) := by
  have key : ∀ m, ∏ x ∈ pausedRun d ↑D (fun _ => 0) ω m, f x ≤
      ∏ i ∈ Finset.range m, f (pausedRunExit d ↑D (fun _ => 0) ω i) := by
    intro m
    induction m with
    | zero => simp [pausedRun]
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hnot : pausedRunExit d ↑D (fun _ => 0) ω m ∉ pausedRun d ↑D (fun _ => 0) ω m :=
        fun h => exitSite_notMem (hω m _) (Finset.mem_coe.2 h)
      by_cases hY : pausedRunExit d ↑D (fun _ => 0) ω m ∈ (D : Set (Fin d → ℤ))
      · rw [IDLA.pausedRun_succ_of_mem _ _ ω m hY, Finset.prod_insert hnot, mul_comm]
        exact mul_le_mul_of_nonneg_right ih (hf0 _)
      · rw [IDLA.pausedRun_succ_of_notMem _ _ ω m hY, hfB _ fun h => hY (hBD h), mul_one]
        exact ih
  refine le_trans ?_ (key n)
  set I := pausedRun d ↑D (fun _ => 0) ω n with hI
  have h1 : ∏ x ∈ B, f x = ∏ x ∈ I ∪ B, f x :=
    Finset.prod_subset Finset.subset_union_right fun x _ hx => hfB x hx
  rw [h1, ← Finset.prod_sdiff (Finset.subset_union_left (s₁ := I) (s₂ := B))]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun x _ => hf0 x)
    (Finset.prod_le_one (fun x _ => hf0 x) fun x _ => hf1 x)

/-- The probability that `y` is vacant is at most the inverse of a lower bound of the product on that event. -/
theorem vacant_le (product : LogProductStatement) {d n : ℕ} (hd : 1 ≤ d) {B D : Finset (Fin d → ℤ)}
    (hBD : B ⊆ D) (h0 : (0 : Fin d → ℤ) ∈ D) {y : Fin d → ℤ} (hy : y ∈ D) {f : (Fin d → ℤ) → ℝ}
    (hf0 : ∀ x, 0 < f x) (hf1 : ∀ x, f x ≤ 1) (hfB : ∀ x ∉ B, f x = 1)
    (hlap : ∀ x ∈ D, x ≠ y → (zd d).laplacian f x ≤ 0) {m : ℝ} (hm : 0 < m)
    (hmle : m ≤ (∏ x ∈ B, f x) / f 0 ^ n) :
    (walksLaw {ω | y ∉ pausedRun d ↑D (fun _ => 0) ω n}).toReal ≤ m⁻¹ := by
  set E : Set (ℕ → ℕ → ℝ) := {ω | y ∉ pausedRun d ↑D (fun _ => 0) ω n} with hE
  have hEm : MeasurableSet E :=
    (measurable_pausedRun _ _ n (Set.to_countable {I : Finset (Fin d → ℤ) | y ∈ I}).measurableSet).compl
  have h := (product d hd D h0 n f (fun x _ => (hf0 x).le) (hf0 0)).2 y hy hlap
  have h2 : ENNReal.ofReal m * walksLaw E ≤ 1 := by
    rw [← lintegral_indicator_const hEm]
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [ae_exits hd] with ω hω
    by_cases hmem : ω ∈ E
    · rw [Set.indicator_of_mem hmem, if_neg hmem]
      refine ENNReal.ofReal_le_ofReal (hmle.trans ?_)
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      exact div_le_div_of_nonneg_right (prod_le_prod_exit hBD (fun x => (hf0 x).le) hf1 hfB hω n)
        (pow_nonneg (hf0 0).le _)
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have h3 := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le, ENNReal.toReal_one] at h3
  rw [← one_div, le_div_iff₀ hm, mul_comm]
  exact h3

end Inner

open Inner

/-- The inner bound, from the bound for the product over the settling sites, the estimates of the killed Green function
and the gap lemma. -/
theorem logInner_of (product : LogProductStatement) (green : LogGreenStatement) (gap : LogGapStatement) :
    LogInnerStatement := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, Hgreen⟩ := green d hd
  obtain ⟨C₂, Hgap⟩ := gap d hd
  set c₀ : ℝ := min 1 (1 / (32 * d * C₁)) with hc₀
  have hc₀0 : 0 < c₀ := lt_min one_pos (div_pos one_pos (by positivity))
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀C : C₁ * c₀ ≤ 1 / (32 * d) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (32 * d * C₁))) hC₁.le).trans (le_of_eq ?_)
    field_simp
  set C₃ : ℝ := max C₂ 0 + 1 with hC₃
  refine ⟨3 ^ d * Real.exp C₃, c₀ / (16 * d), by positivity, div_pos hc₀0 (by positivity),
    fun n hn hr D hD ρ hρ => ?_⟩
  set r := pointSourceRadius d (n : ℝ) with hrdef
  set ℓ := idlaLogFactor d r with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]
    unfold idlaLogFactor
    split_ifs
    · rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    · exact le_rfl
  have hℓ0 : 0 < ℓ := by linarith
  set B := bF d r with hB
  have hBcoe : (B : Set (Fin d → ℤ)) = zdBall d r := Set.Finite.coe_toFinset _
  have hBmem : ∀ x, x ∈ B ↔ x ∈ zdBall d r := fun x => Set.Finite.mem_toFinset _
  have hBD : B ⊆ D := fun x hx => Finset.mem_coe.1 (hD ((hBmem x).1 hx))
  have h0D : (0 : Fin d → ℤ) ∈ D := by
    refine hBD ((hBmem 0).2 (show zdNorm (0 : Fin d → ℤ) < r from ?_))
    have : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    linarith
  -- one site
  have hsite : ∀ y ∈ zdBall d (r - ρ), (walksLaw {ω | y ∉ pausedRun d ↑D (fun _ => 0) ω n}).toReal ≤
      Real.exp (C₃ - c₀ / (16 * d) * ρ ^ 2 / ℓ) := by
    intro y hy
    have hyρ : zdNorm y < r - ρ := hy
    have hyr : y ∈ zdBall d r := show zdNorm y < r by linarith
    set φ : (Fin d → ℤ) → ℝ := fun x => (zdKilledGreen d (zdBall d r) x y).toReal with hφ
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => ENNReal.toReal_nonneg
    have hφB : ∀ x ∉ B, φ x = 0 := fun x hx => by
      have := IDLA.killedGreen_toReal_of_notMem B y x hx
      rwa [hBcoe] at this
    set lam : ℝ := c₀ / ℓ with hlam
    have hlam0 : 0 < lam := div_pos hc₀0 hℓ0
    have hlamφ : ∀ x, lam * φ x ≤ 1 / 2 := by
      intro x
      have h1 : φ x ≤ C₁ * ℓ := (Hgreen r hr y hyr).1 x
      refine (mul_le_mul_of_nonneg_left h1 hlam0.le).trans ?_
      rw [show lam * (C₁ * ℓ) = C₁ * c₀ by rw [hlam]; field_simp]
      refine hc₀C.trans (one_div_le_one_div_of_le two_pos ?_)
      linarith
    set f : (Fin d → ℤ) → ℝ := fun x => 1 - lam * φ x with hf
    have hf0 : ∀ x, 0 < f x := fun x => by
      have := hlamφ x
      simp only [hf]
      linarith
    have hf1 : ∀ x, f x ≤ 1 := fun x => sub_le_self _ (mul_nonneg hlam0.le (hφ0 x))
    have hfB : ∀ x ∉ B, f x = 1 := fun x hx => by simp [hf, hφB x hx]
    have hlap : ∀ x ∈ D, x ≠ y → (zd d).laplacian f x ≤ 0 := by
      intro x _ hxy
      have hsub : (zd d).laplacian f x = -lam * (zd d).laplacian φ x := IDLA.laplacian_const_sub_mul 1 lam φ x
      have hφlap : 0 ≤ (zd d).laplacian φ x := by
        by_cases hxB : x ∈ B
        · have h := IDLA.laplacian_killedGreen_pole hd1 B y x hxB
          rw [hBcoe, if_neg hxy, neg_zero] at h
          exact h.ge
        · unfold Digraph.laplacian
          refine Finset.sum_nonneg fun i _ => ?_
          rw [hφB x hxB, sub_zero]
          exact hφ0 _
      rw [hsub, neg_mul]
      exact neg_nonpos.2 (mul_nonneg hlam0.le hφlap)
    set m : ℝ := Real.exp (c₀ / (16 * d) * ρ ^ 2 / ℓ - C₃) with hm
    have hmle : m ≤ (∏ x ∈ B, f x) / f 0 ^ n := by
      have hP : 0 < ∏ x ∈ B, f x := Finset.prod_pos fun x _ => hf0 x
      have hQ : 0 < f 0 ^ n := pow_pos (hf0 0) _
      rw [hm, ← Real.le_log_iff_exp_le (div_pos hP hQ), Real.log_div hP.ne' hQ.ne',
        Real.log_prod fun x _ => (hf0 x).ne', Real.log_pow]
      have h1 : ∑ x ∈ B, (-(lam * φ x) - (lam * φ x) ^ 2) ≤ ∑ x ∈ B, Real.log (f x) :=
        Finset.sum_le_sum fun x _ => log_one_sub_ge (mul_nonneg hlam0.le (hφ0 x)) (hlamφ x)
      have h2 : Real.log (f 0) ≤ -(lam * φ 0) := by
        have := Real.log_le_sub_one_of_pos (hf0 0)
        simp only [hf] at this ⊢
        linarith
      have h3 : ∑ x ∈ B, (-(lam * φ x) - (lam * φ x) ^ 2) =
          -(lam * ∑ x ∈ B, φ x) - lam ^ 2 * ∑ x ∈ B, φ x ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
        simp_rw [mul_pow]
      have h4 : ∑ x ∈ B, φ x ^ 2 ≤ C₁ * (r + 1 - zdNorm y) ^ 2 * ℓ := by
        have h := (Hgreen r hr y hyr).2
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
        simp only [hφ, KilledGreen.killedGreen_symm hd1 _ x y]
      have h5 : (r - zdNorm y) ^ 2 / (8 * d) - C₂ ≤ (n : ℝ) * φ 0 - ∑ x ∈ B, φ x := Hgap n hn y hyr
      set s := r - zdNorm y with hs
      have hρs : ρ ≤ s := by linarith
      have h6 : (r + 1 - zdNorm y) ^ 2 ≤ 2 * s ^ 2 + 2 := by
        rw [show r + 1 - zdNorm y = s + 1 by rw [hs]; ring]
        nlinarith [sq_nonneg (s - 1)]
      -- the quadratic term is at most a sixteenth of the gap
      have h7 : lam ^ 2 * ∑ x ∈ B, φ x ^ 2 ≤ lam * (s ^ 2 / (16 * d) + 1) := by
        refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans ?_
        have e : lam ^ 2 * (C₁ * (r + 1 - zdNorm y) ^ 2 * ℓ) = lam * (C₁ * c₀ * (r + 1 - zdNorm y) ^ 2) := by
          rw [hlam]
          field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hlam0.le
        refine (mul_le_mul hc₀C h6 (sq_nonneg _) (by positivity)).trans ?_
        have e2 : 1 / (32 * (d : ℝ)) * (2 * s ^ 2 + 2) = s ^ 2 / (16 * d) + 1 / (16 * d) := by
          field_simp
          ring
        have e3 : 1 / (16 * (d : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        rw [e2]
        linarith
      have h8 : c₀ / (16 * d) * ρ ^ 2 / ℓ = lam * (ρ ^ 2 / (16 * d)) := by
        rw [hlam]
        ring
      have h9 : lam * (ρ ^ 2 / (16 * d)) ≤ lam * (s ^ 2 / (16 * d)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ.le hρs 2) (by positivity))
          hlam0.le
      have hlam1 : lam ≤ 1 := (div_le_self hc₀0.le hℓ1).trans hc₀1
      have h10 : lam * C₃ ≤ C₃ :=
        mul_le_of_le_one_left (add_nonneg (le_max_right _ _) zero_le_one) hlam1
      have h11 : lam * (s ^ 2 / (8 * d) - C₂) ≤ lam * ((n : ℝ) * φ 0 - ∑ x ∈ B, φ x) :=
        mul_le_mul_of_nonneg_left h5 hlam0.le
      have h12 : lam * C₂ ≤ lam * max C₂ 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0.le
      have h13 : s ^ 2 / (8 * d) = 2 * (s ^ 2 / (16 * d)) := by ring
      have h14 : (n : ℝ) * Real.log (f 0) ≤ (n : ℝ) * -(lam * φ 0) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      rw [h13] at h11
      rw [h3] at h1
      rw [h8]
      rw [hC₃] at h10 ⊢
      linear_combination h9 + h10 + h11 + h12 + h7 + h1 + h14
    refine (vacant_le product hd1 hBD h0D (hBD ((hBmem y).2 hyr)) hf0 hf1 hfB hlap (Real.exp_pos _) hmle).trans
      (le_of_eq ?_)
    rw [← Real.exp_neg, neg_sub]
  -- the union over the sites of the smaller ball
  set T := bF d (r - ρ) with hT
  have hsub : {ω : ℕ → ℕ → ℝ | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d ↑D (fun _ => 0) ω n)} ⊆
      ⋃ y ∈ T, {ω | y ∉ pausedRun d ↑D (fun _ => 0) ω n} := by
    intro ω hω
    obtain ⟨y, hy, hyI⟩ := Set.not_subset.1 hω
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).2 hy) hyI
  have hcard : (T.card : ℝ) ≤ (3 * r) ^ d := IDLA.card_zdBall_le (by linarith) (by linarith) _
  have hsum : (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d ↑D (fun _ => 0) ω n)}).toReal ≤
      ∑ y ∈ T, (walksLaw {ω | y ∉ pausedRun d ↑D (fun _ => 0) ω n}).toReal := by
    have h := (measure_mono (μ := walksLaw) hsub).trans (measure_biUnion_finset_le T _)
    rw [← ENNReal.toReal_sum fun y _ => measure_ne_top _ _]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun y _ => measure_ne_top _ _) h
  refine hsum.trans ?_
  refine (Finset.sum_le_sum fun y hy => hsite y ((Set.Finite.mem_toFinset _).1 hy)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow, sub_eq_add_neg C₃, Real.exp_add]
  ring

end LaplacianGrowth.IDLALog
