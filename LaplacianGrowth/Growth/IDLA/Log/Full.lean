import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.StackWalkRestart
import LaplacianGrowth.Potential.FirstDifferences

/-!
# Internal DLA: the first pause at a full place

The probability that the inner ball is full, that the first pause is at `z` and that the cluster has many sites near
`z` is exponentially small in `m² / ℓ(r)` (`logFullBound_of`), given the bound for the product over the settling sites,
the Green function with its pole beyond `z` and the statement about the first pause.

One takes `f = 1 + λ 𝒢(·, w)` with the pole `w` outside `D`. On the event, the product over the settling sites is
bounded below by a number that does not depend on the walks, and its mean is at most `1`.
-/

namespace LaplacianGrowth.IDLALog

open MeasureTheory
open scoped ENNReal

namespace Full

/-- For `f ≥ 1` the product over the settled sites is at most the product over the sites where particles settle or
pause. -/
theorem prod_settled_le {d : ℕ} {D : Set (Fin d → ℤ)} {f : (Fin d → ℤ) → ℝ} (hf : ∀ x, 1 ≤ f x)
    (ω : ℕ → ℕ → ℝ) (n : ℕ) :
    ∏ x ∈ pausedRun d D (fun _ => 0) ω n, f x ≤ ∏ i ∈ Finset.range n, f (pausedRunExit d D (fun _ => 0) ω i) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x => zero_le_one.trans (hf x)
  induction n with
  | zero => simp [pausedRun]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hP : 0 ≤ ∏ i ∈ Finset.range n, f (pausedRunExit d D (fun _ => 0) ω i) :=
      Finset.prod_nonneg fun i _ => hf0 _
    by_cases hY : pausedRunExit d D (fun _ => 0) ω n ∈ D
    · rw [IDLA.pausedRun_succ_of_mem _ _ ω n hY]
      by_cases hI : pausedRunExit d D (fun _ => 0) ω n ∈ pausedRun d D (fun _ => 0) ω n
      · rw [Finset.insert_eq_of_mem hI]
        exact ih.trans (le_mul_of_one_le_right hP (hf _))
      · rw [Finset.prod_insert hI, mul_comm]
        exact mul_le_mul_of_nonneg_right ih (hf0 _)
    · rw [IDLA.pausedRun_succ_of_notMem _ _ ω n hY]
      exact ih.trans (le_mul_of_one_le_right hP (hf _))

/-- A lower bound `b` of the product over the settling sites on an event bounds its probability by `b⁻¹`. -/
theorem measure_le_inv (product : LogProductStatement) {d n : ℕ} (hd : 1 ≤ d) (D : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∈ D) {f : (Fin d → ℤ) → ℝ} (hf : ∀ x, 0 ≤ f x) (hf0 : 0 < f 0)
    (hlap : ∀ x ∈ D, (zd d).laplacian f x ≤ 0) {b : ℝ} (hb : 0 < b) (E : Set (ℕ → ℕ → ℝ))
    (hE : ∀ ω ∈ E, b ≤ ∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) :
    (walksLaw E).toReal ≤ b⁻¹ := by
  set M : (ℕ → ℕ → ℝ) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0) with hM
  have hMm : Measurable M := ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
    ((measurable_of_countable f).comp (IDLA.measurable_pausedRunExit _ _ i)).div_const _)
  have h := (product d hd D h0 n f (fun x _ => hf x) hf0).1 hlap
  have h2 : ENNReal.ofReal b * walksLaw E ≤ 1 := by
    refine le_trans (mul_le_mul_right (measure_mono fun ω hω => ?_) _)
      ((mul_meas_ge_le_lintegral hMm (ENNReal.ofReal b)).trans h)
    exact ENNReal.ofReal_le_ofReal (hE ω hω)
  have h3 := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_one] at h3
  rw [← one_div, le_div_iff₀ hb, mul_comm]
  exact h3

theorem sub_sq_le_log_one_add {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
  rw [show 1 - (1 + t)⁻¹ = t / (1 + t) by field_simp; ring, le_div_iff₀ h1]
  nlinarith [pow_nonneg ht 3]

end Full

open Full

/-- The bound for the event that the inner ball is full, the first pause is at `z` and the cluster is not thin
near `z`. -/
theorem logFullBound_of (product : LogProductStatement) (pole : LogPoleStatement) (fp : LogFirstPauseStatement) :
    LogFullBoundStatement := by
  intro d hd b' hb'
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₁, C₂, c₃, C₄, m₀, M₀, -, hC₂, hc₃, hC₄, hm₀, hM₀, Hpole⟩ := pole d hd
  set ε : ℝ := min 1 (b' * c₃ / (8 * C₄)) with hε
  set c₁ : ℝ := min 1 (b' * c₃ / (8 * C₂)) with hc₁
  have hbc : 0 < b' * c₃ := mul_pos hb' hc₃
  have hε0 : 0 < ε := lt_min one_pos (div_pos hbc (by positivity))
  have hc₁0 : 0 < c₁ := lt_min one_pos (div_pos hbc (by positivity))
  have hεC : C₄ * ε ≤ b' * c₃ / 8 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (b' * c₃ / (8 * C₄))) hC₄.le).trans (le_of_eq ?_)
    field_simp
  have hc₁C : C₂ * c₁ ≤ b' * c₃ / 8 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (b' * c₃ / (8 * C₂))) hC₂.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨ε, c₁ * (b' * c₃) / 8, max (max m₀ (8 * C₄ / (b' * c₃))) (2 / b'), M₀, hε0, min_le_left _ _,
    by positivity, le_trans hm₀ (le_trans (le_max_left _ _) (le_max_left _ _)), hM₀, ?_⟩
  intro n m r hm hMr z hz1 hz2
  have hmm₀ : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hmC : 8 * C₄ / (b' * c₃) ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmb : 2 / b' ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := hm₀.trans hmm₀
  have hm0 : 0 < m := by linarith
  have h10 : 10 * m ≤ r := (mul_le_mul_of_nonneg_right hM₀ hm0.le).trans hMr
  have hr0 : 0 < r := by linarith
  obtain ⟨w, -, hwr, -, hsq, hlow, hmean⟩ := Hpole r m hmm₀ hMr z hz1 hz2
  set ℓ := idlaLogFactor d r with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]
    unfold idlaLogFactor
    split_ifs
    · rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    · exact le_rfl
  have hℓ0 : 0 < ℓ := by linarith
  set B := bF d (r + 5 * m) with hB
  have hBcoe : (B : Set (Fin d → ℤ)) = zdBall d (r + 5 * m) := Set.Finite.coe_toFinset _
  have hBmem : ∀ x, x ∈ B ↔ zdNorm x < r + 5 * m := fun x => Set.Finite.mem_toFinset _
  set D := bF d (r + m) with hD
  have hDcoe : (D : Set (Fin d → ℤ)) = zdBall d (r + m) := Set.Finite.coe_toFinset _
  have hDmem : ∀ x, x ∈ D ↔ zdNorm x < r + m := fun x => Set.Finite.mem_toFinset _
  have h0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
  have h0D : (0 : Fin d → ℤ) ∈ D := (hDmem 0).2 (by linarith)
  set φ : (Fin d → ℤ) → ℝ := fun x => (zdKilledGreen d (zdBall d (r + 5 * m)) x w).toReal with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => ENNReal.toReal_nonneg
  set lam : ℝ := c₁ / ℓ with hlam
  have hlam0 : 0 < lam := div_pos hc₁0 hℓ0
  set f : (Fin d → ℤ) → ℝ := fun x => 1 - -lam * φ x with hf
  have hfe : ∀ x, f x = 1 + lam * φ x := fun x => by simp only [hf]; ring
  have hf1 : ∀ x, 1 ≤ f x := fun x => by
    rw [hfe]
    exact le_add_of_nonneg_right (mul_nonneg hlam0.le (hφ0 x))
  have hf0 : ∀ x, 0 < f x := fun x => one_pos.trans_le (hf1 x)
  have hlap : ∀ x ∈ D, (zd d).laplacian f x ≤ 0 := by
    intro x hx
    have hxB : x ∈ B := (hBmem x).2 (((hDmem x).1 hx).trans (by linarith))
    have hxw : x ≠ w := fun h => by
      have := (hDmem x).1 hx
      rw [h] at this
      linarith
    have h : (zd d).laplacian φ x = 0 := by
      have h := IDLA.laplacian_killedGreen_pole hd1 B w x hxB
      rwa [hBcoe, if_neg hxw, neg_zero] at h
    have hsub : (zd d).laplacian f x = - -lam * (zd d).laplacian φ x := IDLA.laplacian_const_sub_mul 1 (-lam) φ x
    rw [hsub, h, mul_zero]
  set c : ℝ := c₁ * (b' * c₃) / 8 with hc
  have key : ∀ ω ∈ logFull d (zdBall d (r + m)) z n (r - ε * m) (m / 8) (b' * m ^ d),
      Real.exp (c * m ^ 2 / ℓ) ≤ ∏ i ∈ Finset.range n, f (pausedRunExit d ↑D (fun _ => 0) ω i) / f 0 := by
    rintro ω ⟨hinner, i, hin, hfirst, hexit, hzD, hcount⟩
    rw [hDcoe, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    set I := pausedRun d (zdBall d (r + m)) (fun _ => 0) ω with hI
    -- the sites of the inner ball, and the settled sites near `z`
    set N := (I i).filter (fun x => zdNorm (x - z) < m / 8) with hN
    set A := bF d (r - ε * m) with hA
    have hAmem : ∀ x, x ∈ A ↔ zdNorm x < r - ε * m := fun x => Set.Finite.mem_toFinset _
    have hdisj : Disjoint A N := by
      refine Finset.disjoint_left.2 fun x hxA hxN => ?_
      have h1 := (hAmem x).1 hxA
      have h2 := (Finset.mem_filter.1 hxN).2
      have h3 := PolynomialGrowth.zdNorm_sub_le' x (x - z)
      rw [sub_sub_cancel] at h3
      have h4 : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
      linarith
    have hImono : Monotone I := monotone_nat_of_le_succ fun k => IDLA.pausedRun_subset_succ _ _ _ k
    have hsub : A ∪ N ⊆ I n := by
      refine Finset.union_subset (fun x hx => ?_) fun x hx => ?_
      · exact Finset.mem_coe.1 (hinner ((hAmem x).1 hx))
      · exact hImono hin.le (Finset.mem_filter.1 hx).1
    have hID : I i ⊆ D := fun x hx =>
      (hDmem x).2 (pausedRun_subset (zdBall d (r + m)) (fun _ => 0) ω i (Finset.mem_coe.2 hx))
    have hSB : A ∪ N ⊆ B := by
      refine Finset.union_subset (fun x hx => (hBmem x).2 ?_) fun x hx => (hBmem x).2 ?_
      · have := (hAmem x).1 hx
        have h4 : 0 ≤ ε * m := mul_nonneg hε0.le hm0.le
        linarith
      · exact ((hDmem x).1 (hID (Finset.mem_filter.1 hx).1)).trans (by linarith)
    -- there are many settled sites near `z`
    have hNcard : b' * m ^ d / 2 ≤ (N.card : ℝ) := by
      have hfp := (fp d (zdBall d (r + m)) (show zdNorm (0 : Fin d → ℤ) < r + m by linarith) ω i hfirst
        (by rw [hexit]; exact hzD)).1
      rw [hexit] at hfp
      have hle : (↑(idlaCluster d (fun _ => 0) ω (i + 1)) ∩ zdBallAt d z (m / 8)).ncard ≤ N.card + 1 := by
        refine le_trans (Set.ncard_le_ncard (t := ↑(insert z N)) ?_ (Finset.finite_toSet _)) ?_
        · rintro x ⟨hx, hxz⟩
          rw [hfp] at hx
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with h | h
          · exact Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl h))
          · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h, hxz⟩))
        · rw [Set.ncard_coe_finset]
          exact Finset.card_insert_le _ _
      have h2 : b' * m ^ d ≤ (N.card : ℝ) + 1 := hcount.trans (by exact_mod_cast hle)
      have h3 : 2 ≤ b' * m ^ d := by
        rw [div_le_iff₀ hb', mul_comm] at hmb
        exact hmb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hm1 (by omega)) hb'.le)
      linarith
    -- the sum of the logarithms
    have hmd : m ^ d * m ^ (2 - (d : ℝ)) = m ^ 2 := by
      rw [← Real.rpow_natCast m d, ← Real.rpow_add hm0, add_sub_cancel, Real.rpow_two]
    have hNsum : b' * c₃ * m ^ 2 / 2 ≤ ∑ x ∈ N, φ x := by
      have h1 : (N.card : ℝ) * (c₃ * m ^ (2 - (d : ℝ))) ≤ ∑ x ∈ N, φ x := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hlow x (Finset.mem_filter.1 hx).2
      refine le_trans (le_of_eq ?_)
        ((mul_le_mul_of_nonneg_right hNcard (mul_nonneg hc₃.le (Real.rpow_nonneg hm0.le _))).trans h1)
      rw [← hmd]
      ring
    have hAsum : (n : ℝ) * φ 0 - C₄ * (ε * m + 1) * m ≤ ∑ x ∈ A, φ x := by
      have h := hmean (ε * m) (mul_nonneg hε0.le hm0.le) (mul_le_of_le_one_left hm0.le (min_le_left _ _))
      have hvol : unitBallVolume d * r ^ d = n :=
        unitBallVolume_mul_pointSourceRadius_pow hd1 (Nat.cast_nonneg n)
      rwa [hvol] at h
    have hsq' : ∑ x ∈ A ∪ N, φ x ^ 2 ≤ C₂ * m ^ 2 * ℓ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSB fun x _ _ => sq_nonneg _).trans hsq
    have hlogS : lam * ∑ x ∈ A ∪ N, φ x - lam ^ 2 * ∑ x ∈ A ∪ N, φ x ^ 2 ≤ ∑ x ∈ A ∪ N, Real.log (f x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hfe, ← mul_pow]
      exact sub_sq_le_log_one_add (mul_nonneg hlam0.le (hφ0 x))
    have hlog0 : Real.log (f 0) ≤ lam * φ 0 := by
      have h := Real.log_le_sub_one_of_pos (hf0 0)
      have e := hfe 0
      linarith
    have hlower : c * m ^ 2 / ℓ ≤ (∑ x ∈ A ∪ N, Real.log (f x)) - (n : ℝ) * Real.log (f 0) := by
      have h1 : lam ^ 2 * ∑ x ∈ A ∪ N, φ x ^ 2 ≤ lam * (b' * c₃ / 8 * m ^ 2) := by
        refine (mul_le_mul_of_nonneg_left hsq' (sq_nonneg _)).trans ?_
        have e : lam ^ 2 * (C₂ * m ^ 2 * ℓ) = lam * (C₂ * c₁ * m ^ 2) := by
          rw [hlam]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₁C (sq_nonneg _)) hlam0.le
      have h2 : C₄ * (ε * m + 1) * m ≤ b' * c₃ / 4 * m ^ 2 := by
        have h3 : C₄ * ε * m ^ 2 ≤ b' * c₃ / 8 * m ^ 2 := mul_le_mul_of_nonneg_right hεC (sq_nonneg _)
        have h4 : C₄ * m ≤ b' * c₃ / 8 * m ^ 2 := by
          rw [div_le_iff₀ hbc] at hmC
          have := mul_le_mul_of_nonneg_right hmC hm0.le
          linarith
        linear_combination h3 + h4
      have h5 : lam * ((n : ℝ) * φ 0 + b' * c₃ / 4 * m ^ 2) ≤ lam * ∑ x ∈ A ∪ N, φ x := by
        refine mul_le_mul_of_nonneg_left ?_ hlam0.le
        rw [Finset.sum_union hdisj]
        linarith
      have h6 : (n : ℝ) * Real.log (f 0) ≤ (n : ℝ) * (lam * φ 0) := mul_le_mul_of_nonneg_left hlog0 (Nat.cast_nonneg _)
      have h7 : c * m ^ 2 / ℓ = lam * (b' * c₃ / 8 * m ^ 2) := by
        rw [hc, hlam]
        ring
      rw [h7]
      linear_combination h1 + h5 + h6 + hlogS
    have hP : 0 < ∏ x ∈ A ∪ N, f x := Finset.prod_pos fun x _ => hf0 x
    have hQ : 0 < f 0 ^ n := pow_pos (hf0 0) _
    have hexp : Real.exp (c * m ^ 2 / ℓ) ≤ (∏ x ∈ A ∪ N, f x) / f 0 ^ n := by
      rw [← Real.le_log_iff_exp_le (div_pos hP hQ), Real.log_div hP.ne' hQ.ne',
        Real.log_prod fun x _ => (hf0 x).ne', Real.log_pow]
      exact hlower
    refine hexp.trans (div_le_div_of_nonneg_right ?_ hQ.le)
    have h1 : ∏ x ∈ A ∪ N, f x ≤ ∏ x ∈ I n, f x := by
      rw [← Finset.prod_sdiff hsub]
      refine le_mul_of_one_le_left hP.le ?_
      exact Finset.one_le_prod fun x _ => hf1 x
    exact h1.trans (prod_settled_le hf1 ω n)
  refine (measure_le_inv product hd1 D h0D (fun x => (hf0 x).le) (hf0 0) hlap (Real.exp_pos _) _ key).trans
    (le_of_eq ?_)
  rw [← Real.exp_neg]

end LaplacianGrowth.IDLALog
