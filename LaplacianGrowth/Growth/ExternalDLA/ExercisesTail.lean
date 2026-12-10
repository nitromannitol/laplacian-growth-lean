import LaplacianGrowth.Growth.ExternalDLA.DiameterBound

/-!
# The exercise `x.dla-sharper-tail` (`chapter-external-dla.tex`, book pin `65beea4`)

The sharper tail bound `P{X_n ⊄ 𝔹^∙(0, R)} ≤ C exp[-cR(1 + log(R / n^{1/(1+β)}))]` for `R ≥ C_0 n^{1/(1+β)}`, in the
setting of `p.dla-diameter-from-boundary-bound` (chapter lines 1228-1241). Solution: `chapter-solutions.tex`, lines
3639-3652. Map of the Lean names to the solution (FILL = a step the solution leaves to the reader):

* Lines 3640-3641: `C_2 = (2e)^{1+β} max{1, 2dJ}` and a choice of `C_0 ≥ e` with `C_0^{(1+β)/2} ≥ C_2`: in
  `dla_sharper_tail`, `C_0 = max{e, C_2^{2/(1+β)}}` (FILL: the choice).
* Lines 3641-3643: `t = R / n^{1/(1+β)}` and `t ≥ C_0 ≥ e`: in `dla_sharper_tail` (FILL: `n^{1/(1+β)} ≥ 1`).
* Line 3643: `C_2 t^{-(1+β)} ≤ t^{-(1+β)/2}`: `sharperTail_base_le`.
* Lines 3644-3647: by `eq:dla-radial-tail` (the library lemma `measure_not_subset_le_radialTail`) and `⌊R⌋ ≥ R/2`
  (`half_le_floor`), `P{X_n ⊄ 𝔹^∙(0, R)} ≤ t^{-(1+β)R/4}`: `measure_le_sharperTail`. FILL: `R ≥ 2`, which
  `eq:dla-radial-tail` assumes (chapter line 228), from `R ≥ C_0 ≥ e`; the base `t^{-(1+β)/2}` is at most `1`, which
  lets the exponent `⌊R⌋` be replaced by the smaller `R/2`; the base of `eq:dla-radial-tail` is `C_2 t^{-(1+β)}`
  since `R^{1+β} = t^{1+β} n`.
* Lines 3647-3650: `t^{-(1+β)R/4} ≤ exp[-(R/8)(1 + log t)]`, using `β > 0` and `log t ≥ 1`: `sharperTail_exp_le`.
* Lines 3650-3651: the bound with `C = 1` and `c = 1/8`: `dla_sharper_tail`.
-/

open MeasureTheory

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

/-- Line 3643: if `C_2 ≤ C_0^{(1+β)/2}` and `t ≥ C_0 > 0`, then `C_2 t^{-(1+β)} ≤ t^{-(1+β)/2}`. -/
theorem sharperTail_base_le {β C₂ C₀ t : ℝ} (hβ : 0 < β) (hC₀ : 0 < C₀) (hC : C₂ ≤ C₀ ^ ((1 + β) / 2))
    (ht : C₀ ≤ t) : C₂ * t ^ (-(1 + β)) ≤ t ^ (-((1 + β) / 2)) := by
  have ht0 : 0 < t := hC₀.trans_le ht
  have h1 : C₂ ≤ t ^ ((1 + β) / 2) := hC.trans (Real.rpow_le_rpow hC₀.le ht (by linarith))
  calc C₂ * t ^ (-(1 + β)) ≤ t ^ ((1 + β) / 2) * t ^ (-(1 + β)) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
    _ = t ^ (-((1 + β) / 2)) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring

/-- Lines 3647-3650: for `t ≥ e` (so `log t ≥ 1`), `β ≥ 0` and `R ≥ 0`, `t^{-(1+β)R/4} ≤ exp[-(R/8)(1 + log t)]`. -/
theorem sharperTail_exp_le {β t R : ℝ} (hβ : 0 ≤ β) (ht : Real.exp 1 ≤ t) (hR : 0 ≤ R) :
    t ^ (-(1 + β) * R / 4) ≤ Real.exp (-(R / 8 * (1 + Real.log t))) := by
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  have hlog : 1 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1) ht
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos ht0]
  apply Real.exp_le_exp.2
  nlinarith [mul_nonneg hR (by linarith : (0 : ℝ) ≤ Real.log t - 1),
    mul_nonneg (mul_nonneg hβ hR) (by linarith : (0 : ℝ) ≤ Real.log t)]

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ} {β J : ℝ}

/-- Lines 3641-3647: with `C_2 = (2e)^{1+β} max{1, 2dJ}`, `C_0 ≥ e`, `C_0^{(1+β)/2} ≥ C_2`, `n ≥ 1`,
`R ≥ C_0 n^{1/(1+β)}` and `t = R / n^{1/(1+β)}`: `t ≥ C_0 ≥ e`, `C_2 t^{-(1+β)} ≤ t^{-(1+β)/2}`, and by
`eq:dla-radial-tail` and `⌊R⌋ ≥ R/2`, `P{X_n ⊄ 𝔹^∙(0, R)} ≤ t^{-(1+β)R/4}`. -/
theorem measure_le_sharperTail (h : IsGrowthProcess μ X Z) (hb : HasAttachmentBound μ X Z β J) (hβ : 0 < β)
    (hJ : 0 ≤ J) {C₀ : ℝ} (hC₀e : Real.exp 1 ≤ C₀)
    (hC₀ : (2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J) ≤ C₀ ^ ((1 + β) / 2)) {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR : C₀ * (n : ℝ) ^ (1 / (1 + β)) ≤ R) :
    (μ {ω | ¬ ((X n ω : Set (Fin d → ℤ)) ⊆ zdBall d R)}).toReal ≤
      (R / (n : ℝ) ^ (1 / (1 + β))) ^ (-(1 + β) * R / 4) := by
  have hq : 0 < 1 + β := by linarith
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hC₀0 : 0 < C₀ := by linarith
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂, C₂ = (2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J) := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂def]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans (le_max_left _ _))
  -- lines 3641-3643: `t = R / n^{1/(1+β)} ≥ C_0 ≥ e` (FILL: `n^{1/(1+β)} ≥ 1`)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N, N = (n : ℝ) ^ (1 / (1 + β)) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; exact Real.one_le_rpow hn1 (by positivity)
  have hN0 : 0 < N := by linarith
  rw [← hNdef] at hR ⊢
  obtain ⟨t, htdef⟩ : ∃ t, t = R / N := ⟨_, rfl⟩
  rw [← htdef]
  have htC₀ : C₀ ≤ t := by rw [htdef, le_div_iff₀ hN0]; exact hR
  have hte : Real.exp 1 ≤ t := hC₀e.trans htC₀
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le hte
  have ht1 : 1 ≤ t := by linarith [he2, hte]
  -- FILL: `R ≥ C_0 ≥ e ≥ 2`, so `eq:dla-radial-tail` applies
  have hR2 : 2 ≤ R := by nlinarith [mul_nonneg hC₀0.le (by linarith : (0 : ℝ) ≤ N - 1), he2, hC₀e, hR]
  have hR0 : 0 < R := by linarith
  -- the base of `eq:dla-radial-tail` is `C_2 t^{-(1+β)}`, since `R^{1+β} = t^{1+β} n`
  have hNq : N ^ (1 + β) = n := by
    rw [hNdef, ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hq.ne', Real.rpow_one]
  have hRt : R = t * N := by rw [htdef, div_mul_cancel₀ R hN0.ne']
  have htq : 0 < t ^ (1 + β) := Real.rpow_pos_of_pos ht0 _
  have hB : C₂ * n / R ^ (1 + β) = C₂ * t ^ (-(1 + β)) := by
    rw [hRt, Real.mul_rpow ht0.le hN0.le, hNq, Real.rpow_neg ht0.le, mul_comm (t ^ (1 + β)), ← div_div,
      mul_div_cancel_right₀ _ hn0.ne', div_eq_mul_inv]
  -- line 3643
  have hbase : C₂ * t ^ (-(1 + β)) ≤ t ^ (-((1 + β) / 2)) :=
    sharperTail_base_le hβ hC₀0 (by rw [hC₂def]; exact hC₀) htC₀
  -- FILL: the base `s = t^{-(1+β)/2}` is at most `1`
  have hs0 : 0 < t ^ (-((1 + β) / 2)) := Real.rpow_pos_of_pos ht0 _
  have hs1 : t ^ (-((1 + β) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hB0 : 0 ≤ C₂ * n / R ^ (1 + β) := by positivity
  -- lines 3644-3647
  have htail := measure_not_subset_le_radialTail h hb hβ.le hJ n hR2
  rw [← hC₂def] at htail
  calc (μ {ω | ¬ ((X n ω : Set (Fin d → ℤ)) ⊆ zdBall d R)}).toReal
      ≤ (C₂ * n / R ^ (1 + β)) ^ ⌊R⌋₊ := htail
    _ ≤ (t ^ (-((1 + β) / 2))) ^ ⌊R⌋₊ := pow_le_pow_left₀ hB0 (by rw [hB]; exact hbase) _
    _ = (t ^ (-((1 + β) / 2))) ^ (⌊R⌋₊ : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (t ^ (-((1 + β) / 2))) ^ (R / 2) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (half_le_floor hR2)
    _ = t ^ (-(1 + β) * R / 4) := by
        rw [← Real.rpow_mul ht0.le]
        congr 1
        ring

/-- `x.dla-sharper-tail` (chapter lines 1228-1241, solution lines 3639-3652): for `β > 0` and `0 < J < ∞` there are
`C_0, C, c > 0`, depending only on `d, β, J`, such that every growth process of `p.dla-diameter-from-boundary-bound`
satisfies `P{X_n ⊄ 𝔹^∙(0, R)} ≤ C exp[-cR(1 + log(R / n^{1/(1+β)}))]` for every `n ≥ 1` and every
`R ≥ C_0 n^{1/(1+β)}`; with `C = 1`, `c = 1/8` and `C_0 = max{e, C_2^{2/(1+β)}}`, `C_2 = (2e)^{1+β} max{1, 2dJ}`
(lines 3640-3641; FILL: the choice of `C_0`). The hypothesis `d ≥ 1` is not used. -/
theorem dla_sharper_tail {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
        IsGrowthProcess μ X Z → HasAttachmentBound μ X Z β J →
          ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (1 / (1 + β)) ≤ R →
            (μ {ω | ¬ ((X n ω : Set (Fin d → ℤ)) ⊆ zdBall d R)}).toReal ≤
              C * Real.exp (-(c * R * (1 + Real.log (R / (n : ℝ) ^ (1 / (1 + β)))))) := by
  have hq : 0 < 1 + β := by linarith
  have hC₂ : 0 ≤ (2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans (le_max_left _ _))
  refine ⟨max (Real.exp 1) (((2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J)) ^ (2 / (1 + β))), 1, 1 / 8,
    (Real.exp_pos 1).trans_le (le_max_left _ _), one_pos, by norm_num, ?_⟩
  intro Ω _ μ X Z h hb n hn R hR
  -- lines 3640-3641: `C_0 ≥ e` and `C_0^{(1+β)/2} ≥ C_2`
  have hC₀ : (2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J) ≤
      (max (Real.exp 1) (((2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J)) ^ (2 / (1 + β)))) ^ ((1 + β) / 2) :=
    calc (2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J)
        = (((2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J)) ^ (2 / (1 + β))) ^ ((1 + β) / 2) := by
          rw [← Real.rpow_mul hC₂, show 2 / (1 + β) * ((1 + β) / 2) = 1 by
            rw [div_mul_div_comm, mul_comm 2 (1 + β), div_self (mul_pos hq two_pos).ne'], Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hC₂ _) (le_max_right _ _) (by linarith)
  have hP := measure_le_sharperTail h hb hβ hJ.le (le_max_left _ _) hC₀ hn hR
  -- lines 3647-3651
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) ^ (1 / (1 + β)) := Real.rpow_pos_of_pos (by linarith) _
  have hC₀e : Real.exp 1 ≤ max (Real.exp 1) (((2 * Real.exp 1) ^ (1 + β) * max 1 (2 * d * J)) ^ (2 / (1 + β))) :=
    le_max_left _ _
  have hte : Real.exp 1 ≤ R / (n : ℝ) ^ (1 / (1 + β)) := by
    rw [le_div_iff₀ hN0]
    exact (mul_le_mul_of_nonneg_right hC₀e hN0.le).trans hR
  have hR0 : 0 ≤ R :=
    (mul_pos (Real.exp_pos 1) hN0).le.trans ((mul_le_mul_of_nonneg_right hC₀e hN0.le).trans hR)
  calc (μ {ω | ¬ ((X n ω : Set (Fin d → ℤ)) ⊆ zdBall d R)}).toReal
      ≤ (R / (n : ℝ) ^ (1 / (1 + β))) ^ (-(1 + β) * R / 4) := hP
    _ ≤ Real.exp (-(R / 8 * (1 + Real.log (R / (n : ℝ) ^ (1 / (1 + β)))))) := sharperTail_exp_le hβ.le hte hR0
    _ = 1 * Real.exp (-(1 / 8 * R * (1 + Real.log (R / (n : ℝ) ^ (1 / (1 + β)))))) := by
        rw [one_mul]
        congr 1
        ring

end Process

end LaplacianGrowth.ExternalDLA
