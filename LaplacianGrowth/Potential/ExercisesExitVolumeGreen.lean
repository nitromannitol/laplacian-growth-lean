import LaplacianGrowth.Potential.ExercisesExitVolume
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.GreenAsymptotics

/-!
# Exit times of finite sets in dimension `d ≥ 3` (`chapter-discrete-potential-theory.tex`, pin `65beea4`)

Library lemmas for Exercise `x.exit-time-volume` (line 3124), the case `d ≥ 3` of its solution
(`chapter-solutions.tex`, lines 2477-2482), and the assembly of the bound on the mean with the tail bound:

* Lines 2477-2478, "since `𝒢_A(x, y) ≤ 𝒢(y - x)`": `killedGreen_le_green`.
* Lines 2478-2479, "by Theorem `t.greenasymp`, `E_x τ_{∂A} = 2d ∑_{y ∈ A} 𝒢_A(x, y) ≤ C ∑_{y ∈ A} (1 + |x - y|)^{2-d}`":
  `green_le` (`𝒢(z) ≤ C (1 + |z|)^{2-d}`, from `GreenAsymptotics.greenasymp_ge_three` away from the origin and the
  finiteness of a ball near it), `expHitTime_le_green`.
* Lines 2479-2482, "the sites within distance `|A|^{1/d}` of `x` contribute at most `C|A|^{2/d}`, and the others at most
  `|A| · |A|^{(2-d)/d}`": `sum_finset_le`. The count behind the first contribution is not printed (FILL): `sum_ball_le`
  (`∑_{|z| < K} (1 + |z|)^{2-d} ≤ C K²`, by `inv_pow_le_tele` and `inv_pow_sub_inv_pow_le`, a telescoping sum over the
  radii `1, …, K` against `|𝔹^∙_j| ≤ M j^d`).
* `expHitTime_le_volume` (both cases), `tail_of_exp_volume` (lines 2475-2476, the tail from the mean).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

variable {d : ℕ}

/-- Solution of `x.exit-time-volume`, lines 2477-2478: "`𝒢_A(x, y) ≤ 𝒢(y - x)`" (`d ≥ 3`): drop the condition
`n < τ_{A^c}` in each term of `𝒢_A(x, y) = (2d)⁻¹ ∑_n P_x{X_n = y, n < τ_{A^c}}`, and
`(2d)⁻¹ ∑_n P_x{X_n = y} = 𝒢(y - x)` (`KilledGreen.zdGreen_eq`, `Polya.pj_zd_Fker`). -/
theorem killedGreen_le_green (hd : 3 ≤ d) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    zdKilledGreen d A x y ≤ ENNReal.ofReal (zdGreen d (y - x)) := by
  have hd1 : 1 ≤ d := by omega
  have hterm : ∀ n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} ≤ ENNReal.ofReal (Polya.Fker d n (y - x)) := fun n => by
    calc _ ≤ driverLaw {ω | (zd d).walkPath x ω n = y} := measure_mono fun ω hω => hω.1
      _ = _ := Polya.pj_zd_Fker hd1 n x y
  unfold zdKilledGreen
  rw [KilledGreen.zdGreen_eq hd, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun n => Polya.Fker_nonneg n _) (KilledGreen.summable_Fker hd _)]
  have h2 : (2 * d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 * d)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hterm) (by simp)

/-- Solution of `x.exit-time-volume`, line 2478, "by Theorem `t.greenasymp`": `𝒢(z) ≤ C (1 + |z|)^{2-d}` for `d ≥ 3`.
Away from the origin, `𝒢(z) ≤ a_d |z|^{2-d} + C|z|^{-d} ≤ (|a_d| + |C|) |z|^{2-d}` (`greenasymp_ge_three`); near it,
`𝒢` is bounded on the finite ball (FILL). -/
theorem green_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin d → ℤ, zdGreen d z ≤ C / (1 + zdNorm z) ^ (d - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C1, R0, h⟩ := GreenAsymptotics.greenasymp_ge_three e (by omega)
  set R1 := max R0 1 with hR1
  set B := ∑ w ∈ (PolynomialGrowth.finite_zdBall (d := e + 1) R1).toFinset, |zdGreen (e + 1) w| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set a := greenConstAd (e + 1) with ha
  set k := e + 1 - 2 with hk
  have hR11 : 1 ≤ R1 := le_max_right _ _
  refine ⟨(|a| + |C1|) * 2 ^ k + B * (1 + R1) ^ k, by positivity, fun z => ?_⟩
  have hr0 := BallExit.zdNorm_nonneg z
  set r := zdNorm z with hr
  have hpos : 0 < (1 + r) ^ k := by positivity
  rw [le_div_iff₀ hpos]
  rcases lt_or_ge r R1 with hlt | hge
  · have hzB : z ∈ (PolynomialGrowth.finite_zdBall (d := e + 1) R1).toFinset :=
      (Set.Finite.mem_toFinset _).2 hlt
    have h1 : |zdGreen (e + 1) z| ≤ B :=
      Finset.single_le_sum (f := fun w => |zdGreen (e + 1) w|) (fun _ _ => abs_nonneg _) hzB
    have h2 : (1 + r) ^ k ≤ (1 + R1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc zdGreen (e + 1) z * (1 + r) ^ k ≤ |zdGreen (e + 1) z| * (1 + r) ^ k :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
      _ ≤ B * (1 + R1) ^ k := mul_le_mul h1 h2 hpos.le hB0
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hr1 : 1 ≤ r := hR11.trans hge
    have hrpos : 0 < r := by linarith
    have hh := h z (le_trans (le_max_left _ _) hge)
    have hrk : 0 < r ^ k := by positivity
    have e1 : r ^ (2 - ((e + 1 : ℕ) : ℝ)) = 1 / r ^ k := by
      rw [show (2 : ℝ) - ((e + 1 : ℕ) : ℝ) = -((k : ℕ) : ℝ) by
        rw [hk, Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_neg hr0, Real.rpow_natCast, one_div]
    have e2 : r ^ (-((e + 1 : ℕ) : ℝ)) ≤ 1 / r ^ k := by
      rw [Real.rpow_neg hr0, Real.rpow_natCast, one_div]
      exact inv_anti₀ hrk (pow_le_pow_right₀ hr1 (by omega))
    have hG : zdGreen (e + 1) z ≤ (|a| + |C1|) / r ^ k := by
      have h3 := (abs_le.1 hh).2
      have h4 : a * r ^ (2 - ((e + 1 : ℕ) : ℝ)) ≤ |a| * (1 / r ^ k) := by
        rw [e1]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h5 : C1 * r ^ (-((e + 1 : ℕ) : ℝ)) ≤ |C1| * (1 / r ^ k) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
      calc zdGreen (e + 1) z ≤ a * r ^ (2 - ((e + 1 : ℕ) : ℝ)) + C1 * r ^ (-((e + 1 : ℕ) : ℝ)) := by linarith
        _ ≤ |a| * (1 / r ^ k) + |C1| * (1 / r ^ k) := add_le_add h4 h5
        _ = (|a| + |C1|) / r ^ k := by ring
    have hk2 : (1 + r) ^ k ≤ 2 ^ k * r ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc zdGreen (e + 1) z * (1 + r) ^ k ≤ (|a| + |C1|) / r ^ k * (1 + r) ^ k :=
          mul_le_mul_of_nonneg_right hG hpos.le
      _ ≤ (|a| + |C1|) / r ^ k * (2 ^ k * r ^ k) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = (|a| + |C1|) * 2 ^ k := by field_simp
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-! ### The count (FILL for lines 2479-2481) -/

/-- `|𝔹^∙_R| ≤ ω_d (1 + √d)^d R^d` for `R ≥ 1` (`IDLA.Weak.ncard_zdBall_le`). -/
theorem ncard_zdBall_le_pow (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    ((zdBall d R).ncard : ℝ) ≤ unitBallVolume d * (1 + Real.sqrt d) ^ d * R ^ d := by
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  refine (IDLA.Weak.ncard_zdBall_le hd (by linarith)).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hω
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-- `t^{-k} - (t + 1)^{-k} ≤ k t^{-k-1}` for `t ≥ 1` (Bernoulli's inequality for `(1 - 1/(t+1))^k`). -/
theorem inv_pow_sub_inv_pow_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 / t ^ k - 1 / (t + 1) ^ k ≤ k / t ^ (k + 1) := by
  have ht0 : 0 < t := by linarith
  have hP : 0 < t ^ k := by positivity
  have hQ : 0 < (t + 1) ^ k := by positivity
  have hm2 : -2 ≤ -1 / (t + 1) := by
    have : 1 / (t + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [neg_div]; linarith
  have hB := one_add_mul_le_pow hm2 k
  have h1 : 1 + -1 / (t + 1) = t / (t + 1) := by field_simp; ring
  rw [h1, div_pow, le_div_iff₀ hQ] at hB
  have hQP : (t + 1) ^ k - t ^ k ≤ k / (t + 1) * (t + 1) ^ k := by
    have e : (1 + (k : ℝ) * (-1 / (t + 1))) * (t + 1) ^ k = (t + 1) ^ k - k / (t + 1) * (t + 1) ^ k := by ring
    rw [e] at hB
    linarith
  calc 1 / t ^ k - 1 / (t + 1) ^ k = ((t + 1) ^ k - t ^ k) / (t ^ k * (t + 1) ^ k) := by
        rw [div_sub_div _ _ hP.ne' hQ.ne']; ring
    _ ≤ (k / (t + 1) * (t + 1) ^ k) / (t ^ k * (t + 1) ^ k) := div_le_div_of_nonneg_right hQP (by positivity)
    _ = (k / (t + 1)) / t ^ k := mul_div_mul_right _ _ hQ.ne'
    _ ≤ (k / t) / t ^ k := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht0 (by linarith)) hP.le
    _ = k / t ^ (k + 1) := by rw [div_div, pow_succ, mul_comm]

/-- The telescoping bound: for `0 ≤ r < K`,
`(1 + r)^{-k} ≤ (K + 1)^{-k} + ∑_{j < K, r < j + 1} ((j + 1)^{-k} - (j + 2)^{-k})`. -/
theorem inv_pow_le_tele (k K : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrK : r < K) :
    1 / (1 + r) ^ k ≤ 1 / ((K : ℝ) + 1) ^ k +
      ∑ j ∈ Finset.range K, if r < (j : ℝ) + 1 then 1 / ((j : ℝ) + 1) ^ k - 1 / ((j : ℝ) + 2) ^ k else 0 := by
  have hδ : ∀ j : ℕ, 0 ≤ 1 / ((j : ℝ) + 1) ^ k - 1 / ((j : ℝ) + 2) ^ k := fun j => by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  induction K with
  | zero => simp at hrK; linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast at hrK ⊢
    rw [if_pos hrK, show (K : ℝ) + 1 + 1 = (K : ℝ) + 2 by ring]
    rcases lt_or_ge r K with h | h
    · have := ih h
      linarith
    · have hsum : 0 ≤ ∑ j ∈ Finset.range K,
          (if r < (j : ℝ) + 1 then 1 / ((j : ℝ) + 1) ^ k - 1 / ((j : ℝ) + 2) ^ k else 0) :=
        Finset.sum_nonneg fun j _ => by split_ifs; exacts [hδ j, le_rfl]
      have h1 : 1 / (1 + r) ^ k ≤ 1 / ((K : ℝ) + 1) ^ k :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
      linarith

/-- FILL for solution lines 2479-2481: `∑_{|z| < K} (1 + |z|)^{2-d} ≤ C K²` for `d ≥ 3` and `K ≥ 1`. By
`inv_pow_le_tele`, the sum is at most `|𝔹^∙_K| (K + 1)^{2-d} + ∑_{j < K} δ_{j+1} |𝔹^∙_{j+1}|` with
`δ_{j+1} = (j + 1)^{2-d} - (j + 2)^{2-d} ≤ (d - 2)(j + 1)^{1-d}` (`inv_pow_sub_inv_pow_le`) and `|𝔹^∙_R| ≤ M R^d`
(`ncard_zdBall_le_pow`). -/
theorem sum_ball_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K →
    ∑ z ∈ (PolynomialGrowth.finite_zdBall (d := d) (K : ℝ)).toFinset, 1 / (1 + zdNorm z) ^ (d - 2) ≤
      C * (K : ℝ) ^ 2 := by
  set k := d - 2 with hk
  have hdk : d = k + 2 := by omega
  set M := unitBallVolume d * (1 + Real.sqrt d) ^ d with hM
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M * (k + 1), by positivity, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  set T := (PolynomialGrowth.finite_zdBall (d := d) (K : ℝ)).toFinset with hT
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) ^ k - 1 / ((j : ℝ) + 2) ^ k with hδ
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    simp only [hδ, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hpt : ∀ z ∈ T, 1 / (1 + zdNorm z) ^ k ≤
      1 / ((K : ℝ) + 1) ^ k + ∑ j ∈ Finset.range K, if zdNorm z < (j : ℝ) + 1 then δ j else 0 := fun z hz =>
    inv_pow_le_tele k K (BallExit.zdNorm_nonneg z)
      (show zdNorm z < (K : ℝ) from (PolynomialGrowth.finite_zdBall (d := d) (K : ℝ)).mem_toFinset.1 hz)
  have hcol : ∀ j ∈ Finset.range K, ∑ z ∈ T, (if zdNorm z < (j : ℝ) + 1 then δ j else 0) ≤
      δ j * (M * ((j : ℝ) + 1) ^ d) := by
    intro j _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hδ0 j)
    have hcard : ((T.filter fun z => zdNorm z < (j : ℝ) + 1).card : ℝ) ≤
        ((zdBall d ((j : ℝ) + 1)).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ (PolynomialGrowth.finite_zdBall _)]
      have hsub : (T.filter fun z => zdNorm z < (j : ℝ) + 1) ⊆
          (PolynomialGrowth.finite_zdBall (d := d) ((j : ℝ) + 1)).toFinset := fun z hz =>
        (PolynomialGrowth.finite_zdBall (d := d) ((j : ℝ) + 1)).mem_toFinset.2 (Finset.mem_filter.1 hz).2
      exact Nat.cast_le.2 (Finset.card_le_card hsub)
    exact hcard.trans (ncard_zdBall_le_pow (by omega) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
  have hδle : ∀ j : ℕ, δ j * (M * ((j : ℝ) + 1) ^ d) ≤ M * k * ((j : ℝ) + 1) := by
    intro j
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h1 := inv_pow_sub_inv_pow_le k hj1
    have h1' : δ j ≤ k / ((j : ℝ) + 1) ^ (k + 1) := by
      simp only [hδ]
      rw [show (j : ℝ) + 2 = (j : ℝ) + 1 + 1 by ring]
      exact h1
    have ht : ((j : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
    calc δ j * (M * ((j : ℝ) + 1) ^ d) ≤ k / ((j : ℝ) + 1) ^ (k + 1) * (M * ((j : ℝ) + 1) ^ d) :=
          mul_le_mul_of_nonneg_right h1' (by positivity)
      _ = M * k * ((j : ℝ) + 1) := by
          rw [show d = k + 1 + 1 by omega, pow_succ ((j : ℝ) + 1) (k + 1), div_mul_eq_mul_div, div_eq_iff ht]
          ring
  have hTc : (T.card : ℝ) ≤ M * (K : ℝ) ^ d := by
    rw [hT, ← Set.ncard_eq_toFinset_card _ _]
    exact ncard_zdBall_le_pow (by omega) (by exact_mod_cast hK)
  have hfirst : (T.card : ℝ) * (1 / ((K : ℝ) + 1) ^ k) ≤ M * (K : ℝ) ^ 2 := by
    calc (T.card : ℝ) * (1 / ((K : ℝ) + 1) ^ k) ≤ M * (K : ℝ) ^ d * (1 / (K : ℝ) ^ k) :=
          mul_le_mul hTc (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) _)) (by positivity) (by positivity)
      _ = M * (K : ℝ) ^ 2 := by
          have hKk : (K : ℝ) ^ k ≠ 0 := by positivity
          rw [hdk, pow_add]
          field_simp
  calc ∑ z ∈ T, 1 / (1 + zdNorm z) ^ k
      ≤ ∑ z ∈ T, (1 / ((K : ℝ) + 1) ^ k + ∑ j ∈ Finset.range K, if zdNorm z < (j : ℝ) + 1 then δ j else 0) :=
        Finset.sum_le_sum hpt
    _ = (T.card : ℝ) * (1 / ((K : ℝ) + 1) ^ k) +
          ∑ j ∈ Finset.range K, ∑ z ∈ T, (if zdNorm z < (j : ℝ) + 1 then δ j else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ M * (K : ℝ) ^ 2 + ∑ j ∈ Finset.range K, M * k * ((j : ℝ) + 1) :=
        add_le_add hfirst (Finset.sum_le_sum fun j hj => (hcol j hj).trans (hδle j))
    _ ≤ M * (K : ℝ) ^ 2 + ∑ _j ∈ Finset.range K, M * k * (K : ℝ) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0 (Nat.cast_nonneg _)))
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    _ = M * (k + 1) * (K : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Solution of `x.exit-time-volume`, lines 2479-2482: for `d ≥ 3` and a finite nonempty `S ⊂ ℤ^d`,
`∑_{z ∈ S} (1 + |z|)^{2-d} ≤ C |S|^{2/d}`. With `ρ = |S|^{1/d}`, "the sites within distance `ρ` contribute at most
`Cρ²`" (`sum_ball_le` with `K = ⌈ρ⌉ ≤ 2ρ`), "and the others at most `|S| · ρ^{2-d} = ρ²`". -/
theorem sum_finset_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset (Fin d → ℤ), S.Nonempty →
    ∑ z ∈ S, 1 / (1 + zdNorm z) ^ (d - 2) ≤ C * (S.card : ℝ) ^ ((2 : ℝ) / d) := by
  obtain ⟨C1, hC1, hball⟩ := sum_ball_le hd
  refine ⟨4 * C1 + 1, by positivity, fun S hS => ?_⟩
  set k := d - 2 with hk
  have hdk : d = k + 2 := by omega
  have hd0 : d ≠ 0 := by omega
  have hc1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  set ρ := (S.card : ℝ) ^ ((d : ℝ)⁻¹) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hc1 (by positivity)
  have hρd : ρ ^ d = S.card := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd0
  have hρ2 : ρ ^ 2 = (S.card : ℝ) ^ ((2 : ℝ) / d) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← hρ2, ← Finset.sum_filter_add_sum_filter_not S (fun z => zdNorm z < ρ)]
  set K := ⌈ρ⌉₊ with hKdef
  have hK1 : 1 ≤ K := Nat.ceil_pos.2 (by linarith)
  have hKρ : (K : ℝ) ≤ ρ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hρK : ρ ≤ K := Nat.le_ceil ρ
  have hnear : ∑ z ∈ S.filter (fun z => zdNorm z < ρ), 1 / (1 + zdNorm z) ^ k ≤ 4 * C1 * ρ ^ 2 := by
    calc _ ≤ ∑ z ∈ (PolynomialGrowth.finite_zdBall (d := d) (K : ℝ)).toFinset, 1 / (1 + zdNorm z) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Set.Finite.mem_toFinset _).2
            (lt_of_lt_of_le (Finset.mem_filter.1 hz).2 hρK))
            (fun z _ _ => by have := BallExit.zdNorm_nonneg z; positivity)
      _ ≤ C1 * (K : ℝ) ^ 2 := hball K hK1
      _ ≤ C1 * (2 * ρ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2) hC1
      _ = 4 * C1 * ρ ^ 2 := by ring
  have hfar : ∑ z ∈ S.filter (fun z => ¬ zdNorm z < ρ), 1 / (1 + zdNorm z) ^ k ≤ ρ ^ 2 := by
    calc _ ≤ ∑ _z ∈ S.filter (fun z => ¬ zdNorm z < ρ), 1 / ρ ^ k := Finset.sum_le_sum fun z hz => by
          have h1 := not_lt.1 (Finset.mem_filter.1 hz).2
          exact one_div_le_one_div_of_le (pow_pos (by linarith) k)
            (pow_le_pow_left₀ (by linarith) (by linarith [BallExit.zdNorm_nonneg z]) k)
      _ ≤ ∑ _z ∈ S, 1 / ρ ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => div_nonneg zero_le_one (pow_nonneg (by linarith) k))
      _ = S.card / ρ ^ k := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ = ρ ^ 2 := by
          have hρk : ρ ^ k ≠ 0 := pow_ne_zero _ (by linarith)
          rw [← hρd, hdk, pow_add]
          field_simp
  calc _ ≤ 4 * C1 * ρ ^ 2 + ρ ^ 2 := add_le_add hnear hfar
    _ = (4 * C1 + 1) * ρ ^ 2 := by ring

/-- Solution of `x.exit-time-volume`, lines 2477-2482, the case `d ≥ 3`: `E_x τ_{∂A} = 2d ∑_{y ∈ A} 𝒢_A(x, y)`
(`KilledGreenFacts.tsum_killedGreen_bdry`) `≤ 2d C ∑_{y ∈ A} (1 + |y - x|)^{2-d}` (`killedGreen_le_green`, `green_le`)
`≤ C' |A|^{2/d}` (`sum_finset_le` for the translate `A - x`). -/
theorem expHitTime_le_green (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ A : Finset (Fin d → ℤ), A.Nonempty → ∀ x ∈ A,
    (zd d).expHitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) x ≤
      ENNReal.ofReal (C * (A.card : ℝ) ^ ((2 : ℝ) / d)) := by
  obtain ⟨CG, hCG, hG⟩ := green_le hd
  obtain ⟨C2, hC2, hS⟩ := sum_finset_le hd
  refine ⟨2 * d * CG * C2 + 1, by positivity, fun A hA x hx => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hx' : x ∈ (A : Set (Fin d → ℤ)) := Finset.mem_coe.2 hx
  have hE : (zd d).expHitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) x =
      (2 * d : ℝ≥0∞) * ∑' y, zdKilledGreen d (A : Set (Fin d → ℤ)) x y := by
    rw [KilledGreenFacts.tsum_killedGreen_bdry hd1 _ hx', ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp; omega) (ENNReal.mul_ne_top (by simp) (by simp)), one_mul]
  have hsum : ∑' y, zdKilledGreen d (A : Set (Fin d → ℤ)) x y = ∑ y ∈ A, zdKilledGreen d (A : Set (Fin d → ℤ)) x y :=
    tsum_eq_sum fun y hy => KilledGreenFacts.killedGreen_of_not_mem_right _ x y (by simpa using hy)
  have hle : ∀ y ∈ A, zdKilledGreen d (A : Set (Fin d → ℤ)) x y ≤
      ENNReal.ofReal (CG * (1 / (1 + zdNorm (y - x)) ^ (d - 2))) := fun y _ =>
    (killedGreen_le_green hd _ x y).trans (ENNReal.ofReal_le_ofReal (by rw [mul_one_div]; exact hG _))
  have hinj : Function.Injective fun y : Fin d → ℤ => y - x := sub_left_injective
  have himg : ∑ y ∈ A, 1 / (1 + zdNorm (y - x)) ^ (d - 2) =
      ∑ z ∈ A.image (fun y => y - x), 1 / (1 + zdNorm z) ^ (d - 2) :=
    (Finset.sum_image (f := fun z => 1 / (1 + zdNorm z) ^ (d - 2)) fun a _ b _ h => hinj h).symm
  have hcard : (A.image fun y => y - x).card = A.card := Finset.card_image_of_injective _ hinj
  have hT := hS (A.image fun y => y - x) (hA.image _)
  rw [hcard, ← himg] at hT
  have hp : 0 ≤ (A.card : ℝ) ^ ((2 : ℝ) / d) := by positivity
  have hsum0 : 0 ≤ ∑ y ∈ A, 1 / (1 + zdNorm (y - x)) ^ (d - 2) :=
    Finset.sum_nonneg fun y _ => by have := BallExit.zdNorm_nonneg (y - x); positivity
  rw [hE, hsum]
  calc (2 * d : ℝ≥0∞) * ∑ y ∈ A, zdKilledGreen d (A : Set (Fin d → ℤ)) x y
      ≤ (2 * d : ℝ≥0∞) * ∑ y ∈ A, ENNReal.ofReal (CG * (1 / (1 + zdNorm (y - x)) ^ (d - 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by simp)
    _ = ENNReal.ofReal (2 * d * (CG * ∑ y ∈ A, 1 / (1 + zdNorm (y - x)) ^ (d - 2))) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sum_of_nonneg (fun y _ =>
          (by have := BallExit.zdNorm_nonneg (y - x); positivity :
            0 ≤ CG * (1 / (1 + zdNorm (y - x)) ^ (d - 2)))), ← Finset.mul_sum]
        congr 1
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
        simp
    _ ≤ ENNReal.ofReal ((2 * d * CG * C2 + 1) * (A.card : ℝ) ^ ((2 : ℝ) / d)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * (d : ℝ) * CG by positivity)
        nlinarith

/-! ### Assembly -/

/-- Solution of `x.exit-time-volume`, lines 2476-2486: `E_x τ_{∂A} ≤ C |A|^{2/d}` for `d ≥ 2`, every finite nonempty
`A` and `x ∈ A` (`expHitTime_le_two` for `d = 2`, `expHitTime_le_green` for `d ≥ 3`). -/
theorem expHitTime_le_volume (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ A : Finset (Fin d → ℤ), A.Nonempty → ∀ x ∈ A,
    (zd d).expHitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) x ≤
      ENNReal.ofReal (C * (A.card : ℝ) ^ ((2 : ℝ) / d)) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · obtain ⟨C, hC, h⟩ := expHitTime_le_two
    refine ⟨C, hC, fun A hA x hx => ?_⟩
    rw [show ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact h A hA x hx
  · exact expHitTime_le_green h3

/-- Solution of `x.exit-time-volume`, lines 2475-2476: the tail from the mean. If `E_y τ_{∂A} ≤ C a` for every `y ∈ A`
with `a = |A|^{2/d} ≥ 1`, then `P_x{τ_{∂A} > t} ≤ 2 e^{-ct/a}` with `c = (log 2)/(2C + 1)` (`prob_tail_le_of_exp`,
since `2Ca + 1 ≤ (2C + 1)a`). -/
theorem tail_of_exp_volume (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (hE : ∀ y ∈ A, (zd d).expHitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) y ≤
      ENNReal.ofReal (C * (A.card : ℝ) ^ ((2 : ℝ) / d))) {x : Fin d → ℤ} (hx : x ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    (driverLaw {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) ((zd d).walkPath x ω) = n →
      t < n}).toReal ≤ 2 * Real.exp (-(Real.log 2 / (2 * C + 1)) * t / (A.card : ℝ) ^ ((2 : ℝ) / d)) := by
  set a := (A.card : ℝ) ^ ((2 : ℝ) / d) with ha
  have hc1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have ha1 : 1 ≤ a := Real.one_le_rpow hc1 (by positivity)
  have hK : 0 < C * a := by positivity
  refine (prob_tail_le_of_exp hd (A : Set (Fin d → ℤ)) hK (fun y hy => hE y (Finset.mem_coe.1 hy))
    (Finset.mem_coe.2 hx) ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 2 * (C * a) + 1 ≤ (2 * C + 1) * a := by nlinarith
  have h1 : Real.log 2 / ((2 * C + 1) * a) ≤ Real.log 2 / (2 * (C * a) + 1) :=
    div_le_div_of_nonneg_left hlog.le (by positivity) hden
  have h2 : -(Real.log 2 / (2 * C + 1)) * t / a = -(Real.log 2 / ((2 * C + 1) * a)) * t := by
    field_simp
  rw [h2]
  nlinarith

end LaplacianGrowth.ExercisesExit
