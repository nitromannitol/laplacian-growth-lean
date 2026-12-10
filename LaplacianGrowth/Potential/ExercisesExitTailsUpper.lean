import LaplacianGrowth.Potential.ExercisesExitTails
import LaplacianGrowth.Walk.StrongMarkov
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The upper tail and the exponential moment of the exit time of a ball (`chapter-discrete-potential-theory.tex`, pin `65beea4`)

Library lemmas for the second bound and the last claim of Exercise `x.ball-exit-tails` (line 2671), following its
solution (`chapter-solutions.tex`, lines 1832-1844):

* Lines 1839-1842, "For the second, by Lemma `l.ballexittime` and Markov's inequality, `P_x{τ_{∂𝔹^∙_R} > b} ≤ 1/2` for
  `b = ⌈8R²⌉ ≤ 9R²`": `prob_gt_le_half` (`BallExit.ballexittime` and `mul_meas_ge_le_lintegral₀`; FILL:
  `(R + 1)² ≤ 4R²` for `R ≥ 1`).
* Lines 1842-1843, "Now use the Markov property at the times `b, 2b, …`": `prob_gt_mul_le`
  (`P_x{τ > kb} ≤ 2^{-k}`, by `Digraph.walkSM_setLIntegral_markov` at the time `kb`; FILL: `RotorAggregate.lt_hitTime_iff`), and
  `prob_gt_le` (`P_x{τ > rR²} ≤ 2^{1-r/9}`, with `k = ⌊rR²/b⌋`; FILL: `k + 1 > r/9` since `b ≤ 9R²`).
* Line 1843, "and integrate for the last claim": `lintegral_exp_le` (the layer cake formula
  `E e^{θT} = 1 + ∫_0^∞ θ e^{θt} P{T ≥ t} dt` for `T = τ/R²`, `lintegral_comp_eq_lintegral_meas_le_mul`, with the
  bound of the second claim, `P{T ≥ t} ≤ 4 · 2^{-t/9}`; FILL: `{T ≥ t} ⊂ {τ > (t - 9)R²}` for `t > 9`, and the
  integral of `θ e^{θt} 2^{-t/9}` over `(0, ∞)` is finite for `θ < (log 2)/9`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

variable {d : ℕ}

/-- Solution of `x.ball-exit-tails`, lines 1839-1842: "by Lemma `l.ballexittime` and Markov's inequality,
`P_x{τ_{∂𝔹^∙_R} > b} ≤ 1/2` for `b = ⌈8R²⌉`", for every `x ∈ 𝔹^∙_R`: `E_x τ < (R + 1)² ≤ 4R²` (FILL: `R ≥ 1`). -/
theorem prob_gt_le_half (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) {y : Fin d → ℤ} (hy : y ∈ zdBall d R) :
    driverLaw {ω | ((⌈8 * R ^ 2⌉₊ : ℕ) : ℕ∞) <
      Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath y ω)} ≤ 2⁻¹ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set b := ⌈8 * R ^ 2⌉₊ with hbdef
  set S := {ω | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath y ω)} with hSdef
  have hE := (ballexittime d hd R (by linarith) y hy).2
  have hfm : Measurable fun ω => ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath y ω) : ℕ∞) :
      ℝ≥0∞) :=
    (measurable_of_countable (fun t : ℕ∞ => (t : ℝ≥0∞))).comp
      ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) y))
  have hmark := mul_meas_ge_le_lintegral₀ (μ := driverLaw) hfm.aemeasurable (b : ℝ≥0∞)
  have hsub : S ⊆ {ω | (b : ℝ≥0∞) ≤ ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R))
      ((zd d).walkPath y ω) : ℕ∞) : ℝ≥0∞)} := fun ω hω => by
    have h : (b : ℕ∞) ≤ _ := le_of_lt hω
    exact_mod_cast ENat.toENNReal_le.2 h
  have h1 : (b : ℝ≥0∞) * driverLaw S ≤ ENNReal.ofReal (4 * R ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (measure_mono hsub) (by simp)).trans (hmark.trans ?_)
    refine hE.le.trans (ENNReal.ofReal_le_ofReal ?_)
    have := zdNorm_nonneg y
    nlinarith
  have hb : 8 * R ^ 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hR2 : 0 < R ^ 2 := by positivity
  set p := (driverLaw S).toReal with hp
  have hpS : driverLaw S = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hpS, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp2 : p ≤ 1 / 2 := by nlinarith
  rw [hpS, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp]
  exact ENNReal.ofReal_le_ofReal hp2

/-- FILL: before the exit time of `A`, the walk from `x ∈ A` is in `A` or on `∂A` (as `BallExit.walk_mem_ball_or_bdry`). -/
theorem walk_mem_or_bdry (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (hx : x ∈ A) (ω : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, (zd d).walkPath x ω j ∉ (zd d).outerBoundary A) :
    (zd d).walkPath x ω n ∈ A ∨ (zd d).walkPath x ω n ∈ (zd d).outerBoundary A := by
  induction n with
  | zero => exact Or.inl hx
  | succ n ih =>
    have hn := ih (fun j hj => h j (by omega))
    have hB : (zd d).walkPath x ω n ∈ A := hn.resolve_right (h n (by omega))
    by_cases hmem : (zd d).walkPath x ω (n + 1) ∈ A
    · exact Or.inl hmem
    · refine Or.inr ⟨hmem, _, hB, ?_⟩
      rw [walkPath_succ_zd hd]
      exact ⟨_, rfl⟩

/-- The Markov property at time `n` for the exit time: `P_x{τ_{∂A} > n + b} = E_x[P_{X_n}{τ_{∂A} > b}; τ_{∂A} > n]`
(the event `{τ > n}` is decided by the first `n` instructions; `Digraph.walkSM_setLIntegral_markov`). -/
theorem prob_gt_add_eq (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (n b : ℕ) :
    driverLaw {ω | ((n + b : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)} =
      ∫⁻ ω in {ω | (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)},
        driverLaw {ω' | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A)
          ((zd d).walkPath ((zd d).walkPath x ω n) ω')} ∂driverLaw := by
  set B := (zd d).outerBoundary A with hBdef
  set S := {ω | (n : ℕ∞) < Digraph.hitTime B ((zd d).walkPath x ω)} with hSdef
  set Q := {q : ℕ → Fin d → ℤ | (b : ℕ∞) < Digraph.hitTime B q} with hQdef
  have hQm : MeasurableSet Q := Digraph.measurable_hitTime B (Set.to_countable {t : ℕ∞ | (b : ℕ∞) < t}).measurableSet
  have hSn : MeasurableSet[driverSigma n] S :=
    (zd d).walkSM_measurableSet_prefix x n {p | (n : ℕ∞) < Digraph.hitTime B p} fun p p' h hp => by
      rw [Set.mem_setOf_eq, RotorAggregate.lt_hitTime_iff] at hp ⊢
      intro j hj
      rw [← h j hj]
      exact hp j hj
  have hshift : Measurable fun ω => fun j => (zd d).walkPath x ω (n + j) :=
    measurable_pi_lambda _ fun j => Digraph.measurable_walkPath_apply (zd d) x (n + j)
  have hYm : MeasurableSet {ω | (fun j => (zd d).walkPath x ω (n + j)) ∈ Q} := hshift hQm
  have hev : {ω | ((n + b : ℕ) : ℕ∞) < Digraph.hitTime B ((zd d).walkPath x ω)} =
      {ω | (fun j => (zd d).walkPath x ω (n + j)) ∈ Q} ∩ S := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hQdef, hSdef, RotorAggregate.lt_hitTime_iff]
    constructor
    · intro h
      exact ⟨fun j hj => h (n + j) (by omega), fun j hj => h j (by omega)⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjn : j ≤ n
      · exact h2 j hjn
      · have := h1 (j - n) (by omega)
        rwa [show n + (j - n) = j by omega] at this
  have hL : driverLaw ({ω | (fun j => (zd d).walkPath x ω (n + j)) ∈ Q} ∩ S) =
      ∫⁻ ω in S, Q.indicator 1 (fun j => (zd d).walkPath x ω (n + j)) ∂driverLaw := by
    have h1 : ∫⁻ ω in S, Q.indicator 1 (fun j => (zd d).walkPath x ω (n + j)) ∂driverLaw =
        ∫⁻ ω, {ω | (fun j => (zd d).walkPath x ω (n + j)) ∈ Q}.indicator 1 ω ∂(driverLaw.restrict S) := rfl
    rw [h1, lintegral_indicator_one hYm, Measure.restrict_apply hYm]
  have hM := (zd d).walkSM_setLIntegral_markov x n S hSn (Q.indicator 1) (measurable_one.indicator hQm)
  have hR' : ∀ y : Fin d → ℤ, ∫⁻ ω', Q.indicator 1 ((zd d).walkPath y ω') ∂driverLaw =
      driverLaw {ω' | (zd d).walkPath y ω' ∈ Q} := fun y =>
    lintegral_indicator_one (s := {ω' | (zd d).walkPath y ω' ∈ Q}) (Digraph.measurable_walkPath (zd d) y hQm)
  simp only [hR'] at hM
  rw [hev, hL, hM]
  rfl

/-- Solution of `x.ball-exit-tails`, lines 1842-1843: "use the Markov property at the times `b, 2b, …`": if
`P_y{τ_{∂A} > b} ≤ 1/2` for every `y ∈ A`, then `P_x{τ_{∂A} > kb} ≤ 2^{-k}` for `x ∈ A`. On `{τ > kb}` the walk is at a
site of `A` at time `kb`, and from there it stays `b` more steps with probability at most `1/2` (`prob_gt_add_eq`). -/
theorem prob_gt_mul_le_of (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (b : ℕ)
    (hb : ∀ y ∈ A, driverLaw {ω | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω)} ≤ 2⁻¹)
    {x : Fin d → ℤ} (hx : x ∈ A) (k : ℕ) :
    driverLaw {ω | ((k * b : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)} ≤
      2⁻¹ ^ k := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero => simpa using prob_le_one
  | succ k ih =>
    rw [show (k + 1) * b = k * b + b by ring, prob_gt_add_eq]
    have hin : ∀ ω ∈ {ω | ((k * b : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)},
        driverLaw {ω' | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A)
          ((zd d).walkPath ((zd d).walkPath x ω (k * b)) ω')} ≤ 2⁻¹ := by
      intro ω hω
      have hω' := (RotorAggregate.lt_hitTime_iff _ _ _).1 hω
      have hmem := walk_mem_or_bdry hd A x hx ω (k * b) fun j hj => hω' j hj.le
      exact hb _ (hmem.resolve_right (hω' _ le_rfl))
    calc _ ≤ ∫⁻ _ in {ω | ((k * b : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)},
          (2⁻¹ : ℝ≥0∞) ∂driverLaw := setLIntegral_mono measurable_const hin
      _ = 2⁻¹ * driverLaw {ω | ((k * b : ℕ) : ℕ∞) <
          Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)} := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ 2⁻¹ * 2⁻¹ ^ k := mul_le_mul_of_nonneg_left ih (by simp)
      _ = 2⁻¹ ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Solution of `x.ball-exit-tails`, lines 1842-1843, for the ball: `P_x{τ > kb} ≤ 2^{-k}` for `x ∈ 𝔹^∙_R` and
`b = ⌈8R²⌉` (`prob_gt_mul_le_of` with `prob_gt_le_half`). -/
theorem prob_gt_mul_le (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) {x : Fin d → ℤ} (hx : x ∈ zdBall d R) (k : ℕ) :
    driverLaw {ω | ((k * ⌈8 * R ^ 2⌉₊ : ℕ) : ℕ∞) <
      Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)} ≤ 2⁻¹ ^ k :=
  prob_gt_mul_le_of hd (zdBall d R) _ (fun _ hy => prob_gt_le_half hd hR hy) hx k

/-- Solution of `x.ball-exit-tails`, lines 1839-1843, the second bound: `P_x{τ_{∂𝔹^∙_R} > rR²} ≤ 2^{1-r/9}` for
`x ∈ 𝔹^∙_R`: with `b = ⌈8R²⌉ ≤ 9R²` and `k = ⌊rR²/b⌋`, `{τ > rR²} ⊂ {τ > kb}` and `2^{-k} ≤ 2^{1-r/9}`. -/
theorem prob_gt_le (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) {r : ℝ} (hr : 0 < r) {x : Fin d → ℤ} (hx : x ∈ zdBall d R) :
    (driverLaw {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω) = n →
      r * R ^ 2 < n}).toReal ≤ (2 : ℝ) ^ (1 - r / 9) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set b := ⌈8 * R ^ 2⌉₊ with hbdef
  have hR2 : 0 < R ^ 2 := by positivity
  have hb1 : 8 * R ^ 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hb2 : (b : ℝ) ≤ 9 * R ^ 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * R ^ 2 by positivity)
    nlinarith
  have hbpos : (0 : ℝ) < b := by linarith
  set k := ⌊r * R ^ 2 / b⌋₊ with hkdef
  have hkb : (k : ℝ) * b ≤ r * R ^ 2 := by
    have := Nat.floor_le (show 0 ≤ r * R ^ 2 / b by positivity)
    rwa [le_div_iff₀ hbpos] at this
  have hsub : {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω) = n →
      r * R ^ 2 < n} ⊆ {ω | ((k * b : ℕ) : ℕ∞) <
        Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rcases eq_or_ne (Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)) ⊤ with h | h
    · rw [h]; exact ENat.coe_lt_top _
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
      have h1 := hω n hn.symm
      rw [← hn]
      have : ((k * b : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
  have h1 := (measure_mono hsub).trans (prob_gt_mul_le hd hR hx k)
  have h2 : (driverLaw {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω) = n →
      r * R ^ 2 < n}).toReal ≤ (2⁻¹ : ℝ) ^ k := by
    have := ENNReal.toReal_mono (by simp) h1
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  refine h2.trans ?_
  have hk1 : r / 9 < k + 1 := by
    have := Nat.lt_floor_add_one (r * R ^ 2 / b)
    have h3 : r / 9 ≤ r * R ^ 2 / b := by
      rw [div_le_div_iff₀ (by norm_num) hbpos]
      nlinarith
    linarith
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- FILL for line 1843: `P{τ/R² ≥ t} ≤ 4 · 2^{-t/9}` for `t > 0`, from the second bound at `r = t - 9` when `t > 9`. -/
theorem prob_ge_le (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) {x : Fin d → ℤ} (hx : x ∈ zdBall d R) {t : ℝ} :
    driverLaw {ω | t ≤ ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) /
      R ^ 2} ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (-t / 9)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hR2 : 0 < R ^ 2 := by positivity
  by_cases ht9 : t ≤ 9
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-t / 9) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    linarith
  · push Not at ht9
    have hsub : {ω | t ≤ ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) /
        R ^ 2} ⊆ {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω) = n →
          (t - 9) * R ^ 2 < n} := by
      intro ω hω n hn
      simp only [Set.mem_setOf_eq, hn, ENat.toNat_coe] at hω
      rw [le_div_iff₀ hR2] at hω
      nlinarith
    have h1 := prob_gt_le hd hR (by linarith : 0 < t - 9) hx
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top driverLaw _)]
    refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
    rw [show 1 - (t - 9) / 9 = 2 + -t / 9 by ring, Real.rpow_add (by norm_num)]
    norm_num

/-- `∫_0^s θ e^{θu} du = e^{θs} - 1`. -/
theorem integral_mul_exp (θ s : ℝ) : ∫ u in (0 : ℝ)..s, θ * Real.exp (θ * u) = Real.exp (θ * s) - 1 := by
  have h : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (fun u => Real.exp (θ * u)) (θ * Real.exp (θ * u)) u := by
    intro u _
    have := ((hasDerivAt_id u).const_mul θ).exp
    simpa [mul_comm] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous fun u => θ * Real.exp (θ * u)).intervalIntegrable 0 s)]
  simp

/-- Solution of `x.ball-exit-tails`, line 1843, "integrate for the last claim": for `θ < (log 2)/9` there is `C` with
`E_x e^{θ τ_{∂𝔹^∙_R}/R²} ≤ C` for all `R ≥ 1` and `x ∈ 𝔹^∙_R`. By the layer cake formula,
`E e^{θT} = 1 + ∫_0^∞ θ e^{θt} P{T ≥ t} dt` for `T = τ/R²` (`θ > 0`), and `P{T ≥ t} ≤ 4 · 2^{-t/9}` (`prob_ge_le`); the
integral of `4θ e^{θt} 2^{-t/9} = 4θ e^{-(log 2/9 - θ) t}` over `(0, ∞)` is finite and does not depend on `R` or `x`.
For `θ ≤ 0` the integrand is at most `1`. -/
theorem lintegral_exp_le (hd : 1 ≤ d) {θ : ℝ} (hθ : θ < Real.log 2 / 9) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x ∈ zdBall d R,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
        ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) / R ^ 2))
          ∂driverLaw ≤ ENNReal.ofReal C := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · refine ⟨1, fun R hR x _ => ?_⟩
    calc _ ≤ ∫⁻ _, ENNReal.ofReal 1 ∂driverLaw := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) / R ^ 2 :=
              by positivity
            rw [mul_div_assoc]
            exact mul_nonpos_of_nonpos_of_nonneg hθ0 this)
      _ = ENNReal.ofReal 1 := by simp
  -- the bound on `(0, ∞)`
  set c := Real.log 2 / 9 - θ with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set g : ℝ → ℝ := fun t => 4 * θ * Real.exp (-c * t) with hg
  have hgint : IntegrableOn g (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hc0).const_mul (4 * θ)
  set I := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) with hI
  have hIfin : I < ⊤ := by
    rw [hI]
    exact hgint.lintegral_lt_top
  refine ⟨1 + I.toReal, fun R hR x hx => ?_⟩
  have hR2 : 0 < R ^ 2 := by positivity
  set T : (ℕ → ℝ) → ℝ := fun ω =>
    ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) / R ^ 2 with hT
  have hTnn : 0 ≤ T := fun ω => by simp only [hT]; positivity
  have hTm : Measurable T :=
    ((measurable_of_countable (fun t : ℕ∞ => ((t.toNat : ℕ) : ℝ))).comp
      ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x))).div_const _
  -- the layer cake formula
  have hlc := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable driverLaw hTnn hTm
    (g := fun u => θ * Real.exp (θ * u))
    (fun t _ => (by fun_prop : Continuous fun u => θ * Real.exp (θ * u)).intervalIntegrable 0 t)
    (by fun_prop) (fun t _ => by positivity)
  simp only [integral_mul_exp] at hlc
  have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (θ * T ω)) = 1 + ENNReal.ofReal (Real.exp (θ * T ω) - 1) := by
    intro ω
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by
      have : 0 ≤ θ * T ω := mul_nonneg hθ0.le (hTnn ω)
      linarith [Real.add_one_le_exp (θ * T ω)])]
    congr 1
    ring
  have hpt : ∀ t ∈ Ioi (0 : ℝ), driverLaw {a | t ≤ T a} * ENNReal.ofReal (θ * Real.exp (θ * t)) ≤
      ENNReal.ofReal (g t) := by
    intro t ht
    have h1 := prob_ge_le hd hR hx (t := t)
    calc driverLaw {a | t ≤ T a} * ENNReal.ofReal (θ * Real.exp (θ * t))
        ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (-t / 9)) * ENNReal.ofReal (θ * Real.exp (θ * t)) :=
          mul_le_mul_of_nonneg_right h1 (by simp)
      _ = ENNReal.ofReal (g t) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hg, Real.rpow_def_of_pos two_pos]
        simp only [hc]
        rw [show 4 * Real.exp (Real.log 2 * (-t / 9)) * (θ * Real.exp (θ * t)) =
          4 * θ * (Real.exp (Real.log 2 * (-t / 9)) * Real.exp (θ * t)) by ring, ← Real.exp_add]
        congr 2
        ring
  have hfun : (fun ω => ENNReal.ofReal (Real.exp (θ *
      ((Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) / R ^ 2))) =
      fun ω => ENNReal.ofReal (Real.exp (θ * T ω)) := by
    funext ω
    simp only [hT, mul_div_assoc]
  rw [hfun]
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hlc]
  calc 1 + ∫⁻ t in Ioi 0, driverLaw {a | t ≤ T a} * ENNReal.ofReal (θ * Real.exp (θ * t))
      ≤ 1 + I := add_le_add_right (setLIntegral_mono' measurableSet_Ioi hpt) _
    _ = ENNReal.ofReal (1 + I.toReal) := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hIfin.ne]

end LaplacianGrowth.ExercisesExit
