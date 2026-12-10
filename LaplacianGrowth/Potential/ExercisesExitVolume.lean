import LaplacianGrowth.Potential.ExercisesExitTailsUpper
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Growth.IDLA.WeakCount

/-!
# Exit times of finite sets: the tail from the mean, the plane, and balls (`chapter-discrete-potential-theory.tex`, pin `65beea4`)

Library lemmas for Exercise `x.exit-time-volume` (line 3124), following its solution (`chapter-solutions.tex`,
lines 2474-2488):

* Lines 2475-2476, "By the argument of the solution of Exercise `x.ball-exit-tails`, it suffices to show that
  `E_x τ_{∂A} ≤ C|A|^{2/d}`": `prob_gt_le_half_of_exp` (Markov's inequality, `P_y{τ > b} ≤ 1/2` for `b = ⌈2K⌉` when
  `E_y τ ≤ K`), `prob_tail_le_of_exp` (the Markov property at the times `b, 2b, …`, `prob_gt_mul_le_of`).
* Lines 2482-2486, the case `d = 2`: `point_mass_two` (`P_x{X_n = y} ≤ C/(n + 1)`, by `eq:rotated-walks` and
  `Polya.pj_zd_two`, `Polya.q_le_sqrt`), `prob_gt_le_half_two` (`P_x{τ > b} ≤ P_x{X_b ∈ A} ≤ 1/2` for `b = ⌈2C|A|⌉`),
  `expHitTime_le_of_half` ("the same argument gives `E_x τ ≤ 2b`"), `expHitTime_le_two`.
* Lines 2486-2487, "For balls, use Lemma `l.ballexittime`": `ball_expHitTime_ge`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

variable {d : ℕ}

/-! ### The tail from the mean -/

/-- Solution of `x.exit-time-volume`, lines 2475-2476, with the argument of `x.ball-exit-tails` (lines 1839-1842):
Markov's inequality: if `E_y τ_{∂A} ≤ K` with `K > 0`, then `P_y{τ_{∂A} > ⌈2K⌉} ≤ 1/2`. -/
theorem prob_gt_le_half_of_exp (A : Set (Fin d → ℤ)) {K : ℝ} (hK : 0 < K) {y : Fin d → ℤ}
    (hE : (zd d).expHitTime ((zd d).outerBoundary A) y ≤ ENNReal.ofReal K) :
    driverLaw {ω | ((⌈2 * K⌉₊ : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω)} ≤ 2⁻¹ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set b := ⌈2 * K⌉₊ with hbdef
  set S := {ω | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω)} with hSdef
  have hfm : Measurable fun ω => ((Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω) : ℕ∞) : ℝ≥0∞) :=
    (measurable_of_countable (fun t : ℕ∞ => (t : ℝ≥0∞))).comp
      ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) y))
  have hmark := mul_meas_ge_le_lintegral₀ (μ := driverLaw) hfm.aemeasurable (b : ℝ≥0∞)
  have hsub : S ⊆ {ω | (b : ℝ≥0∞) ≤ ((Digraph.hitTime ((zd d).outerBoundary A)
      ((zd d).walkPath y ω) : ℕ∞) : ℝ≥0∞)} := fun ω hω => by
    have h : (b : ℕ∞) ≤ _ := le_of_lt hω
    exact_mod_cast ENat.toENNReal_le.2 h
  have h1 : (b : ℝ≥0∞) * driverLaw S ≤ ENNReal.ofReal K :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) (by simp)).trans (hmark.trans hE)
  have hb : 2 * K ≤ (b : ℝ) := Nat.le_ceil _
  set p := (driverLaw S).toReal with hp
  have hpS : driverLaw S = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hpS, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hK.le] at h1
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp2 : p ≤ 1 / 2 := by nlinarith
  rw [hpS, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp]
  exact ENNReal.ofReal_le_ofReal hp2

/-- Solution of `x.exit-time-volume`, lines 2475-2476, with the argument of `x.ball-exit-tails` (lines 1842-1843): if
`E_y τ_{∂A} ≤ K` for every `y ∈ A` (`K > 0`), then the Markov property at the times `b, 2b, …` (`b = ⌈2K⌉ ≤ 2K + 1`)
gives `P_x{τ_{∂A} > t} ≤ 2^{-⌊t/b⌋} ≤ 2 e^{-(log 2) t/(2K + 1)}` for `x ∈ A`, `t ≥ 0`. -/
theorem prob_tail_le_of_exp (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {K : ℝ} (hK : 0 < K)
    (hE : ∀ y ∈ A, (zd d).expHitTime ((zd d).outerBoundary A) y ≤ ENNReal.ofReal K) {x : Fin d → ℤ} (hx : x ∈ A)
    {t : ℝ} (ht : 0 ≤ t) :
    (driverLaw {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) = n → t < n}).toReal ≤
      2 * Real.exp (-(Real.log 2 / (2 * K + 1)) * t) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set b := ⌈2 * K⌉₊ with hbdef
  have hb1 : 2 * K ≤ (b : ℝ) := Nat.le_ceil _
  have hb2 : (b : ℝ) ≤ 2 * K + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hbpos : (0 : ℝ) < b := by linarith
  set k := ⌊t / b⌋₊ with hkdef
  have hkb : (k : ℝ) * b ≤ t := by
    have := Nat.floor_le (show 0 ≤ t / b by positivity)
    rwa [le_div_iff₀ hbpos] at this
  have hsub : {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) = n → t < n} ⊆
      {ω | ((k * b : ℕ) : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rcases eq_or_ne (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)) ⊤ with h | h
    · rw [h]; exact ENat.coe_lt_top _
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
      have h1 := hω n hn.symm
      rw [← hn]
      have : ((k * b : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
  have h1 := (measure_mono hsub).trans
    (prob_gt_mul_le_of hd A b (fun y hy => prob_gt_le_half_of_exp A hK (hE y hy)) hx k)
  have h2 : (driverLaw {ω | ∀ n : ℕ, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) = n →
      t < n}).toReal ≤ (2⁻¹ : ℝ) ^ k := by
    have := ENNReal.toReal_mono (by simp) h1
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  refine h2.trans ?_
  have hk1 : t / b < k + 1 := Nat.lt_floor_add_one (t / b)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (Real.log 2 / (2 * K + 1)) * t ≤ Real.log 2 * (t / b) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlog.le
    exact div_le_div_of_nonneg_left ht hbpos hb2
  calc (2⁻¹ : ℝ) ^ k = Real.exp (-(Real.log 2 * k)) := by
        rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_pow]
    _ ≤ Real.exp (Real.log 2 - Real.log 2 * (t / b)) := Real.exp_le_exp.2 (by nlinarith)
    _ = 2 * Real.exp (-(Real.log 2 * (t / b))) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 * Real.exp (-(Real.log 2 / (2 * K + 1)) * t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
        linarith

/-! ### The plane -/

/-- Solution of `x.exit-time-volume`, lines 2482-2483: "by `eq:rotated-walks` and the proof of Lemma `l.polya`,
`P_x{X_n = y} ≤ C/(n+1)`" in `ℤ²`. By `eq:rotated-walks` (`Polya.pj_zd_two`) the probability is the product
`q_n(a) q_n(b)` of two one-dimensional probabilities, and the proof of `l.polya` bounds each by `A/√(n+1)`
(`Polya.q_le_sqrt`); so `C = A²`. -/
theorem point_mass_two : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : Fin 2 → ℤ),
    (driverLaw {ω | (zd 2).walkPath x ω n = y}).toReal ≤ C / (n + 1) := by
  obtain ⟨A, hA, hq⟩ := Polya.q_le_sqrt
  refine ⟨A ^ 2, by positivity, fun n x y => ?_⟩
  have h : driverLaw {ω | (zd 2).walkPath x ω n = y} = DiracPlusOne.pj (zd 2) n x y := rfl
  rw [h, Polya.pj_zd_two, ENNReal.toReal_ofReal (mul_nonneg (Polya.q_nonneg _ _) (Polya.q_nonneg _ _))]
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  calc _ ≤ A / Real.sqrt ((n : ℝ) + 1) * (A / Real.sqrt ((n : ℝ) + 1)) :=
        mul_le_mul (hq _ _) (hq _ _) (Polya.q_nonneg _ _) (by positivity)
    _ = A ^ 2 / ((n : ℝ) + 1) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), sq]

/-- Solution of `x.exit-time-volume`, lines 2483-2485: "`P_x{τ_{∂A} > b} ≤ P_x{X_b ∈ A} ≤ 1/2` for `b = ⌈2C|A|⌉`"
(on `{τ > b}` the walk is in `A` at time `b`; the union bound over `y ∈ A` and `point_mass_two`). -/
theorem prob_gt_le_half_two {C : ℝ} (hC : 0 < C)
    (hpm : ∀ (n : ℕ) (x y : Fin 2 → ℤ), (driverLaw {ω | (zd 2).walkPath x ω n = y}).toReal ≤ C / (n + 1))
    (A : Finset (Fin 2 → ℤ)) {x : Fin 2 → ℤ} (_hx : x ∈ A) :
    driverLaw {ω | ((⌈2 * C * A.card⌉₊ : ℕ) : ℕ∞) <
      Digraph.hitTime ((zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) ((zd 2).walkPath x ω)} ≤ 2⁻¹ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set b := ⌈2 * C * A.card⌉₊ with hbdef
  have hsub : {ω | (b : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) ((zd 2).walkPath x ω)} ⊆
      ⋃ y ∈ A, {ω | (zd 2).walkPath x ω b = y} := by
    intro ω hω
    rw [Set.mem_setOf_eq, RotorAggregate.lt_hitTime_iff] at hω
    have hm := walk_mem_or_bdry (d := 2) (by norm_num) (A : Set (Fin 2 → ℤ)) x _hx ω b
      (fun j hj => hω j hj.le)
    have hA : (zd 2).walkPath x ω b ∈ (A : Set (Fin 2 → ℤ)) := hm.resolve_right (hω b le_rfl)
    exact Set.mem_biUnion hA rfl
  have hterm : ∀ y ∈ A, driverLaw {ω | (zd 2).walkPath x ω b = y} ≤ ENNReal.ofReal (C / (b + 1)) := fun y _ =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hpm b x y)
  calc _ ≤ driverLaw (⋃ y ∈ A, {ω | (zd 2).walkPath x ω b = y}) := measure_mono hsub
    _ ≤ ∑ y ∈ A, driverLaw {ω | (zd 2).walkPath x ω b = y} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ A, ENNReal.ofReal (C / (b + 1)) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (A.card * (C / (b + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hb : 2 * C * A.card ≤ (b : ℝ) := Nat.le_ceil _
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp

/-- Solution of `x.exit-time-volume`, line 2485: "the same argument gives `E_x τ_{∂A} ≤ 2b`": if
`P_y{τ_{∂A} > b} ≤ 1/2` for every `y ∈ A` (`b ≥ 1`), then `P_x{τ > n} ≤ 2^{-⌊n/b⌋}` (`prob_gt_mul_le_of`), and
`E_x τ = ∑_n P_x{τ > n} ≤ ∑_n 2^{-⌊n/b⌋} = 2b`. -/
theorem expHitTime_le_of_half (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (b : ℕ) (hb0 : 0 < b)
    (hb : ∀ y ∈ A, driverLaw {ω | (b : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω)} ≤ 2⁻¹)
    {x : Fin d → ℤ} (hx : x ∈ A) :
    (zd d).expHitTime ((zd d).outerBoundary A) x ≤ 2 * b := by
  haveI : NeZero b := ⟨hb0.ne'⟩
  unfold Digraph.expHitTime
  rw [KilledGreen.lintegral_enat_eq (fun ω => Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω))
    ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x))]
  have hn : ∀ n : ℕ, driverLaw {ω | (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)} ≤
      (2⁻¹ : ℝ≥0∞) ^ (n / b) := fun n => by
    refine (measure_mono fun ω hω => ?_).trans (prob_gt_mul_le_of hd A b hb hx (n / b))
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast Nat.div_mul_le_self n b) hω
  calc _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n / b) := ENNReal.tsum_le_tsum hn
    _ = ∑' p : ℕ × Fin b, (2⁻¹ : ℝ≥0∞) ^ p.1 := by
        rw [← (Nat.divModEquiv b).symm.tsum_eq]
        congr 1
        funext p
        simp only [Nat.divModEquiv_symm_apply]
        congr 1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt p.2.is_lt, Nat.zero_add]
    _ = 2 * b := by
        rw [ENNReal.tsum_prod']
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]

/-- Solution of `x.exit-time-volume`, lines 2482-2486, the case `d = 2`: `E_x τ_{∂A} ≤ 2b ≤ C' |A|` for every finite
nonempty `A ⊂ ℤ²` and `x ∈ A` (`b = ⌈2C|A|⌉ ≤ (2C + 1)|A|`). -/
theorem expHitTime_le_two : ∃ C : ℝ, 0 < C ∧ ∀ A : Finset (Fin 2 → ℤ), A.Nonempty → ∀ x ∈ A,
    (zd 2).expHitTime ((zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) x ≤ ENNReal.ofReal (C * A.card) := by
  obtain ⟨C, hC, hpm⟩ := point_mass_two
  refine ⟨4 * C + 2, by positivity, fun A hA x hx => ?_⟩
  set b := ⌈2 * C * A.card⌉₊ with hbdef
  have hcard : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hb0 : 0 < b := Nat.ceil_pos.2 (by positivity)
  have h := expHitTime_le_of_half (d := 2) (by norm_num) (A : Set (Fin 2 → ℤ)) b hb0
    (fun y hy => prob_gt_le_half_two hC hpm A hy) hx
  refine h.trans ?_
  have hb : (b : ℝ) ≤ 2 * C * A.card + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [show (2 : ℝ≥0∞) * b = ENNReal.ofReal (2 * b) by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### Balls -/

/-- Solution of `x.exit-time-volume`, lines 2486-2487, "For balls, use Lemma `l.ballexittime`": `E_0 τ_{∂𝔹^∙_R} ≥ R²`,
and `|𝔹^∙_R| ≤ ω_d (R + √d)^d ≤ M R^d` for `R ≥ 1` (FILL: `IDLA.Weak.ncard_zdBall_le`), so
`E_0 τ ≥ c' |𝔹^∙_R|^{2/d}` with `c' = 1/(M^{2/d} + 1)`. -/
theorem ball_expHitTime_ge (hd : 1 ≤ d) : ∃ c' : ℝ, 0 < c' ∧ ∀ R : ℝ, 1 ≤ R →
    ENNReal.ofReal (c' * ((zdBall d R).ncard : ℝ) ^ ((2 : ℝ) / d)) ≤
      (zd d).expHitTime ((zd d).outerBoundary (zdBall d R)) 0 := by
  set M := unitBallVolume d * (1 + Real.sqrt d) ^ d with hMdef
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := by positivity
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨1 / (M ^ ((2 : ℝ) / d) + 1), by positivity, fun R hR => ?_⟩
  have h0 : (0 : Fin d → ℤ) ∈ zdBall d R := by
    show zdNorm (0 : Fin d → ℤ) < R
    simp [zdNorm]; linarith
  refine le_trans ?_ (ballexittime d hd R (by linarith) 0 h0).1
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
  rw [hz]
  have hcard : ((zdBall d R).ncard : ℝ) ≤ M * R ^ d := by
    refine (IDLA.Weak.ncard_zdBall_le hd (by linarith)).trans ?_
    rw [hMdef, mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hω
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hpow : ((zdBall d R).ncard : ℝ) ^ ((2 : ℝ) / d) ≤ M ^ ((2 : ℝ) / d) * R ^ 2 := by
    calc ((zdBall d R).ncard : ℝ) ^ ((2 : ℝ) / d) ≤ (M * R ^ d) ^ ((2 : ℝ) / d) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
      _ = M ^ ((2 : ℝ) / d) * R ^ 2 := by
          rw [Real.mul_rpow hM (by positivity), ← Real.rpow_natCast R d, ← Real.rpow_mul (by linarith),
            show (d : ℝ) * (2 / d) = 2 by field_simp, Real.rpow_two]
  have hR2 : 0 ≤ R ^ 2 := by positivity
  have hMp : 0 ≤ M ^ ((2 : ℝ) / d) := by positivity
  rw [zero_pow two_ne_zero, sub_zero, one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

end LaplacianGrowth.ExercisesExit
