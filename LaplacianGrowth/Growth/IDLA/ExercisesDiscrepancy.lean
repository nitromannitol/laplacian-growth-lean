import LaplacianGrowth.Growth.IDLA.InnerBound
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# The discrepancy of independent uniform stacks (`x.iiddiscrepancy`)

The solution of `x.iiddiscrepancy` (`chapter-solutions.tex` at `65beea4`, lines 3230-3278), step by step:

* lines 3232-3238: `Disc_ρ(x, y, m) = ∑_{j=1}^m (1{ρ_j(x) = (x, y)} - 1/(2d))` (`stackDisc_iidStacks_eq_sum`), the
  increments `Z_j` being `discIncr hd x y` of the instructions; they are independent (`walkM_iIndepFun_coord`), centered
  (`integral_discIncr`) with `|Z_j| < 1` (`abs_discIncr_lt`);
* lines 3238-3244: `E e^{λ Z_j} ≤ 1 + λ² ≤ e^{λ²}` for `0 ≤ λ ≤ 1`, by the exponential series (`mgf_le_exp_sq`; the
  series bound `|e^t - 1 - t| ≤ t²` for `|t| ≤ 1` is Mathlib's `Real.abs_exp_sub_one_sub_id_le`);
* lines 3245-3253: the case `u ≥ m` (empty event) and, for `u < m`, `λ = u/(2m)` with independence and Markov's
  inequality (`tail_sum_le`); the same bound for `-Z_j` and a union bound (`tail_abs_sum_le`), which is
  `2 R^{-C²/4}` for `u = C √(m log R)` (`stackLaw_disc_ge_le`);
* lines 3260-3271: the union of at most `2d (3R)^d R^a` events and the choice of `C` (`union_count_le`,
  `disc_union_bound`), part (a);
* lines 3273-3277: part (a) with `R = m`, `a = 1`, `b = 2`, and the Borel-Cantelli lemma (`disc_ae_eventually`),
  part (b).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace LaplacianGrowth.IDLA.ExercisesDiscrepancy

variable {d : ℕ}

/-! ### The increments `Z_j` (lines 3232-3238) -/

/-- The increment `Z_j = 1{ρ_j(x) = (x, y)} - 1/(2d)` of the discrepancy (line 3238), as a function of the instruction
`v` that selects the arrow `ρ_j(x)` (`iidStacks`). -/
noncomputable def discIncr (hd : 1 ≤ d) (x y : Fin d → ℤ) (v : ℝ) : ℝ :=
  (if (zd d).head x ((zd d).stepIndex x (show 0 < 2 * d by omega) v) = y then 1 else 0) - 1 / (2 * d)

/-- Lines 3232-3237: `Disc_ρ(x, y, m) = ∑_{j=1}^m (1{ρ_j(x) = (x, y)} - 1/(2d))` for the stacks read off the
instructions `u`. -/
theorem stackDisc_iidStacks_eq_sum (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℕ → ℝ) {x y : Fin d → ℤ}
    (hxy : (zd d).Adj x y) (m : ℕ) :
    Stack.stackDisc (iidStacks hd u) x y m = ∑ j ∈ range m, discIncr hd x y (u x j) := by
  rw [Stack.stackDisc_zd _ hxy]
  simp only [iidStacks, discIncr, Finset.sum_sub_distrib, Finset.sum_boole, sum_const, card_range, nsmul_eq_mul]
  ring

theorem measurable_discIncr (hd : 1 ≤ d) (x y : Fin d → ℤ) : Measurable (discIncr hd x y) := by
  unfold discIncr
  exact ((measurable_of_countable
    (fun i : Fin ((zd d).deg x) => if (zd d).head x i = y then (1 : ℝ) else 0)).comp
      ((zd d).walk1_measurable_stepIndex x (show 0 < 2 * d by omega))).sub_const _

/-- Line 3238: `|Z_j| < 1`. -/
theorem abs_discIncr_lt (hd : 1 ≤ d) (x y : Fin d → ℤ) (v : ℝ) : |discIncr hd x y v| < 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
  have hle : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold discIncr
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

/-- Line 3238: `Z_j` is centered, since the arrow `ρ_j(x)` is `(x, y)` with probability `1/(2d)`. -/
theorem integral_discIncr (hd : 1 ≤ d) {x y : Fin d → ℤ} (hxy : (zd d).Adj x y) :
    ∫ v, discIncr hd x y v ∂stepLaw = 0 := by
  obtain ⟨i₀, hi₀⟩ := hxy
  set S : Set ℝ := {v | (zd d).stepIndex x (show 0 < 2 * d by omega) v = i₀} with hSdef
  have hval : stepLaw S = ((zd d).deg x : ℝ≥0∞)⁻¹ := (zd d).stepLaw_stepIndex_eq x _ i₀
  have hmeas : MeasurableSet S :=
    ((zd d).walk1_measurable_stepIndex x (show 0 < 2 * d by omega)) (measurableSet_singleton i₀)
  have hfun : (fun v => discIncr hd x y v) = fun v => S.indicator (fun _ => (1 : ℝ)) v - 1 / (2 * (d : ℝ)) := by
    funext v
    unfold discIncr
    congr 1
    by_cases hv : (zd d).stepIndex x (show 0 < 2 * d by omega) v = i₀
    · have hvS : v ∈ S := hv
      rw [Set.indicator_of_mem hvS,
        if_pos (show (zd d).head x ((zd d).stepIndex x (show 0 < 2 * d by omega) v) = y by rw [hv, hi₀])]
    · have hvS : v ∉ S := hv
      rw [Set.indicator_of_notMem hvS, if_neg]
      exact fun h => hv ((zd_isSimple d).2 x (h.trans hi₀.symm))
  rw [hfun, integral_sub ((integrable_const (1 : ℝ)).indicator hmeas) (integrable_const _),
    integral_indicator hmeas, setIntegral_const, integral_const, measureReal_def, measureReal_def, hval]
  simp only [measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, zd_deg]
  push_cast
  ring

/-! ### The exponential bound (lines 3238-3253) -/

/-- Lines 3238-3244: for a centered `Z` with `|Z| ≤ 1` and `0 ≤ λ ≤ 1`, `E e^{λZ} ≤ 1 + λ² ≤ e^{λ²}`: by the exponential
series, `e^t ≤ 1 + t + t²` for `|t| ≤ 1` (the terms of order at least two sum to at most `t² ∑_{k ≥ 2} 1/k! < t²`). -/
theorem mgf_le_exp_sq {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ 1) (h0 : ∫ ω, Z ω ∂μ = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mgf Z μ t ≤ Real.exp (t ^ 2) := by
  have hint : Integrable Z μ :=
    Integrable.of_bound hZ.aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hexp : Integrable (fun ω => Real.exp (t * Z ω)) μ := by
    refine Integrable.of_bound (hZ.const_mul t).exp.aestronglyMeasurable (Real.exp t) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    nlinarith [(abs_le.1 (hb ω)).2, ht0]
  have hpt : ∀ ω, Real.exp (t * Z ω) ≤ t * Z ω + (1 + t ^ 2) := by
    intro ω
    have hZ2 : Z ω ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb ω)
    have h1 : |t * Z ω| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [mul_le_mul ht1 (hb ω) (abs_nonneg _) zero_le_one]
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
    have h3 : (t * Z ω) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hZ2 (sq_nonneg t)]
    linarith
  calc mgf Z μ t = ∫ ω, Real.exp (t * Z ω) ∂μ := rfl
    _ ≤ ∫ ω, (t * Z ω + (1 + t ^ 2)) ∂μ :=
        integral_mono hexp ((hint.const_mul t).add (integrable_const _)) hpt
    _ = 1 + t ^ 2 := by
        rw [integral_add (hint.const_mul t) (integrable_const _), integral_const_mul, h0, integral_const]
        simp
    _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]

/-- Line 3246: `∑_{j<n} Z_j < n` when every `|Z_j| < 1` and `n ≥ 1`. -/
theorem sum_lt_of_abs_lt {Ω : Type*} {Z : ℕ → Ω → ℝ} (hb : ∀ j ω, |Z j ω| < 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∑ j ∈ range n, Z j ω < n := by
  calc ∑ j ∈ range n, Z j ω < ∑ j ∈ range n, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun j _ => (abs_lt.1 (hb j ω)).2
    _ = n := by simp

/-- Lines 3245-3251: for independent centered `Z_j` with `|Z_j| < 1`, `P{∑_{j<n} Z_j ≥ u} ≤ e^{-u²/(4n)}`. If `u ≥ n`
the event is empty; otherwise `λ = u/(2n) < 1/2`, and by independence and Markov's inequality the probability is at most
`e^{nλ² - λu} = e^{-u²/(4n)}`. -/
theorem tail_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ) (hb : ∀ j ω, |Z j ω| < 1) (h0 : ∀ j, ∫ ω, Z j ω ∂μ = 0)
    {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u ≤ ∑ j ∈ range n, Z j ω} ≤ Real.exp (-(u ^ 2 / (4 * n))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hun : (n : ℝ) ≤ u
  · have hempty : {ω | u ≤ ∑ j ∈ range n, Z j ω} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (sum_lt_of_abs_lt hb hn ω) hun
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  push Not at hun
  set t := u / (2 * (n : ℝ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have hS : Measurable fun ω => ∑ j ∈ range n, Z j ω := Finset.measurable_sum _ fun j _ => hZ j
  have hint : Integrable (fun ω => Real.exp (t * ∑ j ∈ range n, Z j ω)) μ := by
    refine Integrable.of_bound (hS.const_mul t).exp.aestronglyMeasurable (Real.exp (t * n))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sum_lt_of_abs_lt hb hn ω).le ht0
  refine (measure_ge_le_exp_mul_mgf u ht0 hint).trans ?_
  have hfun : (fun ω => ∑ j ∈ range n, Z j ω) = ∑ j ∈ range n, Z j := by
    ext ω; simp [Finset.sum_apply]
  have hmgf : mgf (fun ω => ∑ j ∈ range n, Z j ω) μ t ≤ Real.exp (t ^ 2) ^ n := by
    rw [hfun, hind.mgf_sum hZ]
    calc ∏ j ∈ range n, mgf (Z j) μ t ≤ ∏ _j ∈ range n, Real.exp (t ^ 2) :=
          Finset.prod_le_prod (fun j _ => mgf_nonneg) fun j _ =>
            mgf_le_exp_sq (hZ j) (fun ω => (hb j ω).le) (h0 j) ht0 ht1
      _ = Real.exp (t ^ 2) ^ n := by rw [prod_const, card_range]
  calc Real.exp (-t * u) * mgf (fun ω => ∑ j ∈ range n, Z j ω) μ t
      ≤ Real.exp (-t * u) * Real.exp (t ^ 2) ^ n := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(u ^ 2 / (4 * n))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ht]
        congr 1
        field_simp; ring

/-- Lines 3254-3258: the same bound for `-Z_j` and a union bound give `P{|∑_{j<n} Z_j| ≥ u} ≤ 2 e^{-u²/(4n)}`. -/
theorem tail_abs_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ) (hb : ∀ j ω, |Z j ω| < 1)
    (h0 : ∀ j, ∫ ω, Z j ω ∂μ = 0) {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u ≤ |∑ j ∈ range n, Z j ω|} ≤ 2 * Real.exp (-(u ^ 2 / (4 * n))) := by
  have hsub : {ω | u ≤ |∑ j ∈ range n, Z j ω|} ⊆
      {ω | u ≤ ∑ j ∈ range n, Z j ω} ∪ {ω | u ≤ ∑ j ∈ range n, (fun j ω => -Z j ω) j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_abs.1 hω with h | h
    · exact Or.inl h
    · right
      rw [Finset.sum_neg_distrib]
      exact h
  have hpos := tail_sum_le hZ hind hb h0 hn hu
  have hneg := tail_sum_le (Z := fun j ω => -Z j ω) (fun j => (hZ j).neg)
    (hind.comp (fun _ x => -x) (fun _ => measurable_neg)) (fun j ω => by rw [abs_neg]; exact hb j ω)
    (fun j => by rw [integral_neg, h0, neg_zero]) hn hu
  calc μ.real {ω | u ≤ |∑ j ∈ range n, Z j ω|}
      ≤ μ.real ({ω | u ≤ ∑ j ∈ range n, Z j ω} ∪ {ω | u ≤ ∑ j ∈ range n, (fun j ω => -Z j ω) j ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | u ≤ ∑ j ∈ range n, Z j ω} + μ.real {ω | u ≤ ∑ j ∈ range n, (fun j ω => -Z j ω) j ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(u ^ 2 / (4 * n))) := by linarith

/-- Lines 3254-3258: `P{|Disc_ρ(x, y, m)| ≥ C √(m log R)} ≤ 2 R^{-C²/4}` for `y ∼ x`, `m ≥ 1`, `C > 0`, `R > 1`. -/
theorem stackLaw_disc_ge_le (hd : 1 ≤ d) {x y : Fin d → ℤ} (hxy : (zd d).Adj x y) {m : ℕ} (hm : 1 ≤ m) {C R : ℝ}
    (hC : 0 < C) (hR : 1 < R) :
    (stackLaw d {u | C * Real.sqrt (m * Real.log R) ≤ |Stack.stackDisc (iidStacks hd u) x y m|}).toReal ≤
      2 * R ^ (-(C ^ 2 / 4)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 < Real.log R := Real.log_pos hR
  set w := C * Real.sqrt (m * Real.log R) with hw
  have hw0 : 0 < w := mul_pos hC (Real.sqrt_pos.2 (mul_pos hm' hlog))
  set S : Set (ℕ → ℝ) := {v | w ≤ |∑ j ∈ range m, discIncr hd x y (v j)|} with hSdef
  have hSmeas : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun j _ => (measurable_discIncr hd x y).comp (measurable_pi_apply j)))
  have hset : {u : (Fin d → ℤ) → ℕ → ℝ | w ≤ |Stack.stackDisc (iidStacks hd u) x y m|} =
      (fun u => u x) ⁻¹' S := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hSdef, stackDisc_iidStacks_eq_sum hd u hxy]
  have hmp : MeasurePreserving (fun u : (Fin d → ℤ) → ℕ → ℝ => u x) (stackLaw d) driverLaw :=
    measurePreserving_eval_infinitePi (fun _ : Fin d → ℤ => driverLaw) x
  rw [hset, hmp.measure_preimage hSmeas.nullMeasurableSet, ← measureReal_def]
  have hind : iIndepFun (fun j (v : ℕ → ℝ) => discIncr hd x y (v j)) driverLaw :=
    walkM_iIndepFun_coord.comp (fun _ => discIncr hd x y) (fun _ => measurable_discIncr hd x y)
  have hint0 : ∀ j, ∫ v, discIncr hd x y (v j) ∂driverLaw = 0 := fun j => by
    rw [← integral_discIncr hd hxy, ← (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) j).map_eq]
    exact (integral_map (measurable_pi_apply j).aemeasurable
      (measurable_discIncr hd x y).aestronglyMeasurable).symm
  refine (tail_abs_sum_le (Z := fun j (v : ℕ → ℝ) => discIncr hd x y (v j))
    (fun j => (measurable_discIncr hd x y).comp (measurable_pi_apply j)) hind
    (fun j v => abs_discIncr_lt hd x y (v j)) hint0 hm hw0).trans (le_of_eq ?_)
  congr 1
  rw [Real.rpow_def_of_pos (by linarith), hw, mul_pow, Real.sq_sqrt (mul_pos hm' hlog).le]
  congr 1
  field_simp

/-! ### The union bound and the constant (lines 3260-3271) -/

/-- The exponent `log(4d 3^d)/log 2` of line 3263. -/
noncomputable def countExponent (d : ℕ) : ℝ := Real.log (4 * d * 3 ^ d) / Real.log 2

theorem countExponent_nonneg (hd : 1 ≤ d) : 0 ≤ countExponent d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hK : (1 : ℝ) ≤ 4 * d * 3 ^ d := by nlinarith
  exact div_nonneg (Real.log_nonneg hK) (Real.log_pos one_lt_two).le

/-- Lines 3260-3271: with at most `(3R)^d` sites, `2d` neighbours and `R^a` values of `m`, each event of probability at
most `2 R^{-C²/4}` with `C²/4 = a + b + d + log(4d 3^d)/log 2`, the total `4d 3^d R^{d + a - C²/4}` is at most `R^{-b}`
since `R ≥ 2`. -/
theorem union_count_le (hd : 1 ≤ d) {a b R F N : ℝ} (hR : 2 ≤ R) (_hF0 : 0 ≤ F) (hF : F ≤ (3 * R) ^ d) (hN0 : 0 ≤ N)
    (hN : N ≤ R ^ a) :
    F * (2 * d * (N * (2 * R ^ (-(a + b + d + countExponent d))))) ≤ R ^ (-b) := by
  have hR0 : 0 < R := by linarith
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set L := countExponent d with hL
  set K : ℝ := 4 * d * 3 ^ d with hK
  have hK0 : 0 < K := by positivity
  have hq : 0 ≤ 2 * R ^ (-(a + b + d + L)) := mul_nonneg zero_le_two (Real.rpow_nonneg hR0.le _)
  have hrp : R ^ (d : ℝ) * R ^ a * R ^ (-(a + b + d + L)) = R ^ (-b) * R ^ (-L) := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    ring
  have h2L : (2 : ℝ) ^ (-L) = K⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, hL, countExponent, ← hK]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [show Real.log 2 * -(Real.log K / Real.log 2) = -Real.log K by
        field_simp, Real.exp_neg,
      Real.exp_log hK0]
  have hRL : R ^ (-L) ≤ K⁻¹ := by
    rw [← h2L]
    exact Real.rpow_le_rpow_of_nonpos two_pos hR (neg_nonpos.2 (countExponent_nonneg hd))
  calc F * (2 * d * (N * (2 * R ^ (-(a + b + d + L)))))
      ≤ (3 * R) ^ d * (2 * d * (R ^ a * (2 * R ^ (-(a + b + d + L))))) := by
        refine mul_le_mul hF (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN hq) (by positivity))
          (mul_nonneg (by positivity) (mul_nonneg hN0 hq)) (by positivity)
    _ = K * (R ^ (d : ℝ) * R ^ a * R ^ (-(a + b + d + L))) := by
        rw [mul_pow, Real.rpow_natCast, hK]; ring
    _ = R ^ (-b) * (K * R ^ (-L)) := by rw [hrp]; ring
    _ ≤ R ^ (-b) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR0.le _)
        calc K * R ^ (-L) ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hRL hK0.le
          _ = 1 := mul_inv_cancel₀ hK0.ne'
    _ = R ^ (-b) := mul_one _

/-- Part (a), lines 3230-3266: for `a, b > 0` there is `C = C(a, b, d) > 0` such that for every real `R ≥ 2`,
`P(⋃_{x ∈ 𝔹_R} ⋃_{y ∼ x} ⋃_{m=1}^{⌊R^a⌋} {|Disc_ρ(x, y, m)| ≥ C √(m log R)}) ≤ R^{-b}`. -/
theorem disc_union_bound (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (stackLaw d {u | ∃ x ∈ zdBall d R, ∃ y, (zd d).Adj x y ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ ⌊R ^ a⌋₊ ∧
          C * Real.sqrt (m * Real.log R) ≤
            |Stack.stackDisc (iidStacks (le_trans one_le_two hd) u) x y m|}).toReal ≤ R ^ (-b) := by
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  set L := countExponent d
  have hL : 0 ≤ L := countExponent_nonneg hd1
  have hs : 0 < a + b + d + L := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hC0 : 0 < 2 * Real.sqrt (a + b + d + L) := mul_pos two_pos (Real.sqrt_pos.2 hs)
  refine ⟨2 * Real.sqrt (a + b + d + L), hC0, fun R hR => ?_⟩
  set C := 2 * Real.sqrt (a + b + d + L) with hCdef
  have hC : 0 < C := hC0
  have hC2 : C ^ 2 / 4 = a + b + d + L := by rw [hCdef, mul_pow, Real.sq_sqrt hs.le]; ring
  have hR0 : 0 < R := by linarith
  set N := ⌊R ^ a⌋₊
  have hfin := PolynomialGrowth.finite_zdBall (d := d) R
  set F := hfin.toFinset
  set q : ℝ := 2 * R ^ (-(a + b + d + L))
  have hq0 : 0 ≤ q := mul_nonneg zero_le_two (Real.rpow_nonneg hR0.le _)
  set T : (Fin d → ℤ) → (Fin d → ℤ) → ℕ → Set ((Fin d → ℤ) → ℕ → ℝ) := fun x y m =>
    {u | C * Real.sqrt (m * Real.log R) ≤ |Stack.stackDisc (iidStacks hd1 u) x y m|}
  have hsub : {u | ∃ x ∈ zdBall d R, ∃ y, (zd d).Adj x y ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
      C * Real.sqrt (m * Real.log R) ≤ |Stack.stackDisc (iidStacks hd1 u) x y m|} ⊆
      ⋃ x ∈ F, ⋃ i : Fin ((zd d).deg x), ⋃ m ∈ Icc 1 N, T x ((zd d).head x i) m := by
    rintro u ⟨x, hx, y, ⟨i, hi⟩, m, hm1, hmN, hu⟩
    simp only [Set.mem_iUnion]
    refine ⟨x, hfin.mem_toFinset.2 hx, i, m, mem_Icc.2 ⟨hm1, hmN⟩, ?_⟩
    subst hi
    exact hu
  have hT : ∀ x ∈ F, ∀ i : Fin ((zd d).deg x), ∀ m ∈ Icc 1 N,
      stackLaw d (T x ((zd d).head x i) m) ≤ ENNReal.ofReal q := by
    intro x _ i m hm
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0]
    have h := stackLaw_disc_ge_le hd1 ⟨i, rfl⟩ (mem_Icc.1 hm).1 hC (by linarith : (1 : ℝ) < R)
    rw [hC2] at h
    exact h
  have hle : stackLaw d (⋃ x ∈ F, ⋃ i : Fin ((zd d).deg x), ⋃ m ∈ Icc 1 N, T x ((zd d).head x i) m) ≤
      ∑ x ∈ F, ∑ _i : Fin ((zd d).deg x), ∑ _m ∈ Icc 1 N, ENNReal.ofReal q := by
    refine (measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun x hx => ?_)
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm => hT x hx i m hm)
  have hsum : ∑ x ∈ F, ∑ _i : Fin ((zd d).deg x), ∑ _m ∈ Icc 1 N, ENNReal.ofReal q =
      ENNReal.ofReal (∑ x ∈ F, ∑ _i : Fin ((zd d).deg x), ∑ _m ∈ Icc 1 N, q) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hq0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hq0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => hq0]
  have hreal : (∑ x ∈ F, ∑ _i : Fin ((zd d).deg x), ∑ _m ∈ Icc 1 N, q) = F.card * (2 * d * (N * q)) := by
    have h1 : ∀ x, (∑ _i : Fin ((zd d).deg x), ∑ _m ∈ Icc 1 N, q) = 2 * d * (N * q) := fun x => by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul, zd_deg]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul]
  have htot : 0 ≤ (F.card : ℝ) * (2 * d * (N * q)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hq0))
  have hcard : (F.card : ℝ) ≤ (3 * R) ^ d := card_zdBall_le le_rfl (by linarith) hfin
  have hN : (N : ℝ) ≤ R ^ a := Nat.floor_le (Real.rpow_nonneg hR0.le a)
  rw [hreal] at hsum
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans (hle.trans hsum.le))) ?_
  rw [ENNReal.toReal_ofReal htot]
  exact union_count_le hd1 hR (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) hN

/-! ### Part (b): Borel-Cantelli (lines 3273-3277) -/

/-- The sum `∑_m m^{-2} < ∞` of line 3277, in the form `∑_m 4/(m+1)² < ∞` (which also covers `m = 0, 1`). -/
theorem summable_four_div_sq : Summable fun m : ℕ => 4 / ((m : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine (h.mul_left 4).congr fun m => ?_
  push_cast
  ring

/-- Part (b), lines 3273-3277: there is `C = C(d)` such that almost surely, for all large `m`, every `x ∈ 𝔹_m`, `y ∼ x`
and `1 ≤ j ≤ m` satisfy `|Disc_ρ(x, y, j)| ≤ C √(m log(e + m))`: part (a) with `R = m`, `a = 1`, `b = 2` bounds the
probability of the bad event by `m^{-2}`, and `∑ m^{-2} < ∞` with the Borel-Cantelli lemma. -/
theorem disc_ae_eventually (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ᵐ u ∂stackLaw d, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x ∈ zdBall d m, ∀ y, (zd d).Adj x y →
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        |Stack.stackDisc (iidStacks (le_trans one_le_two hd) u) x y j| ≤
          C * Real.sqrt (m * Real.log (Real.exp 1 + m)) := by
  obtain ⟨C, hC, hA⟩ := disc_union_bound hd (a := 1) (b := 2) one_pos two_pos
  set Bad : ℕ → Set ((Fin d → ℤ) → ℕ → ℝ) := fun m =>
    {u | ∃ x ∈ zdBall d (m : ℝ), ∃ y, (zd d).Adj x y ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ ⌊(m : ℝ) ^ (1 : ℝ)⌋₊ ∧
      C * Real.sqrt (j * Real.log m) ≤ |Stack.stackDisc (iidStacks (le_trans one_le_two hd) u) x y j|}
    with hBad
  have hbound : ∀ m : ℕ, stackLaw d (Bad m) ≤ ENNReal.ofReal (4 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    by_cases hm : 2 ≤ m
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have h := hA m hm'
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      refine h.trans ?_
      rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
      nlinarith
    · have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
      refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal, le_div_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsum : ∑' m, stackLaw d (Bad m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_four_div_sq]
    exact ENNReal.ofReal_ne_top
  refine ⟨C, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with u hu
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hu
  refine ⟨max M 2, fun m hm x hx y hxy j hj1 hjm => ?_⟩
  have hnot := hM m (le_of_max_le_left hm)
  have hm2 : 2 ≤ m := le_of_max_le_right hm
  by_contra hlt
  push Not at hlt
  apply hnot
  simp only [hBad, Set.mem_setOf_eq]
  refine ⟨x, hx, y, hxy, j, hj1, by rw [Real.rpow_one, Nat.floor_natCast]; exact hjm, le_trans ?_ hlt.le⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
  exact mul_le_mul hjm' (Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1]))
    (Real.log_nonneg hm1) (by linarith)

end LaplacianGrowth.IDLA.ExercisesDiscrepancy
