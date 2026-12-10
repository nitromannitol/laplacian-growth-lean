import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Walk.StrongMarkov

/-!
# Visits and the Green function, the bounds of eq:hd-green-bounds (lines 704-714)

The first sections of `HighDimHarmonic`, moved unchanged; `LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic` imports this module.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

namespace HighDimHarmonic

/-! ### Visits and the Green function (lines 704-706) -/

/-- `P_w{X_k = v} = F_k(v - w)`, the law of simple random walk on `ℤ^d` at time `k`. -/
theorem walk_prob_eq_Fker (hd : 1 ≤ d) (k : ℕ) (w v : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath w ω k = v} = ENNReal.ofReal (Polya.Fker d k (v - w)) :=
  Polya.pj_zd_Fker hd k w v

/-- `∑_k P_w{X_k = v} = 2d 𝒢(v - w)` for `d ≥ 3`: "`2d 𝒢(y - x)` is the expected number of visits to `y` of a walk
from `x`" (lines 704-705). -/
theorem tsum_walk_prob_eq (hd : 3 ≤ d) (w v : Fin d → ℤ) :
    ∑' k, driverLaw {ω | (zd d).walkPath w ω k = v} = ENNReal.ofReal (2 * d * zdGreen d (v - w)) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by positivity
  simp_rw [walk_prob_eq_Fker hd1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => Polya.Fker_nonneg k _) (KilledGreen.summable_Fker hd _),
    KilledGreen.zdGreen_eq hd, ← mul_assoc, mul_one_div_cancel hd0, one_mul]

/-- The number of visits to `y` of a path, split at a time `t`: the visits before `t`, and, if `t < ∞`, the visits of
the path after `t`. -/
theorem tsum_ite_eq_add {V : Type*} [DecidableEq V] (p : ℕ → V) (y : V) (t : ℕ∞) :
    (∑' k, if p k = y then (1 : ℝ≥0∞) else 0) =
      (∑' j, if p j = y ∧ (j : ℕ∞) < t then (1 : ℝ≥0∞) else 0) +
        if t < ⊤ then ∑' k, (if p (t.toNat + k) = y then (1 : ℝ≥0∞) else 0) else 0 := by
  classical
  induction t using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [if_pos (ENat.coe_lt_top m), ENat.toNat_coe,
      ← ENNReal.summable.sum_add_tsum_nat_add' (f := fun k => if p k = y then (1 : ℝ≥0∞) else 0) (k := m)]
    congr 1
    · rw [tsum_eq_sum (s := Finset.range m) fun j hj => by
        rw [if_neg]; rintro ⟨-, h⟩; exact hj (Finset.mem_range.2 (by exact_mod_cast h))]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : ((j : ℕ) : ℕ∞) < m := by exact_mod_cast Finset.mem_range.1 hj
      simp only [hj', and_true]
    · simp only [add_comm]

/-- The strong Markov property splits the visits to `y` at a stopping time `T`:
`∑_j P_x{X_j = y} = ∑_j P_x{X_j = y, j < T} + E_x[∑_k P_{X_T}{X_k = y}; T < ∞]` (the splitting of lines 705-706 and
757-758). -/
theorem tsum_walk_prob_split (x y : Fin d → ℤ) {T : (ℕ → Fin d → ℤ) → ℕ∞} (hT : IsPathStoppingTimeENat T) :
    ∑' j, driverLaw {ω | (zd d).walkPath x ω j = y} =
      ∑' j, driverLaw {ω | (zd d).walkPath x ω j = y ∧ (j : ℕ∞) < T ((zd d).walkPath x ω)} +
        ∫⁻ ω in {ω | (zd d).walkPath x ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧ T ((zd d).walkPath x ω) < ⊤},
          ∑' k, driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω (T ((zd d).walkPath x ω)).toNat) ω' k = y}
          ∂driverLaw := by
  let F : (ℕ → Fin d → ℤ) → ℝ≥0∞ := fun p => ∑' k, if p k = y then 1 else 0
  have hFk : ∀ k, Measurable fun p : ℕ → Fin d → ℤ => if p k = y then (1 : ℝ≥0∞) else 0 := fun k =>
    Measurable.ite (show MeasurableSet ((fun p : ℕ → Fin d → ℤ => p k) ⁻¹' {y}) from
      measurable_pi_apply k (measurableSet_singleton y)) measurable_const measurable_const
  have hF : Measurable F := Measurable.tsum hFk
  have hFz : ∀ z, ∫⁻ ω', F ((zd d).walkPath z ω') ∂driverLaw =
      ∑' k, driverLaw {ω' | (zd d).walkPath z ω' k = y} := by
    intro z
    show ∫⁻ ω', ∑' k, (if (zd d).walkPath z ω' k = y then (1 : ℝ≥0∞) else 0) ∂driverLaw = _
    rw [lintegral_tsum (f := fun k ω' => if (zd d).walkPath z ω' k = y then (1 : ℝ≥0∞) else 0)
      fun k => ((hFk k).comp (Digraph.measurable_walkPath (zd d) z)).aemeasurable]
    refine tsum_congr fun k => ?_
    have hm : MeasurableSet {ω' | (zd d).walkPath z ω' k = y} :=
      (Digraph.measurable_walkPath_apply (zd d) z k) (measurableSet_singleton y)
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun ω' => ?_
    by_cases h : (zd d).walkPath z ω' k = y <;> simp [h]
  simp only [← hFz]
  rw [← (zd d).lintegral_strongMarkov x hT Set.univ (fun _ _ _ _ _ h => h) F hF]
  -- the two sides as integrals of the pathwise identity `tsum_ite_eq_add`
  have hS : MeasurableSet {ω | (zd d).walkPath x ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧
      T ((zd d).walkPath x ω) < ⊤} :=
    (zd d).walkSM_measurableSet_stopFinite x hT Set.univ (fun _ _ _ _ _ h => h)
  have hTm := (zd d).walkSM_measurable_stop x hT
  have hj : ∀ j : ℕ, MeasurableSet {ω | (zd d).walkPath x ω j = y ∧ (j : ℕ∞) < T ((zd d).walkPath x ω)} := fun j =>
    ((Digraph.measurable_walkPath_apply (zd d) x j) (measurableSet_singleton y)).inter
      (hTm (Set.to_countable {t : ℕ∞ | (j : ℕ∞) < t}).measurableSet)
  have h1 : ∑' j, driverLaw {ω | (zd d).walkPath x ω j = y ∧ (j : ℕ∞) < T ((zd d).walkPath x ω)} =
      ∫⁻ ω, ∑' j, (if (zd d).walkPath x ω j = y ∧ (j : ℕ∞) < T ((zd d).walkPath x ω) then 1 else 0) ∂driverLaw := by
    rw [lintegral_tsum fun j => (Measurable.ite (hj j) measurable_const measurable_const).aemeasurable]
    refine tsum_congr fun j => ?_
    rw [← lintegral_indicator_one (hj j)]
    refine lintegral_congr fun ω => ?_
    by_cases h : (zd d).walkPath x ω j = y ∧ (j : ℕ∞) < T ((zd d).walkPath x ω)
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp only [Set.indicator_apply, Set.mem_setOf_eq, if_neg h]
  rw [h1, ← lintegral_indicator hS, ← lintegral_add_left
    (Measurable.tsum fun j => Measurable.ite (hj j) measurable_const measurable_const)]
  refine lintegral_congr fun ω => ?_
  show (∑' k, if (zd d).walkPath x ω k = y then (1 : ℝ≥0∞) else 0) = _
  rw [tsum_ite_eq_add ((zd d).walkPath x ω) y (T ((zd d).walkPath x ω))]
  congr 1
  by_cases h : T ((zd d).walkPath x ω) < ⊤
  · rw [if_pos h]; simp [h, F]
  · rw [if_neg h]; simp [h]

/-- `𝒢 ≤ 𝒢(0)` "by the strong Markov property at the first visit" (lines 705-706): the visits to `v` of the walk from
`0` are those of the walk from `X_{τ_v} = v`, on `{τ_v < ∞}`. -/
theorem zdGreen_le_zdGreen_zero (hd : 3 ≤ d) (v : Fin d → ℤ) : zdGreen d v ≤ zdGreen d 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h := tsum_walk_prob_split 0 v (Digraph.isPathStoppingTimeENat_hitTime ({v} : Set (Fin d → ℤ)))
  rw [tsum_walk_prob_eq hd, sub_zero] at h
  -- the walk is not at `v` before `τ_v`
  have h0 : ∀ j : ℕ, driverLaw {ω | (zd d).walkPath 0 ω j = v ∧
      (j : ℕ∞) < Digraph.hitTime ({v} : Set (Fin d → ℤ)) ((zd d).walkPath 0 ω)} = 0 := by
    intro j
    convert measure_empty (μ := driverLaw)
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hj => Digraph.hitT_le_of_mem _ _ j (Set.mem_singleton_iff.2 hj)
  simp only [h0, tsum_zero, zero_add] at h
  set S := {ω | (zd d).walkPath 0 ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧
    Digraph.hitTime ({v} : Set (Fin d → ℤ)) ((zd d).walkPath 0 ω) < ⊤} with hSdef
  have hS : MeasurableSet S := (zd d).walkSM_measurableSet_stopFinite 0
    (Digraph.isPathStoppingTimeENat_hitTime ({v} : Set (Fin d → ℤ))) Set.univ (fun _ _ _ _ _ h => h)
  -- on `{τ_v < ∞}`, `X_{τ_v} = v`
  have hcongr : ∀ ω ∈ S, ∑' k, driverLaw {ω' | (zd d).walkPath ((zd d).walkPath 0 ω
      (Digraph.hitTime ({v} : Set (Fin d → ℤ)) ((zd d).walkPath 0 ω)).toNat) ω' k = v} =
      ENNReal.ofReal (2 * d * zdGreen d 0) := by
    intro ω hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω.2.ne
    rw [hjeq, ENat.toNat_coe, Set.mem_singleton_iff.1 hj, tsum_walk_prob_eq hd, sub_self]
  rw [setLIntegral_congr_fun hS hcongr, setLIntegral_const] at h
  have hle : ENNReal.ofReal (2 * d * zdGreen d v) ≤ ENNReal.ofReal (2 * d * zdGreen d 0) :=
    h.le.trans (mul_le_of_le_one_right zero_le prob_le_one)
  have hpos : 0 < 2 * d * zdGreen d 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact mul_pos (by positivity) ((KilledGreen.crude_potential d hd).1 0)
  have := (ENNReal.ofReal_le_ofReal_iff hpos.le).1 hle
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  exact le_of_mul_le_mul_left this hd0

/-! ### `eq:hd-green-bounds` (lines 706-714), FILL -/

/-- The upper bound of `eq:hd-green-bounds` (line 710), `𝒢(x) ≤ C (1 + |x|)^{2-d}`. FILL: for `x ≠ 0`,
`|x| ≥ 1` and `t.greenasymp` give `𝒢(x) ≤ (a_d + |C₀|) |x|^{2-d}`, and `(2|x|)^{2-d} ≤ (1 + |x|)^{2-d}`; at `x = 0` the
bound is `𝒢(0)`. -/
theorem zdGreen_upper_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ x : Fin d → ℤ, zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := BallGreens.green_asymp_ge_three_all hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := greenConstAd_pos_of_three_le hd
  refine ⟨max (zdGreen d 0) ((greenConstAd d + |C₀|) / (2 : ℝ) ^ (2 - (d : ℝ))), fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    rw [h0, add_zero, Real.one_rpow, mul_one]
    exact le_max_left _ _
  · have hx1 := BallGreens.one_le_zdNorm hx
    have hxpos : 0 < zdNorm x := by linarith
    have h1 := (abs_le.1 (hC₀ x hx)).2
    have h2 : zdNorm x ^ (-(d : ℝ)) ≤ zdNorm x ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : (2 * zdNorm x) ^ (2 - (d : ℝ)) ≤ (1 + zdNorm x) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) hxpos.le] at h3
    have h2pos : 0 < (2 : ℝ) ^ (2 - (d : ℝ)) := by positivity
    have hC : C₀ * zdNorm x ^ (-(d : ℝ)) ≤ |C₀| * zdNorm x ^ (2 - (d : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have ha' : 0 ≤ greenConstAd d + |C₀| := add_nonneg ha.le (abs_nonneg _)
    calc zdGreen d x ≤ (greenConstAd d + |C₀|) * zdNorm x ^ (2 - (d : ℝ)) := by linarith
      _ ≤ (greenConstAd d + |C₀|) / (2 : ℝ) ^ (2 - (d : ℝ)) * (1 + zdNorm x) ^ (2 - (d : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h2pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) ha'
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The lower bound of `eq:hd-green-bounds` (line 710), `c (1 + |x|)^{2-d} ≤ 𝒢(x)` with `c > 0`. FILL: for
`|x| ≥ R = 2|C₀|/a_d + 1`, `t.greenasymp` gives `𝒢(x) ≥ (a_d/2) |x|^{2-d}`; on the finite ball `|x| < R`, `𝒢` is at
least its (positive, `l.crude-potential`) minimum `m`, and `(1 + |x|)^{2-d} ≤ 1`. -/
theorem zdGreen_lower_bound (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x := by
  obtain ⟨C₀, hC₀⟩ := BallGreens.green_asymp_ge_three_all hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := greenConstAd_pos_of_three_le hd
  set a := greenConstAd d with hadef
  set R : ℝ := 2 * |C₀| / a + 1 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 2 * |C₀| / a := by positivity
    linarith
  have hfin := PolynomialGrowth.finite_zdBall (d := d) R
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ zdBall d R, m ≤ zdGreen d x := by
    have h0 : (0 : Fin d → ℤ) ∈ zdBall d R := by
      show zdNorm (0 : Fin d → ℤ) < R
      simp only [zdNorm, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, Real.sqrt_zero]
      linarith
    obtain ⟨x₀, -, hmin⟩ := hfin.toFinset.exists_min_image (zdGreen d) ⟨0, hfin.mem_toFinset.2 h0⟩
    exact ⟨zdGreen d x₀, (KilledGreen.crude_potential d hd).1 x₀, fun x hx => hmin x (hfin.mem_toFinset.2 hx)⟩
  refine ⟨min (a / 2) m, lt_min (by positivity) hm0, fun x => ?_⟩
  have hn0 : 0 ≤ zdNorm x := Real.sqrt_nonneg _
  have hpow1 : (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hpow0 : 0 ≤ (1 + zdNorm x) ^ (2 - (d : ℝ)) := by positivity
  by_cases hxR : zdNorm x < R
  · calc min (a / 2) m * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ m * 1 :=
          mul_le_mul (min_le_right _ _) hpow1 hpow0 hm0.le
      _ = m := mul_one m
      _ ≤ zdGreen d x := hm x hxR
  · rw [not_lt] at hxR
    have hr1 : 1 ≤ zdNorm x := hR1.trans hxR
    have hx : x ≠ 0 := by
      rintro rfl
      have h0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
      linarith
    have hrpos : 0 < zdNorm x := by linarith
    have h1 := (abs_le.1 (hC₀ x hx)).1
    have hsplit : zdNorm x ^ (-(d : ℝ)) = zdNorm x ^ (-1 - 1 : ℝ) * zdNorm x ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_add hrpos]
      congr 1
      ring
    have hr2 : zdNorm x ^ (-1 - 1 : ℝ) ≤ zdNorm x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hCa : |C₀| * zdNorm x ^ (-1 : ℝ) ≤ a / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hrpos]
      have : 2 * |C₀| / a ≤ zdNorm x := by linarith
      rw [div_le_iff₀ ha] at this
      linarith
    have hq : 0 ≤ zdNorm x ^ (2 - (d : ℝ)) := by positivity
    have hkey : C₀ * zdNorm x ^ (-(d : ℝ)) ≤ a / 2 * zdNorm x ^ (2 - (d : ℝ)) := by
      rw [hsplit]
      calc C₀ * (zdNorm x ^ (-1 - 1 : ℝ) * zdNorm x ^ (2 - (d : ℝ))) ≤
            |C₀| * (zdNorm x ^ (-1 : ℝ) * zdNorm x ^ (2 - (d : ℝ))) :=
            mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right hr2 hq) (by positivity) (abs_nonneg _)
        _ = (|C₀| * zdNorm x ^ (-1 : ℝ)) * zdNorm x ^ (2 - (d : ℝ)) := by ring
        _ ≤ a / 2 * zdNorm x ^ (2 - (d : ℝ)) := mul_le_mul_of_nonneg_right hCa hq
    have hmono : (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdNorm x ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hrpos (by linarith) (by linarith)
    calc min (a / 2) m * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ a / 2 * zdNorm x ^ (2 - (d : ℝ)) :=
          mul_le_mul (min_le_left _ _) hmono hpow0 (by positivity)
      _ ≤ zdGreen d x := by linarith

/-- `𝒢(y)/(a_d |y|^{2-d}) → 1` as `|y| → ∞`: the expansion `𝒢(y) = a_d |y|^{2-d} + O(|y|^{-d})` of `t.greenasymp`
(line 707), the relative error being `O(|y|^{-2})`. -/
theorem tendsto_zdGreen_div_greenConstAd (hd : 3 ≤ d) :
    Tendsto (fun y : Fin d → ℤ => zdGreen d y / (greenConstAd d * zdNorm y ^ (2 - (d : ℝ)))) cofinite (𝓝 1) := by
  obtain ⟨C₀, hC₀⟩ := BallGreens.green_asymp_ge_three_all hd
  have ha := greenConstAd_pos_of_three_le hd
  have hN := GreenIntegral.tendsto_norm_zd_cofinite d
  have herr : Tendsto (fun y : Fin d → ℤ => |C₀| / greenConstAd d * zdNorm y ^ (-(2 : ℝ))) cofinite (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hN).const_mul (|C₀| / greenConstAd d)
    rw [mul_zero] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
  filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).eventually_cofinite_notMem] with y hy
  have hy0 : y ≠ 0 := hy
  have hr1 := BallGreens.one_le_zdNorm hy0
  have hrpos : 0 < zdNorm y := by linarith
  have hq : 0 < greenConstAd d * zdNorm y ^ (2 - (d : ℝ)) := by positivity
  rw [Real.norm_eq_abs, div_sub_one hq.ne', abs_div, abs_of_pos hq, div_le_iff₀ hq]
  calc |zdGreen d y - greenConstAd d * zdNorm y ^ (2 - (d : ℝ))| ≤ C₀ * zdNorm y ^ (-(d : ℝ)) := hC₀ y hy0
    _ ≤ |C₀| * zdNorm y ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = |C₀| / greenConstAd d * zdNorm y ^ (-(2 : ℝ)) * (greenConstAd d * zdNorm y ^ (2 - (d : ℝ))) := by
        rw [show (-(d : ℝ)) = -(2 : ℝ) + (2 - (d : ℝ)) by ring, Real.rpow_add hrpos]
        field_simp

/-- The limit of `eq:hd-green-bounds` (line 712): `𝒢(y - v)/𝒢(y) → 1` as `|y| → ∞`, for every `v`. FILL: from
`tendsto_zdGreen_div_greenConstAd` at `y` and at `y - v`, and `|y - v|/|y| → 1`. -/
theorem tendsto_zdGreen_sub_div (hd : 3 ≤ d) (v : Fin d → ℤ) :
    Tendsto (fun y : Fin d → ℤ => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha := greenConstAd_pos_of_three_le hd
  have hg := tendsto_zdGreen_div_greenConstAd hd
  have hgv : Tendsto (fun y : Fin d → ℤ =>
      zdGreen d (y - v) / (greenConstAd d * zdNorm (y - v) ^ (2 - (d : ℝ)))) cofinite (𝓝 1) :=
    hg.comp (sub_left_injective (b := v)).tendsto_cofinite
  have hN := GreenIntegral.tendsto_norm_zd_cofinite d
  have hratio : Tendsto (fun y : Fin d → ℤ => zdNorm (y - v) / zdNorm y) cofinite (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := zdNorm v)).div_atTop hN)
    filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).eventually_cofinite_notMem] with y hy
    have hrpos : 0 < zdNorm y := by linarith [BallGreens.one_le_zdNorm (show y ≠ 0 from hy)]
    rw [Real.norm_eq_abs, div_sub_one hrpos.ne', abs_div, abs_of_pos hrpos]
    refine div_le_div_of_nonneg_right ?_ hrpos.le
    have h1 := PolynomialGrowth.zdNorm_sub_le' y v
    have h2 := PolynomialGrowth.zdNorm_add_le' (y - v) v
    rw [sub_add_cancel] at h2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hpow : Tendsto (fun y : Fin d → ℤ => (zdNorm (y - v) / zdNorm y) ^ (2 - (d : ℝ))) cofinite (𝓝 1) := by
    have h := hratio.rpow_const (p := 2 - (d : ℝ)) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h
  have hlim := (hgv.mul hpow).div hg one_ne_zero
  rw [mul_one, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [(Set.toFinite ({0, v} : Set (Fin d → ℤ))).eventually_cofinite_notMem] with y hy
  have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
  have hyv : y - v ≠ 0 := fun h => hy (Or.inr (sub_eq_zero.1 h))
  have hr := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hy0)
  have hrv := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hyv)
  have hG := (KilledGreen.crude_potential d hd).1 y
  have hp1 : 0 < zdNorm y ^ (2 - (d : ℝ)) := by positivity
  have hp2 : 0 < zdNorm (y - v) ^ (2 - (d : ℝ)) := by positivity
  simp only [Pi.div_apply]
  rw [Real.div_rpow hrv.le hr.le]
  field_simp

end HighDimHarmonic

end LaplacianGrowth.ExternalDLA
