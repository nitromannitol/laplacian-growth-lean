import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.SlicedBall

/-!
# Exercise `x.quadraticexponent`: the power `r²` of the deep inner bound is sharp

The solution of `x.quadraticexponent` (`chapter-solutions.tex`, pin 65beea4, lines 3301-3339), one lemma per step:
- the probability `p_z` that the walk from `0` ever visits `z` is at most `2d 𝒢(z)` (`visitProb_le_green`);
- for `|z - (r/2)𝐞_1| ≤ 1`, `|z| ≥ r/2 - 1 ≥ r/4` and `p_z ≤ C r^{2-d}` (`half_sub_one_le_norm`, `visitProb_le_pow`);
- `z ∉ A_n` if no walk visits `z`, and the walks are independent: `P{z ∉ A_n} ≥ (1 - p_z)^n`
  (`mem_idlaCluster_visit`, `walksLaw_no_visit`, `pow_le_prob_not_mem`);
- `(1 - p)^n ≥ exp(-2np)` for `p ≤ 1/2` (`exp_le_one_sub_pow`), hence `P{z ∉ A_n} ≥ exp(-c r²)` (`quadratic_lower`);
- for even `r` and `z = (r/2 - 1)𝐞_1`: `r_n > r - 2` and `r ≤ 2r_n` (`radius_close`), so
  `P{𝔹_{r_n/2} ⊄ A_n} ≥ exp(-4c r_n²)` (`deep_lower`), and the power `r²` cannot be increased (`not_larger_power`).
-/

open MeasureTheory Filter

namespace LaplacianGrowth.IDLA.Quadratic

open LaplacianGrowth Polya KilledGreen

variable {d : ℕ}

/-- Solution lines 3302-3304: the probability that the walk from `0` ever visits `z` is at most the expected number of
visits to `z`, namely `2d 𝒢(z)` (`𝒢 = (1/2d) ∑_k P_0{X_k = z}`, `KilledGreen.tendsto_zdGreenN`). -/
theorem visitProb_le_green (hd : 3 ≤ d) (z : Fin d → ℤ) :
    (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤ 2 * d * zdGreen d z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : 1 ≤ d := by omega
  have hset : {ω | ∃ k, (zd d).walkPath 0 ω k = z} = ⋃ k, {ω | (zd d).walkPath 0 ω k = z} := by
    ext ω
    simp
  have hterm : ∀ k, driverLaw {ω | (zd d).walkPath 0 ω k = z} = ENNReal.ofReal (Fker d k z) := fun k => by
    rw [← green_term hd1 k z, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hle : driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z} ≤ ENNReal.ofReal (∑' k, Fker d k z) := by
    rw [hset, ENNReal.ofReal_tsum_of_nonneg (fun k => Fker_nonneg _ _) (summable_Fker hd z)]
    refine (measure_iUnion_le _).trans (le_of_eq ?_)
    exact tsum_congr hterm
  have hG : zdGreen d z = (1 / (2 * (d : ℝ))) * ∑' k, Fker d k z := by
    rw [zdGreen, if_neg (by omega)]
    exact (tendsto_zdGreenN hd z).limUnder_eq
  have hsum : 0 ≤ ∑' k, Fker d k z := tsum_nonneg fun k => Fker_nonneg _ _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [hG]
  calc (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤ ∑' k, Fker d k z :=
        ENNReal.toReal_le_of_le_ofReal hsum hle
    _ = 2 * d * ((1 / (2 * (d : ℝ))) * ∑' k, Fker d k z) := by
        field_simp

/-- Solution lines 3304-3305: if `|z - (r/2)𝐞_1| ≤ 1`, then `|z| ≥ r/2 - 1` (triangle inequality in `ℝ^d`). -/
theorem half_sub_one_le_norm {i : Fin d} {r : ℝ} (hr : 0 ≤ r) {z : Fin d → ℤ}
    (hz : ‖zdToEuc d z - EuclideanSpace.single i (r / 2)‖ ≤ 1) : r / 2 - 1 ≤ zdNorm z := by
  rw [← PolynomialGrowth.norm_zdToEuc]
  have h1 := norm_sub_norm_le (EuclideanSpace.single i (r / 2)) (zdToEuc d z)
  have h2 : ‖EuclideanSpace.single i (r / 2)‖ = r / 2 := by
    simp [abs_of_nonneg hr]
  rw [h2, norm_sub_rev] at h1
  linarith

/-- Solution lines 3304-3311: for `r ≥ 4`, `|z| ≥ r/2 - 1 ≥ r/4`, so by `eq:thegreenfunction` of `t.greenasymp`
(`BallGreens.greenasymp_of_three`), for all large `r`, `p_z ≤ 2d 𝒢(z) ≤ C r^{2-d}`. FILL: the constant,
`𝒢(z) ≤ |a_d| |z|^{2-d} + |C_g| |z|^{-d} ≤ (|a_d| + |C_g| + 1)(r/4)^{2-d}` for `|z| ≥ max(R_g, 1)`. -/
theorem visitProb_le_pow (hd : 3 ≤ d) : ∃ C r₁ : ℝ, 0 < C ∧ ∀ r : ℝ, r₁ ≤ r → ∀ z : Fin d → ℤ,
    ‖zdToEuc d z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (r / 2)‖ ≤ 1 →
      (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤ C * r ^ (2 - (d : ℝ)) := by
  obtain ⟨Cg, Rg, hg⟩ := BallGreens.greenasymp_of_three hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 < |greenConstAd d| + |Cg| + 1 := by positivity
  refine ⟨2 * d * (|greenConstAd d| + |Cg| + 1) / 4 ^ (2 - (d : ℝ)), max 4 (4 * max Rg 1), by positivity,
    fun r hr z hz => ?_⟩
  have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
  have hrR : 4 * max Rg 1 ≤ r := le_trans (le_max_right _ _) hr
  have hzn : r / 4 ≤ zdNorm z := by
    have := half_sub_one_le_norm (by linarith) hz
    linarith
  have hz1 : 1 ≤ zdNorm z := by linarith [le_max_right Rg 1]
  have hzR : Rg ≤ zdNorm z := by linarith [le_max_left Rg 1]
  have hzpos : 0 < zdNorm z := by linarith
  have hg' := (abs_le.1 (hg z hzR)).2
  have hp1 : zdNorm z ^ (-(d : ℝ)) ≤ zdNorm z ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  have hq : zdNorm z ^ (2 - (d : ℝ)) ≤ (r / 4) ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hzn (by linarith)
  have e1 : greenConstAd d * zdNorm z ^ (2 - (d : ℝ)) ≤ |greenConstAd d| * zdNorm z ^ (2 - (d : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hzpos.le _)
  have e2 : Cg * zdNorm z ^ (-(d : ℝ)) ≤ |Cg| * zdNorm z ^ (2 - (d : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hzpos.le _)).trans
      (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
  have e3 : 0 ≤ zdNorm z ^ (2 - (d : ℝ)) := Real.rpow_nonneg hzpos.le _
  have hGle : zdGreen d z ≤ (|greenConstAd d| + |Cg| + 1) * (r / 4) ^ (2 - (d : ℝ)) := by
    calc zdGreen d z ≤ (|greenConstAd d| + |Cg| + 1) * zdNorm z ^ (2 - (d : ℝ)) := by
          nlinarith
      _ ≤ (|greenConstAd d| + |Cg| + 1) * (r / 4) ^ (2 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hq hK0.le
  have hdiv : (r / 4) ^ (2 - (d : ℝ)) = r ^ (2 - (d : ℝ)) / 4 ^ (2 - (d : ℝ)) :=
    Real.div_rpow (by linarith) (by norm_num) _
  calc (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤ 2 * d * zdGreen d z := visitProb_le_green hd z
    _ ≤ 2 * d * ((|greenConstAd d| + |Cg| + 1) * (r / 4) ^ (2 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
    _ = 2 * d * (|greenConstAd d| + |Cg| + 1) / 4 ^ (2 - (d : ℝ)) * r ^ (2 - (d : ℝ)) := by
        rw [hdiv]
        ring

/-- Solution lines 3313-3314: `z ∉ A_n` if none of the infinite trajectories of the `n` walks visits `z`; in the
contrapositive, a site of `A_n` is a site of the trajectory of one of the first `n` walks (each new site of the
cluster is a site of the walk that adds it). -/
theorem mem_idlaCluster_visit (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ) (z : Fin d → ℤ)
    (h : z ∈ idlaCluster d s ω n) : ∃ i < n, ∃ k, (zd d).walkPath (s i) (ω i) k = z := by
  induction n with
  | zero => simp [idlaCluster] at h
  | succ n ih =>
    rw [idlaCluster, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, _, h.symm⟩
    · obtain ⟨i, hi, k, hk⟩ := ih h
      exact ⟨i, by omega, k, hk⟩

theorem measurableSet_no_visit (z : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | ∀ k, (zd d).walkPath 0 ω k ≠ z} := by
  have : {ω : ℕ → ℝ | ∀ k, (zd d).walkPath 0 ω k ≠ z} = ⋂ k, (fun ω => (zd d).walkPath 0 ω k) ⁻¹' {z}ᶜ := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iInter fun k => (zd d).measurable_walkPath_apply 0 k (measurableSet_singleton z).compl

/-- Solution line 3313: the `n` walks used to construct IDLA are independent, so the probability that none of them
visits `z` is the `n`-th power of the probability for one walk. -/
theorem walksLaw_no_visit (z : Fin d → ℤ) (n : ℕ) :
    walksLaw {ω : ℕ → ℕ → ℝ | ∀ i < n, ∀ k, (zd d).walkPath 0 (ω i) k ≠ z} =
      (driverLaw {ω | ∀ k, (zd d).walkPath 0 ω k ≠ z}) ^ n := by
  have hset : {ω : ℕ → ℕ → ℝ | ∀ i < n, ∀ k, (zd d).walkPath 0 (ω i) k ≠ z} =
      Set.pi (↑(Finset.range n)) fun _ => {ω | ∀ k, (zd d).walkPath 0 ω k ≠ z} := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, walksLaw, Measure.infinitePi_pi _ fun _ _ => measurableSet_no_visit z, Finset.prod_const,
    Finset.card_range]

/-- Solution lines 3315-3317: `P{z ∉ A_n} ≥ (1 - p_z)^n`. -/
theorem pow_le_prob_not_mem (z : Fin d → ℤ) (n : ℕ) :
    (1 - (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal) ^ n ≤
      (walksLaw {ω | z ∉ idlaCluster d (fun _ => 0) ω n}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hsub : {ω : ℕ → ℕ → ℝ | ∀ i < n, ∀ k, (zd d).walkPath 0 (ω i) k ≠ z} ⊆
      {ω | z ∉ idlaCluster d (fun _ => 0) ω n} := fun ω hω hz => by
    obtain ⟨i, hi, k, hk⟩ := mem_idlaCluster_visit _ ω n z hz
    exact hω i hi k hk
  have hcompl : {ω : ℕ → ℝ | ∀ k, (zd d).walkPath 0 ω k ≠ z} = {ω | ∃ k, (zd d).walkPath 0 ω k = z}ᶜ := by
    ext ω
    simp
  have hmeas : MeasurableSet {ω : ℕ → ℝ | ∃ k, (zd d).walkPath 0 ω k = z} := by
    have := (measurableSet_no_visit (d := d) z).compl
    rwa [hcompl, compl_compl] at this
  have h1 : driverLaw {ω | ∀ k, (zd d).walkPath 0 ω k ≠ z} = 1 - driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z} := by
    rw [hcompl, prob_compl_eq_one_sub hmeas]
  calc (1 - (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal) ^ n =
        ((driverLaw {ω | ∀ k, (zd d).walkPath 0 ω k ≠ z}).toReal) ^ n := by
        rw [h1, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    _ = (walksLaw {ω : ℕ → ℕ → ℝ | ∀ i < n, ∀ k, (zd d).walkPath 0 (ω i) k ≠ z}).toReal := by
        rw [walksLaw_no_visit, ENNReal.toReal_pow]
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- Solution lines 3317-3322: `(1 - p)^n ≥ exp(-C n p)` once `p` is small. FILL: the constant `C = 2`, valid for
`0 ≤ p ≤ 1/2`, since `(1 - p)(1 + 2p) ≥ 1` and `1 + 2p ≤ e^{2p}`. -/
theorem exp_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(2 * n * p)) ≤ (1 - p) ^ n := by
  have h1 : Real.exp (-(2 * p)) ≤ 1 - p := by
    have h2 : 2 * p + 1 ≤ Real.exp (2 * p) := Real.add_one_le_exp (2 * p)
    have hpos : 0 < Real.exp (2 * p) := Real.exp_pos _
    rw [Real.exp_neg, ← one_div, div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - p by linarith)
    nlinarith
  calc Real.exp (-(2 * n * p)) = Real.exp (-(2 * p)) ^ n := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ (1 - p) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- Solution lines 3313-3323, the first assertion: there is `c = c(d) > 0` such that, for all large `r` and every `z`
with `|z - (r/2)𝐞_1| ≤ 1`, `P{z ∉ A_n} ≥ (1 - p_z)^n ≥ exp(-2n p_z) ≥ exp(-c r²)`, using `p_z ≤ C r^{2-d}` and
`n ≤ ω_d r^d`; `c = 2 C ω_d`. FILL: "for all large `r`" (`p_z ≤ 1/2`) is `r ≥ 2C`, since `r^{2-d} ≤ r^{-1}`. -/
theorem quadratic_lower (hd : 3 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, ∀ r : ℝ, 1 ≤ r → r₀ ≤ r → ∀ z : Fin d → ℤ,
    ‖zdToEuc d z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (r / 2)‖ ≤ 1 →
      Real.exp (-(c * r ^ 2)) ≤
        (walksLaw {ω | z ∉ idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * r ^ d⌋₊}).toReal := by
  obtain ⟨C, r₁, hC, hvis⟩ := visitProb_le_pow hd
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * C * unitBallVolume d, by positivity, max r₁ (2 * C), fun r hr1 hr z hz => ?_⟩
  have hr0 : 0 < r := by linarith
  have hp0 : 0 ≤ (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal := ENNReal.toReal_nonneg
  have hpC := hvis r (le_trans (le_max_left _ _) hr) z hz
  have hrpow : r ^ (2 - (d : ℝ)) ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  rw [Real.rpow_neg_one] at hrpow
  have h2C : 2 * C ≤ r := le_trans (le_max_right _ _) hr
  have hCr : C * r⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr0]
    linarith
  have hp_half : (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤ 1 / 2 :=
    hpC.trans ((mul_le_mul_of_nonneg_left hrpow hC.le).trans hCr)
  have hnle : (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) ≤ unitBallVolume d * r ^ d := Nat.floor_le (by positivity)
  have hrr : r ^ d * r ^ (2 - (d : ℝ)) = r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0, show (d : ℝ) + (2 - d) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h2np : 2 * (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) * (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤
      2 * C * unitBallVolume d * r ^ 2 := by
    calc 2 * (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) * (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal ≤
          2 * (unitBallVolume d * r ^ d) * (C * r ^ (2 - (d : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnle (by norm_num)) hpC hp0 (by positivity)
      _ = 2 * C * unitBallVolume d * r ^ 2 := by
          rw [← hrr]
          ring
  calc Real.exp (-(2 * C * unitBallVolume d * r ^ 2)) ≤
        Real.exp (-(2 * (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) *
          (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal)) :=
        Real.exp_le_exp.2 (by linarith)
    _ ≤ (1 - (driverLaw {ω | ∃ k, (zd d).walkPath 0 ω k = z}).toReal) ^ ⌊unitBallVolume d * r ^ d⌋₊ :=
        exp_le_one_sub_pow hp0 hp_half _
    _ ≤ _ := pow_le_prob_not_mem z _

/-- `x^n - y^n ≥ (x - y) y^{n-1}` for `0 ≤ y ≤ x` (the first term of `x^n - y^n = (x - y) ∑ x^i y^{n-1-i}`). -/
theorem sub_mul_pow_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    (x - y) * y ^ (n - 1) ≤ x ^ n - y ^ n := by
  rw [← geom_sum₂_mul]
  have hx : 0 ≤ x := hy.trans hxy
  have h0 : y ^ (n - 1) ≤ ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
    have := Finset.single_le_sum (f := fun i => x ^ i * y ^ (n - 1 - i)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega : 0 < n))
    simp only [pow_zero, one_mul, Nat.sub_zero] at this
    exact this
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h0 (by linarith)

/-- Solution lines 3326-3328: with `n = ⌊ω_d r^d⌋`, the radius `r_n = (n/ω_d)^{1/d}` satisfies `r_n = r + O(r^{1-d})`;
in the form used: `r - 2 < r_n` and `r ≤ 2 r_n` for all large `r`. FILL: `0 ≤ ω_d (r^d - r_n^d) < 1` and
`r^d - s^d ≥ (r - s) s^{d-1}` for `0 ≤ s ≤ r` (`sub_mul_pow_le`); `r ≥ max(2, 2/ω_d)` suffices. -/
theorem radius_close (hd : 3 ≤ d) : ∃ r₂ : ℝ, ∀ r : ℝ, r₂ ≤ r →
    r - 2 < pointSourceRadius d ⌊unitBallVolume d * r ^ d⌋₊ ∧
      r ≤ 2 * pointSourceRadius d ⌊unitBallVolume d * r ^ d⌋₊ := by
  have hω := GreenContinuum.unitBallVolume_pos d
  refine ⟨max 2 (2 / unitBallVolume d), fun r hr => ?_⟩
  have hr2 : 2 ≤ r := le_trans (le_max_left _ _) hr
  have hrω : 2 ≤ unitBallVolume d * r := by
    have := le_trans (le_max_right _ _) hr
    rw [div_le_iff₀ hω] at this
    linarith
  have hρ0 : 0 ≤ pointSourceRadius d ⌊unitBallVolume d * r ^ d⌋₊ :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hω.le) _
  have hρd : unitBallVolume d * pointSourceRadius d ⌊unitBallVolume d * r ^ d⌋₊ ^ d =
      (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) :=
    unitBallVolume_mul_pointSourceRadius_pow (by omega) (Nat.cast_nonneg _)
  have hn1 : unitBallVolume d * r ^ d < ⌊unitBallVolume d * r ^ d⌋₊ + 1 := Nat.lt_floor_add_one _
  have hn2 : (⌊unitBallVolume d * r ^ d⌋₊ : ℝ) ≤ unitBallVolume d * r ^ d := Nat.floor_le (by positivity)
  set ρ := pointSourceRadius d ⌊unitBallVolume d * r ^ d⌋₊ with hρ
  have hgap : unitBallVolume d * (r ^ d - ρ ^ d) < 1 := by
    rw [mul_sub]
    linarith
  have hρr : ρ ≤ r := by
    have h1 : ρ ^ d ≤ r ^ d := by
      have : unitBallVolume d * ρ ^ d ≤ unitBallVolume d * r ^ d := by linarith
      exact le_of_mul_le_mul_left this hω
    exact (pow_le_pow_iff_left₀ hρ0 (by linarith) (by omega)).1 h1
  have key : ∀ s : ℝ, 1 ≤ s → s ≤ r → (r - s) * s ≤ r ^ d - s ^ d := fun s hs hsr => by
    have h1 := sub_mul_pow_le (by linarith : (0 : ℝ) ≤ s) hsr d (by omega)
    have h2 : s ≤ s ^ (d - 1) := le_self_pow₀ hs (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h1
  have hhalf : r / 2 < ρ := by
    by_contra hc
    replace hc := not_lt.1 hc
    have h1 : ρ ^ d ≤ (r / 2) ^ d := pow_le_pow_left₀ hρ0 hc d
    have h2 := key (r / 2) (by linarith) (by linarith)
    have h3 : unitBallVolume d * ((r - r / 2) * (r / 2)) ≤ unitBallVolume d * (r ^ d - ρ ^ d) :=
      mul_le_mul_of_nonneg_left (by linarith) hω.le
    have h4 : r / 2 ≤ (r - r / 2) * (r / 2) := by nlinarith
    have h5 : unitBallVolume d * (r / 2) ≤ unitBallVolume d * ((r - r / 2) * (r / 2)) :=
      mul_le_mul_of_nonneg_left h4 hω.le
    linarith
  refine ⟨?_, by linarith⟩
  by_contra hc
  replace hc := not_lt.1 hc
  have hρ1 : 1 ≤ ρ := by linarith
  have h2 := key ρ hρ1 hρr
  have h4 : r ≤ (r - ρ) * ρ := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - ρ - 2) hρ0]
  have h5 : unitBallVolume d * r ≤ unitBallVolume d * (r ^ d - ρ ^ d) :=
    mul_le_mul_of_nonneg_left (by linarith) hω.le
  linarith

/-- Solution lines 3325-3335: for an even integer `r = 2m` and `z = (r/2 - 1)𝐞_1`, `|z - (r/2)𝐞_1| = 1`;
`r - 2 < r_n` gives `z ∈ 𝔹_{r_n/2}`, and with `r ≤ 2r_n`,
`P{𝔹_{r_n/2} ⊄ A_n} ≥ P{z ∉ A_n} ≥ exp(-c r²) ≥ exp(-4c r_n²)`. -/
theorem deep_lower (hd : 3 ≤ d) {c r₀ : ℝ} (hc : 0 < c)
    (ha : ∀ r : ℝ, 1 ≤ r → r₀ ≤ r → ∀ z : Fin d → ℤ,
      ‖zdToEuc d z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (r / 2)‖ ≤ 1 →
        Real.exp (-(c * r ^ 2)) ≤
          (walksLaw {ω | z ∉ idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * r ^ d⌋₊}).toReal) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ rn : ℝ,
      rn = pointSourceRadius d (⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊ : ℝ) →
        Real.exp (-(4 * c * rn ^ 2)) ≤
          (walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆
            ↑(idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊)}).toReal := by
  obtain ⟨r₂, hr₂⟩ := radius_close hd
  refine ⟨⌈max (max r₀ r₂) 2⌉₊, fun m hm rn hrn => ?_⟩
  have hm' : max (max r₀ r₂) 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hm2 : (2 : ℝ) ≤ m := le_trans (le_max_right _ _) hm'
  have hmr₀ : r₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm'
  have hmr₂ : r₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm'
  have hr_eq : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  obtain ⟨hclose, hhalf⟩ := hr₂ ((2 * m : ℕ) : ℝ) (by rw [hr_eq]; linarith)
  rw [← hrn, hr_eq] at hclose hhalf
  set i : Fin d := ⟨0, by omega⟩ with hi
  set z : Fin d → ℤ := Pi.single i ((m : ℤ) - 1) with hz
  have hzE : zdToEuc d z = EuclideanSpace.single i ((m : ℝ) - 1) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [z, zdToEuc]
    · simp [z, zdToEuc, hj]
  have hzdist : ‖zdToEuc d z - EuclideanSpace.single i (((2 * m : ℕ) : ℝ) / 2)‖ ≤ 1 := by
    have hdiff : zdToEuc d z - EuclideanSpace.single i (((2 * m : ℕ) : ℝ) / 2) = EuclideanSpace.single i (-1 : ℝ) := by
      rw [hzE, hr_eq]
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hdiff]
    simp
  have hzball : z ∈ zdBall d ((1 - 1 / 2) * rn) := by
    show zdNorm z < _
    rw [← PolynomialGrowth.norm_zdToEuc, hzE]
    have : ‖EuclideanSpace.single i ((m : ℝ) - 1)‖ = (m : ℝ) - 1 := by
      simp [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)]
    rw [this]
    linarith
  have hP := ha ((2 * m : ℕ) : ℝ) (by rw [hr_eq]; linarith) (by rw [hr_eq]; linarith) z hzdist
  have hmono : walksLaw {ω | z ∉ idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊} ≤
      walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆
        ↑(idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊)} :=
    measure_mono fun ω hω hsub => hω (hsub hzball)
  have hexp : Real.exp (-(4 * c * rn ^ 2)) ≤ Real.exp (-(c * ((2 * m : ℕ) : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.2
    rw [hr_eq]
    have h1 : (2 * (m : ℝ)) ^ 2 ≤ 4 * rn ^ 2 := by nlinarith
    nlinarith
  exact hexp.trans (hP.trans (ENNReal.toReal_mono (measure_ne_top _ _) hmono))

/-- Solution lines 3336-3338: with `ε = 1/2`, the exponent in `eq:deepinnerbound`, whose radius is `r_n`, is a negative
constant multiple of `r_n²` (`ℓ = 1` for `d ≥ 3`), so the power `r²` there cannot be replaced by a larger one. FILL:
if `P{𝔹_{r_n/2} ⊄ A_n} ≤ exp(-c' r_n^α)` for all large `n` with `α > 2`, then along `n = ⌊ω_d (2m)^d⌋` the lower
bound of `deep_lower` gives `c' r_n^{α-2} ≤ 4c`, which fails for large `m` (`r_n > 2m - 2`). -/
theorem not_larger_power (hd : 3 ≤ d) {c : ℝ}
    (hb : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ rn : ℝ,
      rn = pointSourceRadius d (⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊ : ℝ) →
        Real.exp (-(4 * c * rn ^ 2)) ≤
          (walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆
            ↑(idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊)}).toReal) :
    ∀ α : ℝ, 2 < α → ∀ c' : ℝ, 0 < c' →
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ rn : ℝ, rn = pointSourceRadius d n →
          (walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆ ↑(idlaCluster d (fun _ => 0) ω n)}).toReal ≤
            Real.exp (-(c' * rn ^ α / idlaLogFactor d rn)) := by
  rintro α hα c' hc' ⟨N, hN⟩
  obtain ⟨m₀, hm₀⟩ := hb
  obtain ⟨r₂, hr₂⟩ := radius_close hd
  have hω := GreenContinuum.unitBallVolume_pos d
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (by linarith : 0 < α - 2)).eventually_gt_atTop
    (4 * c / c'))
  set Y : ℝ := max (max X (N / unitBallVolume d)) 1 with hY
  set m : ℕ := max m₀ ⌈max (Y + 2) r₂⌉₊ with hm
  have hmm₀ : m₀ ≤ m := le_max_left _ _
  have hmY : max (Y + 2) r₂ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right m₀ ⌈max (Y + 2) r₂⌉₊))
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hr_eq : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  obtain ⟨hclose, -⟩ := hr₂ ((2 * m : ℕ) : ℝ) (by rw [hr_eq]; linarith [le_max_right (Y + 2) r₂])
  set n : ℕ := ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊ with hn
  set rn : ℝ := pointSourceRadius d n with hrn
  rw [hr_eq] at hclose
  have hrnY : Y ≤ rn := by linarith [le_max_left (Y + 2) r₂]
  have hrn1 : 1 ≤ rn := le_trans hY1 hrnY
  have hrn0 : 0 < rn := by linarith
  -- `n ≥ N`
  have hnN : N ≤ n := by
    have hρd : unitBallVolume d * rn ^ d = (n : ℝ) :=
      unitBallVolume_mul_pointSourceRadius_pow (by omega) (Nat.cast_nonneg _)
    have h1 : rn ≤ rn ^ d := le_self_pow₀ hrn1 (by omega)
    have h2 : (N : ℝ) / unitBallVolume d ≤ rn := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrnY
    rw [div_le_iff₀ hω] at h2
    have h3 : (N : ℝ) ≤ n := by nlinarith
    exact_mod_cast h3
  have hlow := hm₀ m hmm₀ rn rfl
  have hup := hN n hnN rn rfl
  have hℓ : idlaLogFactor d rn = 1 := by simp [idlaLogFactor, show d ≠ 2 by omega]
  rw [hℓ, div_one] at hup
  have hle := Real.exp_le_exp.1 (hlow.trans hup)
  -- `c' r_n^α ≤ 4c r_n²` and `r_n^{α-2} > 4c/c'`
  have hXr : 4 * c / c' < rn ^ (α - 2) := hX rn (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrnY)
  have hsplit : rn ^ α = rn ^ (α - 2) * rn ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hrn0]
    norm_num
  rw [div_lt_iff₀ hc'] at hXr
  have hsq : 0 < rn ^ 2 := by positivity
  rw [hsplit] at hle
  nlinarith
