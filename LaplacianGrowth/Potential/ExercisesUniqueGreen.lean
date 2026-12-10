import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.GreenIntegral
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Potential.GreenAsymptoticsPlane

/-!
# Uniqueness of the Green function (`x.greenunique`, parts (a) and (b))

`chapter-discrete-potential-theory.tex` (book `65beea4`), exercise `x.greenunique` (lines 3242-3263), solution
`chapter-solutions.tex` lines 2601-2621. The steps of the printed solution, in order:

* (a), lines 2602-2603, existence: `Δ^∙ 𝒢 = -δ_0` from the construction of `𝒢` (`KilledGreen.laplacian_zdGreen_all`),
  `𝒢(0) = -a(0) = 0` in the plane (`PotentialKernel.potentialKernel_zero`), and from `t.greenasymp` the sublinear
  growth of `𝒢` (`sublinear_zdGreen`) and `𝒢 → 0` for `d ≥ 3` (`tendsto_zdGreen_zero`).
* (a), lines 2603-2606: `h = u - 𝒢` is harmonic with `h(x) = o(|x|)`, so constant by `t.polynomialgrowth` with
  `n = 1` (`exists_const_of_harmonic_sublinear`); lines 2606-2607: the constant is zero by the normalization
  (`greenunique_a`).
* (b), lines 2609-2613: `u + ∑_{y ∈ K} 𝒢(· - y) Δ^∙ u(y)` is harmonic by `eq:laplacianofgreen`
  (`laplacian_add_green_sum`) and `o(|x|)` by `l.crude-potential` if `d ≥ 3` and by `t.greenasymp` if `d = 2`
  (`sublinear_zdGreen_shift`), so constant by `t.polynomialgrowth` (`exists_eq_sub_sum`).
* (b), line 2613: the limits from `t.greenasymp` (`tendsto_of_eq_sub_sum`, `tendsto_sub_mul_potentialKernel`).
-/

open Filter Topology

namespace LaplacianGrowth.ExercisesUniqueGreen

variable {d : ℕ}

/-! ### Consequences of `t.greenasymp` used in (a) and (b) -/

/-- A function bounded off a finite set has sublinear growth: `f(x)/|x| → 0` as `|x| → ∞`. -/
theorem sublinear_of_bounded {f : (Fin d → ℤ) → ℝ} {C : ℝ} (hC : ∀ᶠ x in cofinite, |f x| ≤ C) :
    Tendsto (fun x => f x / zdNorm x) cofinite (𝓝 0) := by
  have hN := GreenIntegral.tendsto_norm_zd_cofinite d
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hN)
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (BallExit.zdNorm_nonneg x)]
  exact div_le_div_of_nonneg_right hx (BallExit.zdNorm_nonneg x)

/-- `𝒢(x) → 0` as `|x| → ∞` for `d ≥ 3`, from the expansion `𝒢(x) = a_d |x|^{2-d} + O(|x|^{-d})` of `t.greenasymp`
(solution line 2603, the normalization at infinity of `𝒢`; library form `BallGreens.green_asymp_ge_three_all`). -/
theorem tendsto_zdGreen_zero (hd : 3 ≤ d) : Tendsto (zdGreen d) cofinite (𝓝 0) := by
  obtain ⟨C, hC⟩ := BallGreens.green_asymp_ge_three_all hd
  have hN := GreenIntegral.tendsto_norm_zd_cofinite d
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Tendsto (fun x : Fin d → ℤ => zdNorm x ^ (2 - (d : ℝ))) cofinite (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < d - 2 by linarith)).comp hN
    simpa [Function.comp_def, neg_sub] using h
  have h2 : Tendsto (fun x : Fin d → ℤ => zdNorm x ^ (-(d : ℝ))) cofinite (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < d by linarith)).comp hN
  have hmain : Tendsto (fun x : Fin d → ℤ => greenConstAd d * zdNorm x ^ (2 - (d : ℝ))) cofinite (𝓝 0) := by
    simpa using h1.const_mul (greenConstAd d)
  have herr : Tendsto (fun x : Fin d → ℤ => |C| * zdNorm x ^ (-(d : ℝ))) cofinite (𝓝 0) := by
    simpa using h2.const_mul |C|
  have hdiff : Tendsto (fun x => zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))) cofinite (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).eventually_cofinite_notMem] with x hx
    rw [Real.norm_eq_abs]
    exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg (BallExit.zdNorm_nonneg x) _))
  simpa using hdiff.add hmain

/-- In the plane, `a(x) = O(log |x|)` from `t.greenasymp` (`a(x) = (1/2π) log |x| + κ + O(|x|^{-2})`), hence `a` has
sublinear growth. -/
theorem sublinear_potentialKernel :
    Tendsto (fun x : Fin 2 → ℤ => potentialKernel 2 x / zdNorm x) cofinite (𝓝 0) := by
  obtain ⟨C, R, hC⟩ := GreenAsymptotics.greenasymp_two
  set K : ℝ := max (|C| + |potentialKappa|) (1 / (2 * Real.pi)) with hK
  have hlim := (GreenIntegral.tendsto_affine_log_div K).comp (GreenIntegral.tendsto_norm_zd_cofinite 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(GreenIntegral.tendsto_norm_zd_cofinite 2).eventually_ge_atTop (max R 1)] with x hx
  have h1 : 1 ≤ zdNorm x := le_trans (le_max_right _ _) hx
  have hb := hC x (le_trans (le_max_left _ _) hx)
  have hpow : zdNorm x ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hlog0 : 0 ≤ Real.log (zdNorm x) := Real.log_nonneg h1
  have hlog : Real.log (zdNorm x) ≤ Real.log (1 + zdNorm x) := Real.log_le_log (by linarith) (by linarith)
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  have hCb : |potentialKernel 2 x - 1 / (2 * Real.pi) * Real.log (zdNorm x) - potentialKappa| ≤ |C| := by
    have e : (-potentialKernel 2 x) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa) =
        -(potentialKernel 2 x - 1 / (2 * Real.pi) * Real.log (zdNorm x) - potentialKappa) := by ring
    rw [e, abs_neg] at hb
    calc _ ≤ C * zdNorm x ^ (-(2 : ℝ)) := hb
      _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) hpow (Real.rpow_nonneg (by linarith) _) (abs_nonneg C)
      _ = |C| := mul_one _
  have hA : 1 / (2 * Real.pi) * Real.log (zdNorm x) ≤ K * Real.log (1 + zdNorm x) :=
    mul_le_mul (le_max_right _ _) hlog hlog0 (le_trans hpi.le (le_max_right _ _))
  have hA0 : 0 ≤ 1 / (2 * Real.pi) * Real.log (zdNorm x) := mul_nonneg hpi.le hlog0
  have hK1 : |C| + |potentialKappa| ≤ K := le_max_left _ _
  have ha : |potentialKernel 2 x| ≤ K + K * Real.log (1 + zdNorm x) := by
    obtain ⟨h3, h4⟩ := abs_le.1 hCb
    rw [abs_le]
    constructor <;> linarith [neg_abs_le potentialKappa, le_abs_self potentialKappa]
  have hpos : 0 < zdNorm x := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right ha hpos.le

/-- `𝒢` has sublinear growth, `𝒢(x)/|x| → 0` (solution line 2603, "existence follows from the construction of `𝒢`
and `t.greenasymp`"): for `d ≥ 3`, `𝒢 → 0` (`tendsto_zdGreen_zero`); for `d = 2`, `𝒢 = -a = O(log |x|)`
(`sublinear_potentialKernel`). -/
theorem sublinear_zdGreen (hd : 2 ≤ d) : Tendsto (fun x => zdGreen d x / zdNorm x) cofinite (𝓝 0) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    have e : ∀ x : Fin 2 → ℤ, zdGreen 2 x = -potentialKernel 2 x := fun x => by
      unfold zdGreen; rw [if_pos le_rfl]
    simp only [e, neg_div]
    simpa using sublinear_potentialKernel.neg
  · have h0' : Tendsto (fun x => |zdGreen d x|) cofinite (𝓝 0) := by simpa using (tendsto_zdGreen_zero h).abs
    exact sublinear_of_bounded (h0'.eventually (ge_mem_nhds one_pos))

/-! ### Part (a) -/

/-- Solution lines 2604-2606: a discrete harmonic `h` on `ℤ^d`, `d ≥ 2`, with `h(x) = o(|x|)` is constant, by
`t.polynomialgrowth` with `n = 1` (a polynomial of degree at most `0`). -/
theorem exists_const_of_harmonic_sublinear (hd : 2 ≤ d) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ x, (zd d).laplacian h x = 0) (hs : Tendsto (fun x => h x / zdNorm x) cofinite (𝓝 0)) :
    ∃ c : ℝ, ∀ x, h x = c := by
  have hg : Tendsto (fun x => |h x| / zdNorm x ^ 1) cofinite (𝓝 0) := by
    have h' := hs.abs
    simp only [abs_zero] at h'
    refine h'.congr fun x => ?_
    rw [pow_one, abs_div, abs_of_nonneg (BallExit.zdNorm_nonneg x)]
  have hp : IsPolyLE d 0 h := by simpa using PolynomialGrowth.polynomialgrowth hd h hh 1 hg
  exact GreenIntegral.isPolyLE_zero_const hp

/-- The cofinite filter of `ℤ^d` is not trivial for `d ≥ 1` (limits along it are unique). -/
theorem cofinite_neBot (hd : 1 ≤ d) : (cofinite : Filter (Fin d → ℤ)).NeBot := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  infer_instance

/-- `x.greenunique`(a) (solution lines 2602-2607): `𝒢` is the unique function of sublinear growth with
`Δ^∙ u = -δ_0` and the normalization (`u → 0` if `d ≥ 3`, `u(0) = 0` if `d = 2`). Existence (lines 2602-2603):
`Δ^∙ 𝒢 = -δ_0` (`eq:laplacianofgreen`, the construction of `𝒢`), sublinear growth and `𝒢 → 0` for `d ≥ 3` from
`t.greenasymp`, and `𝒢(0) = -a(0) = 0` for `d = 2`. Uniqueness (lines 2603-2607): `h = u - 𝒢` is harmonic and
`o(|x|)`, hence constant (`exists_const_of_harmonic_sublinear`); the constant is `0` by the normalization at infinity if
`d ≥ 3` and since `u(0) = 𝒢(0) = 0` if `d = 2`. -/
theorem greenunique_a (hd : 2 ≤ d) (u : (Fin d → ℤ) → ℝ) :
    (Tendsto (fun x => u x / zdNorm x) cofinite (𝓝 0) ∧
        (∀ x, (zd d).laplacian u x = -(if x = 0 then 1 else 0)) ∧
        (3 ≤ d → Tendsto u cofinite (𝓝 0)) ∧ (d = 2 → u 0 = 0)) ↔ u = zdGreen d := by
  have hG0 : d = 2 → zdGreen d 0 = 0 := fun h => by
    subst h
    unfold zdGreen
    rw [if_pos le_rfl, PotentialKernel.potentialKernel_zero, neg_zero]
  constructor
  · rintro ⟨hs, hl, h3, h2⟩
    obtain ⟨c, hc⟩ := exists_const_of_harmonic_sublinear hd (fun x => u x - zdGreen d x)
      (fun x => by rw [KilledGreen.laplacian_sub_apply, hl, KilledGreen.laplacian_zdGreen_all hd]; ring)
      (by simpa [sub_div] using hs.sub (sublinear_zdGreen hd))
    have hc0 : c = 0 := by
      rcases Nat.lt_or_ge d 3 with h | h
      · have h2' := h2 (by omega)
        have : u 0 - zdGreen d 0 = c := hc 0
        rw [h2', hG0 (by omega)] at this
        linarith
      · haveI := cofinite_neBot (d := d) (by omega)
        have hlim : Tendsto (fun x => u x - zdGreen d x) cofinite (𝓝 0) := by
          simpa using (h3 h).sub (tendsto_zdGreen_zero h)
        have hconst : Tendsto (fun x => u x - zdGreen d x) cofinite (𝓝 c) :=
          tendsto_const_nhds.congr fun x => (hc x).symm
        exact tendsto_nhds_unique hconst hlim
    funext x
    have : u x - zdGreen d x = c := hc x
    rw [hc0] at this
    linarith
  · rintro rfl
    exact ⟨sublinear_zdGreen hd, KilledGreen.laplacian_zdGreen_all hd, tendsto_zdGreen_zero, hG0⟩

/-! ### Part (b) -/

/-- The Laplacian of `u + ∑_{y ∈ K} F_y c_y` is `Δ^∙ u + ∑_{y ∈ K} c_y Δ^∙ F_y` (linearity of `Δ^∙`). -/
theorem laplacian_add_sum_mul (K : Finset (Fin d → ℤ)) (u c : (Fin d → ℤ) → ℝ)
    (F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun z => u z + ∑ y ∈ K, F y z * c y) x =
      (zd d).laplacian u x + ∑ y ∈ K, (zd d).laplacian (F y) x * c y := by
  unfold Digraph.laplacian
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := K), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- Solution lines 2609-2610: `u + ∑_{y ∈ K} 𝒢(· - y) Δ^∙ u(y)` is discrete harmonic, by `eq:laplacianofgreen`
(`Δ^∙ 𝒢(· - y) = -δ_y`) and `Δ^∙ u = 0` off `K`. -/
theorem laplacian_add_green_sum (hd : 2 ≤ d) (K : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∉ K, (zd d).laplacian u x = 0) (x : Fin d → ℤ) :
    (zd d).laplacian (fun z => u z + ∑ y ∈ K, zdGreen d (z - y) * (zd d).laplacian u y) x = 0 := by
  rw [laplacian_add_sum_mul K u (fun y => (zd d).laplacian u y) (fun y z => zdGreen d (z - y)) x]
  simp only [KilledGreen.laplacian_shift_zd, KilledGreen.laplacian_zdGreen_all hd, sub_eq_zero, neg_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq]
  by_cases hx : x ∈ K
  · rw [if_pos hx]; ring
  · rw [if_neg hx, hu x hx]; ring

/-- `|x - v|/|x| → 1` as `|x| → ∞`. -/
theorem tendsto_zdNorm_sub_div (v : Fin d → ℤ) :
    Tendsto (fun x : Fin d → ℤ => zdNorm (x - v) / zdNorm x) cofinite (𝓝 1) := by
  have hN := GreenIntegral.tendsto_norm_zd_cofinite d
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

/-- Solution lines 2610-2612 (book `65beea4`): `𝒢(x - y) = o(|x|)` for each fixed `y`, "by Lemma l.crude-potential
if `d ≥ 3` and by Theorem t.greenasymp if `d = 2`". For `d ≥ 3`, `𝒢` is bounded (`l.crude-potential`).
In the plane `𝒢 = -a` has sublinear growth by part (a) (`sublinear_zdGreen`, from `t.greenasymp`), and
`|x - y|/|x| → 1`. -/
theorem sublinear_zdGreen_shift (hd : 2 ≤ d) (y : Fin d → ℤ) :
    Tendsto (fun x => zdGreen d (x - y) / zdNorm x) cofinite (𝓝 0) := by
  rcases Nat.lt_or_ge d 3 with h | h
  · have h1 := (sublinear_zdGreen hd).comp (sub_left_injective (b := y)).tendsto_cofinite
    have h2 := h1.mul (tendsto_zdNorm_sub_div y)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [(Set.finite_singleton y).eventually_cofinite_notMem] with x hx
    have hxy : x - y ≠ 0 := sub_ne_zero.2 hx
    have hpos : 0 < zdNorm (x - y) := by linarith [BallGreens.one_le_zdNorm hxy]
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hpos.ne']
  · obtain ⟨C, hC⟩ := (KilledGreen.crude_potential d h).2.1
    exact sublinear_of_bounded (C := C) (Eventually.of_forall fun x => by
      rw [abs_of_pos ((KilledGreen.crude_potential d h).1 _)]; exact hC _)

/-- `x.greenunique`(b), the representation (solution lines 2609-2613): `u + ∑_{y ∈ K} 𝒢(· - y) Δ^∙ u(y)` is harmonic
(`laplacian_add_green_sum`) and `o(|x|)` (`sublinear_zdGreen_shift`), so it is a constant `b` by
`t.polynomialgrowth` (`exists_const_of_harmonic_sublinear`): `u(x) = b - ∑_{y ∈ K} 𝒢(x - y) Δ^∙ u(y)`. -/
theorem exists_eq_sub_sum (hd : 2 ≤ d) (K : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ)
    (hs : Tendsto (fun x => u x / zdNorm x) cofinite (𝓝 0)) (hu : ∀ x ∉ K, (zd d).laplacian u x = 0) :
    ∃ b : ℝ, ∀ x, u x = b - ∑ y ∈ K, zdGreen d (x - y) * (zd d).laplacian u y := by
  obtain ⟨b, hb⟩ := exists_const_of_harmonic_sublinear hd
    (fun z => u z + ∑ y ∈ K, zdGreen d (z - y) * (zd d).laplacian u y) (laplacian_add_green_sum hd K u hu) (by
      have h := hs.add (tendsto_finsetSum K fun y _ =>
        (sublinear_zdGreen_shift hd y).mul_const ((zd d).laplacian u y))
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
      refine h.congr fun x => ?_
      simp only [add_div, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring)
  refine ⟨b, fun x => ?_⟩
  have : u x + ∑ y ∈ K, zdGreen d (x - y) * (zd d).laplacian u y = b := hb x
  linarith

/-- `x.greenunique`(b), the limit for `d ≥ 3` (solution line 2613, from `t.greenasymp`): `𝒢(x - y) → 0` for each
`y ∈ K` (`tendsto_zdGreen_zero`), so `u(x) → b`. -/
theorem tendsto_of_eq_sub_sum (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) (b : ℝ)
    (hb : ∀ x, u x = b - ∑ y ∈ K, zdGreen d (x - y) * (zd d).laplacian u y) : Tendsto u cofinite (𝓝 b) := by
  have h := tendsto_finsetSum K fun y (_ : y ∈ K) =>
    ((tendsto_zdGreen_zero hd).comp (sub_left_injective (b := y)).tendsto_cofinite).mul_const
      ((zd d).laplacian u y)
  simp only [zero_mul, Finset.sum_const_zero] at h
  have h2 := (tendsto_const_nhds (x := b)).sub h
  rw [sub_zero] at h2
  exact h2.congr fun x => (hb x).symm

/-- In the plane, `a(x) - (1/2π) log |x| - κ → 0` as `|x| → ∞` (`t.greenasymp`, the error being `O(|x|^{-2})`). -/
theorem tendsto_potentialKernel_sub_log :
    Tendsto (fun x : Fin 2 → ℤ => potentialKernel 2 x - 1 / (2 * Real.pi) * Real.log (zdNorm x) - potentialKappa)
      cofinite (𝓝 0) := by
  obtain ⟨C, R, hC⟩ := GreenAsymptotics.greenasymp_two
  have hN := GreenIntegral.tendsto_norm_zd_cofinite 2
  have h2 : Tendsto (fun x : Fin 2 → ℤ => |C| * zdNorm x ^ (-(2 : ℝ))) cofinite (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp hN).const_mul |C|
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hN.eventually_ge_atTop R] with x hx
  have hb := hC x hx
  have e : (-potentialKernel 2 x) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa) =
      -(potentialKernel 2 x - 1 / (2 * Real.pi) * Real.log (zdNorm x) - potentialKappa) := by ring
  rw [e, abs_neg] at hb
  rw [Real.norm_eq_abs]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (BallExit.zdNorm_nonneg x) _))

/-- In the plane, `a(x - y) - a(x) → 0` as `|x| → ∞`, from `t.greenasymp` (`tendsto_potentialKernel_sub_log` at `x - y`
and at `x`) and `log |x - y| - log |x| = log (|x - y|/|x|) → 0`. -/
theorem tendsto_potentialKernel_sub_sub (y : Fin 2 → ℤ) :
    Tendsto (fun x => potentialKernel 2 (x - y) - potentialKernel 2 x) cofinite (𝓝 0) := by
  have h1 := tendsto_potentialKernel_sub_log.comp (sub_left_injective (b := y)).tendsto_cofinite
  have h3 : Tendsto (fun x : Fin 2 → ℤ => Real.log (zdNorm (x - y) / zdNorm x)) cofinite (𝓝 0) := by
    simpa using (tendsto_zdNorm_sub_div y).log one_ne_zero
  have h := (h1.sub tendsto_potentialKernel_sub_log).add (h3.const_mul (1 / (2 * Real.pi)))
  simp only [sub_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 2 → ℤ)).eventually_cofinite_notMem,
    (Set.finite_singleton y).eventually_cofinite_notMem] with x hx hxy
  have hx0 : 0 < zdNorm x := by linarith [BallGreens.one_le_zdNorm (show x ≠ 0 from hx)]
  have hxy0 : 0 < zdNorm (x - y) := by
    linarith [BallGreens.one_le_zdNorm (sub_ne_zero.2 (show x ≠ y from hxy))]
  simp only [Function.comp_apply]
  rw [Real.log_div hxy0.ne' hx0.ne']
  ring

/-- `x.greenunique`(b), the limit for `d = 2` (solution line 2613, from `t.greenasymp`): with `𝒢 = -a` and
`s = ∑_{y ∈ K} Δ^∙ u(y)`, `u(x) - s a(x) = b + ∑_{y ∈ K} (a(x - y) - a(x)) Δ^∙ u(y) → b`
(`tendsto_potentialKernel_sub_sub`). -/
theorem tendsto_sub_mul_potentialKernel (K : Finset (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℝ) (b : ℝ)
    (hb : ∀ x, u x = b - ∑ y ∈ K, zdGreen 2 (x - y) * (zd 2).laplacian u y) :
    Tendsto (fun x => u x - (∑ y ∈ K, (zd 2).laplacian u y) * potentialKernel 2 x) cofinite (𝓝 b) := by
  have h := tendsto_finsetSum K fun y (_ : y ∈ K) =>
    (tendsto_potentialKernel_sub_sub y).mul_const ((zd 2).laplacian u y)
  simp only [zero_mul, Finset.sum_const_zero] at h
  have h2 := (tendsto_const_nhds (x := b)).add h
  rw [add_zero] at h2
  refine h2.congr fun x => ?_
  have e : ∀ z : Fin 2 → ℤ, zdGreen 2 z = -potentialKernel 2 z := fun z => by
    unfold zdGreen; rw [if_pos le_rfl]
  rw [hb x, Finset.sum_mul, sub_sub, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [e]
  ring

end LaplacianGrowth.ExercisesUniqueGreen
