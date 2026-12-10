import LaplacianGrowth.Potential.GreenAsymptotics
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.PolynomialGrowth

/-!
# `l.ballgreens`: the killed Green function of a discrete ball with pole at its center

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 969-1042 (`l.ballgreens`, proof 1010-1041).

The proof of the book:

1. (lines 1011-1018) `𝒢_B(0, x) = 𝒢(x) - E_x 𝒢(X_{τ_{∂B}})` for `x ∈ B`, from `eq:killed-green-representation`
   (`KilledGreen.killedGreen_representation`) and the symmetry of the killed Green function (`KilledGreen.killedGreen_symm`):
   `killedGreen_zero_pole`.
2. (lines 1019-1022) every site of `∂B` has norm in `[r, r + 1)` (`bdry_norm`), so by `t.greenasymp` `𝒢(v) = -(1/2π) log r - κ + O(r⁻¹)`
   if `d = 2`, and `𝒢(v) = a_d r^{2-d} + O(r^{1-d})` if `d ≥ 3`, uniformly in `v ∈ ∂B` (`green_bdry_two`, `green_bdry_ge_three`).
3. (lines 1024-1035) `eq:greenkernelball`: `greenkernelball_two`, `greenkernelball_ge_three` (the expectation of a function within `ε` of a constant
   on `∂B` is within `ε` of the constant: `zdExitExp_sub_const_le`).
4. (a) (lines 1036-1037) from `eq:greenkernelball` and `t.greenasymp` at `x` (`green_asymp_two_all`, `green_asymp_ge_three_all`).
5. (b) (lines 1039-1041) `x = 0` in `eq:greenkernelball`, with `𝒢(0) = 0` (`a(0) = 0`) in dimension two.

The two theorems `ballgreens_two`, `ballgreens_ge_three` are the two halves of the frozen `Statement.l_ballgreens`.

FILL (marked in the docstrings below): `t.greenasymp` holds for `|x| ≥ R₀`; for `0 < |x| < R₀` the error term `|x|^{-d}` (resp. `|x|^{-2}`) is bounded below
by a positive constant, so the bound holds for all `x ≠ 0` after enlarging the constant (`green_asymp_two_all`, `green_asymp_ge_three_all`); likewise the
boundary estimate of step 2, which the book states for large `r`, holds for all `r ≥ 2` after enlarging the constant, since `𝒢` is bounded on a ball.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.BallGreens

variable {d : ℕ}

/-! ### The expectation of a function that is nearly constant on `∂A` -/

/-- If `|f(v) - c| ≤ M` on the outer boundary `∂A` of a finite set `A`, then `|E_x f(X_{τ_{∂A}}) - c| ≤ M` for `x ∈ A` (the walk almost surely exits through `∂A`,
and the expectation of a variable within `M` of `c` is within `M` of `c`). Used in step 3 (lines 1024-1035); FILL, the book uses it without comment. -/
theorem zdExitExp_sub_const_le (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (f : (Fin d → ℤ) → ℝ) (c M : ℝ)
    (hf : ∀ v ∈ (zd d).outerBoundary A, |f v - c| ≤ M) (x : Fin d → ℤ) (hx : x ∈ A) :
    |zdExitExp d A f x - c| ≤ M := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hae := BallExit.hitTime_bdry_ae_ne_top hd A hA x (Or.inl hx)
  have hFm : Measurable fun ω : ℕ → ℝ => BallExit.exitF ((zd d).outerBoundary A) f ((zd d).walkPath x ω) :=
    (BallExit.measurable_exitF _ f).comp (Digraph.measurable_walkPath (zd d) x)
  have hEq : (fun ω => f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat)) =ᵐ[driverLaw]
      fun ω => BallExit.exitF ((zd d).outerBoundary A) f ((zd d).walkPath x ω) := by
    filter_upwards [hae] with ω hω
    simp [BallExit.exitF, hω]
  have hb : ∀ᵐ ω ∂driverLaw,
      ‖f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) - c‖ ≤ M := by
    filter_upwards [hae] with ω hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
    rw [Real.norm_eq_abs]
    apply hf
    rw [hjeq, ENat.toNat_coe]
    exact hj
  have hint : Integrable (fun ω => f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) - c)
      driverLaw :=
    Integrable.of_bound ((hFm.aestronglyMeasurable.congr hEq.symm).sub aestronglyMeasurable_const) M hb
  have hint' : Integrable (fun ω => f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat))
      driverLaw := by
    exact (hint.add (integrable_const c)).congr (ae_of_all _ fun ω => by simp)
  have e : zdExitExp d A f x - c =
      ∫ ω, (f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) - c) ∂driverLaw := by
    unfold zdExitExp
    rw [integral_sub hint' (integrable_const c)]
    simp
  rw [e, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const hb
  simpa using this

/-! ### Step 1: `𝒢_B(0, x) = 𝒢(x) - E_x 𝒢(X_τ)` (book lines 1011-1018) -/

/-- `𝒢_A(0, x) = 𝒢(x) - E_x 𝒢(X_{τ_{∂A}})` for a finite set `A` and `x ∈ A` (book lines 1011-1018): `eq:killed-green-representation` with `y = 0`, after the symmetry
`𝒢_A(0, x) = 𝒢_A(x, 0)` of the killed Green function. -/
theorem killedGreen_zero_pole (hd : 2 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ) (hx : x ∈ A) :
    (zdKilledGreen d A 0 x).toReal = zdGreen d x - zdExitExp d A (zdGreen d) x := by
  rw [KilledGreen.killedGreen_symm (by omega) A 0 x]
  have := KilledGreen.killedGreen_representation hd A hA x 0 hx
  simpa using this

/-! ### Elementary facts -/

/-- Every site `v` of `∂B`, `B = 𝔹^∙(0, r)`, has norm in `[r, r + 1)` (book line 1019; also
used for `∂𝔹^∙_{rR}` at book lines 1426-1427). -/
theorem bdry_norm (r : ℝ) (hr : 0 < r) (v : Fin d → ℤ) (hv : v ∈ (zd d).outerBoundary (zdBall d r)) :
    r ≤ zdNorm v ∧ zdNorm v < r + 1 := by
  have h1 := BallExit.sq_le_nsq_of_mem_bdry r hr v hv
  have h2 := BallExit.nsq_lt_of_mem r hr v (Or.inr hv)
  have h0 := BallExit.zdNorm_nonneg v
  have hs := BallExit.zdNorm_sq v
  constructor
  · by_contra h
    have h := not_le.1 h
    nlinarith
  · by_contra h
    have h := not_lt.1 h
    nlinarith

/-- A nonzero site of `ℤ^d` has norm at least `1`. -/
theorem one_le_zdNorm {x : Fin d → ℤ} (hx : x ≠ 0) : 1 ≤ zdNorm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  have h1 : (1 : ℝ) ≤ ((x i : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (x i) ^ 2 := by
      have := Int.one_le_abs hi
      nlinarith [sq_abs (x i)]
    exact_mod_cast this
  have h2 : ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((x j : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((x j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold zdNorm
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (h1.trans h2)

/-- `𝒢` is bounded on every ball of `ℤ^d`: there is `M ≥ 0` with `|f(v)| ≤ M` for `|v| < R` (a ball of `ℤ^d` is finite). -/
theorem exists_abs_le_ball (f : (Fin d → ℤ) → ℝ) (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Fin d → ℤ, zdNorm v < R → |f v| ≤ M := by
  have hfin := PolynomialGrowth.finite_zdBall (d := d) R
  refine ⟨∑ v ∈ hfin.toFinset, |f v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v hv => ?_⟩
  exact Finset.single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 hv)

/-- A nonnegative `W` is at most `(W / w) e` when `0 < w ≤ e`: the constant is enlarged to cover the values where the error term is not small. -/
theorem le_div_mul_of_le {W w e : ℝ} (hW : 0 ≤ W) (hw : 0 < w) (hwe : w ≤ e) : W ≤ W / w * e := by
  calc W = W / w * w := by field_simp
    _ ≤ W / w * e := by gcongr

/-- Mean value estimate: `|t^{2-d} - r^{2-d}| ≤ (d - 2) r^{1-d} (t - r)` for `0 < r ≤ t` and `d ≥ 2` (`|v|^{2-d}` against `r^{2-d}` for `v ∈ ∂B`). -/
theorem abs_rpow_sub_le (hd : 2 ≤ d) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    |t ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ))| ≤ ((d : ℝ) - 2) * r ^ (1 - (d : ℝ)) * (t - r) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : (2 - (d : ℝ) - 1) = 1 - (d : ℝ) := by ring
  have hf : ∀ x ∈ Set.Ici r, HasDerivWithinAt (fun x : ℝ => x ^ (2 - (d : ℝ))) ((2 - (d : ℝ)) * x ^ (2 - (d : ℝ) - 1)) (Set.Ici r) x :=
    fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hr.trans_le hx)))).hasDerivWithinAt
  have hb : ∀ x ∈ Set.Ici r, ‖(2 - (d : ℝ)) * x ^ (2 - (d : ℝ) - 1)‖ ≤ ((d : ℝ) - 2) * r ^ (1 - (d : ℝ)) := by
    intro x hx
    have hx' : r ≤ x := hx
    rw [e1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith),
      abs_of_nonneg (Real.rpow_nonneg (hr.le.trans hx') _)]
    have := Real.rpow_le_rpow_of_nonpos hr hx' (show 1 - (d : ℝ) ≤ 0 by linarith)
    nlinarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb (convex_Ici r) Set.self_mem_Ici (show t ∈ Set.Ici r from hrt)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hrt)] at this
  exact this

/-! ### The asymptotics of `t.greenasymp` for all `x ≠ 0` -/

/-- `t.greenasymp` for `d ≥ 3` (the case `d = e + 1`, `e ≥ 2` of `GreenAsymptotics.greenasymp_ge_three`). -/
theorem greenasymp_of_three (hd : 3 ≤ d) : ∃ C R : ℝ, ∀ x : Fin d → ℤ, R ≤ zdNorm x →
    |zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))| ≤ C * zdNorm x ^ (-(d : ℝ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact GreenAsymptotics.greenasymp_ge_three e (by omega)

/-- `𝒢 = -a` in dimension two (the book's convention of `t.greenasymp`). -/
theorem zdGreen_two (x : Fin 2 → ℤ) : zdGreen 2 x = -potentialKernel 2 x := by
  simp [zdGreen]

/-- `t.greenasymp` for `d ≥ 3` at every `x ≠ 0` (book line 1036, "`(a)` ... follow from `eq:greenkernelball` and Theorem `t.greenasymp`"). FILL: `t.greenasymp`
holds for `|x| ≥ R₀`; for `0 < |x| < R₀` the error term `|x|^{-d}` is at least `R₀^{-d} > 0` and `|x| ≥ 1`, so `|𝒢(x) - a_d |x|^{2-d}|` is at most
the maximum `M` of `|𝒢|` on the ball of radius `R₀` plus `a_d` (as `|x|^{2-d} ≤ 1`), and the bound holds with the constant enlarged to `max(C, (M + a_d) R₀^d)`. -/
theorem green_asymp_ge_three_all (hd : 3 ≤ d) : ∃ C : ℝ, ∀ x : Fin d → ℤ, x ≠ 0 →
    |zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))| ≤ C * zdNorm x ^ (-(d : ℝ)) := by
  obtain ⟨C₀, R₀, h₀⟩ := greenasymp_of_three hd
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball (zdGreen d) R₀
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨max C₀ ((M + |greenConstAd d|) / R₀ ^ (-(d : ℝ))), fun x hx => ?_⟩
  have hx1 := one_le_zdNorm hx
  have hxpos : 0 < zdNorm x := by linarith
  by_cases hR : R₀ ≤ zdNorm x
  · refine (h₀ x hR).trans ?_
    gcongr
    exact le_max_left _ _
  · replace hR := not_le.1 hR
    have hR0 : 0 < R₀ := by linarith
    have h1 : |zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))| ≤ M + |greenConstAd d| := by
      refine (abs_sub _ _).trans (add_le_add (hM x hR) ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
      have : zdNorm x ^ (2 - (d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      nlinarith [abs_nonneg (greenConstAd d)]
    have h2 : R₀ ^ (-(d : ℝ)) ≤ zdNorm x ^ (-(d : ℝ)) := Real.rpow_le_rpow_of_nonpos hxpos hR.le (by linarith)
    refine h1.trans ((le_div_mul_of_le (by positivity) (Real.rpow_pos_of_pos hR0 _) h2).trans ?_)
    gcongr
    exact le_max_right _ _

/-- `t.greenasymp` for `d = 2` at every `x ≠ 0` (book line 1036). FILL: as for `green_asymp_ge_three_all`; here `|x| ≥ 1` gives
`0 ≤ log |x| ≤ log R₀` for `|x| < R₀`, and the constant is enlarged by `(M + (1/2π) log R₀ + |κ|) R₀²`. -/
theorem green_asymp_two_all : ∃ C : ℝ, ∀ x : Fin 2 → ℤ, x ≠ 0 →
    |zdGreen 2 x - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)| ≤ C * zdNorm x ^ (-(2 : ℝ)) := by
  obtain ⟨C₀, R₀, h₀⟩ := GreenAsymptotics.greenasymp_two
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball (zdGreen 2) R₀
  have hπ := Real.pi_pos
  refine ⟨max C₀ ((M + 1 / (2 * Real.pi) * Real.log R₀ + |potentialKappa|) / R₀ ^ (-(2 : ℝ))), fun x hx => ?_⟩
  have hx1 := one_le_zdNorm hx
  have hxpos : 0 < zdNorm x := by linarith
  by_cases hR : R₀ ≤ zdNorm x
  · refine ?_
    have := h₀ x hR
    rw [zdGreen_two]
    refine this.trans ?_
    gcongr
    exact le_max_left _ _
  · replace hR := not_le.1 hR
    have hR0 : 0 < R₀ := by linarith
    have hlog0 : 0 ≤ Real.log (zdNorm x) := Real.log_nonneg hx1
    have hlogR : Real.log (zdNorm x) ≤ Real.log R₀ := Real.log_le_log hxpos hR.le
    have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
    have h1 : |zdGreen 2 x - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)| ≤
        M + 1 / (2 * Real.pi) * Real.log R₀ + |potentialKappa| := by
      have h3 : |-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa| ≤ 1 / (2 * Real.pi) * Real.log R₀ + |potentialKappa| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_neg, abs_of_nonneg hc, abs_of_nonneg hlog0]
        exact mul_le_mul_of_nonneg_left hlogR hc
      calc _ ≤ |zdGreen 2 x| + |-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa| := abs_sub _ _
        _ ≤ M + (1 / (2 * Real.pi) * Real.log R₀ + |potentialKappa|) := add_le_add (hM x hR) h3
        _ = _ := by ring
    have h2 : R₀ ^ (-(2 : ℝ)) ≤ zdNorm x ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hxpos hR.le (by norm_num)
    have hW : 0 ≤ M + 1 / (2 * Real.pi) * Real.log R₀ + |potentialKappa| := by
      have : 0 ≤ Real.log R₀ := hlog0.trans hlogR
      positivity
    refine h1.trans ((le_div_mul_of_le hW (Real.rpow_pos_of_pos hR0 _) h2).trans ?_)
    gcongr
    exact le_max_right _ _

/-! ### Step 2: the values of `𝒢` on `∂B` (book lines 1019-1022) -/

/-- `d ≥ 3` (book lines 1019-1022): `𝒢(v) = a_d r^{2-d} + O(r^{1-d})` uniformly in `v ∈ ∂B`, `r ≥ 2`. For `r ≥ R₀` this is `t.greenasymp` at `v` (`|v| ∈ [r, r + 1)`)
together with `| |v|^{2-d} - r^{2-d} | ≤ (d - 2) r^{1-d}` (mean value theorem) and `|v|^{-d} ≤ r^{1-d}`; FILL: for `2 ≤ r < R₀` the sites of `∂B` lie in a ball of
radius `R₀ + 1`, where `|𝒢|` is bounded, and `r^{1-d} ≥ R₀^{1-d}`, so the constant is enlarged. -/
theorem green_bdry_ge_three (hd : 3 ≤ d) : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r → ∀ v ∈ (zd d).outerBoundary (zdBall d r),
    |zdGreen d v - greenConstAd d * r ^ (2 - (d : ℝ))| ≤ C * r ^ (1 - (d : ℝ)) := by
  obtain ⟨C₀, R₀, h₀⟩ := greenasymp_of_three hd
  set R : ℝ := max R₀ 2 with hRdef
  have hR2 : 2 ≤ R := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball (zdGreen d) (R + 1)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨max (|C₀| + |greenConstAd d| * ((d : ℝ) - 2)) ((M + |greenConstAd d|) / R ^ (1 - (d : ℝ))), fun r hr v hv => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hv1, hv2⟩ := bdry_norm r hr0 v hv
  have hvpos : 0 < zdNorm v := by linarith
  by_cases hrR : R ≤ r
  · have hRv : R₀ ≤ zdNorm v := (le_max_left R₀ 2).trans (hrR.trans hv1)
    have e1 : |zdGreen d v - greenConstAd d * r ^ (2 - (d : ℝ))| ≤
        |zdGreen d v - greenConstAd d * zdNorm v ^ (2 - (d : ℝ))| +
          |greenConstAd d| * |zdNorm v ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ))| := by
      have : zdGreen d v - greenConstAd d * r ^ (2 - (d : ℝ)) =
          (zdGreen d v - greenConstAd d * zdNorm v ^ (2 - (d : ℝ))) +
            greenConstAd d * (zdNorm v ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ))) := by ring
      rw [this, ← abs_mul]
      exact abs_add_le _ _
    have e2 := h₀ v hRv
    have e3 := abs_rpow_sub_le (d := d) (by omega) hr0 hv1
    have e4 : zdNorm v ^ (-(d : ℝ)) ≤ r ^ (1 - (d : ℝ)) := by
      calc zdNorm v ^ (-(d : ℝ)) ≤ r ^ (-(d : ℝ)) := Real.rpow_le_rpow_of_nonpos hr0 hv1 (by linarith)
        _ ≤ r ^ (1 - (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpos : 0 ≤ r ^ (1 - (d : ℝ)) := Real.rpow_nonneg hr0.le _
    have e5 : |zdNorm v ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ))| ≤ ((d : ℝ) - 2) * r ^ (1 - (d : ℝ)) := by
      refine e3.trans ?_
      have : zdNorm v - r ≤ 1 := by linarith
      have h3 : 0 ≤ ((d : ℝ) - 2) * r ^ (1 - (d : ℝ)) := by
        have : (0 : ℝ) ≤ (d : ℝ) - 2 := by linarith
        positivity
      nlinarith
    calc |zdGreen d v - greenConstAd d * r ^ (2 - (d : ℝ))|
        ≤ |C₀| * r ^ (1 - (d : ℝ)) + |greenConstAd d| * (((d : ℝ) - 2) * r ^ (1 - (d : ℝ))) := by
          refine e1.trans (add_le_add (e2.trans ?_) (mul_le_mul_of_nonneg_left e5 (abs_nonneg _)))
          calc C₀ * zdNorm v ^ (-(d : ℝ)) ≤ |C₀| * zdNorm v ^ (-(d : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hvpos.le _)
            _ ≤ |C₀| * r ^ (1 - (d : ℝ)) := mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
      _ = (|C₀| + |greenConstAd d| * ((d : ℝ) - 2)) * r ^ (1 - (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · replace hrR := not_le.1 hrR
    have hvR : zdNorm v < R + 1 := by linarith
    have h1 : |zdGreen d v - greenConstAd d * r ^ (2 - (d : ℝ))| ≤ M + |greenConstAd d| := by
      refine (abs_sub _ _).trans (add_le_add (hM v hvR) ?_)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
      have : r ^ (2 - (d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith [abs_nonneg (greenConstAd d)]
    have h2 : R ^ (1 - (d : ℝ)) ≤ r ^ (1 - (d : ℝ)) := Real.rpow_le_rpow_of_nonpos hr0 hrR.le (by linarith)
    refine h1.trans ((le_div_mul_of_le (by positivity) (Real.rpow_pos_of_pos (by linarith) _) h2).trans ?_)
    gcongr
    exact le_max_right _ _

/-- `0 ≤ log t - log r ≤ r⁻¹` for `0 < r ≤ t ≤ r + 1` (`log |v|` against `log r`, `v ∈ ∂B`). -/
theorem log_sub_le {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (htr : t ≤ r + 1) :
    0 ≤ Real.log t - Real.log r ∧ Real.log t - Real.log r ≤ r⁻¹ := by
  have ht : 0 < t := hr.trans_le hrt
  constructor
  · linarith [Real.log_le_log hr hrt]
  · rw [← Real.log_div ht.ne' hr.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht hr)
    have h2 : t / r - 1 ≤ r⁻¹ := by
      calc t / r - 1 = (t - r) / r := by field_simp
        _ ≤ 1 / r := by gcongr; linarith
        _ = r⁻¹ := one_div r
    linarith

/-- `d = 2` (book lines 1019-1022): `𝒢(v) = -(1/2π) log r - κ + O(r⁻¹)` uniformly in `v ∈ ∂B`, `r ≥ 2`. For `r ≥ R₀` this is `t.greenasymp` at `v`
(`|v| ∈ [r, r + 1)`) together with `0 ≤ log |v| - log r ≤ r⁻¹` and `|v|^{-2} ≤ r⁻¹`; FILL: for `2 ≤ r < R₀` the sites of `∂B` lie in a ball of radius `R₀ + 1`,
where `|𝒢|` is bounded, and `r⁻¹ ≥ R₀⁻¹`, so the constant is enlarged. -/
theorem green_bdry_two : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r → ∀ v ∈ (zd 2).outerBoundary (zdBall 2 r),
    |zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa)| ≤ C * r⁻¹ := by
  obtain ⟨C₀, R₀, h₀⟩ := GreenAsymptotics.greenasymp_two
  set R : ℝ := max R₀ 2 with hRdef
  have hR2 : 2 ≤ R := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball (zdGreen 2) (R + 1)
  have hπ := Real.pi_pos
  have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
  refine ⟨max (|C₀| + 1 / (2 * Real.pi)) ((M + 1 / (2 * Real.pi) * Real.log R + |potentialKappa|) / R⁻¹), fun r hr v hv => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hv1, hv2⟩ := bdry_norm r hr0 v hv
  have hvpos : 0 < zdNorm v := by linarith
  have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  by_cases hrR : R ≤ r
  · have hRv : R₀ ≤ zdNorm v := (le_max_left R₀ 2).trans (hrR.trans hv1)
    obtain ⟨hl1, hl2⟩ := log_sub_le hr0 hv1 hv2.le
    have e2 := h₀ v hRv
    rw [← zdGreen_two] at e2
    have e4 : zdNorm v ^ (-(2 : ℝ)) ≤ r⁻¹ := by
      calc zdNorm v ^ (-(2 : ℝ)) ≤ r ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hr0 hv1 (by norm_num)
        _ ≤ r ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = r⁻¹ := by rw [Real.rpow_neg_one]
    have hpos : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
    have e1 : |zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa)| ≤
        |zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log (zdNorm v) - potentialKappa)| +
          1 / (2 * Real.pi) * |Real.log (zdNorm v) - Real.log r| := by
      have : zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa) =
          (zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log (zdNorm v) - potentialKappa)) +
            ((1 / (2 * Real.pi)) * (Real.log r - Real.log (zdNorm v))) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hc, abs_sub_comm]
    have e5 : |Real.log (zdNorm v) - Real.log r| ≤ r⁻¹ := by
      rw [abs_of_nonneg hl1]; exact hl2
    calc |zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa)|
        ≤ |C₀| * r⁻¹ + 1 / (2 * Real.pi) * r⁻¹ := by
          refine e1.trans (add_le_add (e2.trans ?_) (mul_le_mul_of_nonneg_left e5 hc))
          calc C₀ * zdNorm v ^ (-(2 : ℝ)) ≤ |C₀| * zdNorm v ^ (-(2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hvpos.le _)
            _ ≤ |C₀| * r⁻¹ := mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
      _ = (|C₀| + 1 / (2 * Real.pi)) * r⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · replace hrR := not_le.1 hrR
    have hvR : zdNorm v < R + 1 := by linarith
    have hlogR : Real.log r ≤ Real.log R := Real.log_le_log hr0 hrR.le
    have h1 : |zdGreen 2 v - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa)| ≤
        M + 1 / (2 * Real.pi) * Real.log R + |potentialKappa| := by
      have h3 : |-(1 / (2 * Real.pi)) * Real.log r - potentialKappa| ≤ 1 / (2 * Real.pi) * Real.log R + |potentialKappa| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_mul, abs_neg, abs_of_nonneg hc, abs_of_nonneg hlogr0]
        exact mul_le_mul_of_nonneg_left hlogR hc
      calc _ ≤ |zdGreen 2 v| + |-(1 / (2 * Real.pi)) * Real.log r - potentialKappa| := abs_sub _ _
        _ ≤ M + (1 / (2 * Real.pi) * Real.log R + |potentialKappa|) := add_le_add (hM v hvR) h3
        _ = _ := by ring
    have h2 : R⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hrR.le
    have hW : 0 ≤ M + 1 / (2 * Real.pi) * Real.log R + |potentialKappa| := by
      have : 0 ≤ Real.log R := hlogr0.trans hlogR
      positivity
    refine h1.trans ((le_div_mul_of_le hW (inv_pos.2 (by linarith)) h2).trans ?_)
    gcongr
    exact le_max_right _ _

/-! ### Step 3: `eq:greenkernelball` (book lines 1024-1035) -/

/-- `eq:greenkernelball` for `d = 2` (book lines 1024-1035): for `x ∈ B`, `𝒢_B(0, x) = 𝒢(x) + (1/2π) log r + κ + O(r⁻¹)`, uniformly in `r ≥ 2` and `x`. -/
theorem greenkernelball_two : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r → ∀ x ∈ zdBall 2 r,
    |(zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (zdGreen 2 x + (1 / (2 * Real.pi)) * Real.log r + potentialKappa)| ≤ C * r⁻¹ := by
  obtain ⟨C, hC⟩ := green_bdry_two
  refine ⟨C, fun r hr x hx => ?_⟩
  have hfin := PolynomialGrowth.finite_zdBall (d := 2) r
  have h1 := killedGreen_zero_pole (d := 2) le_rfl (zdBall 2 r) hfin x hx
  have h2 := zdExitExp_sub_const_le (d := 2) (by norm_num) (zdBall 2 r) hfin (zdGreen 2)
    (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa) (C * r⁻¹) (hC r hr) x hx
  have e : (zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (zdGreen 2 x + (1 / (2 * Real.pi)) * Real.log r + potentialKappa) =
      -(zdExitExp 2 (zdBall 2 r) (zdGreen 2) x - (-(1 / (2 * Real.pi)) * Real.log r - potentialKappa)) := by
    rw [h1]; ring
  rw [e, abs_neg]
  exact h2

/-- `eq:greenkernelball` for `d ≥ 3` (book lines 1024-1035): for `x ∈ B`, `𝒢_B(0, x) = 𝒢(x) - a_d r^{2-d} + O(r^{1-d})`, uniformly in `r ≥ 2` and `x`. -/
theorem greenkernelball_ge_three (hd : 3 ≤ d) : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r → ∀ x ∈ zdBall d r,
    |(zdKilledGreen d (zdBall d r) 0 x).toReal - (zdGreen d x - greenConstAd d * r ^ (2 - (d : ℝ)))| ≤ C * r ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC⟩ := green_bdry_ge_three hd
  refine ⟨C, fun r hr x hx => ?_⟩
  have hfin := PolynomialGrowth.finite_zdBall (d := d) r
  have h1 := killedGreen_zero_pole (d := d) (by omega) (zdBall d r) hfin x hx
  have h2 := zdExitExp_sub_const_le (d := d) (by omega) (zdBall d r) hfin (zdGreen d)
    (greenConstAd d * r ^ (2 - (d : ℝ))) (C * r ^ (1 - (d : ℝ))) (hC r hr) x hx
  have e : (zdKilledGreen d (zdBall d r) 0 x).toReal - (zdGreen d x - greenConstAd d * r ^ (2 - (d : ℝ))) =
      -(zdExitExp d (zdBall d r) (zdGreen d) x - greenConstAd d * r ^ (2 - (d : ℝ))) := by
    rw [h1]; ring
  rw [e, abs_neg]
  exact h2

/-! ### Steps 4 and 5: (a) and (b) -/

theorem zero_mem_zdBall {r : ℝ} (hr : 0 < r) : (0 : Fin d → ℤ) ∈ zdBall d r := by
  show zdNorm (0 : Fin d → ℤ) < r
  simpa [zdNorm] using hr

/-- `l.ballgreens`, `d = 2` (book lines 1036-1041): (a) for `x ∈ B ∖ {0}`, `𝒢_B(0, x) = (1/2π) log (r/|x|) + O(r⁻¹ + |x|⁻²)`; (b) `𝒢_B(0, 0) = (1/2π) log r + κ + O(r⁻¹)`;
the constant is uniform in `r ≥ 2` and `x`. (a) is `eq:greenkernelball` with `t.greenasymp` at `x` (`green_asymp_two_all`), (b) is `x = 0` in `eq:greenkernelball`
with `𝒢(0) = -a(0) = 0`. -/
theorem ballgreens_two : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    (∀ x ∈ zdBall 2 r, x ≠ 0 →
      |(zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (1 / (2 * Real.pi)) * Real.log (r / zdNorm x)| ≤ C * (r⁻¹ + zdNorm x ^ (-(2 : ℝ)))) ∧
    |(zdKilledGreen 2 (zdBall 2 r) 0 0).toReal - ((1 / (2 * Real.pi)) * Real.log r + potentialKappa)| ≤ C * r⁻¹ := by
  obtain ⟨C₁, h₁⟩ := greenkernelball_two
  obtain ⟨C₂, h₂⟩ := green_asymp_two_all
  have hπ := Real.pi_pos
  refine ⟨|C₁| + |C₂|, fun r hr => ⟨fun x hx hx0 => ?_, ?_⟩⟩
  · have hr0 : 0 < r := by linarith
    have hxpos : 0 < zdNorm x := by linarith [one_le_zdNorm hx0]
    have e1 := h₁ r hr x hx
    have e2 := h₂ x hx0
    have hlog : Real.log (r / zdNorm x) = Real.log r - Real.log (zdNorm x) := Real.log_div hr0.ne' hxpos.ne'
    have e3 : (zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (1 / (2 * Real.pi)) * Real.log (r / zdNorm x) =
        ((zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (zdGreen 2 x + (1 / (2 * Real.pi)) * Real.log r + potentialKappa)) +
          (zdGreen 2 x - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)) := by
      rw [hlog]; ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have hp1 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
    have hp2 : 0 ≤ zdNorm x ^ (-(2 : ℝ)) := Real.rpow_nonneg hxpos.le _
    calc _ ≤ C₁ * r⁻¹ + C₂ * zdNorm x ^ (-(2 : ℝ)) := add_le_add e1 e2
      _ ≤ |C₁| * r⁻¹ + |C₂| * zdNorm x ^ (-(2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hp1) (mul_le_mul_of_nonneg_right (le_abs_self _) hp2)
      _ ≤ (|C₁| + |C₂|) * (r⁻¹ + zdNorm x ^ (-(2 : ℝ))) := by
          nlinarith [abs_nonneg C₁, abs_nonneg C₂, mul_nonneg (abs_nonneg C₂) hp1, mul_nonneg (abs_nonneg C₁) hp2]
  · have hr0 : 0 < r := by linarith
    have e1 := h₁ r hr 0 (zero_mem_zdBall hr0)
    rw [zdGreen_two, PotentialKernel.potentialKernel_zero] at e1
    have hp1 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
    refine (show _ ≤ C₁ * r⁻¹ by simpa using e1).trans ?_
    nlinarith [le_abs_self C₁, abs_nonneg C₂, mul_nonneg (abs_nonneg C₂) hp1, mul_nonneg (abs_nonneg C₁) hp1]

/-- `l.ballgreens`, `d ≥ 3` (book lines 1036-1041): (a) for `x ∈ B ∖ {0}`, `𝒢_B(0, x) = a_d (|x|^{2-d} - r^{2-d}) + O(r^{1-d} + |x|^{-d})`; (b) `𝒢_B(0, 0) = 𝒢(0) - a_d r^{2-d} + O(r^{1-d})`;
the constant is uniform in `r ≥ 2` and `x`. (a) is `eq:greenkernelball` with `t.greenasymp` at `x` (`green_asymp_ge_three_all`), (b) is `x = 0` in `eq:greenkernelball`. -/
theorem ballgreens_ge_three (hd : 3 ≤ d) : ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    (∀ x ∈ zdBall d r, x ≠ 0 →
      |(zdKilledGreen d (zdBall d r) 0 x).toReal - greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ)))| ≤
        C * (r ^ (1 - (d : ℝ)) + zdNorm x ^ (-(d : ℝ)))) ∧
    |(zdKilledGreen d (zdBall d r) 0 0).toReal - (zdGreen d 0 - greenConstAd d * r ^ (2 - (d : ℝ)))| ≤ C * r ^ (1 - (d : ℝ)) := by
  obtain ⟨C₁, h₁⟩ := greenkernelball_ge_three hd
  obtain ⟨C₂, h₂⟩ := green_asymp_ge_three_all hd
  refine ⟨|C₁| + |C₂|, fun r hr => ⟨fun x hx hx0 => ?_, ?_⟩⟩
  · have hr0 : 0 < r := by linarith
    have hxpos : 0 < zdNorm x := by linarith [one_le_zdNorm hx0]
    have e1 := h₁ r hr x hx
    have e2 := h₂ x hx0
    have e3 : (zdKilledGreen d (zdBall d r) 0 x).toReal - greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ))) =
        ((zdKilledGreen d (zdBall d r) 0 x).toReal - (zdGreen d x - greenConstAd d * r ^ (2 - (d : ℝ)))) +
          (zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))) := by ring
    rw [e3]
    refine (abs_add_le _ _).trans ?_
    have hp1 : 0 ≤ r ^ (1 - (d : ℝ)) := Real.rpow_nonneg hr0.le _
    have hp2 : 0 ≤ zdNorm x ^ (-(d : ℝ)) := Real.rpow_nonneg hxpos.le _
    calc _ ≤ C₁ * r ^ (1 - (d : ℝ)) + C₂ * zdNorm x ^ (-(d : ℝ)) := add_le_add e1 e2
      _ ≤ |C₁| * r ^ (1 - (d : ℝ)) + |C₂| * zdNorm x ^ (-(d : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hp1) (mul_le_mul_of_nonneg_right (le_abs_self _) hp2)
      _ ≤ (|C₁| + |C₂|) * (r ^ (1 - (d : ℝ)) + zdNorm x ^ (-(d : ℝ))) := by
          nlinarith [abs_nonneg C₁, abs_nonneg C₂, mul_nonneg (abs_nonneg C₂) hp1, mul_nonneg (abs_nonneg C₁) hp2]
  · have hr0 : 0 < r := by linarith
    have e1 := h₁ r hr 0 (zero_mem_zdBall hr0)
    have hp1 : 0 ≤ r ^ (1 - (d : ℝ)) := Real.rpow_nonneg hr0.le _
    refine e1.trans ?_
    nlinarith [le_abs_self C₁, abs_nonneg C₂, mul_nonneg (abs_nonneg C₂) hp1, mul_nonneg (abs_nonneg C₁) hp1]

end LaplacianGrowth.BallGreens
