import LaplacianGrowth.Potential.ExitExpectation
import LaplacianGrowth.Potential.ImageGreenBounds
import LaplacianGrowth.Potential.GreenAsymptotics
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Potential.BallGreens

/-!
# The scaled killed Green function of a ball and its expansion through the exit position

`chapter-discrete-potential-theory.tex` (pin `65beea4`), proof of `l.killed-green-convergence`, Step 1 (lines 1344-1370)
and Step 3 (lines 1423-1451).

* (Step 1, lines 1344-1360) `scaledGreen d R u` is the book's `g̃_R(u)`, and `killedGreen_scaled` is
  `eq:killed-green-scaled` `R^{d-2} 𝒢_A(x,y) = g̃_R(x-y) - E_x g̃_R(X_τ-y)`, from `eq:killed-green-representation`
  (`KilledGreen.killedGreen_representation`) and `E_x c = c` (`ExitExpectation.zdExitExp_const`, "the constant added in
  dimension two cancels").
* (Step 1, lines 1362-1368) `scaledGreen_asymp` is `eq:killed-green-scaling`, from `t.greenasymp`
  (`GreenAsymptotics.greenasymp_two`, `GreenAsymptotics.greenasymp_ge_three`), uniformly for `|u| ≥ cR`, for every
  `R > 0`. FILL (`bound_of_ne_zero`): `t.greenasymp` is a bound "as `|x| → ∞`"; the library states it for `|x| ≥ R_g`,
  and on `ℤ^d` it holds for every `x ≠ 0` with a larger constant (finitely many lattice points have `0 < |x| < R_g`).
* (Step 3, lines 1423-1451) `BallGreens.bdry_norm` (`rR ≤ |v| < rR + 1` on `∂𝔹^∙_{rR}`), `exit_estimate`
  (`eq:killed-green-exit`) and `exit_boundary_replace` (the replacement of `𝒢(v/R - η)` by `h_η(v/R)` under `E_x`, from
  `eq:killed-green-boundary`).

The threshold of Step 3 is the book's `R ≥ R₀ = 2/ε` (line 1424); it is used in `KilledGreenConvergence`. With the
FILL `bound_of_ne_zero`, `eq:killed-green-scaling` holds for all `R > 0` with `|u| ≥ cR`, so `exit_estimate` needs no
threshold on `R`, and `exit_boundary_replace` needs `1/R ≤ ε`. -/

open MeasureTheory

namespace LaplacianGrowth.KilledGreenScaling

variable {d : ℕ}

/-! ### Step 1: the scaled Green function (book lines 1344-1368) -/

/-- The book's `g̃_R` (lines 1351-1353): `g̃_R(u) = R^{d-2} 𝒢(u)` for `d ≥ 3`, and `g̃_R(u) = 𝒢(u) + (1/2π) log R + κ`
for `d = 2`, with the constant `κ` of `eq:thepotentialkernel` (`potentialKappa`). The case `d = 2` is tested first, as
in the book (`d ≠ 2` is `d ≥ 3` in the lemma; `d = 1` is not used). -/
noncomputable def scaledGreen (d : ℕ) (R : ℝ) (u : Fin d → ℤ) : ℝ :=
  if d = 2 then zdGreen d u + (1 / (2 * Real.pi) * Real.log R + potentialKappa) else R ^ (d - 2) * zdGreen d u

theorem scaledGreen_two (R : ℝ) (u : Fin 2 → ℤ) :
    scaledGreen 2 R u = zdGreen 2 u + (1 / (2 * Real.pi) * Real.log R + potentialKappa) := by
  simp [scaledGreen]

theorem scaledGreen_of_ne_two (h : d ≠ 2) (R : ℝ) (u : Fin d → ℤ) : scaledGreen d R u = R ^ (d - 2) * zdGreen d u := by
  simp [scaledGreen, h]

/-- `eq:killed-green-scaled` (book lines 1351-1360): for finite `A` and `x ∈ A`,
`R^{d-2} 𝒢_A(x, y) = g̃_R(x - y) - E_x g̃_R(X_τ - y)`, `τ = τ_{∂A}`. The proof is `eq:killed-green-representation`
multiplied by `R^{d-2}` for `d ≥ 3`, and, for `d = 2`, `E_x[c] = c` (lines 1353-1355, "the constant added in dimension
two cancels in the difference"; FILL: `ExitExpectation.zdExitExp_add`, `ExitExpectation.zdExitExp_const`). -/
theorem killedGreen_scaled (hd : 2 ≤ d) (R : ℝ) {A : Set (Fin d → ℤ)} (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) (y : Fin d → ℤ) :
    R ^ (d - 2) * (zdKilledGreen d A x y).toReal =
      scaledGreen d R (x - y) - zdExitExp d A (fun z => scaledGreen d R (z - y)) x := by
  have hrep := KilledGreen.killedGreen_representation hd A hA x y hx
  by_cases h2 : d = 2
  · subst h2
    have e := ExitExpectation.zdExitExp_add (d := 2) (by norm_num) A hA (fun z => zdGreen 2 (z - y))
      (fun _ => 1 / (2 * Real.pi) * Real.log R + potentialKappa) x (Or.inl hx)
    rw [ExitExpectation.zdExitExp_const] at e
    simp only [scaledGreen_two]
    rw [e, hrep]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring
  · have e := ExitExpectation.zdExitExp_const_mul d A (R ^ (d - 2)) (fun z => zdGreen d (z - y)) x
    simp only [scaledGreen_of_ne_two h2]
    rw [e, hrep]
    ring

/-- `‖R⁻¹ • zdToEuc u‖ = |u| / R`, the norm of the rescaled lattice point. -/
theorem norm_inv_smul_zdToEuc {R : ℝ} (hR : 0 < R) (u : Fin d → ℤ) : ‖R⁻¹ • zdToEuc d u‖ = R⁻¹ * zdNorm u := by
  rw [norm_smul, PolynomialGrowth.norm_zdToEuc, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]

/-- `Cg * n^{-k} ≤ |Cg| * m^{-k}` when `0 < m ≤ n`. -/
theorem bound_aux {Cg n m : ℝ} (k : ℕ) (hm : 0 < m) (h : m ≤ n) : Cg * (n ^ k)⁻¹ ≤ |Cg| * (m ^ k)⁻¹ := by
  have hn : 0 < n := lt_of_lt_of_le hm h
  calc Cg * (n ^ k)⁻¹ ≤ |Cg| * (n ^ k)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |Cg| * (m ^ k)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le h k)) (abs_nonneg _)

/-- FILL (book lines 1362-1368, "By Theorem `t.greenasymp`"): a bound
`|F(x)| ≤ C |x|^{-p}` for `|x| ≥ R₁` (the library form of `t.greenasymp`, "as `|x| → ∞`") gives a bound
`|F(x)| ≤ C' |x|^{-p}` for every `x ∈ ℤ^d ∖ {0}`, with a larger constant `C'`: the lattice points with `|x| < R₁` are
finitely many (`PolynomialGrowth.finite_zdBall`), and `|F(x)| |x|^p` is bounded on them; `|x| > 0` for `x ≠ 0`
(`BallGreens.one_le_zdNorm`). -/
theorem bound_of_ne_zero {F : (Fin d → ℤ) → ℝ} {p : ℝ}
    (h : ∃ C R₁ : ℝ, ∀ x : Fin d → ℤ, R₁ ≤ zdNorm x → |F x| ≤ C * zdNorm x ^ (-p)) :
    ∃ C : ℝ, ∀ x : Fin d → ℤ, x ≠ 0 → |F x| ≤ C * zdNorm x ^ (-p) := by
  obtain ⟨C, R₁, hC⟩ := h
  obtain ⟨M, hM⟩ := ((PolynomialGrowth.finite_zdBall (d := d) R₁).image fun x => |F x| * zdNorm x ^ p).bddAbove
  refine ⟨max C M, fun x hx => ?_⟩
  have hn : 0 < zdNorm x := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hx)
  have hp : 0 < zdNorm x ^ (-p) := Real.rpow_pos_of_pos hn _
  rcases le_or_gt R₁ (zdNorm x) with h1 | h1
  · exact (hC x h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · have h2 : |F x| * zdNorm x ^ p ≤ M := hM (Set.mem_image_of_mem _ h1)
    have h3 : |F x| = |F x| * zdNorm x ^ p * zdNorm x ^ (-p) := by
      rw [mul_assoc, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (h2.trans (le_max_right _ _)) hp.le

/-- `u ≠ 0` when `0 < |u|`. -/
theorem ne_zero_of_zdNorm_pos {u : Fin d → ℤ} (h : 0 < zdNorm u) : u ≠ 0 := by
  rintro rfl
  simp [zdNorm] at h

/-- `eq:killed-green-scaling` (book lines 1362-1368) for `d = 2`: `g̃_R(u) = 𝒢(u/R) + O(R⁻²)` uniformly for `|u| ≥ cR`.
Here `g̃_R(u) - 𝒢_{ℝ²}(u/R) = -a(u) + (1/2π) log |u| + κ`, bounded by `C_g |u|⁻²` from `t.greenasymp`
(`GreenAsymptotics.greenasymp_two`, for every `u ≠ 0` by the FILL `bound_of_ne_zero`, in its log form). -/
theorem scaledGreen_asymp_two {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ u : Fin 2 → ℤ, c * R ≤ zdNorm u →
      |scaledGreen 2 R u - contGreen 2 (R⁻¹ • zdToEuc 2 u)| ≤ C / R ^ 2 := by
  obtain ⟨Cg, hg⟩ := bound_of_ne_zero GreenAsymptotics.greenasymp_two
  refine ⟨|Cg| / c ^ 2, fun R hR u hu => ?_⟩
  have hcR : 0 < c * R := mul_pos hc hR
  have hn : 0 < zdNorm u := lt_of_lt_of_le hcR hu
  have h1 := hg u (ne_zero_of_zdNorm_pos hn)
  have hlog : Real.log (R⁻¹ * zdNorm u) = -Real.log R + Real.log (zdNorm u) := by
    rw [Real.log_mul (inv_ne_zero hR.ne') hn.ne', Real.log_inv]
  have hz : zdGreen 2 u = -potentialKernel 2 u := by simp [zdGreen]
  have hdiff : scaledGreen 2 R u - contGreen 2 (R⁻¹ • zdToEuc 2 u) =
      (-potentialKernel 2 u) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm u) - potentialKappa) := by
    simp only [scaledGreen_two, contGreen, if_true, norm_inv_smul_zdToEuc hR, hlog, hz]
    ring
  rw [hdiff]
  refine h1.trans ?_
  have hpow : zdNorm u ^ (-(2 : ℝ)) = (zdNorm u ^ 2)⁻¹ := by rw [Real.rpow_neg hn.le, Real.rpow_two]
  rw [hpow]
  calc Cg * (zdNorm u ^ 2)⁻¹ ≤ |Cg| * ((c * R) ^ 2)⁻¹ := bound_aux 2 hcR hu
    _ = |Cg| / c ^ 2 / R ^ 2 := by field_simp

/-- `eq:killed-green-scaling` (book lines 1362-1368) for `d ≥ 3`: `g̃_R(u) = R^{d-2} 𝒢(u) = 𝒢(u/R) + O(R⁻²)` uniformly
for `|u| ≥ cR`. Here `R^{d-2} a_d |u|^{2-d} = a_d |u/R|^{2-d}` and `R^{d-2} |u|^{-d} ≤ c^{-d} R⁻²` (FILL: the arithmetic
the book leaves out); `t.greenasymp` for every `u ≠ 0` by the FILL `bound_of_ne_zero`. -/
theorem scaledGreen_asymp_ge_three (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ u : Fin d → ℤ, c * R ≤ zdNorm u →
      |scaledGreen d R u - contGreen d (R⁻¹ • zdToEuc d u)| ≤ C / R ^ 2 := by
  obtain ⟨Cg, hg⟩ := bound_of_ne_zero (BallGreens.greenasymp_of_three hd)
  refine ⟨|Cg| / c ^ d, fun R hR u hu => ?_⟩
  have hcR : 0 < c * R := mul_pos hc hR
  have hn : 0 < zdNorm u := lt_of_lt_of_le hcR hu
  have h1 := hg u (ne_zero_of_zdNorm_pos hn)
  obtain ⟨k, hk⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hdR : (d : ℝ) = k + 2 := by rw [hk]; push_cast; ring
  have hd2 : d ≠ 2 := by omega
  have e1 : zdNorm u ^ (2 - (d : ℝ)) = (zdNorm u ^ k)⁻¹ := by
    rw [hdR, show (2 : ℝ) - (k + 2) = -(k : ℝ) by ring, Real.rpow_neg hn.le, Real.rpow_natCast]
  have e2 : zdNorm u ^ (-(d : ℝ)) = (zdNorm u ^ d)⁻¹ := by rw [Real.rpow_neg hn.le, Real.rpow_natCast]
  rw [e1, e2] at h1
  have hcont : contGreen d (R⁻¹ • zdToEuc d u) = greenConstAd d * (R ^ k * (zdNorm u ^ k)⁻¹) := by
    unfold contGreen
    rw [if_neg hd2, norm_inv_smul_zdToEuc hR, hdR, show (2 : ℝ) - (k + 2) = -(k : ℝ) by ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, inv_pow]
    field_simp
  have hsc : scaledGreen d R u = R ^ k * zdGreen d u := by
    rw [scaledGreen_of_ne_two hd2, show d - 2 = k by omega]
  rw [hsc, hcont]
  have hring : R ^ k * zdGreen d u - greenConstAd d * (R ^ k * (zdNorm u ^ k)⁻¹) =
      R ^ k * (zdGreen d u - greenConstAd d * (zdNorm u ^ k)⁻¹) := by ring
  rw [hring, abs_mul, abs_of_pos (pow_pos hR k)]
  calc R ^ k * |zdGreen d u - greenConstAd d * (zdNorm u ^ k)⁻¹| ≤ R ^ k * (Cg * (zdNorm u ^ d)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (pow_pos hR k).le
    _ ≤ R ^ k * (|Cg| * ((c * R) ^ d)⁻¹) := mul_le_mul_of_nonneg_left (bound_aux d hcR hu) (pow_pos hR k).le
    _ = |Cg| / c ^ d / R ^ 2 := by
        rw [hk]
        field_simp
        ring

/-- `eq:killed-green-scaling` (book lines 1362-1368): for each fixed `c > 0`, uniformly for `|u| ≥ cR`,
`g̃_R(u) = 𝒢_{ℝ^d}(u/R) + O(R⁻²)`, for every `R > 0`. The constant `C` depends only on `d` and `c`. -/
theorem scaledGreen_asymp (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ u : Fin d → ℤ, c * R ≤ zdNorm u →
      |scaledGreen d R u - contGreen d (R⁻¹ • zdToEuc d u)| ≤ C / R ^ 2 := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact scaledGreen_asymp_two hc
  · exact scaledGreen_asymp_ge_three h hc

/-! ### Step 3: the exit position (book lines 1423-1451) -/

/-- `eq:killed-green-exit` (book lines 1428-1438): for `x ∈ 𝔹^∙_{rR}` with `ξ = x/R`, `η = y/R`, `|η| ≤ r - 2ε` and
`|ξ - η| ≥ 2ε`, and every `R > 0`, `R^{d-2} 𝒢_{𝔹^∙_{rR}}(x, y) = 𝒢(ξ - η) - E_x 𝒢(X_τ/R - η) + O(R⁻²)`. The constant `C`
depends only on `d` and `ε`. The proof is the book's: `|v - y| ≥ |v| - |y| ≥ rR - (r - 2ε)R = 2εR` for
`v ∈ ∂𝔹^∙_{rR}` (`BallGreens.bdry_norm`), `|x - y| ≥ 2εR`, then `killedGreen_scaled`, `scaledGreen_asymp` with `c = 2ε` at
`x - y` and at every `v - y`, and `E_x` of a bound (`abs_zdExitExp_le`, `zdExitExp_sub`); `y ∈ 𝔹^∙_{rR}` is not
needed. -/
theorem exit_estimate (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ r R : ℝ, 0 < R → ∀ x y : Fin d → ℤ, x ∈ zdBall d (r * R) →
      ‖R⁻¹ • zdToEuc d y‖ ≤ r - 2 * ε → 2 * ε ≤ ‖R⁻¹ • zdToEuc d x - R⁻¹ • zdToEuc d y‖ →
      |R ^ (d - 2) * (zdKilledGreen d (zdBall d (r * R)) x y).toReal -
          (contGreen d (R⁻¹ • zdToEuc d x - R⁻¹ • zdToEuc d y) -
            zdExitExp d (zdBall d (r * R)) (fun v => contGreen d (R⁻¹ • zdToEuc d v - R⁻¹ • zdToEuc d y)) x)| ≤ C / R ^ 2 := by
  obtain ⟨C, hC⟩ := scaledGreen_asymp hd (c := 2 * ε) (by positivity)
  refine ⟨2 * C, fun r R hR x y hx hη hξη => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hr : 0 < r := by
    have := norm_nonneg (R⁻¹ • zdToEuc d y)
    linarith
  have hA : (zdBall d (r * R)).Finite := PolynomialGrowth.finite_zdBall _
  have hxA : x ∈ zdBall d (r * R) ∨ x ∈ (zd d).outerBoundary (zdBall d (r * R)) := Or.inl hx
  have h1 := killedGreen_scaled hd R hA hx y
  have hsub : ∀ w : Fin d → ℤ, R⁻¹ • zdToEuc d (w - y) = R⁻¹ • zdToEuc d w - R⁻¹ • zdToEuc d y := fun w => by
    rw [PolynomialGrowth.zdToEuc_sub, smul_sub]
  -- the bound at `x - y`
  have hxy : 2 * ε * R ≤ zdNorm (x - y) := by
    have h3 := norm_inv_smul_zdToEuc (d := d) hR (x - y)
    rw [hsub] at h3
    rw [h3] at hξη
    calc 2 * ε * R ≤ R⁻¹ * zdNorm (x - y) * R := by gcongr
      _ = zdNorm (x - y) := by field_simp
  have hA1 := hC R hR (x - y) hxy
  rw [hsub] at hA1
  -- the bound at every `v - y`, `v ∈ ∂𝔹^∙_{rR}`
  have hyn : zdNorm y ≤ R * (r - 2 * ε) := by
    rw [norm_inv_smul_zdToEuc hR] at hη
    calc zdNorm y = R * (R⁻¹ * zdNorm y) := by field_simp
      _ ≤ R * (r - 2 * ε) := mul_le_mul_of_nonneg_left hη hR.le
  have hbd : ∀ v ∈ (zd d).outerBoundary (zdBall d (r * R)),
      |scaledGreen d R (v - y) - contGreen d (R⁻¹ • zdToEuc d v - R⁻¹ • zdToEuc d y)| ≤ C / R ^ 2 := by
    intro v hv
    have hv1 := (BallGreens.bdry_norm _ (mul_pos hr hR) _ hv).1
    have h3 := norm_sub_norm_le (zdToEuc d v) (zdToEuc d y)
    rw [← PolynomialGrowth.zdToEuc_sub, PolynomialGrowth.norm_zdToEuc, PolynomialGrowth.norm_zdToEuc,
      PolynomialGrowth.norm_zdToEuc] at h3
    have hvy : 2 * ε * R ≤ zdNorm (v - y) := by nlinarith
    have h4 := hC R hR (v - y) hvy
    rwa [hsub] at h4
  -- `E_x` of the bound
  have hE := ExitExpectation.abs_zdExitExp_le hd1 (zdBall d (r * R)) hA
    (fun z => scaledGreen d R (z - y) - contGreen d (R⁻¹ • zdToEuc d z - R⁻¹ • zdToEuc d y)) (C / R ^ 2) hbd x hxA
  rw [ExitExpectation.zdExitExp_sub hd1 (zdBall d (r * R)) hA (fun z => scaledGreen d R (z - y))
    (fun z => contGreen d (R⁻¹ • zdToEuc d z - R⁻¹ • zdToEuc d y)) x hxA] at hE
  rw [h1]
  have a1 := abs_le.1 hA1
  have a2 := abs_le.1 hE
  have h2C : 2 * C / R ^ 2 = C / R ^ 2 + C / R ^ 2 := by ring
  rw [abs_le, h2C]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The replacement `𝒢(v/R - η) → h_η(v/R)` under `E_x` (book lines 1440-1451, `eq:killed-green-boundary`): for
`R⁻¹ ≤ ε`, `x ∈ 𝔹^∙_{rR}`, `|η| ≤ r - 2ε`, `|E_x 𝒢(X_τ/R - η) - E_x h_η(X_τ/R)| ≤ C/R`, with `C` depending only on `d`,
`r`, `ε`. For `v ∈ ∂𝔹^∙_{rR}` the point `z = v/R` has `r ≤ |z| < r + 1/R ≤ r + ε` (`BallGreens.bdry_norm`), so
`ImageGreen.boundary_error` gives `|𝒢(z - η) - h_η(z)| ≤ C_b (|z| - r) ≤ C_b/R`; then `E_x` of a bound. (The book's
`2C/R` is the sum of its two gradient bounds; `ImageGreen.boundary_error` has them in one constant.) -/
theorem exit_boundary_replace (hd : 2 ≤ d) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → R⁻¹ ≤ ε → ∀ x : Fin d → ℤ, x ∈ zdBall d (r * R) → ∀ η : EucSpace d, ‖η‖ ≤ r - 2 * ε →
      |zdExitExp d (zdBall d (r * R)) (fun v => contGreen d (R⁻¹ • zdToEuc d v - η)) x -
          zdExitExp d (zdBall d (r * R)) (fun v => ImageGreen.imageGreen d r η (R⁻¹ • zdToEuc d v)) x| ≤ C / R := by
  obtain ⟨Cb, hCb⟩ := ImageGreen.boundary_error hd hr hε
  refine ⟨|Cb|, fun R hR hRε x hx η hη => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hA : (zdBall d (r * R)).Finite := PolynomialGrowth.finite_zdBall _
  have hxA : x ∈ zdBall d (r * R) ∨ x ∈ (zd d).outerBoundary (zdBall d (r * R)) := Or.inl hx
  rw [← ExitExpectation.zdExitExp_sub hd1 (zdBall d (r * R)) hA (fun z => contGreen d (R⁻¹ • zdToEuc d z - η))
    (fun z => ImageGreen.imageGreen d r η (R⁻¹ • zdToEuc d z)) x hxA]
  refine ExitExpectation.abs_zdExitExp_le hd1 (zdBall d (r * R)) hA _ (|Cb| / R) (fun v hv => ?_) x hxA
  obtain ⟨hv1, hv2⟩ := BallGreens.bdry_norm _ (mul_pos hr hR) _ hv
  have hRinv : 0 < R⁻¹ := inv_pos.2 hR
  have hn := norm_inv_smul_zdToEuc (d := d) hR v
  have hz1 : r ≤ ‖R⁻¹ • zdToEuc d v‖ := by
    rw [hn]
    calc r = R⁻¹ * (r * R) := by field_simp
      _ ≤ R⁻¹ * zdNorm v := mul_le_mul_of_nonneg_left hv1 hRinv.le
  have hz2 : ‖R⁻¹ • zdToEuc d v‖ - r < R⁻¹ := by
    rw [hn]
    have : R⁻¹ * zdNorm v < R⁻¹ * (r * R + 1) := mul_lt_mul_of_pos_left hv2 hRinv
    have h5 : R⁻¹ * (r * R + 1) = r + R⁻¹ := by field_simp
    linarith
  have h6 := hCb η hη _ hz1 (by linarith)
  have h7 : Cb * (‖R⁻¹ • zdToEuc d v‖ - r) ≤ |Cb| * R⁻¹ :=
    calc Cb * (‖R⁻¹ • zdToEuc d v‖ - r) ≤ |Cb| * (‖R⁻¹ • zdToEuc d v‖ - r) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |Cb| * R⁻¹ := mul_le_mul_of_nonneg_left hz2.le (abs_nonneg _)
  rw [div_eq_mul_inv]
  exact h6.trans h7

end LaplacianGrowth.KilledGreenScaling
