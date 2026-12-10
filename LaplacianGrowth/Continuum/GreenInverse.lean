import LaplacianGrowth.Continuum.PotentialRegularity
import LaplacianGrowth.Continuum.SuperharmonicPotential
import LaplacianGrowth.Continuum.BallPotential
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Potential.LaplacianRadial

/-!
# The Green function as the inverse of the Laplacian (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Theorem `t.greenisinverse` (statement lines 1172-1181, proof lines 1182-1201): for `d ≥ 2` and `σ` continuous with compact
support, if `𝒢σ` is `C²`, then `Δ(𝒢σ) = -σ` (`eq:gisinverselap`). Corollary `c.otherorder` (statement lines 1240-1243,
proof lines 1246-1249): `𝒢(Δψ) = -ψ` for `ψ` of class `C²` with compact support. Corollary `c.otherorder.dist` (statement
lines 1261-1269, proof lines 1271-1278): `∫ (𝒢σ) Δψ = -∫ σψ` for `σ` bounded, measurable, with compact support. The
potential `𝒢σ` is the library's `contPotential d σ`. The proofs are the book's, in the book's order. Map of the Lean names to
the book (FILL = a step the book leaves to the reader):

* Lines 1183-1185, "Fix `z`. Given `ε > 0`, choose `δ > 0` so that `|σ - σ(z)| ≤ ε` on `𝔹(z, δ)`, and let
  `q = 𝒢1_{𝔹(z, δ)}`": inside `euclLaplacian_contPotential_eq_neg`.
* Lines 1186-1187, "By `l.potentialofaball` (translated to `z`), `q` is `C²` and `Δq = -1` in `𝔹(z, δ)`":
  `exists_contPotential_ball_eq` (Lemma `l.potentialofaball` for a ball about `z`, `BallPotential.contPotential_ball_of_three_le`
  and `BallPotential.contPotential_ball_two`: in `𝔹(z, δ)`, `q(y) = A - |y - z|²/(2d)`), `contDiffAt_contPotential_ball` and
  `euclLaplacian_contPotential_ball`. FILL: the quadratic `y ↦ A - |y - z|²/(2d)` is smooth with Laplacian `-1`
  (`contDiff_quadratic`, `euclLaplacian_quadratic`, from the Laplacian of a function of `|y - z|²`,
  `LaplacianRadial.euclLaplacian_comp_sq`), and `q` agrees with it near every point of the open ball.
* Lines 1188-1193, "The functions `𝒢σ - (σ(z) - ε) q` and `(σ(z) + ε) q - 𝒢σ` are potentials of functions that are
  nonnegative on `𝔹(z, δ)`": both are `a 𝒢σ + b q = 𝒢(aσ + b 1_{𝔹(z, δ)})`, with `(a, b) = (1, -(σ(z) - ε))` and
  `(a, b) = (-1, σ(z) + ε)`; FILL: the linearity of the potential, `contPotential_mul_add_mul`.
* Lines 1193-1194, "so they are superharmonic there by `l.superharmonicpotential`(a)":
  `SuperharmonicPotential.isSuperharmonicOn_contPotential`, inside `mul_euclLaplacian_contPotential_sub_le`.
* Lines 1194-1195, "Since they are also `C²` there, their Laplacians are nonpositive by `l.equivalentdefs`":
  `laplacian_nonpos_of_isSuperharmonicOn`, and `mul_euclLaplacian_contPotential_sub_le`
  (`a Δ𝒢σ(z) - b ≤ 0`; FILL: the linearity of the Laplacian, `euclLaplacian_mul_add_mul`).
* Lines 1196-1200, "which gives `-σ(z) - ε ≤ Δ𝒢σ(z) ≤ -σ(z) + ε`. Since `ε` was arbitrary, we conclude that
  `Δ𝒢σ(z) = -σ(z)`": `euclLaplacian_contPotential_eq_neg` (`t.greenisinverse`).
* Lines 1247-1248 (`c.otherorder`), "By Lemma `l.potential-regularity`(b), `𝒢ψ` is `C²` and `Δ𝒢ψ = 𝒢(Δψ)`. By Theorem
  `t.greenisinverse`, the left side equals `-ψ`": `contPotential_euclLaplacian`.
* Lines 1272-1277 (`c.otherorder.dist`), "By Fubini's theorem, `∫ (∫ 𝒢(x - y) σ(y) dy) Δψ(x) dx = ∫ 𝒢(Δψ)(y) σ(y) dy`.
  Now use Corollary `c.otherorder`": `integral_contPotential_mul_euclLaplacian`. FILL: the integrability of
  `(x, y) ↦ Δψ(x) σ(y) 𝒢(x - y)` (Fubini's theorem applies: `SuperharmonicPotential.integrable_prod_mul_contGreen_sub` on
  `𝔹(0, L) × ℝ^d`, `Δψ` bounded and vanishing off `𝔹(0, L)`), and `𝒢(x - y) = 𝒢(y - x)`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.GreenInverse

variable {d : ℕ}

/-! ### The potential `q` of a ball (lines 1185-1187) -/

section Ball

/-- FILL (line 1187): the quadratic `y ↦ A - |y - z|²/(2d)` is smooth. -/
theorem contDiff_quadratic (A : ℝ) (z : EucSpace d) :
    ContDiff ℝ 2 (fun y : EucSpace d => A - ‖y - z‖ ^ 2 / (2 * (d : ℝ))) :=
  contDiff_const.sub (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)

/-- FILL (line 1187): `Δ(A - |y - z|²/(2d)) = -1`, from the Laplacian `4 s f''(s) + 2 d f'(s)` of `y ↦ f(|y - z|²)`
(`LaplacianRadial.euclLaplacian_comp_sq`) with `f(s) = A - s/(2d)`. -/
theorem euclLaplacian_quadratic (hd : 1 ≤ d) (A : ℝ) (z y : EucSpace d) :
    euclLaplacian d (fun x : EucSpace d => A - ‖x - z‖ ^ 2 / (2 * (d : ℝ))) y = -1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf : ContDiffOn ℝ 2 (fun s : ℝ => A - s / (2 * (d : ℝ))) univ :=
    (contDiff_const.sub (contDiff_id.div_const _)).contDiffOn
  have h := LaplacianRadial.euclLaplacian_comp_sq isOpen_univ hf z y (mem_univ _)
  have hder : ∀ s, HasDerivAt (fun s : ℝ => A - s / (2 * (d : ℝ))) (-(1 / (2 * (d : ℝ)))) s := fun s => by
    simpa using ((hasDerivAt_id s).div_const (2 * (d : ℝ))).const_sub A
  have h1 : deriv (fun s : ℝ => A - s / (2 * (d : ℝ))) = fun _ => -(1 / (2 * (d : ℝ))) :=
    funext fun s => (hder s).deriv
  rw [h1, deriv_const, mul_zero, zero_add] at h
  rw [h]
  field_simp

/-- Line 1186, "By `l.potentialofaball` (translated to `z`)": for `d ≥ 2` and `δ > 0`, there is a constant `A` with
`q(y) = 𝒢1_{𝔹(z, δ)}(y) = A - |y - z|²/(2d)` for `y ∈ 𝔹(z, δ)` (`eq:ballpotential`, `eq:ballpotentialdim2` inside the ball:
`A = δ²/(2(d-2))` for `d ≥ 3`, `A = (δ²/4)(1 - 2 log δ)` for `d = 2`). -/
theorem exists_contPotential_ball_eq (hd : 2 ≤ d) (z : EucSpace d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ y ∈ ball z δ,
      contPotential d ((ball z δ).indicator fun _ => (1 : ℝ)) y = A - ‖y - z‖ ^ 2 / (2 * (d : ℝ)) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · refine ⟨δ ^ 2 / 4 * (1 - 2 * Real.log δ), fun y hy => ?_⟩
    have hy' : ‖y - z‖ < δ := by rwa [mem_ball, dist_eq_norm] at hy
    rw [BallPotential.contPotential_ball_two hδ z y, if_pos hy']
    norm_num
  · refine ⟨δ ^ 2 / (2 * ((d : ℝ) - 2)), fun y hy => ?_⟩
    have hy' : ‖y - z‖ < δ := by rwa [mem_ball, dist_eq_norm] at hy
    rw [BallPotential.contPotential_ball_of_three_le h3 hδ z y, if_pos hy']

/-- Near every point of `𝔹(z, δ)`, `q` is the quadratic of `exists_contPotential_ball_eq` (the ball is open). -/
theorem exists_eventuallyEq_contPotential_ball (hd : 2 ≤ d) (z : EucSpace d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ y ∈ ball z δ, contPotential d ((ball z δ).indicator fun _ => (1 : ℝ)) =ᶠ[𝓝 y]
      fun x => A - ‖x - z‖ ^ 2 / (2 * (d : ℝ)) := by
  obtain ⟨A, hA⟩ := exists_contPotential_ball_eq hd z hδ
  exact ⟨A, fun y hy => Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hA⟩

/-- Line 1187, "`q` is `C²` ... in `𝔹(z, δ)`". -/
theorem contDiffAt_contPotential_ball (hd : 2 ≤ d) (z : EucSpace d) {δ : ℝ} (hδ : 0 < δ) {y : EucSpace d}
    (hy : y ∈ ball z δ) : ContDiffAt ℝ 2 (contPotential d ((ball z δ).indicator fun _ => (1 : ℝ))) y := by
  obtain ⟨A, hA⟩ := exists_eventuallyEq_contPotential_ball hd z hδ
  exact (contDiff_quadratic A z).contDiffAt.congr_of_eventuallyEq (hA y hy)

/-- Line 1187, "`Δq = -1` in `𝔹(z, δ)`". -/
theorem euclLaplacian_contPotential_ball (hd : 2 ≤ d) (z : EucSpace d) {δ : ℝ} (hδ : 0 < δ) {y : EucSpace d}
    (hy : y ∈ ball z δ) : euclLaplacian d (contPotential d ((ball z δ).indicator fun _ => (1 : ℝ))) y = -1 := by
  obtain ⟨A, hA⟩ := exists_eventuallyEq_contPotential_ball hd z hδ
  have h : euclLaplacian d (contPotential d ((ball z δ).indicator fun _ => (1 : ℝ))) y =
      euclLaplacian d (fun x : EucSpace d => A - ‖x - z‖ ^ 2 / (2 * (d : ℝ))) y := by
    unfold euclLaplacian
    rw [((hA y hy).iteratedFDeriv ℝ 2).eq_of_nhds]
  rw [h, euclLaplacian_quadratic (by omega) A z y]

end Ball

/-! ### Linearity (FILL, lines 1188-1195) -/

section Linear

/-- FILL (lines 1188-1193, "are potentials of functions"): `𝒢(aσ + bτ) = a 𝒢σ + b 𝒢τ` for `σ`, `τ` bounded, measurable,
with compact support (both integrals exist, `GreenIntegrable.integrable_mul_contGreen_sub_of_hasCompactSupport`). -/
theorem contPotential_mul_add_mul (hd : 2 ≤ d) {σ τ : EucSpace d → ℝ} {M N : ℝ} (hσ : Measurable σ)
    (hMσ : ∀ y, |σ y| ≤ M) (hcσ : HasCompactSupport σ) (hτ : Measurable τ) (hMτ : ∀ y, |τ y| ≤ N)
    (hcτ : HasCompactSupport τ) (a b : ℝ) (x : EucSpace d) :
    contPotential d (fun y => a * σ y + b * τ y) x = a * contPotential d σ x + b * contPotential d τ x := by
  simp only [SuperharmonicPotential.contPotential_eq_integral]
  have h1 := GreenIntegrable.integrable_mul_contGreen_sub_of_hasCompactSupport hd hσ hMσ hcσ x
  have h2 := GreenIntegrable.integrable_mul_contGreen_sub_of_hasCompactSupport hd hτ hMτ hcτ x
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  congr 1
  funext y
  ring

/-- FILL (lines 1194-1199): `Δ(a u + b v) = a Δu + b Δv` at a point where `u` and `v` are `C²`. -/
theorem euclLaplacian_mul_add_mul {u v : EucSpace d → ℝ} {x : EucSpace d} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (a b : ℝ) :
    euclLaplacian d (fun y => a * u y + b * v y) x = a * euclLaplacian d u x + b * euclLaplacian d v x := by
  have h : (fun y => a * u y + b * v y) = a • u + b • v := rfl
  have hau : ContDiffAt ℝ 2 (a • u) x := hu.const_smul a
  have hbv : ContDiffAt ℝ 2 (b • v) x := hv.const_smul b
  simp only [euclLaplacian, h]
  rw [iteratedFDeriv_add_apply hau hbv, iteratedFDeriv_const_smul_apply hu, iteratedFDeriv_const_smul_apply hv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

end Linear

/-! ### `t.greenisinverse` (lines 1182-1201) -/

section Inverse

variable {σ : EucSpace d → ℝ}

/-- Book lines 1188-1197: for `σ` continuous with compact support, `𝒢σ` of class `C²`, `δ > 0` and reals `a`, `b` with
`aσ + b ≥ 0` on `𝔹(z, δ)`, the comparison function `a 𝒢σ + b q` (`q = 𝒢1_{𝔹(z, δ)}`) is the potential `𝒢(aσ + b 1_{𝔹(z, δ)})`
(`contPotential_mul_add_mul`) of a function nonnegative on `𝔹(z, δ)`, hence superharmonic there by
`l.superharmonicpotential`(a); it is `C²` there (`contDiffAt_contPotential_ball`), so its Laplacian is nonpositive by
`l.equivalentdefs`; at `z`, with `Δq(z) = -1`, this reads `a Δ𝒢σ(z) - b ≤ 0`. The book's two functions are
`(a, b) = (1, -(σ(z) - ε))` and `(a, b) = (-1, σ(z) + ε)`. -/
theorem mul_euclLaplacian_contPotential_sub_le (hd : 2 ≤ d) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hG : ContDiff ℝ 2 (contPotential d σ)) {z : EucSpace d} {δ : ℝ} (hδ : 0 < δ) (a b : ℝ)
    (hnn : ∀ y ∈ ball z δ, 0 ≤ a * σ y + b) :
    a * euclLaplacian d (contPotential d σ) z - b ≤ 0 := by
  obtain ⟨Mσ, hMσ⟩ := hc.exists_bound_of_continuous hσ
  have hιm : Measurable ((ball z δ).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_ball
  have hιM : ∀ y, |(ball z δ).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
    by_cases hy : y ∈ ball z δ <;> simp [hy]
  have hιc : HasCompactSupport ((ball z δ).indicator fun _ => (1 : ℝ)) :=
    HasCompactSupport.intro (isCompact_closedBall z δ) fun y hy =>
      indicator_of_notMem (fun h => hy (ball_subset_closedBall h)) _
  have hσM : ∀ y, |σ y| ≤ Mσ := fun y => by simpa only [Real.norm_eq_abs] using hMσ y
  -- the comparison function is the potential of `τ = aσ + b 1_{𝔹(z, δ)}`
  have hτm : Measurable fun y => a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y :=
    (hσ.measurable.const_mul a).add (hιm.const_mul b)
  have hτM : ∀ y, |a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y| ≤ |a| * Mσ + |b| * 1 := fun y => by
    calc |a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y|
        ≤ |a * σ y| + |b * (ball z δ).indicator (fun _ => (1 : ℝ)) y| := abs_add_le _ _
      _ = |a| * |σ y| + |b| * |(ball z δ).indicator (fun _ => (1 : ℝ)) y| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * Mσ + |b| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hσM y) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (hιM y) (abs_nonneg b))
  have hτc : HasCompactSupport fun y => a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y :=
    (hc.mul_left (f := fun _ => a)).add (hιc.mul_left (f := fun _ => b))
  have hlin : ∀ y, contPotential d (fun y => a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y) y =
      a * contPotential d σ y + b * contPotential d ((ball z δ).indicator fun _ => (1 : ℝ)) y :=
    contPotential_mul_add_mul hd hσ.measurable hσM hc hιm hιM hιc a b
  -- nonnegative on `𝔹(z, δ)`, so superharmonic there (`l.superharmonicpotential`(a))
  have hτB : ∀ y ∈ ball z δ, 0 ≤ a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y := fun y hy => by
    rw [indicator_of_mem hy, mul_one]
    exact hnn y hy
  have hsup := SuperharmonicPotential.isSuperharmonicOn_contPotential hd hτm hτM hτc isOpen_ball hτB
  -- `C²` in `𝔹(z, δ)`, so `Δ ≤ 0` there (`l.equivalentdefs`)
  have hCat : ∀ y ∈ ball z δ, ContDiffAt ℝ 2
      (contPotential d (fun y => a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y)) y := fun y hy =>
    ((contDiffAt_const.mul hG.contDiffAt).add
      (contDiffAt_const.mul (contDiffAt_contPotential_ball hd z hδ hy))).congr_of_eventuallyEq
      (Eventually.of_forall hlin)
  have hΔ := laplacian_nonpos_of_isSuperharmonicOn (by omega) isOpen_ball
    (fun y hy => (hCat y hy).contDiffWithinAt) hsup z (mem_ball_self hδ)
  -- at `z`: `Δ(a 𝒢σ + b q)(z) = a Δ𝒢σ(z) - b`
  have hfun : contPotential d (fun y => a * σ y + b * (ball z δ).indicator (fun _ => (1 : ℝ)) y) =
      fun y => a * contPotential d σ y + b * contPotential d ((ball z δ).indicator fun _ => (1 : ℝ)) y :=
    funext hlin
  rw [hfun, euclLaplacian_mul_add_mul hG.contDiffAt (contDiffAt_contPotential_ball hd z hδ (mem_ball_self hδ)),
    euclLaplacian_contPotential_ball hd z hδ (mem_ball_self hδ)] at hΔ
  linarith

/-- `t.greenisinverse` (book lines 1172-1201, `eq:gisinverselap`): for `d ≥ 2` and `σ` continuous with compact support, if
`𝒢σ` is `C²`, then `Δ(𝒢σ) = -σ`. Fix `z` and `ε > 0`, choose `δ > 0` with `|σ - σ(z)| ≤ ε` on `𝔹(z, δ)` (lines 1183-1185);
`mul_euclLaplacian_contPotential_sub_le` for `𝒢σ - (σ(z) - ε) q` and `(σ(z) + ε) q - 𝒢σ` gives
`-σ(z) - ε ≤ Δ𝒢σ(z) ≤ -σ(z) + ε` (lines 1196-1199), and `ε` is arbitrary (line 1200). -/
theorem euclLaplacian_contPotential_eq_neg (hd : 2 ≤ d) (hσ : Continuous σ) (hc : HasCompactSupport σ)
    (hG : ContDiff ℝ 2 (contPotential d σ)) (z : EucSpace d) :
    euclLaplacian d (contPotential d σ) z = -σ z := by
  have key : ∀ ε > 0, -σ z - ε ≤ euclLaplacian d (contPotential d σ) z ∧
      euclLaplacian d (contPotential d σ) z ≤ -σ z + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδσ⟩ := Metric.continuousAt_iff.1 hσ.continuousAt ε hε
    have hclose : ∀ y ∈ ball z δ, |σ y - σ z| < ε := fun y hy => by
      have h := hδσ hy
      rwa [Real.dist_eq] at h
    have h1 := mul_euclLaplacian_contPotential_sub_le hd hσ hc hG hδ 1 (-(σ z - ε)) fun y hy => by
      have h := abs_lt.1 (hclose y hy)
      linarith
    have h2 := mul_euclLaplacian_contPotential_sub_le hd hσ hc hG hδ (-1) (σ z + ε) fun y hy => by
      have h := abs_lt.1 (hclose y hy)
      linarith
    constructor <;> linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · linarith [(key ε hε).2]
  · linarith [(key ε hε).1]

end Inverse

/-! ### `c.otherorder` (lines 1246-1249) -/

/-- `c.otherorder` (book lines 1240-1249): for `d ≥ 2` and `ψ` of class `C²` with compact support, `𝒢(Δψ) = -ψ`. By
`l.potential-regularity`(b), `𝒢ψ` is `C²` and `Δ𝒢ψ = 𝒢(Δψ)` (`PotentialRegularity.contDiff_contPotential`,
`PotentialRegularity.euclLaplacian_contPotential`); by `t.greenisinverse` (`euclLaplacian_contPotential_eq_neg`), the
left side `Δ𝒢ψ` equals `-ψ`. -/
theorem contPotential_euclLaplacian (hd : 2 ≤ d) {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (x : EucSpace d) : contPotential d (euclLaplacian d ψ) x = -ψ x := by
  rw [← PotentialRegularity.euclLaplacian_contPotential hd hψ hc x]
  exact euclLaplacian_contPotential_eq_neg hd hψ.continuous hc (PotentialRegularity.contDiff_contPotential hd hψ hc) x

/-! ### `c.otherorder.dist` (lines 1271-1278) -/

/-- FILL (line 1272, the hypotheses of Fubini's theorem): for `ψ` of class `C²` with compact support, `Δψ` is continuous
(`continuousOn_euclLaplacian`, `Continuum/EquivalentDefs.lean`) and vanishes off the support of `ψ`
(`DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport`). -/
theorem continuous_euclLaplacian_and_hasCompactSupport {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) : Continuous (euclLaplacian d ψ) ∧ HasCompactSupport (euclLaplacian d ψ) :=
  ⟨continuousOn_univ.1 (continuousOn_euclLaplacian isOpen_univ hψ.contDiffOn),
    hc.mono' fun x hx => by
      by_contra h
      exact hx (DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport h)⟩

/-- `c.otherorder.dist` (book lines 1261-1278): for `d ≥ 2`, `σ` bounded, measurable, with compact support, and `ψ` of class
`C²` with compact support, `∫ (𝒢σ) Δψ = -∫ σψ`. By Fubini's theorem (lines 1272-1276),
`∫ (∫ 𝒢(x - y) σ(y) dy) Δψ(x) dx = ∫ 𝒢(Δψ)(y) σ(y) dy` (FILL: `Δψ` vanishes off a ball `𝔹(0, L)`, the integrand is
integrable on `𝔹(0, L) × ℝ^d` by `SuperharmonicPotential.integrable_prod_mul_contGreen_sub` and the boundedness of `Δψ`,
and `𝒢(x - y) = 𝒢(y - x)`); then `𝒢(Δψ) = -ψ` by `c.otherorder` (`contPotential_euclLaplacian`, line 1277). -/
theorem integral_contPotential_mul_euclLaplacian (hd : 2 ≤ d) {σ : EucSpace d → ℝ} (hσ : Measurable σ) {M : ℝ}
    (hM : ∀ y, |σ y| ≤ M) (hc : HasCompactSupport σ) {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, contPotential d σ x * euclLaplacian d ψ x = -∫ x, σ x * ψ x := by
  obtain ⟨L, hL⟩ := GreenIntegrable.exists_notMem_ball_eq_zero hc
  obtain ⟨hφ, hφc⟩ := continuous_euclLaplacian_and_hasCompactSupport hψ hψc
  obtain ⟨Lφ, hLφ⟩ := GreenIntegrable.exists_notMem_ball_eq_zero hφc
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ
  -- Fubini's theorem applies (FILL)
  have hF : Integrable (Function.uncurry fun x y : EucSpace d =>
      euclLaplacian d ψ x * (σ y * contGreen d (x - y))) ((volume.restrict (ball 0 Lφ)).prod volume) :=
    (SuperharmonicPotential.integrable_prod_mul_contGreen_sub hd hσ hM hL 0 Lφ).bdd_mul
      (hφ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hMφ p.1)
  calc ∫ x, contPotential d σ x * euclLaplacian d ψ x
      = ∫ x in ball 0 Lφ, contPotential d σ x * euclLaplacian d ψ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hLφ x hx, mul_zero]).symm
    _ = ∫ x in ball 0 Lφ, ∫ y, euclLaplacian d ψ x * (σ y * contGreen d (x - y)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [SuperharmonicPotential.contPotential_eq_integral, mul_comm, ← integral_const_mul]
    _ = ∫ y, ∫ x in ball 0 Lφ, euclLaplacian d ψ x * (σ y * contGreen d (x - y)) := integral_integral_swap hF
    _ = ∫ y, σ y * contPotential d (euclLaplacian d ψ) y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have h0 : ∀ x, x ∉ ball (0 : EucSpace d) Lφ →
            σ y * (contGreen d (y - x) * euclLaplacian d ψ x) = 0 := fun x hx => by
          rw [hLφ x hx, mul_zero, mul_zero]
        rw [contPotential_apply, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        rw [Continuum.DiscontinuousExample.contGreen_sub_comm x y]
        ring
    _ = ∫ y, σ y * -ψ y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [contPotential_euclLaplacian hd hψ hψc]
    _ = -∫ x, σ x * ψ x := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        ring

end LaplacianGrowth.Continuum.GreenInverse
