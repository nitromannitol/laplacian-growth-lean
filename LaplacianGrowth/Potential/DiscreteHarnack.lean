import LaplacianGrowth.Potential.DiscreteHarnackBalls
import LaplacianGrowth.Potential.DiscreteHarnackBulk
import LaplacianGrowth.Potential.DiscreteDirichlet
import LaplacianGrowth.Potential.ExitDistribution
import LaplacianGrowth.Potential.BallGreenHarnack

/-!
# The discrete Harnack inequality

`l.discrete-harnack` (`chapter-discrete-potential-theory.tex`, pin `65beea4`, lemma lines 1523-1536, proof lines 1538-1626):
for each `d ≥ 2` there is `R₀(d) < ∞` such that, for every `z ∈ ℤ^d`, every `R ≥ R₀(d)` and every `h : 𝔹^∙(z, R) → ℝ_{≥0}`
that is discrete harmonic at every lattice point whose nearest neighbours all lie in `𝔹^∙(z, R)`,
`max_{𝔹^∙(z, R/2)} h ≤ 4^d min_{𝔹^∙(z, R/2)} h`.

This file assembles the parts of the proof:

* `ballGreen_harnack_bound`: `l.continuous-killed-green`(b) (`BallGreenContinuous.continuous_killed_green_right`) for the
  kernel `𝒢_U = BallGreenContinuous.ballGreen d r` of the family `h := ImageGreen.imageGreen d r` (lines 1546-1547 and 1572);
  it is the hypothesis `hH` of `bulk_green_comparison`.
* `discrete_harnack_zero`: the lemma at `z = 0` (lines 1539-1625), from `eq:harnack-bulk-green-comparison`
  (`bulk_green_comparison`, lines 1588-1595), the comparison on the shell (`green_comparison_shell`, lines 1597-1606),
  the exit distribution summed over the last step (`ExitDistribution.exitExp_eq_sum_killedGreen`, lines 1608-1615),
  `l.exitharmonic` with uniqueness for the Dirichlet problem (`eq_exitExp_of_harmonic`, lines 1617-1618), and the
  comparison of exit distributions summed against `h ≥ 0` (lines 1616-1624).
* `discrete_harnack`: the lemma at every `z` (line 1539, "by translation we may assume `z = 0`", `harnack_translate`).

The balls are `A = 𝔹^∙(0, 7R/8) = zdBall d (7 / 8 * R)` and `B = 𝔹^∙(0, 15R/16) = zdBall d (15 / 16 * R)` (lines 1540-1545);
the closure `S̄` of the book is `S ∪ (zd d).outerBoundary S` (line 41). The frozen statement is pointwise (`h x ≤ 4^d h y`
for all `x, y ∈ 𝔹^∙(z, R/2)`), which is the book's `max ≤ 4^d min` before "taking the maximum over `x` and the minimum
over `y`" (lines 1624-1625).

FILLs (the book states these without proof; marked in the docstrings): the instantiation of the family in
`l.continuous-killed-green`(b) (line 1572); the explicit `R₀ := R₁ ≥ 32` (lines 1539 and 1589-1590); `h` harmonic on `B` and
`h ≥ 0` on `∂B` from `B̄ ⊂ 𝔹^∙(0, R)` (lines 1548-1550 and 1624); `B` nonempty (lines 1617-1618); the reason why `q ∼ w ∈ ∂B`
forces `q ∉ A` (lines 1616-1617).
-/

open Set Metric

namespace LaplacianGrowth.DiscreteHarnack

variable {d : ℕ}

/-- `l.continuous-killed-green`(b) (lines 1572-1580 use it with `s = 1/2`, `t = 27/32`) for the kernel
`𝒢_U(ξ, p) = 𝒢(ξ - p) - h_p(ξ) = BallGreenContinuous.ballGreen d r ξ p` of the family `h := ImageGreen.imageGreen d r`, the
family that makes `𝒢_U` the kernel of `l.killed-green-convergence` (lines 1546-1547). The three hypotheses on the family
(continuous on `𝔹̄(0, r)`, harmonic in `𝔹(0, r)`, boundary values `𝒢(· - p)`) are `ImageGreen.imageGreen_continuousOn_closedBall`,
`ImageGreen.imageGreen_isHarmonicR_ball` and `ImageGreen.imageGreen_sphere`; the two sides are `ballGreen` by definition.
This is the hypothesis `hH` of `bulk_green_comparison`. FILL: the book applies (b) to `𝒢_U` (line 1572) without naming the
family; the instantiation `h := ImageGreen.imageGreen d r` and its three hypotheses are this lemma. -/
theorem ballGreen_harnack_bound (hd : 2 ≤ d) {s t r : ℝ} (hs : 0 < s) (hst : s < t) (htr : t < r) {p : EucSpace d}
    (hp : p ∈ ball (0 : EucSpace d) r) (htp : t ≤ ‖p‖) {ξ η : EucSpace d} (hξ : ξ ∈ closedBall (0 : EucSpace d) s)
    (hη : η ∈ closedBall (0 : EucSpace d) s) :
    BallGreenContinuous.ballGreen d r ξ p ≤ ((t + s) / (t - s)) ^ d * BallGreenContinuous.ballGreen d r η p := by
  have hr : 0 < r := hs.trans (hst.trans htr)
  exact BallGreenContinuous.continuous_killed_green_right d hd r hr (ImageGreen.imageGreen d r)
    (fun y hy => ⟨ImageGreen.imageGreen_continuousOn_closedBall hr (mem_ball_zero_iff.1 hy),
      ImageGreen.imageGreen_isHarmonicR_ball hr (mem_ball_zero_iff.1 hy),
      fun x hx => ImageGreen.imageGreen_sphere hr y (mem_sphere_zero_iff_norm.1 hx)⟩)
    s t hs hst htr p hp htp ξ hξ η hη

open scoped Classical in
/-- `l.discrete-harnack` at `z = 0` (proof lines 1539-1625). `R₀ := R₁` is the threshold of
`eq:harnack-bulk-green-comparison` (`bulk_green_comparison`, "for all sufficiently large `R`", lines 1589-1590), with `R₁ ≥ 32`
("Let `R ≥ 32`", line 1539); FILL: the book does not name `R₀(d)`.
The threshold of 1589 is chosen first, as the statement's `R₀(d)` (the order of quantifiers of the statement); it
depends only on `d`, as printed.
The printed `R ≥ 32` (line 1539) is part of the max that defines it (`bulk_green_comparison`:
`R₁ = max 32 (max R₀' (...))`, so `R₁ ≥ 32`). For `R ≥ R₀` and `x, y ∈ 𝔹^∙(0, R/2)`:
* lines 1548-1550: `Ā ⊂ B` (`closure_A_subset_B`) and `B̄ ⊂ 𝔹^∙(0, R)` (`closure_B_subset_ball`), so `h` is discrete harmonic
  on `B` (FILL: every neighbour of a point of `B` lies in `B̄`), and `h ≥ 0` on `∂B` (FILL: `∂B ⊂ B̄ ⊂ 𝔹^∙(0, R)`; used at
  line 1624); `x, y ∈ A` (`half_subset_A`);
* lines 1566-1595: for `q ∈ A` with a neighbour outside `A`, `27/32 ≤ |q|/R < 7/8` (`shell_norm_bounds`), so
  `eq:harnack-bulk-green-comparison` gives `𝒢_B(x, q) ≤ 4^d 𝒢_B(y, q)`;
* lines 1597-1606: `φ ≥ 0` on `B ∖ A` (`green_comparison_shell`), that is `𝒢_B(x, q) ≤ 4^d 𝒢_B(y, q)` for `q ∈ B ∖ A`;
* lines 1608-1615: `μ_u(w) = ∑_{q ∈ B, q ∼ w} 𝒢_B(u, q)`; with the equality in the display at line 1620,
  `E_u h(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) h(w)` (`ExitDistribution.exitExp_eq_sum_killedGreen`);
* lines 1616-1617: "Since `Ā ⊂ B`", every `q` in this sum lies in `B ∖ A` (FILL: `q ∈ A` and `q ∼ w` would put
  `w ∈ Ā ⊂ B`, but `w ∈ ∂B` is not in `B`), so `μ_x(w) ≤ 4^d μ_y(w)`;
* lines 1617-1618: by `l.exitharmonic` and uniqueness for the Dirichlet problem, `h(u) = E_u h(X_{τ_{∂B}})` for `u ∈ B`
  (`eq_exitExp_of_harmonic`; FILL: `B` is finite and nonempty, as it contains `x`);
* lines 1619-1624: `h(x) = ∑_{w ∈ ∂B} μ_x(w) h(w) ≤ 4^d ∑_{w ∈ ∂B} μ_y(w) h(w) = 4^d h(y)`, since `h ≥ 0` on `∂B`.

The statement is pointwise in `x` and `y`, so "taking the maximum over `x` and the minimum over `y`" (lines 1624-1625) is not
needed. -/
theorem discrete_harnack_zero (hd : 2 ≤ d) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ, (∀ y ∈ zdBall d R, 0 ≤ h y) →
      (∀ y ∈ zdBall d R, (∀ w, (zd d).Adj y w → w ∈ zdBall d R) → (zd d).laplacian h y = 0) →
        ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2), h x ≤ 4 ^ d * h y := by
  have hd1 : 1 ≤ d := by omega
  -- `eq:harnack-bulk-green-comparison` for all sufficiently large `R` (lines 1572-1595)
  obtain ⟨R₁, hR₁32, hR₁⟩ := bulk_green_comparison hd
    (fun hs hst htr => ballGreen_harnack_bound hd hs hst htr)
  refine ⟨R₁, fun R hR h hpos hharm x hx y hy => ?_⟩
  have hR32 : 32 ≤ R := hR₁32.trans hR
  have hR0 : 0 < R := by linarith
  -- the balls `A`, `B` and the closures `Ā ⊂ B`, `B̄ ⊂ 𝔹^∙(0, R)` (lines 1539-1550)
  set A : Set (Fin d → ℤ) := zdBall d (7 / 8 * R) with hAdef
  set B : Set (Fin d → ℤ) := zdBall d (15 / 16 * R) with hBdef
  have hAB : A ∪ (zd d).outerBoundary A ⊆ B := closure_A_subset_B hR32
  have hBR : B ∪ (zd d).outerBoundary B ⊆ zdBall d R := closure_B_subset_ball hR32
  have hxA : x ∈ A := half_subset_A hR0 hx
  have hyA : y ∈ A := half_subset_A hR0 hy
  have hxB : x ∈ B := hAB (Or.inl hxA)
  have hyB : y ∈ B := hAB (Or.inl hyA)
  have hBfin : B.Finite := PolynomialGrowth.finite_zdBall _
  -- `h` is discrete harmonic on `B` (lines 1548-1550)
  have hhB : ∀ u ∈ B, (zd d).laplacian h u = 0 := by
    intro u hu
    refine hharm u (hBR (Or.inl hu)) fun w hw => hBR ?_
    by_cases hwB : w ∈ B
    · exact Or.inl hwB
    · exact Or.inr ⟨hwB, u, hu, hw⟩
  -- `h ≥ 0` on `∂B` (line 1624)
  have hposB : ∀ w ∈ (zd d).outerBoundary B, 0 ≤ h w := fun w hw => hpos w (hBR (Or.inr hw))
  -- `eq:harnack-bulk-green-comparison` at the sites of `A` with a neighbour outside `A` (lines 1566-1595)
  have hbulk : ∀ q ∈ A, (∃ w, (zd d).Adj q w ∧ w ∉ A) →
      (zdKilledGreen d B x q).toReal ≤ 4 ^ d * (zdKilledGreen d B y q).toReal :=
    fun q hq hnb => hR₁ R hR x hx y hy q (shell_norm_bounds hR32 hq hnb) hq
  -- `φ ≥ 0` on `B ∖ A` (lines 1597-1606)
  have hshell := green_comparison_shell hd1 hR32 hxA hyA hbulk
  -- `h(u) = E_u h(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) h(w)` for `u ∈ B` (lines 1608-1620)
  have hrep : ∀ u ∈ B, h u = ∑ w ∈ (BallExit.outerBoundary_finite B hBfin).toFinset,
      (∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B u q).toReal) * h w := fun u hu =>
    (eq_exitExp_of_harmonic hd1 B hBfin ⟨x, hxB⟩ h hhB u (Or.inl hu)).trans
      (ExitDistribution.exitExp_eq_sum_killedGreen hd1 B hBfin hu h)
  rw [hrep x hxB, hrep y hyB, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw' : w ∈ (zd d).outerBoundary B := (Set.Finite.mem_toFinset _).1 hw
  -- `μ_x(w) ≤ 4^d μ_y(w)`: every `q ∈ B` with `q ∼ w` lies in `B ∖ A`, since `Ā ⊂ B` (lines 1616-1617)
  have hμ : ∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B x q).toReal ≤
      4 ^ d * ∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B y q).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hqB, hqw⟩ := Finset.mem_filter.1 hq
    refine hshell q ⟨(Set.Finite.mem_toFinset _).1 hqB, fun hqA => hw'.1 (hAB ?_)⟩
    by_cases hwA : w ∈ A
    · exact Or.inl hwA
    · exact Or.inr ⟨hwA, q, hqA, hqw⟩
  -- summed against `h(w) ≥ 0` (lines 1619-1624)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hμ (hposB w hw')

/-- `l.discrete-harnack` (lemma lines 1523-1536, proof lines 1538-1626), the body of the frozen
`Statement.l_discrete_harnack`: for `d ≥ 2` there is `R₀` such that for every `z ∈ ℤ^d`, every `R ≥ R₀` and every `h` that
is nonnegative on `𝔹^∙(z, R)` and discrete harmonic at every point of `𝔹^∙(z, R)` whose neighbours all lie in `𝔹^∙(z, R)`,
`h(x) ≤ 4^d h(y)` for all `x, y ∈ 𝔹^∙(z, R/2)`. "By translation we may assume `z = 0`" (line 1539): `harnack_translate`
applied to `discrete_harnack_zero`. -/
theorem discrete_harnack (d : ℕ) (hd : 2 ≤ d) :
    ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ 4 ^ d * h y :=
  harnack_translate (discrete_harnack_zero hd)

end LaplacianGrowth.DiscreteHarnack
