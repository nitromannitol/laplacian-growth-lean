import LaplacianGrowth.Potential.FiniteMaximum
import LaplacianGrowth.Lattice.Properties
import LaplacianGrowth.Potential.OptionalStopping
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.DiagonalPotential
import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Potential.Taylor
import LaplacianGrowth.Potential.DirichletConvergence
import LaplacianGrowth.Potential.PolynomialGrowth
import LaplacianGrowth.Potential.SlicedBall
import LaplacianGrowth.Potential.ReflectionCouplingProof
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.DiscreteHarmonicPoly
import LaplacianGrowth.Potential.PolynomialDimension
import LaplacianGrowth.Potential.GreenAsymptotics
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.KilledGreenConvergence
import LaplacianGrowth.Potential.BallGreenHarnack
import LaplacianGrowth.Potential.DiscreteHarnack
import LaplacianGrowth.Book.Statements.DiscretePotential

/-!
# `chapter-discrete-potential-theory.tex`

Book statements, proved from the library (`LaplacianGrowth.Potential.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.finite-graph-maximum`. -/
theorem l_finite_graph_maximum : Statement.l_finite_graph_maximum.{u} :=
  fun G hs hsym hc A hA hne hprop h hsub x hx => G.exists_mem_outerBoundary_le hs hsym hc A hA hne hprop h hsub x hx

/-- `l.finite-graph-maximum` at book pin `65beea4`: the outer boundary is nonempty (it contains a vertex at least as
large as any point of `A`), and on `∂A` itself `h x ≤ h x` (`Digraph.outerBoundary_nonempty_and_exists_le`). -/
theorem l_finite_graph_maximum_v2 : Statement.l_finite_graph_maximum_v2.{u} :=
  Digraph.outerBoundary_nonempty_and_exists_le

/-- `l.discreteMP`. -/
theorem l_discreteMP : Statement.l_discreteMP :=
  fun d hd A hA hne f hf => zd_discreteMP d hd A hA hne f hf

/-- `t.DOST` (Doob's optional stopping theorem). -/
theorem t_DOST : Statement.t_DOST.{u} := by
  intro Ω m0 μ _ ℱ M T hM hT hfin hcond
  exact martingale_optionalStopping μ ℱ M T hM hT hfin hcond

/-- `l.ballexittime`: for `x ∈ 𝔹^∙(0, r)`, `r² - |x|² ≤ E_x[τ_{∂B}] < (r + 1)² - |x|²`
(book lines 247-287: the martingale `|X_n|² - n` stopped at `τ ∧ n`, `LaplacianGrowth.BallExit`). -/
theorem l_ballexittime : Statement.l_ballexittime :=
  fun d hd r hr x hx => BallExit.ballexittime d hd r hr x hx

/-- `l.exitharmonic`: `h(x) = E_x[h₀(X_{τ_{∂A}})]` agrees with `h₀` on `∂A` and is discrete harmonic in `A`
(book lines 292-318, `LaplacianGrowth.BallExit.exitharmonic`). -/
theorem l_exitharmonic : Statement.l_exitharmonic :=
  fun d hd A hA h₀ h hh => BallExit.exitharmonic d hd A hA h₀ h hh

/-- `l.diagonal-potential`: the potential kernel on the diagonal of `ℤ²`
(book lines 590-662, `LaplacianGrowth.DiagonalPotential`). -/
theorem l_diagonal_potential : Statement.l_diagonal_potential :=
  DiagonalPotential.diagonal_potential

/-- `l.polya` (`chapter-discrete-potential-theory.tex` lines 469-528): the library proof is `LaplacianGrowth.Polya`. -/
theorem l_polya : Statement.l_polya :=
  ⟨fun _ hd1 hd2 x => Polya.recurrent_of_le_two hd1 hd2 x,
    fun _ hd x => Polya.not_recurrent_of_three_le hd x,
    fun _ hd1 hd2 x y => Polya.ae_infinite_visits_zd hd1 hd2 x y,
    fun _ hd => by obtain ⟨C, hC⟩ := Polya.point_mass_bound hd; exact ⟨C, hC⟩⟩

/-- `l.taylor234` (`chapter-discrete-potential-theory.tex` lines 1098-1185): Taylor's theorem along the coordinate directions; the library proof is
`LaplacianGrowth.Taylor`. -/
theorem l_taylor234 : Statement.l_taylor234 := by
  intro d hd Ω hΩ f
  refine ⟨fun hf huc ε hε => ?_, fun hf hM δ hδ x hx => ?_, fun hf hM δ hδ x hx => ?_⟩
  · exact Taylor.part_a hd hΩ hf huc hε
  · obtain ⟨M, hM⟩ := hM
    exact Taylor.part_b hΩ hf hM hδ hx
  · obtain ⟨M, hM⟩ := hM
    exact Taylor.part_c hΩ hf hM hδ hx

/-- `l.potential-kernel`: the potential kernel of `ℤ²` exists, is even, vanishes at `0`, is positive elsewhere, satisfies `Δ a = δ_0` and
`a(𝐞₁) = 1/4`, and differs from `(1/2π) log(1 + |x|)` by a bounded amount
(book lines 677-771, `LaplacianGrowth.PotentialKernel`). -/
theorem l_potential_kernel : Statement.l_potential_kernel :=
  PotentialKernel.potential_kernel

/-- `t.dirichletconvergenceC2`: convergence of discrete Dirichlet problems with the rates of parts (a), (b), (c)
(book `e62dbdb` lines 1192-1288, as printed there; at `65beea4` these lines are the proof of the successor
`t_dirichletconvergenceC2_v2`; `LaplacianGrowth.DirichletConvergence`). -/
theorem t_dirichletconvergenceC2 : Statement.t_dirichletconvergenceC2 := by
  intro d hd x₀ R hR Ω hΩo hΩ h hh U hδ hU hH
  refine ⟨fun huc ε hε => ?_, fun h4 hM δ hδpos x hx => ?_, fun h6 hM β hβ hpos => ?_⟩
  · exact DirichletConvergence.part_a hd hR hΩo hΩ hh U hδ hU hH huc hε
  · exact DirichletConvergence.part_b hd hΩo hΩ hh U hδ hU hH h4 hM hδpos x hx
  · exact DirichletConvergence.part_c hd hΩo hΩ hh U hδ hU hH h6 hM hβ hpos

/-- `t.dirichletconvergenceC2` (successor; book `65beea4` lines 1195-1196: "For each `δ>0` with `Ω_δ^+` nonempty, let
`U_δ` be a nonempty subset of `Ω_δ^+`"; the frozen successor asks only `U_δ ⊆ Ω_δ^+`) (book lines 1192-1288,
`LaplacianGrowth.DirichletConvergence.part_a'`, `part_b'`, `part_c'`). -/
theorem t_dirichletconvergenceC2_v2 : Statement.t_dirichletconvergenceC2_v2 := by
  intro d hd x₀ R hR Ω hΩo hΩ h hh U hδ hU hH
  refine ⟨fun huc ε hε => ?_, fun h4 hM δ hδpos x hx => ?_, fun h6 hM β hβ hpos => ?_⟩
  · exact DirichletConvergence.part_a' hd hR hΩo hΩ hh U hδ hU hH huc hε
  · exact DirichletConvergence.part_b' hd hΩo hΩ hh U hδ hU hH h4 hM hδpos x hx
  · exact DirichletConvergence.part_c' hd hΩo hΩ hh U hδ hU hH h6 hM hβ hpos

/-- `l.potential-killed-green`: the killed Green function of `ℤ² ∖ {0}` is `a(x) + a(y) - a(x - y)`
(book lines 875-903, `LaplacianGrowth.KilledGreen`). -/
theorem l_potential_killed_green : Statement.l_potential_killed_green :=
  KilledGreen.potential_killed_green

/-- `c.potential-subadditive`: `a(u + v) ≤ a(u) + a(v)` and `|a(x) - a(x - y)| ≤ a(y) ≤ (|y₁| + |y₂|)/4`
(book lines 929-948, `LaplacianGrowth.KilledGreen`). -/
theorem c_potential_subadditive : Statement.c_potential_subadditive :=
  KilledGreen.potential_subadditive

/-- `l.crude-potential`: for `d ≥ 3` the Green function is positive, bounded and tends to `0` at infinity
(book lines 953-967, `LaplacianGrowth.KilledGreen`). -/
theorem l_crude_potential : Statement.l_crude_potential :=
  KilledGreen.crude_potential

/-- `l.zeroboundary`: a discrete harmonic function on `ℤ^d` tending to `0` at infinity vanishes
(book lines 1641-1652, `LaplacianGrowth.PolynomialGrowth.zeroboundary`). -/
theorem l_zeroboundary : Statement.l_zeroboundary :=
  fun _ hd h hh ht x => PolynomialGrowth.zeroboundary hd h hh ht x

/-- `l.finitedif`: a function on `ℤ^d` is a polynomial of degree at most `n` iff its differences are polynomials of degree at most `n - 1`
(book lines 1670-1703, `LaplacianGrowth.PolynomialGrowth.finitedif`). -/
theorem l_finitedif : Statement.l_finitedif :=
  fun _ n f => PolynomialGrowth.finitedif n f

/-- `l.slicedball`: `P_0{T_R ≤ T_ℍ} ≤ d (r + 1)(R + 1)/R²`, by optional stopping of the quadratic martingale `(r + 1 - b·X)(R + 1 + b·X) + |X|²/d`
(book lines 1827-1871, `LaplacianGrowth.PolynomialGrowth.slicedball`). -/
theorem l_slicedball : Statement.l_slicedball :=
  fun _ hd _ _ hR hr _ hb => PolynomialGrowth.slicedball hd hR hr hb

/-- `l.discretepolynomial` (book lines 2065-2096): `Δ^∙ Ξ(f) = Ξ(Δ f)`, `Ξ(f)` is discrete harmonic iff `f` is harmonic, and `f - Ξ(f)` has degree at most `k - 2`
(`LaplacianGrowth.DiscretePolynomial.discretepolynomial`). -/
theorem l_discretepolynomial : Statement.l_discretepolynomial :=
  fun _ k f hk => DiscretePolynomial.discretepolynomial f k hk

/-- `l.dimension` (book lines 2108-2140): the space of discrete harmonic polynomials of degree at most `k` in `x_1, …, x_d` has dimension `C(k + d, d) - C(k + d - 2, d)`
(`LaplacianGrowth.PolynomialDimension.dimension`: `𝒫_k = (1 - |x|²) 𝒫_{k-2} ⊕ Harm_{≤k}` by `l.harmonicextensionofpolynomial` and the minimum principle, `dim 𝒫_j = C(j + d, d)`, and
`Ξ(Harm_{≤k}) = Harm^∙_{≤k}`). -/
theorem l_dimension : Statement.l_dimension :=
  fun _ hd k => PolynomialDimension.dimension hd k

/-- `l.reflectioncoupling`: the reflection coupling of two lazy walks started at neighbouring points does not leave the ball `𝔹^∙(x, R)` before meeting,
except with probability at most `4d/R` (book lines 1806-1826, proof 1883-1906, `LaplacianGrowth.PolynomialGrowth.reflectioncoupling`). -/
theorem l_reflectioncoupling : Statement.l_reflectioncoupling :=
  fun _ hd _ hR x i => PolynomialGrowth.reflectioncoupling hd hR x i

/-- `l.first-differences`: for `h` harmonic in `𝔹^∙(x, R)`, `|h(x + v) - h(x)| ≤ (4d/R) osc_{∂𝔹^∙(x, R)} h` for every unit step `v`
(book lines 1915-1953, `LaplacianGrowth.PolynomialGrowth.first_differences_aux`). -/
theorem l_first_differences : Statement.l_first_differences :=
  fun _ hd x _ hR h hh i σ hσ => PolynomialGrowth.first_differences_aux hd hR x h hh i σ hσ

/-- `t.polynomialgrowth`: a discrete harmonic function on `ℤ^d`, `d ≥ 2`, with `|h(x)|/|x|^n → 0` is a polynomial of degree at most `n - 1`
(book lines 1961-1984, `LaplacianGrowth.PolynomialGrowth.polynomialgrowth`). -/
theorem t_polynomialgrowth : Statement.t_polynomialgrowth :=
  fun _ hd h hh n hg => PolynomialGrowth.polynomialgrowth hd h hh n hg

/-- `t.greenasymp` (book lines 2152-2374): for `d ≥ 3`, `GreenAsymptotics.greenasymp_ge_three` (the lattice integral
`l.green-integral` against `eq:continuum-partial-integral`); for `d = 2`, `GreenAsymptotics.greenasymp_two`
(`eq:log-partial-integral` and `b = κ` from `l.diagonal-potential`). -/
theorem t_greenasymp : Statement.t_greenasymp := by
  refine ⟨fun d hd => ?_, GreenAsymptotics.greenasymp_two⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  exact GreenAsymptotics.greenasymp_ge_three e (by omega)

/-- `l.ballgreens` (book lines 973-1042): `𝒢_B(0, x) = 𝒢(x) - E_x 𝒢(X_{τ_{∂B}})` (`eq:killed-green-representation` and the symmetry of the killed Green function),
`𝒢` on `∂B` from `t.greenasymp` (`eq:greenkernelball`), then (a) and (b) (`LaplacianGrowth.BallGreens.ballgreens_two`, `LaplacianGrowth.BallGreens.ballgreens_ge_three`). -/
theorem l_ballgreens : Statement.l_ballgreens :=
  ⟨BallGreens.ballgreens_two, fun _ hd => BallGreens.ballgreens_ge_three hd⟩

/-- `l.external-harmonic-measure-exists` (65beea4 lines 2469-2537): harmonic measure from infinity in the plane. (a) the
hitting distributions `μ_y` on a finite nonempty `K ⊂ ℤ²` converge as `|y| → ∞` to the unique probability measure on `K`
with constant potential on `K`; (b) the properties of `U_K` (nonnegative, zero and with `Δ U_K = ℋ_K` on `K`, harmonic
off `K`, its growth at infinity); (c) `F - U_K = E_x[F(X_{τ_K})]` for `F` harmonic off `K` with `F - a` bounded. Proof in
`LaplacianGrowth.ExternalHarmonicMeasure.external_harmonic_measure_exists`, by the book's route (translates of the
potential kernel vanish, the potential identity, compactness and uniqueness, the discrete minimum principle). -/
theorem l_external_harmonic_measure_exists : Statement.l_external_harmonic_measure_exists :=
  ExternalHarmonicMeasure.external_harmonic_measure_exists

/-- `l.killed-green-convergence` (65beea4 lines 1325-1341, proof 1343-1474): `|R^{d-2} 𝒢_{𝔹^∙_{rR}}(x, y) - 𝒢_B(x/R, y/R)| ≤ C/R`
for `(x/R, y/R)` in a compact `K ⊂ B × B` off the diagonal, `R ≥ R₀`. Proof in
`LaplacianGrowth.KilledGreenConvergence.killed_green_convergence`, by the book's route (`eq:killed-green-exit`, `eq:killed-green-boundary`,
`t.dirichletconvergenceC2`(b) at `δ = 1/R`, the method of images and uniqueness for the Dirichlet problem on a ball for the
identification of `h_η`). -/
theorem l_killed_green_convergence : Statement.l_killed_green_convergence :=
  KilledGreenConvergence.killed_green_convergence

/-- `l.continuous-killed-green` (65beea4 lines 1482-1513): (a) `𝒢_B` is positive and continuous off the diagonal
(`LaplacianGrowth.BallGreenContinuous.continuous_killed_green_left`, the proof of (a), lines 1501-1508), (b) the Harnack bound
`𝒢_B(ξ, p) ≤ ((t + s)/(t - s))^d 𝒢_B(η, p)` for `|p| ≥ t` (`LaplacianGrowth.BallGreenContinuous.continuous_killed_green_right`,
the proof of (b), lines 1510-1513, from `t.harnack` applied to `z ↦ 𝒢_B(tz, p)`). -/
theorem l_continuous_killed_green : Statement.l_continuous_killed_green :=
  fun d hd r hr h hh => ⟨BallGreenContinuous.continuous_killed_green_left d hd r hr h hh,
    BallGreenContinuous.continuous_killed_green_right d hd r hr h hh⟩

/-- `l.discrete-harnack` (65beea4 lines 1523-1536, proof 1538-1626): for `d ≥ 2` there is `R₀(d)` such that every `h ≥ 0` on
`𝔹^∙(z, R)`, `R ≥ R₀(d)`, discrete harmonic at the points of `𝔹^∙(z, R)` whose neighbours all lie in `𝔹^∙(z, R)`, satisfies
`h(x) ≤ 4^d h(y)` for `x, y ∈ 𝔹^∙(z, R/2)`. Proof in `LaplacianGrowth.DiscreteHarnack.discrete_harnack`, by the book's route (the
comparison of killed Green functions near the inner sphere from `l.killed-green-convergence` and `l.continuous-killed-green`, the
minimum principle on the shell `B ∖ A`, the exit distribution summed over the last step, `l.exitharmonic` and uniqueness for the
Dirichlet problem, translation to `z = 0`). -/
theorem l_discrete_harnack : Statement.l_discrete_harnack := DiscreteHarnack.discrete_harnack

end LaplacianGrowth.Book
