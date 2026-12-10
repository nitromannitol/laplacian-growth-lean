import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.HarmonicSmooth
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.Poisson
import LaplacianGrowth.Continuum.PoissonBall
import LaplacianGrowth.Continuum.HarmonicPolynomial
import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.Harnack
import LaplacianGrowth.Continuum.Averages
import LaplacianGrowth.Continuum.DistributionalSuper
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

Book statements of section `s.harmonic` (`d.ballaverage`, line 17, and `t.harmonicsmooth`, lines 105-116), of section
`s.superharmonic` (lines 120-375: `l.equivalentdefs` and the bridge of line 375 included), and of the section on the Poisson
kernel (`l.harmonicextensionofpolynomial`, lines 459-471, `t.poisson`, lines 493-536, and `c.poisson-ball`, lines 549-554),
`l.allballsmeanvalue` (lines 567-578), `l.monotonicityofaverages` (lines 615-632), `l.limitsuperharmonic` (lines 636-647),
`t.distributionalsuper` (lines 796-842) and, in the section on the Harnack inequality, `t.harnack` (lines 850-888), proved from the library (`LaplacianGrowth.Continuum.HarmonicSmooth`, `LaplacianGrowth.Continuum.MinimumPrinciple`,
`LaplacianGrowth.Continuum.EquivalentDefs`, `LaplacianGrowth.Continuum.HarmonicPolynomial`, `LaplacianGrowth.Continuum.Poisson`,
`LaplacianGrowth.Continuum.PoissonBall`, `LaplacianGrowth.Continuum.AllBalls`, `LaplacianGrowth.Continuum.Harnack`,
`LaplacianGrowth.Continuum.Averages`, `LaplacianGrowth.Continuum.DistributionalSuper`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `t.harmonicsmooth` (65beea4 lines 105-116; `LaplacianGrowth.Continuum.IsMVHarmonicOn.contDiffOn`): a function harmonic
on an open set `Ω ⊂ ℝ^d` is `C^∞` on `Ω`, by mollification. -/
theorem t_harmonicsmooth : Statement.t_harmonicsmooth :=
  fun _ hd _ _ _ hu => hu.contDiffOn hd

/-- `l.openhalfline` (65beea4 lines 136-144; `Continuum.LscExercises.openhalfline`):
the proof of Exercise `x.openhalfline` (SOLNS 142-153), as the book refers to it at CPT 134
(`LaplacianGrowth.Continuum.LscExercises.openhalfline`). -/
theorem l_openhalfline : Statement.l_openhalfline :=
  fun _ _ _ hΩ _ _ => Continuum.LscExercises.openhalfline hΩ

/-- `l.strongmin` (65beea4 lines 188-208; `LaplacianGrowth.Continuum.strongMin`): `u` equals its minimum value
everywhere in `Ω`. -/
theorem l_strongmin : Statement.l_strongmin := by
  intro d _ Ω hΩ hconn u hsup hlsc ⟨x₀, hx₀, hmin⟩ x hx y hy
  rw [strongMin hΩ hconn hsup hlsc hx₀ hmin x hx, strongMin hΩ hconn hsup hlsc hx₀ hmin y hy]

/-- `l.boundaryofcomponent` (65beea4 lines 220-227;
`LaplacianGrowth.Continuum.frontier_connectedComponentIn_subset`). -/
theorem l_boundaryofcomponent : Statement.l_boundaryofcomponent :=
  fun _ _ _ hΩ x _ => frontier_connectedComponentIn_subset hΩ x

/-- `l.unboundedminimumprinciple` (book `65beea4` lines 230-237; `LaplacianGrowth.Continuum.unboundedMinimumPrinciple`).
Line 232: "Let `Ω ⊂ ℝ^d` be open and nonempty." (the hypothesis `Ω.Nonempty`). The proof is the printed one. -/
theorem l_unboundedminimumprinciple : Statement.l_unboundedminimumprinciple :=
  fun _ hd _ hΩ hne _ hsup hlsc => unboundedMinimumPrinciple hd hΩ hne hsup hlsc

/-- `c.unboundedsupermajorize` (65beea4 lines 239-246; `LaplacianGrowth.Continuum.unboundedSupermajorize`). -/
theorem c_unboundedsupermajorize : Statement.c_unboundedsupermajorize :=
  fun _ hd _ hΩ _ _ hu hul hh hhu hbd => unboundedSupermajorize hd hΩ hu hul hh hhu hbd

/-- `l.minimumprinciple` (65beea4 lines 251-267; (a) `LaplacianGrowth.Continuum.minimumPrinciple_attained`, (b)
`LaplacianGrowth.Continuum.minimumPrinciple_majorize`); the infimum is attained by Exercise
`x.lowersemiinfimumattained` with its printed solution SOLNS 155-165
(`LaplacianGrowth.Continuum.LscExercises.exists_eq_iInf_of_isCompact`). -/
theorem l_minimumprinciple : Statement.l_minimumprinciple :=
  fun _ hd _ hbdd hΩ _ hbot hlsc hsup => ⟨minimumPrinciple_attained hd hbdd hΩ hbot hlsc hsup,
    fun _ hh hhc hbd => minimumPrinciple_majorize hd hbdd hΩ hbot hlsc hsup hh hhc hbd⟩

/-- `E.distancefunction` (65beea4 lines 171-176; `LaplacianGrowth.Continuum.distanceFunction`). -/
theorem E_distancefunction : Statement.E_distancefunction :=
  fun _ hd => distanceFunction hd

/-- `l.linearquadratic` (65beea4 lines 275-299; `LaplacianGrowth.Continuum.linearQuadratic`). -/
theorem l_linearquadratic : Statement.l_linearquadratic :=
  fun _ hd b M => linearQuadratic hd b M

/-- `l.equivalentdefs` (65beea4 lines 338-369; `LaplacianGrowth.Continuum.isSuperharmonicOn_iff_laplacian_nonpos`): for
`u ∈ C²(Ω)`, `u` is superharmonic in `Ω` iff `Δu ≤ 0` in `Ω`, through the derivative of the spherical averages and the
mixture of spheres. -/
theorem l_equivalentdefs : Statement.l_equivalentdefs :=
  fun _ hd _ hΩ _ hu => isSuperharmonicOn_iff_laplacian_nonpos hd hΩ hu

/-- The bridge of 65beea4 line 375 (`LaplacianGrowth.Continuum.isMVHarmonicOn_iff_isHarmonicR`): harmonic (mean value
property) on an open set `Ω` iff `C²` with vanishing Laplacian on `Ω`, from `t.harmonicsmooth` and `l.equivalentdefs`. -/
theorem bridge_isMVHarmonicOn_iff_isHarmonicR : Statement.bridge_isMVHarmonicOn_iff_isHarmonicR :=
  fun _ hd _ hΩ _ => isMVHarmonicOn_iff_isHarmonicR hd hΩ

/-- `l.harmonicextensionofpolynomial` (65beea4 lines 459-471; `LaplacianGrowth.Continuum.harmonicextensionofpolynomial`): a polynomial `F` of total degree `m`
is `(1 - |x|²) g + h` with `g` of total degree at most `m - 2` and `h` a polynomial of total degree at most `m` with `Δh = 0` and `h = F` on `∂B`. `g ↦ Δ((1 - |x|²) g)` is
an injective linear map of `V_{m-2}` to itself (a harmonic `(1 - |x|²) g` vanishes on `B` by the minimum principle), hence surjective. -/
theorem l_harmonicextensionofpolynomial : Statement.l_harmonicextensionofpolynomial :=
  fun _ hd F => harmonicextensionofpolynomial hd F

/-- `t.poisson` (65beea4 lines 493-536; `LaplacianGrowth.Continuum.Poisson.poissonIntegralFormula`), the Poisson integral
formula: the Poisson integral of an integrable `F : ∂B → ℝ` is harmonic in `B = 𝔹(0, 1)` (the kernel is harmonic, and
the integral is differentiated twice under the integral sign), and it tends to `F(y₀)` at every point `y₀ ∈ ∂B` where
`F` is continuous (`h₁ ≡ 1` by symmetry and the minimum principle, and the `ε`-`δ` estimate). -/
theorem t_poisson : Statement.t_poisson :=
  fun _ hd _ hF => Poisson.poissonIntegralFormula hd hF

/-- `d.ballaverage` (65beea4 line 17; `LaplacianGrowth.Continuum.PoissonBall.setAverage_ball_eq`): the average over the open
ball is `(ω_d r^d)⁻¹ ∫_{𝔹(x, r)} u`. -/
theorem d_ballaverage : Statement.d_ballaverage :=
  fun _ hd u x _ hr => PoissonBall.setAverage_ball_eq hd u x hr

/-- `c.poisson-ball` (65beea4 lines 549-554, proof at line 553; `LaplacianGrowth.Continuum.PoissonBall.exists_dirichlet_ball`
and `LaplacianGrowth.Continuum.PoissonBall.eq_of_dirichlet_ball`): the Dirichlet problem on every ball. Uniqueness is the
minimum principle (`LaplacianGrowth.Continuum.eq_of_isMVHarmonicOn_of_eq_on_sphere`); existence is the Poisson integral on
`𝔹(0, 1)` extended by `F` (`t.poisson`), transported to `𝔹(x₀, r)` by `x ↦ (x - x₀)/r`, and `h(x₀) = ⨍ F` since
`P(0, y) = 1`. -/
theorem c_poisson_ball : Statement.c_poisson_ball := by
  intro d hd x₀ r hr F hF
  obtain ⟨h, hc, hh, hb, hx₀, hP⟩ := PoissonBall.exists_dirichlet_ball hd x₀ hr hF
  exact ⟨h, hc, hh, hb, fun h' hc' hh' hb' y hy =>
    PoissonBall.eq_of_dirichlet_ball hd hc hh hc' hh' (fun z hz => (hb' z hz).trans (hb z hz).symm) y hy, hx₀, hP⟩

/-- `l.allballsmeanvalue` (65beea4 lines 567-578; `LaplacianGrowth.Continuum.AllBalls.sphereAvg_eq_of_isMVHarmonicOn` and
`LaplacianGrowth.Continuum.AllBalls.ballAvg_eq_of_isMVHarmonicOn`), the mean value equality for all spheres and balls: `h` is
`C²` with `Δh = 0` (`t.harmonicsmooth`, `l.equivalentdefs`), so `avg_r h(x)` has derivative zero (the divergence theorem) and
tends to `h(x)` as `r ↓ 0`; the ball equality is the mixture of spheres. -/
theorem l_allballsmeanvalue : Statement.l_allballsmeanvalue :=
  fun _ hd _ hΩ _ hh _ _ hxR _ hr hrR =>
    ⟨(AllBalls.sphereAvg_eq_of_isMVHarmonicOn hd hΩ hh hxR hr hrR).symm,
      (AllBalls.ballAvg_eq_of_isMVHarmonicOn hd hΩ hh hxR hr hrR).symm⟩

/-- `t.harnack` (65beea4 lines 850-888, the proof using the Poisson kernel; `LaplacianGrowth.Continuum.Harnack.harnack`), the
Harnack inequality: for `h ≥ 0` harmonic in `𝔹(0, 1)`, `h(x) ≤ ((1 + r)/(1 - r))^d h(y)` on `𝔹̄(0, r)`. `h(w)` is the
average of the scaled Poisson kernel against `h` on `∂𝔹(0, ρ)` (`c.poisson-ball`), which is bounded above and below by
`l.allballsmeanvalue` and the bounds on `|w - v|`; then `ρ ↑ 1` and the worst case over `|w| ≤ r`. -/
theorem t_harnack : Statement.t_harnack :=
  fun _ hd _ _ hr1 _ hh0 hh _ hx _ hy => Harnack.harnack hd hr1 hh0 hh hx hy

/-- `l.monotonicityofaverages` (65beea4 lines 615-632; `LaplacianGrowth.Continuum.Averages.sphereAvg_le_sphereAvg`,
`LaplacianGrowth.Continuum.Averages.sphereAvg_le_center`, `LaplacianGrowth.Continuum.Averages.ballAvg_le_ballAvg` and
`LaplacianGrowth.Continuum.Averages.ballAvg_le_center`): for `u` superharmonic and continuous on `Ω` and `0 < r < R` with
`𝔹̄(x, R) ⊂ Ω`, `avg_R u(x) ≤ avg_r u(x) ≤ u(x)` and `Avg_R u(x) ≤ Avg_r u(x) ≤ u(x)`. The harmonic function `h` on `𝔹(x, R)` with
the boundary values of `u` (`c.poisson-ball`) satisfies `h ≤ u` (`l.minimumprinciple`(b)) and `avg_R u(x) = h(x) = avg_r h(x)`
(`l.allballsmeanvalue`); the inequalities for `Avg` follow from the mixture of spheres. -/
theorem l_monotonicityofaverages : Statement.l_monotonicityofaverages :=
  fun _ hd _ _ _ hsup hcont _ _ _ hr hrR hxR =>
    ⟨Averages.sphereAvg_le_sphereAvg hd hsup hcont hr hrR hxR,
      Averages.sphereAvg_le_center hd hsup hcont hr ((Metric.closedBall_subset_closedBall hrR.le).trans hxR),
      Averages.ballAvg_le_ballAvg hd hsup hcont hr hrR hxR,
      Averages.ballAvg_le_center hd hsup hcont hr ((Metric.closedBall_subset_closedBall hrR.le).trans hxR)⟩

/-- `l.limitsuperharmonic` (65beea4 lines 636-647; `LaplacianGrowth.Continuum.Averages.limit_superharmonic`): let `Ω_n ↑ Ω` be
open sets, `u_n` superharmonic and continuous in `Ω_n`, and `u_n → u` uniformly on compact subsets of `Ω`; then `u` is
superharmonic and continuous in `Ω`. Continuity is the uniform limit of continuous functions on compact sets; for the mean
value inequality, `𝔹̄(y, ρ) ⊂ Ω_n` for large `n`, `Avg_ρ u_n(y) ≤ u_n(y)` (`l.monotonicityofaverages`), and integration passes
to uniform limits. -/
theorem l_limitsuperharmonic : Statement.l_limitsuperharmonic :=
  fun _ hd _ _ hopen hmono hunion _ _ hu hconv => Averages.limit_superharmonic hd hopen hmono hunion hu hconv

/-- `t.distributionalsuper` (65beea4 lines 796-842;
`LaplacianGrowth.Continuum.DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos`): for `u` continuous on an open
`Ω ⊂ ℝ^d`, `u` is superharmonic in `Ω` iff `∫ u Δψ ≤ 0` for all nonnegative `C^∞` functions `ψ` with compact support in `Ω`. With
`u_ε = u * φ_ε` on `Ω_ε`: `(⇒)` `Avg_r u_ε = (Avg_r u) * φ_ε ≤ u_ε` (Fubini and `l.monotonicityofaverages`), so `Δu_ε ≤ 0`
(`l.equivalentdefs`), integration by parts twice and `ε ↓ 0`; `(⇐)` `Δu_ε(x) = ∫ u Δψ ≤ 0` for `ψ(y) = φ_ε(x - y)`, and
`l.limitsuperharmonic`. -/
theorem t_distributionalsuper : Statement.t_distributionalsuper :=
  fun _ hd _ hΩ _ hu => DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos hd hΩ hu

end LaplacianGrowth.Book
