import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesConformal
import LaplacianGrowth.Continuum.ExercisesConformalLog
import LaplacianGrowth.Continuum.ExercisesConformalCylinderExample
import LaplacianGrowth.Continuum.ExercisesConformalMuHarmonic
import LaplacianGrowth.Continuum.ExercisesConformalSuper

/-!
# Exercises of `chapter-continuous-potential-theory.tex` on the logarithm and conformal maps (book pin `65beea4`)

The Book statements of the exercises of `LaplacianGrowth/Book/Statements/ContinuousPotentialExercisesConformal.lean`,
proved from the library (`LaplacianGrowth/Continuum/ExercisesConformal*.lean`) on the routes of
`chapter-solutions.tex`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.log` (65beea4 line 2385; `chapter-solutions.tex` lines 593-602), with the book's example: `log |z|` is
harmonic in the punctured disk (`LogExample.isMVHarmonicOn_log_norm`) and is not the real part of a holomorphic
function there: such an `F` would have `F'(z) = 1/z` by the Cauchy-Riemann equations, but the integral of a derivative
around a circle vanishes, whereas `∫_{|z|=r} dz/z = 2πi` (`LogExample.not_exists_re_eq_log_norm`). -/
theorem x_log : Statement.x_log :=
  ⟨fun z hz => LogExample.isMVHarmonicOn_log_norm z fun h => hz.2 h,
    LogExample.not_exists_re_eq_log_norm⟩

/-- `x.growth-rate-in-cylinder` (65beea4 line 2275; `chapter-solutions.tex` lines 368-406). (a) With
`M = max{sup_Ω u, 0}`, the harmonic functions `v_T(x,y) = (cos x/cos 1) e^{-y} + M y/T` are at least `u` on the
boundary of the rectangle `(-1,1) × (0,T)`, so `u ≤ v_T` there by `c.unboundedsupermajorize`, and `T → ∞` gives
`u(x,y) ≤ (1/cos 1) e^{-y}` (`Cylinder.le_exp_of_bounded`). (b) The book's example `u_0 + w`, with
`w(x,y) = sinh(πy/2) cos(πx/2)` and `u_0 = (1/π)(arg(ξ - 1) - arg(ξ + 1))`, `ξ = sin(π(x + iy)/2)`, satisfies every
hypothesis except boundedness above (`CylinderExample.example_data`), and `(u_0 + w)(0,y) ≥ sinh(πy/2)`
(`CylinderExample.example_not_bounded`). -/
theorem x_growth_rate_in_cylinder : Statement.x_growth_rate_in_cylinder :=
  ⟨fun _ hD hB => ⟨1 / Real.cos 1, Cylinder.le_exp_of_bounded hD.1 hD.2.1 hD.2.2.1 hD.2.2.2 hB⟩,
    CylinderExample.exE, CylinderExample.example_data, CylinderExample.example_not_bounded⟩

/-- `x.mudonsker` (65beea4 line 2364; `chapter-solutions.tex` lines 536-572): for `ψ ∈ C_c^∞(Ω)`,
`F(s) = ∫ u(z) ∫ ψ(z - s y) dμ(y) dz` is `C²` and equals `∫ u ψ` for small `s ≥ 0` (Fubini and `z = x + s y`), so
`0 = F''(0) = c ∫ u Δψ`; `u` and `-u` are superharmonic by `t.distributionalsuper`, so `u` is harmonic, and
`l.allballsmeanvalue` gives the mean value property on spheres (`MuHarmonic.mean_value_of_mu_mean`). -/
theorem x_mudonsker : Statement.x_mudonsker := by
  intro d hd μ hμ hK c hc _ hcov Ω hΩ u hu hmean
  exact MuHarmonic.mean_value_of_mu_mean hd hK hc hcov hΩ hu hmean

/-- `x.conformalsuper` (65beea4 line 2402; `chapter-solutions.tex` lines 620-681): with the smooth approximations
`u_n` of `x.supersmoothapprox`, `u_n ∘ ψ` is superharmonic on `ψ⁻¹((Ω₂)_{1/n})` by `l.equivalentdefs` and
`x.conformal-laplacian` (`ConformalSuper.isSuperharmonicOn_approx_comp`); `ψ⁻¹` of a null set is null
(`ConformalSuper.ae_comp_of_ae`), so `u_n ∘ ψ → u ∘ ψ` almost everywhere; with the lower bound of
`x.superharmonicboundedbelow`, Fatou's lemma gives the integrability of `u ∘ ψ` near each point and
`Avg_r(u ∘ ψ) ≤ u ∘ ψ` (`ConformalSuper.isSuperharmonicOn_comp`). -/
theorem x_conformalsuper : Statement.x_conformalsuper :=
  fun _ _ hΩ₁ hconn hΩ₂ _ hu _ hψ hmaps hnc =>
    ConformalSuper.isSuperharmonicOn_comp hΩ₁ hconn hΩ₂ hu hψ hmaps hnc

end LaplacianGrowth.Book
