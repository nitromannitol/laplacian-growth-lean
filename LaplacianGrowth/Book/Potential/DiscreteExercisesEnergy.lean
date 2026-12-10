import LaplacianGrowth.Potential.ExercisesEnergy
import LaplacianGrowth.Potential.ExercisesEnergyGraph
import LaplacianGrowth.Potential.ExercisesEnergyExtension
import LaplacianGrowth.Potential.ExercisesEnergyHarmonic
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesEnergy

/-!
# `chapter-discrete-potential-theory.tex`: four exercises

Book statements `x.dirichlet-energy`, `x.laplacian.finitegraph`, `x.laplacian-extension` and `x.odd-harmonic-sum`,
proved from the library (`LaplacianGrowth.Potential.ExercisesEnergy`, `ExercisesEnergyGraph`,
`ExercisesEnergyExtension`, `ExercisesEnergyHarmonic`), on the routes of the solutions in `chapter-solutions.tex`
(pin `65beea4`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.dirichlet-energy` (solution lines 1672-1682): the cross term vanishes by summation by parts
(`zdEnergy_add_of_harmonic`); a function of energy zero that vanishes on `∂A` vanishes on `A`
(`eq_zero_of_zdEnergy_eq_zero`, used in `zdEnergy_least`). -/
theorem x_dirichlet_energy : Statement.x_dirichlet_energy :=
  fun _ hd A _ h hh =>
    ⟨fun v hv => ExercisesEnergy.zdEnergy_add_of_harmonic A h v hh hv,
      fun u hu => ExercisesEnergy.zdEnergy_least hd A h u hh hu⟩

/-- `x.laplacian.finitegraph` (solution lines 1684-1708): (a) the image lies in the functions that sum to zero, the
kernel is the constants, and rank-nullity (`range_laplacian`); (b) `f = 0` for `v = w`, and `f = -N / deg(v)` for
`v ≠ w`, by first-step conditioning and the vanishing of the sum of the Laplacian (`exists_laplacian_eq`,
`laplacian_neg_killedGreen`).
DIFFERENCE OF FORM (E-038): the book's `N(x) = E_x ∑_{k=0}^{τ_w - 1} 1{X_k = v}`
(solution lines 1695-1699) is `deg(v) · 𝒢_{V ∖ {w}}(x, v)`, with the library's killed Green function, which gives the
expected number of visits as a sum of probabilities in `ℝ≥0∞`; the library has no separate object for that
expectation. -/
theorem x_laplacian_finitegraph : Statement.x_laplacian_finitegraph.{u} :=
  fun G hs hsym hc =>
    ⟨ExercisesEnergy.range_laplacian G hs hsym hc,
      fun v w => ExercisesEnergy.exists_laplacian_eq G hs hsym hc v w,
      fun v w hvw => ExercisesEnergy.laplacian_neg_killedGreen G hs hsym hc v w hvw⟩

/-- `x.laplacian-extension` (solution lines 1871-1886): the recurrence on the layers upwards and downwards
(`existsUnique_extension`). -/
theorem x_laplacian_extension : Statement.x_laplacian_extension :=
  fun _ hd f F₀ => ExercisesEnergy.existsUnique_extension hd f F₀

/-- `x.odd-harmonic-sum` (solution lines 1896-1921): `𝒮_{2n} - 𝒮_n / 2` and the expansion of `𝒮_m` with remainder
`O(m^{-2})` (`odd_harmonic_sum`). -/
theorem x_odd_harmonic_sum : Statement.x_odd_harmonic_sum :=
  ExercisesEnergy.odd_harmonic_sum

end LaplacianGrowth.Book
