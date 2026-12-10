import LaplacianGrowth.Potential.ExercisesCompactnessHarnack
import LaplacianGrowth.Potential.ExercisesCompactnessMain
import LaplacianGrowth.Potential.ExercisesCompactnessInterp
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesCompactness

/-!
# `chapter-discrete-potential-theory.tex`: the Harnack constant `(3 + ε)^d`

Book exercise `x.discrete-harnack-improved-constant` (pin `65beea4`), proved from the library on the route of
`chapter-solutions.tex` (`LaplacianGrowth.Potential.ExercisesCompactnessHarnack`), and the sanity lemma of the Book-level
definition `Statement.multilinearInterp` used by the statement of `x.harmonic-compactness`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- Sanity lemma for `Statement.multilinearInterp` (`eq:multilinear-interpolation`, `dirichlet-problem.tex` line 1057,
"it equals `f` at lattice points"): for `δ > 0` and a lattice point `x = δ z ∈ δℤ^d`, `𝓜_δ f(x) = f(x)`
(`CompactnessInterp.mInterp_toLp_lattice`). -/
theorem multilinearInterp_lattice {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) (z : Fin d → ℤ) :
    Statement.multilinearInterp d δ f (WithLp.toLp 2 fun i => δ * (z i : ℝ)) =
      f (WithLp.toLp 2 fun i => δ * (z i : ℝ)) :=
  CompactnessInterp.mInterp_toLp_lattice hδ f z

/-- `x.discrete-harnack-improved-constant` (65beea4 line 3146): proved on the route of the printed
solution, lines 2495-2525. -/
theorem x_discrete_harnack_improved_constant : Statement.x_discrete_harnack_improved_constant :=
  fun _ hd _ hε => ExercisesCompactnessHarnack.discrete_harnack_improved hd hε

/-- `x.harmonic-compactness` (65beea4 line 3168, label line 3169): proved on the route of the printed solution, lines 2527-2543
(`LaplacianGrowth.Potential.ExercisesCompactnessMain`); `Statement.multilinearInterp` and the library copy
`CompactnessInterp.mInterp` have the same body. -/
theorem x_harmonic_compactness : Statement.x_harmonic_compactness :=
  fun _ hd _ hΩ _ hδ _ hδ0 _ hh hbd => CompactnessMain.harmonic_compactness hd hΩ hδ hδ0 hh hbd

end LaplacianGrowth.Book
