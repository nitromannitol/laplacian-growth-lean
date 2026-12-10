import LaplacianGrowth.Potential.ExercisesGreenKilled
import LaplacianGrowth.Potential.ExercisesGreenProbe
import LaplacianGrowth.Potential.ExercisesGreenResistance
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesGreen

/-!
# `chapter-discrete-potential-theory.tex`: exercises on the Green kernel and the image of the Laplacian

Book exercises `x.laplacianofgreenkernel`, `x.probecoordinates`, `x.imageoflaplacian` and `x.finite-resistance-escape`
(pin `65beea4`), proved from the library on the routes of `chapter-solutions.tex`
(`LaplacianGrowth.Potential.ExercisesGreenKilled`, `LaplacianGrowth.Potential.ExercisesGreenProbe`,
`LaplacianGrowth.Potential.ExercisesGreenResistance`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.laplacianofgreenkernel` (solution lines 1976-1999). -/
theorem x_laplacianofgreenkernel : Statement.x_laplacianofgreenkernel :=
  fun _ hd A hA _ hx y => ExercisesGreenKilled.laplacian_killedGreen hd A hA hx y

/-- `x.probecoordinates` (solution lines 2050-2065). -/
theorem x_probecoordinates : Statement.x_probecoordinates :=
  fun _ hd f g hf hg h => ExercisesGreenProbe.eq_of_probe_eq hd f g hf hg h

/-- `x.imageoflaplacian` (solution lines 2067-2079). -/
theorem x_imageoflaplacian : Statement.x_imageoflaplacian :=
  fun _ hd f hf => ExercisesGreenProbe.image_iff hd f hf

/-- `x.finite-resistance-escape` (solution lines 2081-2107). The hypothesis of zero row sums is not used by the
solution. -/
theorem x_finite_resistance_escape : Statement.x_finite_resistance_escape.{u} :=
  fun G hs hsym hc g hsymg _ hlap _ _ huv =>
    ⟨ExercisesGreenResistance.resistance_mul_escape G hs hsym hc g hsymg hlap huv,
      ExercisesGreenResistance.escape_symm G hs hsym hc g hsymg hlap huv⟩

end LaplacianGrowth.Book
