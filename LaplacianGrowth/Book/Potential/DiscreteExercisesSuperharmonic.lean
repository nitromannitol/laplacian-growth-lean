import LaplacianGrowth.Potential.ExercisesSuperharmonic
import LaplacianGrowth.Potential.ExercisesSuperharmonicAdjoint
import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesSuperharmonic

/-!
# `chapter-discrete-potential-theory.tex`: exercises on harmonic and superharmonic functions

Book statements `x.aboveharmonic`, `x.discrete-perron`, `x.min-superharmonic` and `x.selfadjoint`, proved from the
library (`LaplacianGrowth.Potential.ExercisesSuperharmonic`, `LaplacianGrowth.Potential.ExercisesSuperharmonicAdjoint`)
on the routes of the solutions (`chapter-solutions.tex`, lines 1616-1670 at book pin `65beea4`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.aboveharmonic` (solution lines 1616-1626: the discrete minimum principle for `g - h`).
DIFFERENCE OF FORM (E-039): the book's "by the discrete minimum principle
(Lemma l.discreteMP) `min_{Ā} f = min_{∂A} f ≥ 0`" (solution lines 1619-1624) is used in the form of
`Statement.l_discreteMP` (`zd_discreteMP`): every value of `f` on `Ā` dominates a value of `f` on `∂A`; the library
states the minimum principle this way and has no `min_{Ā}` object, so the equality of minima has no literal
counterpart. -/
theorem x_aboveharmonic : Statement.x_aboveharmonic :=
  fun _ hd _ hA _ _ hh hg hb => ExercisesSuperharmonic.aboveharmonic hd hA hh hg hb

/-- `x.discrete-perron` (solution lines 1628-1639: `h ≤ g` by `x.aboveharmonic`, then `Δh ≤ Δg ≤ 0` outside `A`). -/
theorem x_discrete_perron : Statement.x_discrete_perron :=
  fun _ hd _ hg _ hA _ hout hh => ExercisesSuperharmonic.discrete_perron hd hA hg hout hh

/-- `x.min-superharmonic` (solution lines 1641-1655): the minimum is discrete superharmonic; for the maximum, the
example `x_1` and `-x_1` (both discrete harmonic), whose maximum `|x_1|` has discrete Laplacian `2` at the origin
(`ExercisesSuperharmonic.min_superharmonic_and_max_example`). -/
theorem x_min_superharmonic : Statement.x_min_superharmonic :=
  ExercisesSuperharmonic.min_superharmonic_and_max_example

/-- `x.selfadjoint` (solution lines 1657-1670: `𝒯_i^* = 𝒯_i⁻¹` and `Δ = ∑_i (𝒯_i + 𝒯_i⁻¹ - 2I)`).
DIFFERENCE OF FORM (E-040): the book's "so `𝒯_i^* = 𝒯_i⁻¹`" (solution lines
1658-1660) appears only as the two inner-product identities `(f, 𝒯_i g) = (𝒯_i⁻¹ f, g)` and `(f, 𝒯_i⁻¹ g) =
(𝒯_i f, g)` (`tsum_mul_shift`, `tsum_mul_shift_neg`); in the reading of the statement `L²(ℤ^d)` is the set of square-summable
functions and `(f, g)` is `∑'`, with no Hilbert space and no adjoint operator, so `𝒯_i^*` has no literal counterpart. -/
theorem x_selfadjoint : Statement.x_selfadjoint :=
  fun _ _ => ⟨fun _ hg => ExercisesSuperharmonic.summable_sq_laplacian hg, fun _ _ hf hg =>
    ⟨ExercisesSuperharmonic.summable_mul_of_sq hf (ExercisesSuperharmonic.summable_sq_laplacian hg),
      ExercisesSuperharmonic.summable_mul_of_sq (ExercisesSuperharmonic.summable_sq_laplacian hf) hg,
      ExercisesSuperharmonic.selfadjoint hf hg⟩⟩

end LaplacianGrowth.Book
