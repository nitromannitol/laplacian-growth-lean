import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesHarnack
import LaplacianGrowth.Continuum.ExercisesPolyGrowth

/-!
# Book: Exercise `x.harmonic-polynomial-growth`

The Book statement of the exercise `x.harmonic-polynomial-growth` of `chapter-continuous-potential-theory.tex` (statement
in `LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesHarnack`), proved on the route of the solution in
`chapter-solutions.tex` (book pin `65beea4`) by the library file `LaplacianGrowth.Continuum.ExercisesPolyGrowth`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth.Continuum.PolyGrowth

/-- `x.harmonic-polynomial-growth` (65beea4 line 2604; solution lines 1025-1048): `h = h * η_R` by the spherical mean
value equality, differentiating the kernel gives `|D^α h(x)| ≤ C_{α,x} R^{k-|α|}`, so every derivative of order
`⌊k⌋ + 1` vanishes and `h` is a polynomial of degree at most `⌊k⌋` by Taylor's theorem
(`Continuum.PolyGrowth.exists_mvPolynomial_of_isBigO`). -/
theorem x_harmonic_polynomial_growth : Statement.x_harmonic_polynomial_growth :=
  fun _ hd _ hk _ hh hO => exists_mvPolynomial_of_isBigO hd hk hh hO

end LaplacianGrowth.Book
