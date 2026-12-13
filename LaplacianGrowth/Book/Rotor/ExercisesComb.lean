import LaplacianGrowth.Rotor.ExercisesCombLopsidedPlane
import LaplacianGrowth.Book.Statements.RotorExercisesComb

/-!
# `chapter-rotor-basic.tex`, exercises: the comb with lopsided cyclic orders

Book proof of `x.comb-lopsided` (solution `chapter-solutions.tex` lines 5374-5450, pin `65beea4`): part (a) is
`CombLopsided.plane_part_a`, part (b) is `CombLopsided.lop_part_b` (shape theorem, volume of `K`, circuit times,
range growth). The hypothesis of (b) that the cyclic order depends only on the top index is not used.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.comb-lopsided` (`chapter-rotor-basic.tex` 2539-2581; solution `chapter-solutions.tex` 5374-5451, pin 65beea4): the labels
concentrate around `F(x) = ∑ q_{j,s_j} |x_j|`, so the circuit ranges are squeezed between `(1 ∓ ε) n K`, from which
`Leb(K)`, `T(n)` and the range follow, part (a) being the case `d = 2` with the order N, E, W, S; the route is in
`Rotor/ExercisesCombLopsidedShape.lean`, `ExercisesCombLopsidedVolume.lean`, `ExercisesCombLopsidedRange.lean` and
`ExercisesCombLopsidedPlane.lean`. -/
theorem x_comb_lopsided : Statement.x_comb_lopsided := by
  refine ⟨CombLopsided.plane_part_a, ?_⟩
  intro d hd G hG _ m hm
  exact CombLopsided.lop_part_b (by omega) G hG m hm

end LaplacianGrowth.Book
