import LaplacianGrowth.Sandpile.ExercisesPlanarDualIso
import LaplacianGrowth.Book.Statements.SandpileExercisesPlanarDual

/-!
# `chapter-sandpile.tex`: the sandpile groups of a plane graph and of its dual

Book proof of `x.planardualiso` (book pin `65beea4`, solution `chapter-solutions.tex` lines 4156-4188), from the library
(`LaplacianGrowth.Sandpile.ExercisesPlanarDualBidir`, `LaplacianGrowth.Sandpile.ExercisesPlanarDualIso`, and
`x.moduloh` in `LaplacianGrowth.Sandpile.ExercisesGroupHarmonic`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- Proof of `x.planardualiso`. Step map of the solution (lines 4156-4188):
* "the two digraphs are Eulerian" (statement): each edge at `v` gives one edge out of and one into `v`
  (`isEulerian_bidirected`, FILL: the solution does not prove it);
* lines 4158-4162 (values on dual edges), 4163-4166 (sums at every vertex, the sink included), 4168-4175 (closed walks
  of `G^*`), 4175-4178 (summing along paths gives `g`), 4180-4183 (`g` harmonic), 4183-4185 (additive, inverse by the
  same construction from `G^*`): `PlaneDualPair.harmonicAddEquiv`;
* lines 4186-4187 (`x.moduloh` twice): `PlaneDualPair.nonempty_sandpileGroup_addEquiv`. -/
theorem x_planardualiso : Statement.x_planardualiso.{u} := by
  intro V F E _ _ _ _ _ P
  exact ⟨isEulerian_bidirected P.tail P.head P.connected, isEulerian_bidirected P.left P.right P.dual_connected,
    fun s φ => P.nonempty_sandpileGroup_addEquiv s φ⟩

end LaplacianGrowth.Book
