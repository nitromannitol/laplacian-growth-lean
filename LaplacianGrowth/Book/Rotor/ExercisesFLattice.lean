import LaplacianGrowth.Book.Statements.RotorExercisesFLattice
import LaplacianGrowth.Rotor.ExercisesFLatticeCompare

/-!
# Book proof: `x.f-lattice-no-return`

`chapter-rotor-basic.tex` lines 2505-2518, solution `chapter-solutions.tex` lines 5278-5319 (book `65beea4`).

* the bound `ℙ{u_t(0) = 1} ≥ 1/(2t-1)`: `ExercisesFLattice.noReturnBound` (S 5279-5311);
* the first return time has infinite expectation: `ExercisesFLattice.lintegral_returnTime_eq_top` (S 5312-5315);
* the inequality of `t.quant-recurrence` fails for every `a > 1`, `c > 0` and all large `t`:
  `ExercisesFLattice.quant_fails` (S 5315-5318).
-/

namespace LaplacianGrowth.Book

open ExercisesFLattice

theorem x_f_lattice_no_return : Statement.x_f_lattice_no_return :=
  ⟨noReturnBound, lintegral_returnTime_eq_top noReturnBound, fun _ _ ha hc => quant_fails noReturnBound ha hc⟩

end LaplacianGrowth.Book
