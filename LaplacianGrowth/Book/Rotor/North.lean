import LaplacianGrowth.Book.Statements.RotorNorth
import LaplacianGrowth.Rotor.Aligned.Settling

/-!
# `chapter-rotor-north-temporary.tex`: rotor aggregation with all rotors initially North

Proposed addition of December 2026. Proofs of the statements of `LaplacianGrowth/Book/Statements/RotorNorth.lean`.
Library: `LaplacianGrowth/Rotor/Aligned/`. The proof of the circularity theorem was not compared step by step with the
proof in the chapter.
-/

namespace LaplacianGrowth.Book

/-- `t_rotor_north`. Library: `AlignedRotor.alignedCircularity_holds`. -/
theorem t_rotor_north : Statement.t_rotor_north := AlignedRotor.alignedCircularity_holds

/-- `c_rotor_north_settling`. Library: `AlignedRotor.settling_of_bounds`. -/
theorem c_rotor_north_settling : Statement.c_rotor_north_settling :=
  fun _C hC j hj A A' v v' h h' => AlignedRotor.settling_of_bounds hC j hj A A' v v' h h'

end LaplacianGrowth.Book
