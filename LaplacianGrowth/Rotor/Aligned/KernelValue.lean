/-
The value asymptotic of the potential kernel of the plane, from the library.
-/
import LaplacianGrowth.Rotor.Aligned.Statements
import LaplacianGrowth.Potential.BallGreens

namespace AlignedRotor

open LaplacianGrowth

theorem kernelAsymptotics_holds : kernelAsymptotics := by
  obtain ⟨C, hC⟩ := BallGreens.green_asymp_two_all
  refine ⟨potentialKappa, C, fun x hx => ?_⟩
  have h := hC x hx
  have hpos : 0 < zdNorm x := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hx)
  rw [BallGreens.zdGreen_two, Real.rpow_neg hpos.le, Real.rpow_two, ← abs_neg] at h
  rw [div_eq_mul_inv]
  refine le_of_eq_of_le (congrArg abs ?_) h
  ring

end AlignedRotor

