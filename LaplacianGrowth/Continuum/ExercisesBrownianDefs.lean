import LaplacianGrowth.Continuum.Basic

/-!
# Brownian motion in `ℝ^d` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Exercise `x.brownian-motion-superharmonic-nonnegative` (line 2726) speaks of "Brownian motion `Z` started at a point
`x ∈ D ⊂ ℝ^d`". The library has planar Brownian motion only (`Continuum.IsPlanarBrownian`, the case `d = 2` written in
`ℂ`). `IsBrownianEuc P Z x` is the same notion in `ℝ^d = EucSpace d`: `Z_t = x + (B¹_t, …, B^d_t)` for independent real
Brownian motions `B¹, …, B^d`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LaplacianGrowth.Continuum

/-- Brownian motion in `ℝ^d` started at `x`: `Z_t = x + (B¹_t, …, B^d_t)` for independent real Brownian motions
`B¹, …, B^d` (the coordinates of `IsPlanarBrownian`, for `d` coordinates). -/
def IsBrownianEuc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (Z : ℝ≥0 → Ω → EucSpace d)
    (x : EucSpace d) : Prop :=
  ∃ B : Fin d → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) ∧ iIndepFun (fun i ω t => B i t ω) P ∧
    ∀ t ω, Z t ω = x + WithLp.toLp 2 (fun i => B i t ω)

end LaplacianGrowth.Continuum
