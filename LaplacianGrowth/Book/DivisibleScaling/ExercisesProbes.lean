import LaplacianGrowth.Growth.DivisibleScaling.ExercisesProbes
import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesProbes

/-!
# The exercise `x.divsandprobes` of `chapter-divisible-zd-scaling.tex` (book pin `65beea4`)

Proved from the library (`LaplacianGrowth/Growth/DivisibleScaling/ExercisesProbes.lean`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.divsandprobes` (book lines 730-748, solution lines 2923-2956 of `chapter-solutions.tex`): the least
superharmonic majorant `s` of `γ` is superharmonic and harmonic where `s > γ`, so `σ_∞ = σ + Δ(s - γ)` is at most `1`
and equals `1` on `{s - γ > 0}`. Library: `DivisibleScaling.ExProbes.divsandprobes`. -/
theorem x_divsandprobes : Statement.x_divsandprobes.{u} :=
  fun G hsimple hsymm _ _ _σ _γ hγ hne _s hs => DivisibleScaling.ExProbes.divsandprobes G hsimple hsymm hγ hne hs

end LaplacianGrowth.Book
