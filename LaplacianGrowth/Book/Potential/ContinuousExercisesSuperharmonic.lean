import LaplacianGrowth.Continuum.ExercisesSuperharmonic
import LaplacianGrowth.Continuum.ExercisesSuperharmonicQuadratic
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesSuperharmonic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Four exercises on superharmonic functions of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

Book statements of `x.convexsubharmonic` (line 2191), `x.superharmonicboundedbelow` (line 2197), `x.linearquadratic`
(line 2206) and `x.stepfunction` (line 2218), proved from the library (`LaplacianGrowth.Continuum.ExercisesSuperharmonic`,
`LaplacianGrowth.Continuum.ExercisesSuperharmonicQuadratic`) on the routes of the solutions (`chapter-solutions.tex`,
lines 204-287).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.convexsubharmonic` (65beea4 line 2191; solution lines 204-217;
`LaplacianGrowth.Continuum.ExercisesSuperharmonic.isSubharmonicOn_convex_comp`): for `h` harmonic on an open set `Ω`
and `f : ℝ → ℝ` convex, `f ∘ h` is subharmonic on `Ω`, by the mean value property and Jensen's inequality; "the
choices `f(t) = |t|` and `f(t) = t²` give the two stated cases" (lines 215-216; FILL: these two functions are convex,
Mathlib's `convexOn_norm` and `Even.convexOn_pow`). -/
theorem x_convexsubharmonic : Statement.x_convexsubharmonic := by
  intro d hd Ω hΩ h hh
  have habs : ConvexOn ℝ Set.univ (fun t : ℝ => |t|) := convexOn_norm convex_univ
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
  exact ⟨ExercisesSuperharmonic.isSubharmonicOn_convex_comp hd hΩ hh habs,
    ExercisesSuperharmonic.isSubharmonicOn_convex_comp hd hΩ hh hsq,
    fun _ hf => ExercisesSuperharmonic.isSubharmonicOn_convex_comp hd hΩ hh hf⟩

/-- `x.superharmonicboundedbelow` (65beea4 line 2197; solution lines 219-243). First part
(`LaplacianGrowth.Continuum.ExercisesSuperharmonic.exists_lower_bound_of_isCompact`): `u ≥ Avg_r u` on a ball about
each point of `K`, `Avg_r u` is continuous, and finitely many of the balls cover `K`. The example
(`LaplacianGrowth.Continuum.ExercisesSuperharmonic.exists_real_superharmonic_not_bddAbove`): `u(𝐞_1/n) = n` and
`u = 0` elsewhere, on `Ω = ℝ^d`, with `K = {0, 𝐞_1, 𝐞_1/2, …}`. -/
theorem x_superharmonicboundedbelow : Statement.x_superharmonicboundedbelow := by
  refine ⟨fun d hd Ω _ u hu K hK hKΩ =>
    ExercisesSuperharmonic.exists_lower_bound_of_isCompact hd hK fun x hx => hu.2 x (hKΩ hx), fun d hd => ?_⟩
  obtain ⟨u, hu, K, hK, hnb⟩ := ExercisesSuperharmonic.exists_real_superharmonic_not_bddAbove hd
  exact ⟨Set.univ, isOpen_univ, u, hu, K, hK, Set.subset_univ K, hnb⟩

/-- `x.linearquadratic` (65beea4 line 2206; solution lines 245-278). The three functions
(`LaplacianGrowth.Continuum.ExercisesSuperharmonic.isMVHarmonicOn_coord`, `isMVHarmonicOn_coord_mul_coord`,
`isMVHarmonicOn_sq_sub_sq`): their ball averages are their values at the centre, by translation invariance and
reflection symmetry of the ball. The second proof of `l.linearquadratic`
(`LaplacianGrowth.Continuum.ExercisesSuperharmonic.linearQuadratic_second`): the trace-free part of the quadratic is a
linear combination of the functions `x_i x_j` and `x_i² - x_j²`, and `Avg_r|·|²(y) = |y|² + d r²/(d+2)`. -/
theorem x_linearquadratic : Statement.x_linearquadratic := by
  intro d hd
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  refine ⟨⟨ExercisesSuperharmonic.isMVHarmonicOn_coord hd1 _,
    ExercisesSuperharmonic.isMVHarmonicOn_coord_mul_coord hd1 (fun h => ?_),
    ExercisesSuperharmonic.isMVHarmonicOn_sq_sub_sq hd1 _ _⟩,
    fun b M => ExercisesSuperharmonic.linearQuadratic_second hd1 b M⟩
  exact absurd (congrArg Fin.val h) (by simp)

/-- `x.stepfunction` (65beea4 line 2218; solution lines 280-287;
`LaplacianGrowth.Continuum.ExercisesSuperharmonic.not_isSuperharmonicAt_step`): the step function is not
superharmonic on `ℝ`, the mean value inequality failing in every neighbourhood of `0`. -/
theorem x_stepfunction : Statement.x_stepfunction :=
  fun h => ExercisesSuperharmonic.not_isSuperharmonicAt_step (h.2 0 (Set.mem_univ _))

end LaplacianGrowth.Book
