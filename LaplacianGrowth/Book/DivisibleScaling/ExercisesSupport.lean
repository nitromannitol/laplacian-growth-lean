import LaplacianGrowth.Book.Statements.DivisibleScalingExercisesSupport
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesSupportMeanValue

/-!
# Exercises of `chapter-divisible-zd-scaling.tex`: the support of the point source sandpile, a Harnack inequality, an
exact mean value property

Proofs of the statements of `LaplacianGrowth/Book/Statements/DivisibleScalingExercisesSupport.lean`, in the order
`x.supportofdivisiblesandpile`, `x.exact-lattice-mean-value`, `x.discreteharnack`. Library:
`LaplacianGrowth/Growth/DivisibleScaling/ExercisesSupport.lean` and `ExercisesSupportMeanValue.lean`.
-/

namespace LaplacianGrowth.Book

/-- `x.supportofdivisiblesandpile` (chapter lines 766-775, solution lines 3019-3036): Step 1 of `t.divsandcirc` and
`l.odom-support` (i), the remark after the theorem (`σ_∞` vanishes off `{0} ∪ D_m ∪ ∂D_m`), `D_m ⊂ 𝔹^∙_{r+c}`, and
`c + 1` in place of `c`. Library: `DivisibleScaling.supportofdivisiblesandpile`. -/
theorem x_supportofdivisiblesandpile : Statement.x_supportofdivisiblesandpile :=
  fun _d hd => DivisibleScaling.supportofdivisiblesandpile hd

/-- `x.exact-lattice-mean-value` (chapter lines 808-825, solution lines 3090-3116): `c = 2c₀` with `c₀` the constant of
`x.supportofdivisiblesandpile` (its library lemma), `σ ≡ 0` for `r ≤ c₀`, otherwise the final configuration from
`ω_d (r - c₀)^d δ₀`, and `eq:divsandmeanvalue`. Library: `DivisibleScaling.exact_lattice_mean_value`. -/
theorem x_exact_lattice_mean_value : Statement.x_exact_lattice_mean_value :=
  fun _d hd => DivisibleScaling.exact_lattice_mean_value hd

/-- `x.discreteharnack` (chapter lines 791-806, solution lines 3049-3088): point source divisible sandpiles from
`ω_d (R - c)^d δ₀` and `ω_d (R - r - 3c)^d δ_x` in place of balls, the conclusion of `x.supportofdivisiblesandpile` for `c`
(the hypothesis) and `eq:divsandmeanvalue`; `l.discrete-harnack` is not used. Library: `DivisibleScaling.discreteharnack`. -/
theorem x_discreteharnack : Statement.x_discreteharnack :=
  fun _d hd _c H _R _r hR hr hrR _h hh0 hharm _x hx => DivisibleScaling.discreteharnack hd H hR hr hrR hh0 hharm hx

end LaplacianGrowth.Book
