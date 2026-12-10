import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesStopping
import LaplacianGrowth.Potential.ExercisesStopping
import LaplacianGrowth.Potential.ExercisesStoppingSimple
import LaplacianGrowth.Potential.ExercisesStoppingGeneratingRoots
import LaplacianGrowth.Potential.ExercisesStoppingIntegrable

/-!
# Exercises on martingales and stopping times of `chapter-discrete-potential-theory.tex`: proofs

Proofs of the statements of `LaplacianGrowth.Book.Statements.DiscretePotentialExercisesStopping` from the lemmas of
`LaplacianGrowth.Potential.ExercisesStopping*`, which follow the solutions of the book (`chapter-solutions.tex`,
lines 1709-1830) step by step.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.natural.filtration` (solution lines 1709-1723): tower property (`ExercisesStopping.supermartingale_natural`). -/
theorem x_natural_filtration : Statement.x_natural_filtration.{u} :=
  fun μ _ ℱ X hX => ExercisesStopping.supermartingale_natural μ ℱ X hX

/-- `x.optional.stopping.simple` (solution lines 1725-1757): `τ < ∞` almost surely by blocks of `ℓ + r` positive
increments (`ExercisesStopping.biasedTau_ae_ne_top`); (a) with `p = 1/2`, optional stopping for the bounded martingale
`X_{t ∧ τ}` (`ExercisesStopping.hitProbIn_interval`); (b) optional stopping for the bounded martingale `ρ^{X_{t ∧ τ}}`
(`ExercisesStopping.biased_exit`). -/
theorem x_optional_stopping_simple : Statement.x_optional_stopping_simple :=
  fun ℓ r hℓ hr => ⟨ExercisesStopping.hitProbIn_interval ℓ r hℓ,
    fun p hp hp1 => ExercisesStopping.biased_exit ℓ r hr p hp hp1⟩

/-- `x.hitting-generating-function` (solution lines 1759-1783): the roots `λ_±` of the characteristic equation, the
bounded solution `u(j) = λ_+^{j-b}`, and `λ_+^{-b} = λ_-^b` (`ExercisesStopping.generating_function`). -/
theorem x_hitting_generating_function : Statement.x_hitting_generating_function :=
  fun b _ s hs0 hs1 => ExercisesStopping.generating_function b s hs0 hs1

/-- `x.stoppingtimeintegrable` (solution lines 1785-1830): `T = 2S` with `S` the first return time to zero
(`ExercisesStopping.isPathStoppingTimeENat_twiceRet`, `ExercisesStopping.twiceRet_ae_ne_top`), and `E|X_T| = ∞`
(`ExercisesStopping.not_integrable_twiceRet`). -/
theorem x_stoppingtimeintegrable : Statement.x_stoppingtimeintegrable :=
  ⟨ExercisesStopping.twiceRet, ExercisesStopping.isPathStoppingTimeENat_twiceRet,
    ExercisesStopping.twiceRet_ae_ne_top, ExercisesStopping.not_integrable_twiceRet⟩

end LaplacianGrowth.Book
