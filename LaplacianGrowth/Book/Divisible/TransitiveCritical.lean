import LaplacianGrowth.Book.Statements.DivisibleSandpileTransitiveCritical
import LaplacianGrowth.Divisible.CriticalExplosion.Main

/-!
# Theorem of `chapter-divisible-sandpile.tex`: explosion at mean one on transitive graphs

Proposed addition of December 2026. Proofs of the statements of
`LaplacianGrowth/Book/Statements/DivisibleSandpileTransitiveCritical.lean`. Library:
`LaplacianGrowth/Divisible/CriticalExplosion/`.
-/

universe u

namespace LaplacianGrowth.Book

/-- `t_divsand_transitive_critical`. Library: `CriticalExplosion.explosionAtMeanOne`. -/
theorem t_divsand_transitive_critical : Statement.t_divsand_transitive_critical.{u} :=
  CriticalExplosion.explosionAtMeanOne.{u}

/-- `t_divsand_transitive_critical_invariant_ergodic`. Library: `CriticalExplosion.iidInvariantErgodic`. -/
theorem t_divsand_transitive_critical_invariant_ergodic : Statement.t_divsand_transitive_critical_invariant_ergodic.{u} :=
  CriticalExplosion.iidInvariantErgodic.{u}

/-- `t_divsand_transitive_critical_satisfiable`. Library: `CriticalExplosion.hypothesesSatisfiable`. -/
theorem t_divsand_transitive_critical_satisfiable : Statement.t_divsand_transitive_critical_satisfiable :=
  CriticalExplosion.hypothesesSatisfiable

/-- `t_divsand_transitive_critical_constant_one`. Library: `CriticalExplosion.constantOneStabilizes`. -/
theorem t_divsand_transitive_critical_constant_one : Statement.t_divsand_transitive_critical_constant_one.{u} :=
  CriticalExplosion.constantOneStabilizes.{u}

end LaplacianGrowth.Book
