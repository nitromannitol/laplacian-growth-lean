import LaplacianGrowth.Divisible.ExercisesExplodes
import LaplacianGrowth.Divisible.ExercisesExplodesRound
import LaplacianGrowth.Divisible.ExercisesExplodesBlocks
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesExplodes

/-!
# `x.explodesbutlimitexists` (`chapter-divisible-sandpile.tex`, pin `65beea4`, lines 1571-1598)

Proof on the route of the solution (`chapter-solutions.tex` lines 4539-4599):
(a) by `l.dichot-odometer` (`Divisible/ExercisesExplodes.lean`);
(b) by `p.diracplusone` (b) and the recurrence of `ℤ`, and parallel toppling simulated by rounds
(`Divisible/ExercisesExplodesRound.lean`);
(c) by the same sequence: during round `n` the largest excess is at most `max_v p_n(v)` (`expl_excess_le_iSup`,
solution lines 4573-4574 at `65beea4`), `p_n ≤ √2 (n+1)^{-1/2}` (`q_le_book`, solution lines 4556-4567), so `α = 1/4`
with constant `√2`;
(d) by blocks of rounds of the walk killed at the origin, each followed by a toppling of the origin
(`Divisible/ExercisesExplodesKilled.lean`, `ExercisesExplodesSim.lean`, `ExercisesExplodesBlocks.lean`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph Explodes Polya

/-- `x.explodesbutlimitexists`. -/
theorem x_explodesbutlimitexists : Statement.x_explodesbutlimitexists.{u} := by
  refine ⟨fun {V} _ G hs hsym hc hnt σ hns v hv L hL => ?_, ⟨expl_not_stabilizes, explSeq, expl_thorough,
    fun x => ⟨1, expl_tendsto _ rfl x⟩⟩, ?_, ⟨fun n => ExercisesLine.site (explSeqD n), explD_thorough, explD_not_tendsto⟩⟩
  · haveI := hnt
    exact G.expl_limit_eq_one hs hsym hc σ hns v hv L hL
  · exact ⟨explSeq, expl_thorough, 1 / 4, by norm_num, Real.sqrt 2, fun k hk x =>
      expl_excess_rpow _ rfl (Real.sqrt 2) (by positivity) q_le_book k hk x⟩

end LaplacianGrowth.Book
