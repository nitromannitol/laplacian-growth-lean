import LaplacianGrowth.Book.Statements.DiscretePotentialExercisesDiagonal
import LaplacianGrowth.Potential.ExercisesDiagonalGreedy
import LaplacianGrowth.Potential.ExercisesDiagonalReflection
import LaplacianGrowth.Potential.ExercisesDiagonalReturnVisits

/-!
# Exercises of the chapter on discrete potential theory (book pin `65beea4`)

The Book statements of the exercises `x.diagonal-reflection`, `x.2dreturn` and `x.greedy-descent-can-fail` of
`chapter-discrete-potential-theory.tex` (statements in `LaplacianGrowth.Book.Statements.DiscretePotentialExercisesDiagonal`),
proved from the library on the routes of the solutions in `chapter-solutions.tex`
(`LaplacianGrowth.Potential.ExercisesDiagonalReflection`, `LaplacianGrowth.Potential.ExercisesDiagonalReturn`,
`LaplacianGrowth.Potential.ExercisesDiagonalReturnExit`, `LaplacianGrowth.Potential.ExercisesDiagonalReturnVisits`,
`LaplacianGrowth.Potential.ExercisesDiagonalGreedy`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `x.greedy-descent-can-fail` (65beea4 line 3285; solution lines 2682-2724,
`ExercisesDiagonalGreedy.greedy_descent_can_fail`): for `K = {0, 𝐞₁}` and `h(y) = P_y{X_{τ_K} = 0}`, the function
`g(y) = 1/2 + 2[a(y - 𝐞₁) - a(y)]` is bounded, harmonic off `K` and equal to `h` on `K`, so `h = g` by
`eq:beurling-optional-stopping`; the values of `a` at `𝐞₁ + 𝐞₂`, `2𝐞₁`, `2𝐞₁ + 𝐞₂`, `3𝐞₁` (from `l.diagonal-potential`
and the harmonicity of `a`) give `h(2𝐞₁) = -1 + 4/π`, `h(3𝐞₁) = -6 + 20/π`, `h(2𝐞₁ ± 𝐞₂) = 1 - 2/π`, and `3 < π < 16/5`
gives the inequalities. -/
theorem x_greedy_descent_can_fail : Statement.x_greedy_descent_can_fail :=
  ExercisesDiagonalGreedy.greedy_descent_can_fail

/-- `x.diagonal-reflection` (65beea4 line 2740; solution lines 1924-1974,
`ExercisesDiagonalReflection.diagonal_reflection`): (a) reflecting the path of `U` across `b` after `τ_b` gives
`P{U_{2m} = b-1} - P{U_{2m} = b+1} = P{U_{2m} = b-1, τ_b > 2m} = 2 P{τ_b = 2m+1}`; (b) `P{V_{2m} = 0} = (2/π) ∫ cos^{2m}`,
`τ_b` is odd, Tonelli's theorem and Exercise `x.hitting-generating-function` with `s = cos t`, and the substitution
`w = (1 - sin t)/cos t` give `∑_m P{V_{2m} = 0} P{τ_b = 2m+1} = 2/(πb)`; by `eq:rotated-truncation` and (a), the
increment `4[a(n,n) - a(n-1,n-1)]` is the limit of the truncated sums, so `a(n,n) - a(n-1,n-1) = 1/(πb)`; summing
over `n` from `D_M(0) = 0` gives the convergence of the truncations `𝒢_J(0) - 𝒢_J(n,n)`. Reading of `a`: the statement
writes `a(x)` as `potentialKernel 2 x`, the `limUnder` of `𝒢_J(0) - 𝒢_J(x)` as `J → ∞` (`eq:potentialkerneldef`); the
statement does not itself assert that this limit exists, and the proof shows it at `(n, n)` and `(n-1, n-1)` by the
summing over `n` (`ExercisesDiagonalReflection.tendsto_green_diag`), so the third conjunct is the book's equation of
limits. FILL: `U` is the walk on `ℤ¹` driven by the same instructions, `E[s^{τ_b}] = ∑_k P{τ_b = k} s^k`, and the
summing over `n` (a sum of finitely many limits). -/
theorem x_diagonal_reflection : Statement.x_diagonal_reflection :=
  ExercisesDiagonalReflection.diagonal_reflection

/-- `x.2dreturn` (65beea4 line 2903; solution lines 2109-2236): (a) `P{X_{2k} = 0} = b_k²` with
`b_k² = 1/(πk) + O(k^{-2})`; (b) summing (a) gives `∑_{k ≤ 2n} P{X_k = 0} = (1/π) log n + O(1)`; (c) optional stopping
and `l.ballexittime` give `P{τ_r ≤ m} ≤ m/r²` and `P{τ_r > m} ≤ (r+1)²/m`, hence the concentration of `τ_r`; with
`sup p_n ≤ 1/n`, the Markov property at time `n` and the reversal of paths, `0 ≤ p_{2n} - q_{2n} ≤ 2/r²` and
`q_{2n} ≤ (r+1)²/n²`, so the expected number of visits to `0` before `τ_r` is `(2/π) log r + O(1)`, and the Green
function is a quarter of it. FILL: `τ_r` is the library exit time, the counting over step sequences for the reversal,
and `∑_{n > M} n^{-2} ≤ 1/M` by telescoping. -/
theorem x_2dreturn : Statement.x_2dreturn :=
  ⟨ExercisesDiagonalReturn.return_prob_estimate, ExercisesDiagonalReturn.return_sum_estimate,
    ExercisesDiagonalReturnExit.concentration, ExercisesDiagonalReturnVisits.visits_limit,
    ExercisesDiagonalReturnVisits.green_limit⟩

end LaplacianGrowth.Book
