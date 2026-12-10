import LaplacianGrowth.Divisible.ParallelInvariantLaw
import LaplacianGrowth.Divisible.OneSidedIntegrability
import LaplacianGrowth.Divisible.NestProcLegal
import LaplacianGrowth.Divisible.PoissonClocks
import LaplacianGrowth.Divisible.TwoStageProc
import LaplacianGrowth.Book.Statements.DivisibleSandpileExamples

/-!
# `chapter-divisible-sandpile.tex` (book pin `65beea4`), examples and a remark

`E.parallel` (lines 151-159), `E.nest` (lines 437-465), `E.poisson2` (lines 467-505), `E.steps` (lines 507-519) and
`r.one-sided-integrability` (lines 1477-1492), proved from the library
(`LaplacianGrowth.Divisible.ParallelInvariantLaw`, `LaplacianGrowth.Divisible.NestProcLegal`,
`LaplacianGrowth.Divisible.PoissonClocks`, `LaplacianGrowth.Divisible.TwoStageProc`,
`LaplacianGrowth.Divisible.OneSidedIntegrability`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `E.parallel` (65beea4 lines 154-158; `LaplacianGrowth.ParallelInvariantLaw.isInvariantLaw_map_parallelConfig`): if
the law of the initial configuration is invariant under a group of automorphisms of `G`, then the law of the
configuration at time `n` of parallel toppling is also invariant. -/
theorem E_parallel : Statement.E_parallel.{u} := by
  intro V _ G hs _ hc _ Γ hΓ P _ hinv n
  exact ParallelInvariantLaw.isInvariantLaw_map_parallelConfig G hs hc hΓ hinv n

/-- `E.nest` (65beea4 lines 437-465; `LaplacianGrowth.Digraph.Nest.toppling_in_nested_volumes`), toppling in nested
volumes: in an infinite graph the procedure is a legal toppling procedure which leaves `V_n` stable at the time `n`,
and toppling in parallel inside a finite set converges to an odometer that leaves the set stable. -/
theorem E_nest : Statement.E_nest.{u} :=
  fun G hs hsym hc hV => haveI := hV; Digraph.Nest.toppling_in_nested_volumes G hs hsym hc

/-- `E.poisson2` (65beea4 lines 467-505; `LaplacianGrowth.PoissonClocks.poisson_clocks_toppling_procedure`), Poisson
clocks as a toppling procedure: with degrees at most `D`, a backward chain of `N` rings from `(v₀, t₀)` has
probability at most `(D+1)^N t₀^N / N!`, and almost surely exactly one toppling procedure satisfies the displayed
formula. The ring times `T` of the statement are the partial sums `PoissonClocks.ringTime`. -/
theorem E_poisson2 : Statement.E_poisson2.{u} :=
  fun G _ _ hc _ _ _ hD ν _ hν T hT => by
    obtain rfl : T = PoissonClocks.ringTime := funext fun ω => funext fun v => funext fun k => hT ω v k
    exact PoissonClocks.poisson_clocks_toppling_procedure G hc hD ν hν

/-- `E.steps` (65beea4 lines 507-519; `LaplacianGrowth.Digraph.toppling_in_two_stages`), toppling in two stages: for
`σ = η + ξ` with `η` stabilizing and `ξ ≥ 0`, the topplings of the first stage are legal for `σ`, and if the second
stage stabilizes then the combined odometer is `u_∞^σ` (by `p.generalLAP` (ii) for the two-stage procedure). -/
theorem E_steps : Statement.E_steps.{u} :=
  fun G hs hsym hc hnt η ξ hη hξ => G.toppling_in_two_stages hs hsym hc hnt η ξ hη hξ

/-- `r.one-sided-integrability` (65beea4 lines 1478-1490;
`LaplacianGrowth.OneSidedIntegrability.one_sided_integrability`): parts (b) and (c) of `p.notstab` for laws integrable
on one side only, by truncation. -/
theorem r_one_sided_integrability : Statement.r_one_sided_integrability.{u} := by
  intro V _ G hs hsym hc _ Γ hΓ htrans o P _ hinv herg
  exact OneSidedIntegrability.one_sided_integrability ⟨hs, hsym, hc, hΓ, htrans, hinv⟩ herg o

end LaplacianGrowth.Book
