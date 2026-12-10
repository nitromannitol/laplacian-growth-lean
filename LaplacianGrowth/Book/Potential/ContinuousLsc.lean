import LaplacianGrowth.Continuum.LscRepresentative
import LaplacianGrowth.Continuum.LscRepresentativeThm
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# Lower semicontinuous superharmonic functions (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statements of Theorem `t.lscrepresentative` (statement lines 681-697, proof lines 699-739), Corollary
`c.allballs-superharmonic` (statement lines 743-746, proof lines 748-752) and Lemma `l.approximationbylocalaverages`
(statement lines 756-765, proof lines 767-779), proved from the library (`LaplacianGrowth.Continuum.LscRepresentativeThm` and
`LaplacianGrowth.Continuum.LscRepresentative`) by the book's argument.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `t.lscrepresentative` (65beea4 lines 681-739): for `u` superharmonic in the open set `Ω ⊂ ℝ^d`, (a)
`Avg_R u(x) ≤ Avg_r u(x)` for `0 < r < R` and `𝔹̄(x, R) ⊂ Ω`
(`LaplacianGrowth.Continuum.LscRepresentativeThm.eBallAvg_antitone`); (b) the limit `ũ(x) = lim_{ε↓0} Avg_ε u(x)` exists for
every `x ∈ Ω` (`tendsto_tildeU`), `ũ` is lower semicontinuous (`lowerSemicontinuous_tildeU`) and superharmonic
(`isSuperharmonicOn_tildeU`) in `Ω`, and `ũ = u` almost everywhere in `Ω` (`tildeU_ae_eq`). -/
theorem t_lscrepresentative : Statement.t_lscrepresentative :=
  fun _ hd _ hΩ _ hu =>
    ⟨fun _ _ hr hrR _ hxR => LscRepresentativeThm.eBallAvg_antitone hd hΩ hu hr hrR hxR,
      LscRepresentativeThm.tildeU _ _, fun _ hx => LscRepresentativeThm.tendsto_tildeU hd hΩ hu hx,
      (LscRepresentativeThm.lowerSemicontinuous_tildeU hd hΩ hu).lowerSemicontinuousOn _,
      LscRepresentativeThm.isSuperharmonicOn_tildeU hd hΩ hu, LscRepresentativeThm.tildeU_ae_eq hd hΩ hu⟩

/-- `c.allballs-superharmonic` (65beea4 lines 743-752;
`LaplacianGrowth.Continuum.LscRepresentativeThm.allballs_superharmonic`): let `u` be superharmonic on an open set
`Ω ⊂ ℝ^d` and `𝔹̄(x, R) ⊂ Ω`. Then `Avg_R u(x) ≤ u(x)`. -/
theorem c_allballs_superharmonic : Statement.c_allballs_superharmonic :=
  fun _ hd _ hΩ _ hu _ _ hR hxR => LscRepresentativeThm.allballs_superharmonic hd hΩ hu hR hxR

/-- `l.approximationbylocalaverages` (65beea4 lines 756-779;
`LaplacianGrowth.Continuum.LscRepresentative.approximation_by_local_averages`): if `u` is lower semicontinuous and
superharmonic on an open set `Ω ⊂ ℝ^d`, then `u(x) = lim_{r↓0} Avg_r u(x)` for all `x ∈ Ω`, in `ℝ ∪ {+∞}` and also when
`u(x) = +∞`. -/
theorem l_approximationbylocalaverages : Statement.l_approximationbylocalaverages :=
  fun _ _ _ hΩ _ hlsc hsh _ hx => LscRepresentative.approximation_by_local_averages hΩ hlsc hsh hx

end LaplacianGrowth.Book
