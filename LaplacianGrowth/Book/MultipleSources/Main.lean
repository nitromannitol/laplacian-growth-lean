import LaplacianGrowth.MultipleSources.DivisibleLimit
import LaplacianGrowth.MultipleSources.RotorLimit
import LaplacianGrowth.MultipleSources.RotorInner
import LaplacianGrowth.MultipleSources.RotorDensity
import LaplacianGrowth.MultipleSources.IDLALimit
import LaplacianGrowth.Book.Statements.MultipleSourcesMain

/-!
# The main theorem of `chapter-multiple-sources.tex` (book pin `65beea4`)

`t.multiple-sources` (lines 79-102), proved from the library theorems of its three parts.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-- `t.multiple-sources` (book lines 79-102; proofs of (i) 560-609, of (ii) 771-790, of (iii) 827-911): the divisible
sandpile, the rotor aggregate and the internal DLA cluster from `σ_n = n δ_0 + n δ_{b_n}`, `b_n/√n → p`, all fill the
shape `√n Ω(p)`. Library: (i) `MultipleSources.divisibleLimitShape` with `t.ms-oval` (`OvalTheorem.t_ms_oval`), and for
the facts of the setting (lines 69-71, `l.odom-support`) `Digraph.divStabilizes_of_finite_support` and
`DivisibleLimit.divFinal_eq_one`; (ii) `MultipleSources.t_multiple_sources_ii` with `l.ms-rotor-inner`
(`RotorInner.ms_rotor_inner`) and `l.ms-rotor-density` (`RotorDensity.ms_rotor_density`); (iii)
`IDLALimit.t_multiple_sources_iii`. -/
theorem t_multiple_sources : Statement.t_multiple_sources.{u} := by
  intro p b hp
  obtain ⟨hset, hi⟩ := divisibleLimitShape (fun _ ha => OvalTheorem.t_ms_oval ha) p b hp
  haveI : Infinite (Fin 2 → ℤ) := zd_infinite 2 (by norm_num)
  refine ⟨⟨fun n v hv => ⟨?_, fun x => ⟨(hset n v hv x).1, fun hx => ?_, (hset n v hv x).2⟩⟩, hi⟩,
    fun ε hε => MultipleSources.t_multiple_sources_ii RotorInner.ms_rotor_inner RotorDensity.ms_rotor_density p b hp ε hε,
    fun Ω' _ μ A hA => IDLALimit.t_multiple_sources_iii hp hA⟩
  · exact ((zd 2).divStabilizes_of_finite_support (zd_isSimple 2) (zd_isSymmetric 2) (zd_isStronglyConnected 2) _
      (DivisibleLimit.twoSources_support_finite n (b n))).2 v hv
  · exact DivisibleLimit.divFinal_eq_one (DivisibleLimit.twoSources_support_finite n (b n)) hv hx

end LaplacianGrowth.Book
