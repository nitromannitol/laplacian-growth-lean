import LaplacianGrowth.Sandpile.GroupRows
import LaplacianGrowth.Sandpile.AccessibleSeq
import LaplacianGrowth.Rotor.Reachable
import LaplacianGrowth.Book.Statements.DefinitionsSandpileRotor

/-!
# Proofs of the identification statements for four definitions of the sandpile and rotor chapters

Statements in `LaplacianGrowth/Book/Statements/DefinitionsSandpileRotor.lean` (book pin `65beea4`). The proofs of
`d.groupdef`, accessible/recurrent and `d.recu` are the library theorems
`LaplacianGrowth.Sandpile.GroupRows.sandpileGroup_eq_iff_mem_span_rows`,
`LaplacianGrowth.Sandpile.AccessibleSeq.isRecurrent_iff_seq` and `LaplacianGrowth.Rotor.Reachable.rotorReachable_iff`.
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- Definition row "stabilization" (`chapter-sandpile.tex` lines 218-222): the library's `stabilization σ h` is the end of
the legal sequence chosen by `h`, which is stable; any other finite legal sequence ending at a stable sandpile ends at the
same sandpile by the abelian property (`Digraph.stabilizesTo_unique`, the remark of lines 214-216). -/
theorem d_stabilization : Statement.d_stabilization.{u} := by
  intro V _ G σ h
  have hc := h.choose_spec
  refine ⟨hc.2, fun l hl hs => ?_⟩
  exact G.stabilizesTo_unique ⟨l, hl, hs, rfl⟩ ⟨h.choose, hc.1, hc.2, rfl⟩

/-- `d.groupdef` (`chapter-sandpile.tex` lines 611-618): the global sink is the only sink (`Digraph.deg_ne_zero_of_ne`),
so the non-sink vertices are the `n - 1` vertices other than `s`; the library's row lattice is the range of `x ↦ x rLap`,
the `ℤ`-span of the rows of `rLap` (`range_vecMulLinear`), and `rLap = -L'`, whose rows span the same lattice; two
classes agree if and only if the difference lies in it (`QuotientAddGroup.eq`). -/
theorem d_groupdef : Statement.d_groupdef.{u} :=
  Sandpile.GroupRows.sandpileGroup_eq_iff_mem_span_rows

/-- Definition row "accessible/recurrent" (`chapter-sandpile.tex` lines 790-796): the library's `Accessible σ` is the
reflexive-transitive closure of single steps "add one grain or topple an unstable vertex"; a single grain is an addition of
grains, and an addition of grains `β ≥ 0` is a chain of single grains (`Digraph.reflTransGen_add`). -/
theorem d_accessible_recurrent : Statement.d_accessible_recurrent.{u} :=
  Sandpile.AccessibleSeq.isRecurrent_iff_seq

/-- `d.recu` (`chapter-rotor-basic.tex` lines 486-491): `σ(ρ₀)` is well defined, since a complete routing exists
(`Digraph.exists_routesTo`, routing the particles one at a time, lines 137-139) and any two end with the same rotors
(`Digraph.routesTo_unique`, `l.abelian-rotor` (b)); particles of the library's `σ` that sit at `s` are already at the sink
and do not change `σ(ρ₀)` (`Digraph.routesTo_add`). -/
theorem d_recu : Statement.d_recu.{u} :=
  Rotor.Reachable.rotorReachable_iff

end LaplacianGrowth.Book
