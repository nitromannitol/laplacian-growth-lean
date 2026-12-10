import LaplacianGrowth.Sandpile.Recurrent
import LaplacianGrowth.Graph.Distance

/-!
# The sandpile group as the quotient by the span of the rows of the reduced Laplacian

Moved from `LaplacianGrowth/Book/Definitions/DefinitionsSandpileRotor.lean`: the Book theorem `d_groupdef` is
`sandpileGroup_eq_iff_mem_span_rows`.
-/

universe u

namespace LaplacianGrowth.Sandpile.GroupRows

open LaplacianGrowth Digraph

/-- `d.groupdef` (`chapter-sandpile.tex` lines 611-618): the global sink is the only sink (`Digraph.deg_ne_zero_of_ne`),
so the non-sink vertices are the `n - 1` vertices other than `s`; the library's row lattice is the range of `x ↦ x rLap`,
the `ℤ`-span of the rows of `rLap` (`range_vecMulLinear`), and `rLap = -L'`, whose rows span the same lattice; two
classes agree if and only if the difference lies in it (`QuotientAddGroup.eq`). -/
theorem sandpileGroup_eq_iff_mem_span_rows :
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    (∀ v : V, G.deg v ≠ 0 ↔ v ≠ s) ∧ Fintype.card G.NonSink = Fintype.card V - 1 ∧
      ∀ a b : G.NonSink → ℤ, (QuotientAddGroup.mk a : G.SandpileGroup) = QuotientAddGroup.mk b ↔
        b - a ∈ Submodule.span ℤ (Set.range fun v : G.NonSink => fun w : G.NonSink =>
          (G.adj v w : ℤ) - if w = v then (G.deg v : ℤ) else 0) := by
  intro V _ _ G s hs
  have hiff : ∀ v : V, G.deg v ≠ 0 ↔ v ≠ s := fun v =>
    ⟨fun h hvs => h (hvs ▸ hs.1), fun h => G.deg_ne_zero_of_ne hs h⟩
  refine ⟨hiff, ?_, ?_⟩
  · rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun v : V => G.deg v ≠ 0) = Finset.univ.erase s := by
      ext v
      simp [hiff v]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · have hrows : (Set.range fun v : G.NonSink => fun w : G.NonSink =>
        (G.adj v w : ℤ) - if w = v then (G.deg v : ℤ) else 0) = -Set.range G.rLap.row := by
      ext x
      simp only [Set.mem_range, Set.mem_neg]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨v, ?_⟩
        funext w
        simp only [Matrix.row, rLap, lap, Pi.neg_apply]
        by_cases hw : w = v
        · subst hw; simp
        · have : (v : V) ≠ w := fun h => hw (Subtype.ext h).symm
          simp [hw, this]
      · rintro ⟨v, hv⟩
        refine ⟨v, ?_⟩
        rw [← neg_neg x, ← hv]
        funext w
        simp only [Matrix.row, rLap, lap, Pi.neg_apply]
        by_cases hw : w = v
        · subst hw; simp
        · have : (v : V) ≠ w := fun h => hw (Subtype.ext h).symm
          simp [hw, this]
    have hlat : G.rowLattice = (Submodule.span ℤ (Set.range fun v : G.NonSink => fun w : G.NonSink =>
        (G.adj v w : ℤ) - if w = v then (G.deg v : ℤ) else 0)).toAddSubgroup := by
      rw [hrows, Submodule.span_neg, ← range_vecMulLinear]
      rfl
    intro a b
    rw [QuotientAddGroup.eq, hlat, neg_add_eq_sub]
    rfl

end LaplacianGrowth.Sandpile.GroupRows
