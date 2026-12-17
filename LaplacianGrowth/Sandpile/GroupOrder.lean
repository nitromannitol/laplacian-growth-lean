import LaplacianGrowth.Sandpile.GroupOrderCount

/-!
# The order of the sandpile group (`l.size`)

The book's proof (`chapter-sandpile.tex` at pin `65beea4`, statement lines 669-673, proof lines 678-695): the case
`m = 0` (line 679), then, for `m ≥ 1`, the tile `P = [0,1)^m Δ'` has volume `|det Δ'|`, its translates by
`ℤ^m Δ'` partition `ℝ^m`, and cutting `P` along unit cubes counts the cosets (`Sandpile/GroupOrderTiling.lean`,
`Sandpile/GroupOrderCount.lean`). E-001 (see PROOF-NOTES.md): reworked to follow the book.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The case `m = 0` of `l.size` (`chapter-sandpile.tex` at `65beea4`, line 679, "If `m = 0`, then both sides equal
`1`"): with no non-sink vertex, `ℤ^0` is a point, so the sandpile group has one element, and the determinant of the
empty matrix is `1`. -/
theorem natCard_sandpileGroup_of_isEmpty [Fintype G.NonSink] [IsEmpty G.NonSink] :
    Nat.card G.SandpileGroup = G.rLap.det.natAbs := by
  have hsub : Subsingleton G.SandpileGroup := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [Subsingleton.elim x y]
  calc Nat.card G.SandpileGroup = 1 := Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨0⟩⟩
    _ = (1 : ℤ).natAbs := rfl
    _ = G.rLap.det.natAbs := by rw [Matrix.det_isEmpty]

/-- `l.size` (`chapter-sandpile.tex` at `65beea4`, lines 669-695): if `det Δ' ≠ 0` (`l.lemma:rLap-nonsingular`, line
680), the sandpile group has order `|det Δ'|`. Line 679: "Let `m := n - 1`. If `m = 0`, then both sides equal `1`, so let
`m ≥ 1`": the case of no non-sink vertex is `natCard_sandpileGroup_of_isEmpty`; for `m ≥ 1` the tiling argument of lines
680-695 (`natCard_sandpileGroup_tiling`). -/
theorem natCard_sandpileGroup [Fintype G.NonSink] (h : G.rLap.det ≠ 0) :
    Nat.card G.SandpileGroup = G.rLap.det.natAbs := by
  rcases isEmpty_or_nonempty G.NonSink with hm | _hm
  · haveI := hm
    exact G.natCard_sandpileGroup_of_isEmpty
  · exact G.natCard_sandpileGroup_tiling h

end LaplacianGrowth.Digraph
