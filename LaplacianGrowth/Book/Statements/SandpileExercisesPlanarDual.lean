import LaplacianGrowth.Sandpile.ExercisesPlanarDualDefs

/-!
# Statements: exercises of `chapter-sandpile.tex` (the sandpile groups of a plane graph and of its dual)

One `Prop` per exercise (book pin `65beea4`): `x.planardualiso`. Docstring line numbers are lines of
`chapter-sandpile.tex` of `65beea4`. The plane graph and its dual are a `PlaneDualPair` (new definition, in
`LaplacianGrowth.Sandpile.ExercisesPlanarDualDefs`); each edge replaced by two oppositely directed edges is
`Digraph.bidirected`; deleting the outgoing edges of a vertex is `Digraph.deleteOut`, and the sandpile group is
`Digraph.SandpileGroup`, as in the frozen `p_eulerian_sink`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.planardualiso` (65beea4 line 2492, statement lines 2493-2498): let `G` be a finite connected plane graph and `G^*`
its plane dual. Replace every edge of `G` and `G^*` by two oppositely directed edges. The two digraphs are Eulerian in
the sense of Section `s.sec:burning`. Choose a vertex of each digraph and delete its outgoing edges, so that it becomes a
sink. Whichever vertices are chosen, the sandpile groups of the two digraphs are isomorphic.

(reading: `G` and `G^*` are given as a `PlaneDualPair V F E` (vertices `V`, faces `F`, common edges `E`, with the facts
about plane duals that the solution uses, see its docstring); the two digraphs are `bidirected P.tail P.head` and
`bidirected P.left P.right`. "The two digraphs are Eulerian" is stated in the text and is part of the statement
(`IsEulerian`: strongly connected, in-degree equal to out-degree). The sinks are any `s : V` and any `φ : F`; the
sandpile group of the digraph with the out-edges of `s` deleted is `(… .deleteOut s).SandpileGroup`, as in the frozen
`p_eulerian_sink`; "isomorphic" is the existence of an isomorphism of additive groups.) -/
def x_planardualiso : Prop :=
  ∀ {V F E : Type u} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq F]
    (P : PlaneDualPair V F E),
    (bidirected P.tail P.head).IsEulerian ∧ (bidirected P.left P.right).IsEulerian ∧
      ∀ (s : V) (φ : F), Nonempty (((bidirected P.tail P.head).deleteOut s).SandpileGroup ≃+
        ((bidirected P.left P.right).deleteOut φ).SandpileGroup)

end LaplacianGrowth.Book.Statement
