import LaplacianGrowth.Sandpile.Recurrent
import LaplacianGrowth.Rotor.Routing

/-!
# Identification statements: four definitions of `chapter-sandpile.tex` and `chapter-rotor-basic.tex`

One `Prop` per definition row, stating that the library object is the book's definition, written in the book's words
(book pin `65beea4`; docstring line numbers are lines of that copy). Proofs in
`LaplacianGrowth/Book/Definitions/DefinitionsSandpileRotor.lean`.

Readings common to all statements: a digraph is `Digraph V` (out-degree `deg`, number of edges `adj v w` from `v` to `w`);
a sandpile is an integer function on the non-sink vertices (`G.Sandpile`, book lines 74-76); toppling at `v` is `G.topple`
(book lines 81-90); a finite toppling sequence is a list of non-sink vertices, applied from its head (`G.toppleList`), and
it is legal if each of its topplings is at an unstable vertex (`G.IsLegal`); "finite digraph" is `[Fintype V]` and "global
sink `s`" is `G.IsGlobalSink s` (book lines 52-53).
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- Definition row "stabilization" (`chapter-sandpile.tex`, the definition at lines 218-222, anchor "call it the
\defn{stabilization}"), printed: "If a sandpile `σ` stabilizes, then we denote the resulting stable sandpile by `σ°` and
call it the stabilization of `σ`." Here `σ` stabilizes if it "yields a stable sandpile after a finite sequence of legal
topplings" (lines 97-98), and "the resulting stable sandpile" is the end of any such sequence (well defined by the
remark of lines 214-216 after `l.toppling-sequence-comparison`). The statement: for every sandpile `σ` on a digraph
(finite or infinite, as in the section) that stabilizes, `Digraph.stabilization σ h` is stable, and it is the end
`toppleList σ l` of every finite legal toppling sequence `l` from `σ` that ends at a stable sandpile. Form: the library
takes the proof `h` that `σ` stabilizes as an argument. -/
def d_stabilization : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (σ : G.Sandpile) (h : G.Stabilizes σ),
    G.IsStable (G.stabilization σ h) ∧
      ∀ l : List G.NonSink, G.IsLegal σ l → G.IsStable (G.toppleList σ l) →
        G.toppleList σ l = G.stabilization σ h

/-- `d.groupdef` (`chapter-sandpile.tex` lines 611-618), printed: "Let `G` be a digraph on `n` vertices with global sink
`s`. The sandpile group of `G` is the group quotient `𝒮(G) ≔ ℤ^{n-1}/ℤ^{n-1} L'(G)`." Here `L'` is the reduced
Laplacian, obtained from the graph Laplacian `L = A - diag(deg(v))`, `L_{vw} = a_{vw} - [v = w] deg(v)` (lines 57-65),
by deleting the row and column of the sink (lines 601-603), and `ℤ^{n-1} L'` is the integer row-span of `L'` (lines 608-609).
The statement: for a finite digraph with global sink `s`, the non-sink vertices are exactly the vertices other than `s`,
so there are `n - 1` of them (the coordinates of `ℤ^{n-1}`), and `Digraph.SandpileGroup G` is the quotient of the
integer functions on them by the `ℤ`-span of the rows `w ↦ a_{vw} - [w = v] deg(v)` of `L'`, stated on elements: two
integer functions `a, b` have the same class in `Digraph.SandpileGroup G` if and only if `b - a` lies in that span. Form:
`ℤ^{n-1}` is indexed by the non-sink vertices (`G.NonSink → ℤ`) rather than by `1, …, n - 1`; the class of `a` is
`QuotientAddGroup.mk a`, so the group law is that of the quotient. -/
def d_groupdef : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    (∀ v : V, G.deg v ≠ 0 ↔ v ≠ s) ∧ Fintype.card G.NonSink = Fintype.card V - 1 ∧
      ∀ a b : G.NonSink → ℤ, (QuotientAddGroup.mk a : G.SandpileGroup) = QuotientAddGroup.mk b ↔
        b - a ∈ Submodule.span ℤ (Set.range fun v : G.NonSink => fun w : G.NonSink =>
          (G.adj v w : ℤ) - if w = v then (G.deg v : ℤ) else 0)

/-- Definition row "accessible/recurrent" (`chapter-sandpile.tex` lines 790-796, anchor "is \defn{accessible} if"),
printed: "A sandpile `σ` on `G` is accessible if from every sandpile on `G` it is possible to obtain `σ` by a combination
of adding grains and selectively toppling unstable vertices. A sandpile that is both stable and accessible is called
recurrent." (`G` is a finite digraph with a global sink, line 787.) The statement: `Digraph.IsRecurrent σ` holds if and
only if `σ` is stable and, for every sandpile `τ`, there is a finite sequence of sandpiles `η 0 = τ, η 1, …, η n = σ`
each obtained from the one before either by adding grains (`η (i+1) = η i + β` with `β ≥ 0`) or by toppling an
unstable vertex `v` of `η i`. -/
def d_accessible_recurrent : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, G.IsRecurrent σ ↔
      G.IsStable σ ∧ ∀ τ : G.Sandpile, ∃ (n : ℕ) (η : ℕ → G.Sandpile), η 0 = τ ∧ η n = σ ∧
        ∀ i < n, (∃ β : G.Sandpile, 0 ≤ β ∧ η (i + 1) = η i + β) ∨
          (∃ v : G.NonSink, G.IsUnstable (η i) v ∧ η (i + 1) = G.topple (η i) v)

/-- `d.recu` (`chapter-rotor-basic.tex` lines 486-491), printed: "Let `G` be a finite digraph with a global sink, and fix
a rotor mechanism. Given rotor configurations `ρ` and `ρ_0` on `G`, we say that `ρ` is reachable from `ρ_0` if there is a
particle configuration `σ` such that `σ(ρ_0) = ρ`." Here (lines 292-296) `σ` is a particle configuration on
`V ∖ {s}` and `σ(ρ_0)` is "the rotor configuration obtained by adding `σ(v)` particles at each vertex `v` and routing
them all to the sink", the order of the routings being immaterial (`l.abelian-rotor` (b)). The statement: for a finite
digraph with global sink `s` and rotor configurations `ρ_0, ρ` on `V ∖ {s}`, `Digraph.RotorReachable ρ_0 ρ` holds if and
only if there is `σ : V → ℕ` with no particle at `s` such that a complete routing of `σ` from `ρ_0` (a legal sequence
of actuations ending in a stable state, all particles at `s`) exists, so that `σ(ρ_0)` is defined (lines 137-139), and
every complete routing of `σ` from `ρ_0` ends with the rotors `ρ`. Form: the rotor mechanism is the
numbering of the out-edges, as in `LaplacianGrowth/Rotor/Basic.lean`; the chapter's convention that digraphs are simple
is not assumed. -/
def d_recu : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ₀ ρ : G.RotorConfig {s}, G.RotorReachable ρ₀ ρ ↔
      ∃ σ : V → ℕ, σ s = 0 ∧
        (∃ l : List {v : V // v ∉ ({s} : Set V)}, G.IsLegalAct ⟨σ, ρ₀⟩ l ∧ (G.actuateList ⟨σ, ρ₀⟩ l).IsStable) ∧
        ∀ l : List {v : V // v ∉ ({s} : Set V)}, G.IsLegalAct ⟨σ, ρ₀⟩ l →
          (G.actuateList ⟨σ, ρ₀⟩ l).IsStable → (G.actuateList ⟨σ, ρ₀⟩ l).ρ = ρ

end LaplacianGrowth.Book.Statement
