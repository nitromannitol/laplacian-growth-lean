import LaplacianGrowth.Graph.Digraph

/-!
# Sandpiles, toppling, stabilization

Definitions of `chapter-sandpile.tex`, Section `s.sec:basic-properties`. A sandpile is an integer function on the
non-sink vertices; grains sent to a sink disappear. A toppling sequence is a list of non-sink vertices, applied from the
head of the list.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The non-sink vertices. -/
abbrev NonSink := {v : V // G.deg v ≠ 0}

/-- A sandpile: an integer height at each non-sink vertex. -/
abbrev Sandpile := G.NonSink → ℤ

/-- Toppling at the non-sink vertex `v` (legal or not): one grain moves along each out-edge of `v`. -/
def topple (σ : G.Sandpile) (v : G.NonSink) : G.Sandpile :=
  fun w => σ w + G.adj v w - if w = v then (G.deg v : ℤ) else 0

/-- The sandpile reached from `σ` by toppling the vertices of `l` in order. -/
def toppleList (σ : G.Sandpile) (l : List G.NonSink) : G.Sandpile :=
  l.foldl G.topple σ

/-- `v` is unstable in `σ`: it holds at least `deg v` grains. -/
def IsUnstable (σ : G.Sandpile) (v : G.NonSink) : Prop := (G.deg v : ℤ) ≤ σ v

/-- A sandpile is stable if every non-sink vertex holds fewer than `deg v` grains. -/
def IsStable (σ : G.Sandpile) : Prop := ∀ v : G.NonSink, σ v < G.deg v

/-- Every toppling of the sequence `l`, started from `σ`, is legal. -/
def IsLegal : G.Sandpile → List G.NonSink → Prop
  | _, [] => True
  | σ, v :: l => G.IsUnstable σ v ∧ IsLegal (G.topple σ v) l

/-- `σ` stabilizes: some finite legal toppling sequence ends at a stable sandpile. -/
def Stabilizes (σ : G.Sandpile) : Prop :=
  ∃ l, G.IsLegal σ l ∧ G.IsStable (G.toppleList σ l)

/-- The odometer of a toppling sequence: the number of topplings at each non-sink vertex. -/
def odometer (l : List G.NonSink) (v : G.NonSink) : ℕ := l.count v

end LaplacianGrowth.Digraph

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The stabilization `σ°` of a sandpile that stabilizes (`chapter-sandpile.tex`, the definition after
`l.toppling-sequence-comparison`): the stable sandpile reached by some legal toppling sequence. By the abelian property
it does not depend on the sequence. -/
noncomputable def stabilization (σ : G.Sandpile) (h : G.Stabilizes σ) : G.Sandpile :=
  G.toppleList σ h.choose

end LaplacianGrowth.Digraph

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `σ + gL` (`L = A - diag(deg)`, the book's graph Laplacian): the sandpile reached from `σ` by toppling each non-sink vertex `v` exactly `g v` times, legal or not (`g`
is meant to be finitely supported; `finsum` is `0` otherwise). -/
noncomputable def toppleBy (σ : G.Sandpile) (g : G.NonSink → ℕ) : G.Sandpile :=
  fun w => σ w + ∑ᶠ v, (g v : ℤ) * G.adj v w - (g w : ℤ) * G.deg w

/-- `σ` stabilizes to `τ`: some legal toppling sequence from `σ` ends at the stable sandpile `τ`. By the abelian property
`τ` is then the stabilization `σ°`. -/
def StabilizesTo (σ τ : G.Sandpile) : Prop :=
  ∃ l, G.IsLegal σ l ∧ G.IsStable τ ∧ G.toppleList σ l = τ

end LaplacianGrowth.Digraph
