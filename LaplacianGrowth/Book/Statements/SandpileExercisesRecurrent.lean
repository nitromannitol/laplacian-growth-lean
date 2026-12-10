import LaplacianGrowth.Book.Statements.Sandpile

/-!
# Statements of exercises: `chapter-sandpile.tex` (the discrete divergence identity, recurrent sandpiles)

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`
(docstring line numbers are lines of `chapter-sandpile.tex` at that pin). The proofs are the theorems of the same names
in `LaplacianGrowth.Book`.

As in `LaplacianGrowth.Book.Statements.Sandpile`: a sandpile is an integer function on the non-sink vertices, a toppling
sequence is a list of non-sink vertices, "the number of topplings of a vertex" is its odometer, and `σ° = τ` is
`StabilizesTo σ τ` (some legal toppling sequence from `σ` ends at the stable sandpile `τ`).
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.discrete-divergence` (65beea4 line 2393): let `G = (V, E)` be a locally finite simple undirected graph (each edge
taken in both directions: `H.toDigraph`), `σ₀` a sandpile on `G`, `σ_t = toppleList σ₀ l` the sandpile after the topplings
of a list `l`, and `u = odometer l` the corresponding odometer. Then for every finite set `U ⊆ V`,
`∑_{w ∈ U, v ∈ V ∖ U} (u(v) - u(w)) 1{{v, w} ∈ E} = ∑_{w ∈ U} (σ_t - σ₀)(w)`.

Reading choices. (1) "After some topplings": any finite list of topplings, legal or not (the book's formula
`σ_t = σ₀ + uL`, recalled by the exercise with "so", holds for both; it is not restated here). (2) Sandpiles and
odometers live on the non-sink vertices, and in a simple graph the sinks are the isolated vertices; so both sums over
`w ∈ U` run over the non-sink vertices of `U` (`U.subtype`), and `v` runs over the non-sink vertices outside `U`. An
isolated vertex has no edge, so it would contribute no term on the left. (3) The sum over `v ∈ V ∖ U` with the indicator of
`{v, w} ∈ E` is a `finsum` over all non-sink `v`; for each `w` only the finitely many neighbours of `w` give a nonzero
term. (4) The differences `u(v) - u(w)` are taken in `ℤ`. -/
def x_discrete_divergence : Prop :=
  ∀ {V : Type u} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite]
    (σ₀ : H.toDigraph.Sandpile) (l : List H.toDigraph.NonSink) (U : Finset V),
    ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0),
        ∑ᶠ v : H.toDigraph.NonSink,
          (if v.1 ∉ U ∧ H.Adj v.1 w.1 then (H.toDigraph.odometer l v : ℤ) - (H.toDigraph.odometer l w : ℤ) else 0)
      = ∑ w ∈ U.subtype (fun v => H.toDigraph.deg v ≠ 0), (H.toDigraph.toppleList σ₀ l w - σ₀ w)

/-- `x.recurrent-absorption` (65beea4 line 2438): in the setting of Section `s.sec:recurrent-sandpiles` (`G` a finite
digraph with a global sink), let `δ` be the sandpile with `δ(v) = deg(v)` at every non-sink vertex and `α = δ - δ°`. Then
every entry of `α` is at least `1`, and `(σ + α)° = σ` for every recurrent sandpile `σ` on `G`.

Reading choices. `δ°` is any `δ'` with `StabilizesTo δ δ'`; the statement includes that such a `δ'` exists (it is unique
by the abelian property), and `(σ + α)° = σ` is `StabilizesTo (σ + α) σ`. -/
def x_recurrent_absorption : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    let δ : G.Sandpile := fun v => (G.deg v.1 : ℤ)
    (∃ δ' : G.Sandpile, G.StabilizesTo δ δ') ∧
    ∀ δ' : G.Sandpile, G.StabilizesTo δ δ' →
      (∀ v : G.NonSink, 1 ≤ (δ - δ') v) ∧
      ∀ σ : G.Sandpile, G.IsRecurrent σ → G.StabilizesTo (σ + (δ - δ')) σ

/-- `x.recurrentsandpile` (65beea4 line 2447): let `G` be a finite digraph with a global sink, and `I` the identity
element of the sandpile group. The inverse of a recurrent sandpile `σ` is the recurrent sandpile `σ̄` with
`(σ + σ̄)° = I`. If `ξ` is a sandpile with `ξ(v) ≥ 3 deg(v) - 3` for all non-sink vertices `v`, then
`σ̄ = (ξ - ξ° - σ)°`: the sandpile `(ξ - ξ° - σ)°` is recurrent and satisfies `(σ + (ξ - ξ° - σ)°)° = I`.

Reading choices. (1) The sandpile group is the group of recurrent sandpiles, identified with `𝒮(G)` by the class map
(`c.sand`); its identity element `I` is the recurrent sandpile whose class in `𝒮(G)` is `0` (there is exactly one, by
`l.rec0` and `l.rec1`), so `I` is any sandpile with these two properties. (2) `ξ°` is any `ξ'` with `StabilizesTo ξ ξ'`
and `(ξ - ξ° - σ)°` is any `τ` with `StabilizesTo (ξ - ξ' - σ) τ`; the statement includes that both exist. (3) "The
inverse can be computed via the formula" is stated as: `τ` has the two properties that define the inverse, it is
recurrent and `(σ + τ)° = I`, for every such `ξ`. -/
def x_recurrentsandpile : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ I : G.Sandpile, G.IsRecurrent I → (QuotientAddGroup.mk I : G.SandpileGroup) = 0 →
    ∀ σ : G.Sandpile, G.IsRecurrent σ →
    ∀ ξ : G.Sandpile, (∀ v : G.NonSink, 3 * (G.deg v.1 : ℤ) - 3 ≤ ξ v) →
      (∃ ξ' : G.Sandpile, G.StabilizesTo ξ ξ') ∧
      ∀ ξ' : G.Sandpile, G.StabilizesTo ξ ξ' →
        (∃ τ : G.Sandpile, G.StabilizesTo (ξ - ξ' - σ) τ) ∧
        ∀ τ : G.Sandpile, G.StabilizesTo (ξ - ξ' - σ) τ → G.IsRecurrent τ ∧ G.StabilizesTo (σ + τ) I

end LaplacianGrowth.Book.Statement
