import LaplacianGrowth.Sandpile.Basic
import LaplacianGrowth.Sandpile.Group
import LaplacianGrowth.Sandpile.Recurrent
import LaplacianGrowth.Sandpile.Burning
import LaplacianGrowth.Graph.Undirected
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Graph.Multigraph
import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Sandpile.Explosive
import LaplacianGrowth.Sandpile.Bootstrap

/-!
# Frozen statements: `chapter-sandpile.tex`

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (re-pinned from `202e94f` through `e62dbdb`; docstring line numbers refer to `65beea4`). These
definitions are frozen: `tools/frozen.py check` fails if one changes. The proofs are the theorems of the same names in
`LaplacianGrowth.Book`.

A toppling sequence is a list of non-sink vertices. A sequence of sandpiles each of which is a successor of the one before
(the book's form) is a legal toppling list (`IsLegal`), and "the number of topplings of a vertex" is its odometer.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- The complete digraph on three vertices without self-loops: the two out-edges of `v` go to the other two vertices. -/
def completeDigraph3 : Digraph (Fin 3) where
  deg _ := 2
  head v i := v.succAbove i

/-- The sandpile on `completeDigraph3` with `k` grains at `v` and none elsewhere. -/
def grainsAt (v : Fin 3) (k : ℤ) : completeDigraph3.Sandpile := fun w => if w.1 = v then k else 0

/-- `E.complete-graph` (65beea4 line 124): on the complete digraph on three vertices, three grains at a vertex stabilize in one
toppling, and four grains at a vertex never stabilize. -/
def E_complete_graph : Prop :=
  ∀ v : Fin 3,
    (∃ x, completeDigraph3.IsLegal (grainsAt v 3) [x] ∧
      completeDigraph3.IsStable (completeDigraph3.toppleList (grainsAt v 3) [x])) ∧
    ¬ completeDigraph3.Stabilizes (grainsAt v 4)

/-- `l.lemma:lap` (65beea4 line 158, least action principle): if `xs` (legal or not) ends at a stable sandpile and `ys` is legal,
both from `σ`, then `ys` is a permutation of a subsequence of `xs`. -/
def l_lemma_lap : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (σ : G.Sandpile) (xs ys : List G.NonSink),
    G.IsStable (G.toppleList σ xs) → G.IsLegal σ ys → ys.Subperm xs

/-- `l.toppling-sequence-comparison` (65beea4 line 192): for two legal sequences from the same sandpile, (a) if the first ends
stable, each vertex topples at most as often in the second; (b) if both end stable, each vertex topples equally often. -/
def l_toppling_sequence_comparison : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (σ : G.Sandpile) (xs ys : List G.NonSink),
    G.IsLegal σ xs → G.IsLegal σ ys →
      (G.IsStable (G.toppleList σ xs) → ∀ v, G.odometer ys v ≤ G.odometer xs v) ∧
      (G.IsStable (G.toppleList σ xs) → G.IsStable (G.toppleList σ ys) → ∀ v, G.odometer ys v = G.odometer xs v)

/-- `l.finite-sandpile-stabilizes` (65beea4 line 228): on a digraph with a global sink, every nonnegative sandpile with finitely
many grains stabilizes. -/
def l_finite_sandpile_stabilizes : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, 0 ≤ σ → (Function.support σ).Finite → G.Stabilizes σ

/-- `c.signed-sandpile-stabilizes` (65beea4 line 276): on a finite digraph with a global sink, every sandpile stabilizes,
including sandpiles with negative entries. -/
def c_signed_sandpile_stabilizes : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Finite V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, G.Stabilizes σ

/-- `l.lemma:rLap-nonsingular` (65beea4 line 622): on a finite digraph with a global sink, the reduced Laplacian is nonsingular
(`rLap` is the book's `−L'`; the sign does not matter here). -/
def l_lemma_rLap_nonsingular : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s → G.rLap.det ≠ 0

/-- `l.size` (65beea4 line 669): on a finite digraph with a global sink, the order of the sandpile group is `|det L'|`
(`rLap` is the book's `−L'`; `|det|` does not see the sign). -/
def l_size : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    Nat.card G.SandpileGroup = G.rLap.det.natAbs

/-- `l.grain` (65beea4 line 739): on a finite digraph with a global sink, every class of `ℤ^{n-1}/ℤ^{n-1}L'` contains a nonnegative
stable sandpile (the lattice `ℤ^{n-1}L'` is that of `rLap = −L'`). -/
def l_grain : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ α : G.NonSink → ℤ, ∃ β : G.Sandpile, 0 ≤ β ∧ G.IsStable β ∧
      (QuotientAddGroup.mk α : G.SandpileGroup) = QuotientAddGroup.mk β

/-- The complete digraph on three vertices with vertex `0` made into a sink by deleting its two out-edges. -/
def completeDigraph3Sink : Digraph (Fin 3) where
  deg v := if v = 0 then 0 else 2
  head v i := v.succAbove ⟨i.1, lt_of_lt_of_le i.2 (by split_ifs <;> omega)⟩

/-- `E.hu` as frozen at book pin `202e94f`, superseded at `e62dbdb` by `E_hu_v2` (the book now displays
`L' = −rLap = [[-2, 1], [1, -2]]`): on `completeDigraph3Sink`, `rLap = [[2, -1], [-1, 2]]`, and the stable sandpiles `0` and
`1` (Figure `fig:zero`) are distinct, differ by the sum of the two rows of `rLap`, and lie in the class of the identity. -/
def E_hu : Prop :=
  (∀ v w : completeDigraph3Sink.NonSink, completeDigraph3Sink.rLap v w = if v = w then 2 else -1) ∧
  completeDigraph3Sink.IsStable 0 ∧ completeDigraph3Sink.IsStable (fun _ => 1) ∧
  (0 : completeDigraph3Sink.Sandpile) ≠ (fun _ => 1) ∧
  (fun w => ∑ v, completeDigraph3Sink.rLap v w) = (fun _ => (1 : ℤ)) ∧
  (QuotientAddGroup.mk 0 : completeDigraph3Sink.SandpileGroup) = QuotientAddGroup.mk (fun _ => 1)

/-- The book's graph Laplacian `L = A − diag(deg)` (`chapter-sandpile.tex`, 65beea4, Section `s.sec:basic-properties`):
the negative of the library's `Digraph.lap`. Book statements in which the sign of `L` is visible use this name. -/
abbrev graphLaplacian {V : Type*} [DecidableEq V] (G : Digraph V) : Matrix V V ℤ := -G.lap

/-- The book's reduced Laplacian `L'` (`chapter-sandpile.tex`, 65beea4, Section `s.sec:sandpile-group`): `L` with the row
and column of the sink deleted, indexed by the non-sink vertices; the negative of the library's `Digraph.rLap`. -/
abbrev reducedLaplacian {V : Type*} [DecidableEq V] (G : Digraph V) : Matrix G.NonSink G.NonSink ℤ := -G.rLap

/-- `E.hu` (65beea4 line 763). Successor of `E_hu` at book pin `e62dbdb`, in the book's sign: on the complete digraph on
three vertices with vertex `0` made a sink by deleting its two out-edges, the reduced Laplacian is `L' = [[-2, 1], [1, -2]]`;
the stable sandpiles `0` (left of Figure `fig:zero`) and `1` (right) are distinct, the right one is obtained from the left one
by subtracting the two rows of `L'`, and both lie in the class of the identity. -/
def E_hu_v2 : Prop :=
  (∀ v w : completeDigraph3Sink.NonSink, reducedLaplacian completeDigraph3Sink v w = if v = w then -2 else 1) ∧
  completeDigraph3Sink.IsStable 0 ∧ completeDigraph3Sink.IsStable (fun _ => 1) ∧
  (0 : completeDigraph3Sink.Sandpile) ≠ (fun _ => 1) ∧
  (fun w => (0 : completeDigraph3Sink.Sandpile) w - ∑ v, reducedLaplacian completeDigraph3Sink v w) = (fun _ => (1 : ℤ)) ∧
  (QuotientAddGroup.mk 0 : completeDigraph3Sink.SandpileGroup) = QuotientAddGroup.mk (fun _ => 1)

/-- `l.lemma:basic-rec-sandpile-equivalence` (65beea4 line 799): on a finite digraph with a global sink, if `σ` is recurrent and
`ξ ≥ 0`, then `(σ + ξ)°` exists and is recurrent. -/
def l_lemma_basic_rec_sandpile_equivalence : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ ξ : G.Sandpile, G.IsRecurrent σ → 0 ≤ ξ →
      (∃ τ, G.StabilizesTo (σ + ξ) τ) ∧ ∀ τ, G.StabilizesTo (σ + ξ) τ → G.IsRecurrent τ

/-- `l.rec0` (65beea4 line 825): every class of `ℤ^{n-1}/ℤ^{n-1}L'` contains a recurrent sandpile. -/
def l_rec0 : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ α : G.NonSink → ℤ, ∃ σ : G.Sandpile, G.IsRecurrent σ ∧
      (QuotientAddGroup.mk α : G.SandpileGroup) = QuotientAddGroup.mk σ

/-- `l.rec1` (65beea4 line 863): every class of `ℤ^{n-1}/ℤ^{n-1}L'` contains at most one recurrent sandpile. -/
def l_rec1 : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ ξ : G.Sandpile, G.IsRecurrent σ → G.IsRecurrent ξ →
      (QuotientAddGroup.mk σ : G.SandpileGroup) = QuotientAddGroup.mk ξ → σ = ξ

/-- `c.sand` (65beea4 line 904): the recurrent sandpiles under `(σ, ξ) ↦ (σ + ξ)°` form an abelian group isomorphic to `𝒮(G)` via
the class map. Stated as: the class map is a bijection from the recurrent sandpiles onto `𝒮(G)`, the operation is defined
on recurrent sandpiles and stays recurrent, and the class map carries it to addition (so the group structure of `𝒮(G)`
transports to the recurrent sandpiles). -/
def c_sand : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    Function.Bijective (fun σ : {σ : G.Sandpile // G.IsRecurrent σ} => (QuotientAddGroup.mk σ.1 : G.SandpileGroup)) ∧
    ∀ σ ξ : G.Sandpile, G.IsRecurrent σ → G.IsRecurrent ξ →
      (∃ τ, G.StabilizesTo (σ + ξ) τ) ∧
      ∀ τ, G.StabilizesTo (σ + ξ) τ → G.IsRecurrent τ ∧
        (QuotientAddGroup.mk τ : G.SandpileGroup) = QuotientAddGroup.mk σ + QuotientAddGroup.mk ξ

/-- `l.route-grains` (65beea4 line 991): on a finite digraph with a global sink, if `σ, α ≥ 0`, `(σ + α)° = σ`, and every non-sink
vertex can be reached by a directed path from the support of `α`, then `σ` is recurrent. -/
def l_route_grains : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ α : G.Sandpile, 0 ≤ σ → 0 ≤ α → G.StabilizesTo (σ + α) σ →
      (∀ w : G.NonSink, ∃ v : G.NonSink, α v ≠ 0 ∧ G.Reaches v.1 w.1) → G.IsRecurrent σ

/-- `l.eq` (65beea4 line 1031): for a nonnegative sandpile `σ` on a finite digraph with a global sink `s`, these are equivalent:
(1) `σ` is recurrent; (2) if `ξ` is reachable from `σ`, then `σ` is reachable from `ξ`; (3) `σ` is reachable from every
`E_v(σ) = (σ + δ_v)°`; (4) each strongly connected component of `G ∖ s` contains a vertex `v` such that `σ` is reachable
from `E_v(σ)`. -/
def l_eq : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, 0 ≤ σ →
      List.TFAE
        [G.IsRecurrent σ,
         ∀ ξ, G.ReachableFrom σ ξ → G.ReachableFrom ξ σ,
         ∀ (v : G.NonSink) (τ : G.Sandpile), G.StabilizesTo (σ + Pi.single v 1) τ → G.ReachableFrom τ σ,
         ∀ w : G.NonSink, ∃ v : G.NonSink, G.ReachesAvoiding s v.1 w.1 ∧ G.ReachesAvoiding s w.1 v.1 ∧
           ∀ τ : G.Sandpile, G.StabilizesTo (σ + Pi.single v 1) τ → G.ReachableFrom τ σ]

/-- `c.corollary:least-action-principle` (65beea4 line 1259): on any digraph, if `g ≥ 0` is finitely supported (and lives on the
non-sink vertices) and `σ + gL` is stable (`L = A - diag(deg)`, the book's graph Laplacian; `toppleBy σ g`), then every legal toppling sequence from `σ` has odometer at most `g`, and there
is no infinite legal toppling sequence from `σ`. -/
def c_corollary_least_action_principle : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (σ : G.Sandpile) (g : G.NonSink → ℕ),
    (Function.support g).Finite → G.IsStable (G.toppleBy σ g) →
      (∀ ys, G.IsLegal σ ys → ∀ v, G.odometer ys v ≤ g v) ∧
      ¬ ∃ f : ℕ → G.NonSink, ∀ n, G.IsLegal σ ((List.range n).map f)

/-- `l.burn` (65beea4 line 1086, Dhar's burning algorithm): let `G` be the Eulerian digraph with sink `s` obtained from a finite
Eulerian digraph `H`, and `β v = deg v - indeg v` for `v ≠ s` (in `G`). (a) A sandpile `σ` is recurrent iff
`(σ + β)° = σ`. (b) If `σ` is recurrent, each non-sink vertex topples exactly once in the stabilization of `σ + β`. -/
def l_burn : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (H : Digraph V) (s : V), H.IsEulerian →
    let G := H.deleteOut s
    let β : G.Sandpile := fun v => (G.deg v : ℤ) - G.indeg v
    (∀ σ : G.Sandpile, G.IsRecurrent σ ↔ G.StabilizesTo (σ + β) σ) ∧
    (∀ σ : G.Sandpile, G.IsRecurrent σ → ∀ l, G.IsLegal (σ + β) l → G.IsStable (G.toppleList (σ + β) l) →
      ∀ v, l.count v = 1)

/-- `l.defi` (65beea4 line 1188): on an Eulerian digraph with sink, a stable sandpile is recurrent iff it has no forbidden
subconfiguration. -/
def l_defi : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (H : Digraph V) (s : V), H.IsEulerian →
    ∀ σ : (H.deleteOut s).Sandpile, (H.deleteOut s).IsStable σ →
      ((H.deleteOut s).IsRecurrent σ ↔ ¬ (H.deleteOut s).HasForbidden σ)

/-- `p.eulerian-sink` (65beea4 line 1217): for a finite Eulerian digraph `H`, the sandpile groups of `H` with the out-edges of `v`
deleted and of `H` with the out-edges of `w` deleted are isomorphic, for all `v, w`. -/
def p_eulerian_sink : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (H : Digraph V), H.IsEulerian →
    ∀ v w : V, Nonempty ((H.deleteOut v).SandpileGroup ≃+ (H.deleteOut w).SandpileGroup)

/-- `l.lemma:stabilize-dichot` (65beea4 line 394): on a finite connected simple graph with at least two vertices (each edge doubled),
for a nonnegative sandpile `σ₀`: (a) if `σ₀` stabilizes, two adjacent vertices do not topple during the stabilization;
(b) if it does not stabilize, every vertex topples infinitely often in every maximal toppling sequence (such sequences are
then infinite: a finite maximal legal sequence ends at a stable sandpile). -/
def l_lemma_stabilize_dichot : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    2 ≤ Fintype.card V → ∀ σ₀ : H.toDigraph.Sandpile, 0 ≤ σ₀ →
      (∀ l, H.toDigraph.IsLegal σ₀ l → H.toDigraph.IsStable (H.toDigraph.toppleList σ₀ l) →
        ∃ v w : H.toDigraph.NonSink, H.Adj v.1 w.1 ∧ v ∉ l ∧ w ∉ l) ∧
      (¬ H.toDigraph.Stabilizes σ₀ → ∀ f : ℕ → H.toDigraph.NonSink,
        (∀ n, H.toDigraph.IsLegal σ₀ ((List.range n).map f)) → ∀ v, {n | f n = v}.Infinite)

/-- `l.lemma:stabilize-finite-graph-no-sink` (65beea4 line 474): on a finite connected simple graph `G = (V, E)` with at least two
vertices, (a) every nonnegative sandpile with fewer than `|E|` grains stabilizes, and (b) some sandpile with `|E|` grains does
not stabilize (the book's example is nonnegative). -/
def l_lemma_stabilize_finite_graph_no_sink : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    2 ≤ Fintype.card V →
      (∀ σ₀ : H.toDigraph.Sandpile, 0 ≤ σ₀ → ∑ v, σ₀ v < H.edgeFinset.card → H.toDigraph.Stabilizes σ₀) ∧
      (∃ σ₀ : H.toDigraph.Sandpile, 0 ≤ σ₀ ∧ ∑ v, σ₀ v = H.edgeFinset.card ∧ ¬ H.toDigraph.Stabilizes σ₀)

/-- `l.lemma:tardos-bound` (65beea4 line 507): on a finite connected simple graph with at least two vertices, if a nonnegative
sandpile with `N` grains stabilizes, the number of topplings is at most `N · diam(G) · |V|`. -/
def l_lemma_tardos_bound : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    2 ≤ Fintype.card V → ∀ σ : H.toDigraph.Sandpile, 0 ≤ σ → ∀ l, H.toDigraph.IsLegal σ l →
      H.toDigraph.IsStable (H.toDigraph.toppleList σ l) →
        (l.length : ℤ) ≤ (∑ v, σ v) * H.diam * Fintype.card V

/-- `l.com` (65beea4 line 350): on a digraph with a global sink, the grain addition operators `E_v(σ) = (σ + δ_v)°` (on nonnegative
sandpiles with finitely many grains) commute: `E_w (E_v σ) = E_v (E_w σ)`. Here `E_v σ = τ` is `StabilizesTo (σ + δ_v) τ`. -/
def l_com : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ : G.Sandpile, 0 ≤ σ → (Function.support σ).Finite → ∀ v w : G.NonSink, ∀ τ₁ τ₂ τ₃ τ₄ : G.Sandpile,
      G.StabilizesTo (σ + Pi.single v 1) τ₁ → G.StabilizesTo (τ₁ + Pi.single w 1) τ₂ →
        G.StabilizesTo (σ + Pi.single w 1) τ₃ → G.StabilizesTo (τ₃ + Pi.single v 1) τ₄ → τ₂ = τ₄

/-- `cor:after-l.com` (unlabelled corollary after `l.com`, 65beea4 line 372): on a digraph with a global sink, for non-sink
vertices `v_1, ..., v_k` (`k ≥ 1`) and a nonnegative sandpile `σ` with finitely many grains,
`(E_{v_k} ∘ ⋯ ∘ E_{v_1})(σ) = (σ + ∑_i δ_{v_i})°`. As in `l_com`, `E_v σ = τ` is `StabilizesTo (σ + δ_v) τ`: if `τ 0 = σ` and
`τ (i + 1) = E_{v_{i+1}} (τ i)` for `i < k`, then `σ + ∑_i δ_{v_i}` stabilizes to `τ k`. -/
def cor_after_l_com : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ vs : List G.NonSink, vs ≠ [] → ∀ σ : G.Sandpile, 0 ≤ σ → (Function.support σ).Finite →
      ∀ τ : ℕ → G.Sandpile, τ 0 = σ → (∀ i (h : i < vs.length), G.StabilizesTo (τ i + Pi.single vs[i] 1) (τ (i + 1))) →
        G.StabilizesTo (σ + (vs.map fun v => (Pi.single v 1 : G.Sandpile)).sum) (τ vs.length)

/-- `p.resistancebound` (65beea4 line 290): on a digraph with a global sink `s`, if `σ ≥ 0` has `∑_x σ(x) E_x τ_s < ∞`, then `σ`
stabilizes, and the number of grain moves of any legal stabilizing sequence (`deg v` per toppling of `v`) is at most
`∑_x σ(x) E_x τ_s`. -/
def p_resistancebound : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V) (s : V), G.IsGlobalSink s → ∀ σ : G.Sandpile, 0 ≤ σ →
    ∑' x : G.NonSink, ((σ x).toNat : ENNReal) * G.expHitTime {s} x < ⊤ →
      G.Stabilizes σ ∧ ∀ l, G.IsLegal σ l → G.IsStable (G.toppleList σ l) →
        ((l.map fun v => G.deg v.1).sum : ENNReal) ≤ ∑' x : G.NonSink, ((σ x).toNat : ENNReal) * G.expHitTime {s} x

/-- `l.toppled-edges` (65beea4 line 430): let `M` be an undirected multigraph without self-loops, finite or infinite, in
which every vertex has finite degree, regarded as a digraph with the vertices of `S` made sinks (`M.toDigraph S`). Let
`σ₀ ≥ 0` have `N` grains. For a legal toppling sequence and a time `t` (its first `t` topplings form a legal list `l`), at
most `N` edges of `M` have an endpoint in the set `W` of vertices that topple in `l`. (Sandpiles live on the non-sink
vertices, so `N` counts the grains off the sinks; grains on a sink never move.) -/
def l_toppled_edges : Prop :=
  ∀ {V : Type u} {E : Type u} [DecidableEq V] (M : Multigraph V E) (S : Set V) (σ₀ : (M.toDigraph S).Sandpile),
    0 ≤ σ₀ → (Function.support σ₀).Finite → ∀ l : List (M.toDigraph S).NonSink, (M.toDigraph S).IsLegal σ₀ l →
      {e : E | ∃ v ∈ l, v.1 ∈ M.ends e}.encard ≤ ((∑ᶠ x, σ₀ x).toNat : ℕ∞)

/-- `l.lemma:stabilize-on-infinite-graph` (65beea4 line 553): let `G` be a connected locally finite simple graph, `σ₀ ≥ 0`
a sandpile with `N` grains, and `B` the set of vertices at graph distance at most `N` from `supp σ₀`. If `B` is not the
whole vertex set, then no grain ever leaves `B` (every legal toppling sequence leaves no grain outside `B`), `σ₀`
stabilizes, and the number of grain moves of a legal stabilizing sequence (`deg v` per toppling of `v`) is at most
`∑_{x ∈ B} σ₀(x) E_x τ_{B^c}`, with `E_x τ_{B^c}` the expected exit time of `B` for simple random walk from `x`. -/
def l_lemma_stabilize_on_infinite_graph : Prop :=
  ∀ {V : Type u} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [H.LocallyFinite], H.Connected →
    ∀ σ₀ : H.toDigraph.Sandpile, 0 ≤ σ₀ → (Function.support σ₀).Finite →
      ∀ B : Set V, B = {y | ∃ x : H.toDigraph.NonSink, σ₀ x ≠ 0 ∧ (H.dist x.1 y : ℤ) ≤ ∑ᶠ z, σ₀ z} → B ≠ Set.univ →
        (∀ l, H.toDigraph.IsLegal σ₀ l → ∀ x : H.toDigraph.NonSink, x.1 ∉ B → H.toDigraph.toppleList σ₀ l x = 0) ∧
        H.toDigraph.Stabilizes σ₀ ∧
        ∀ l, H.toDigraph.IsLegal σ₀ l → H.toDigraph.IsStable (H.toDigraph.toppleList σ₀ l) →
          ((l.map fun v => H.toDigraph.deg v.1).sum : ENNReal) ≤
            ∑' x : {x : H.toDigraph.NonSink // x.1 ∈ B}, ((σ₀ x.1).toNat : ENNReal) * H.toDigraph.expHitTime Bᶜ x.1.1

/-- `E.zero-one-robust` (65beea4 line 1284): let `σ` be a periodic sandpile on `ℤ` that takes values `0` or `1` and is not
identically `1`. Then `σ` is robust. Here `ℤ` is `zd 1` and periodic means `σ(x + p) = σ(x)` for all `x`, for some
integer `p ≥ 1` (the book does not define "periodic"). -/
def E_zero_one_robust : Prop :=
  ∀ σ : (zd 1).Sandpile,
    (∃ p : ℕ, 0 < p ∧ ∀ x : (zd 1).NonSink, σ ⟨x.1 + fun _ => (p : ℤ), x.2⟩ = σ x) →
    (∀ x, σ x = 0 ∨ σ x = 1) →
    ¬ (∀ x, σ x = 1) →
    (zd 1).IsRobust σ

/-- `l.parallel-dominates` (65beea4 line 1407): let `d ≥ 1`, let `σ` be a sandpile on `ℤ^d`, and let `(u_t)_{t ≥ 0}` be the
parallel toppling odometers started from `σ`. (a) For every finite legal toppling sequence from `σ` there is an integer
`t ≥ 0` such that `u_t` is at least the odometer of the finite sequence. (b) If `σ` stabilizes with final odometer `u`,
then `u_t = u` for some integer `t ≥ 0`. -/
def l_parallel_dominates : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ : (Fin d → ℤ) → ℤ,
    (∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l →
      ∃ t : ℕ, ∀ v : (zd d).NonSink, (zd d).odometer l v ≤ (zd d).parallelToppleOdometer σ t v.1) ∧
    (∀ u : (zd d).NonSink → ℕ,
      (∃ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l ∧ (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l) ∧
        ∀ v, (zd d).odometer l v = u v) →
      ∃ t : ℕ, ∀ v : (zd d).NonSink, (zd d).parallelToppleOdometer σ t v.1 = u v)

/-- `l.symmetry_lemma` (65beea4 line 1454): let `d ≥ 1`, let `σ₀` be a sandpile on `ℤ^d`, and let `(σ_t, u_t)_{t ≥ 0}` be its
parallel toppling process. Let `φ` be a graph automorphism of `ℤ^d`. If `σ₀ ∘ φ = σ₀`, then `σ_t ∘ φ = σ_t` and
`u_t ∘ φ = u_t` for every integer `t ≥ 0`. -/
def l_symmetry_lemma : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ₀ : (Fin d → ℤ) → ℤ, ∀ φ : (Fin d → ℤ) ≃ (Fin d → ℤ), (zd d).IsAutomorphism φ →
    σ₀ ∘ φ = σ₀ → ∀ t : ℕ,
      (zd d).parallelSandpile σ₀ t ∘ φ = (zd d).parallelSandpile σ₀ t ∧
        (zd d).parallelToppleOdometer σ₀ t ∘ φ = (zd d).parallelToppleOdometer σ₀ t

/-- `l.lemma:monotonicity_lemma` (65beea4 line 1487): let `d ≥ 1`, and let `e = 𝐞_i` for some `1 ≤ i ≤ d` or `e = 𝐞_i - 𝐞_j`
for distinct `1 ≤ i, j ≤ d`. Let `σ₀` be a sandpile on `ℤ^d`, and let `(σ_t, u_t)_{t ≥ 0}` be its parallel toppling process.
Suppose `σ₀ ∘ φ_e = σ₀` and `σ₀` is decreasing in direction `e` on the half-space `{x : x · e ≥ 0}`. Then for every integer
`t ≥ 0`, the odometer `u_t` is invariant under `φ_e` and is decreasing in direction `e` on this half-space. -/
def l_lemma_monotonicity_lemma : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ e : Fin d → ℤ,
    ((∃ i : Fin d, e = Pi.single i 1) ∨ (∃ i j : Fin d, i ≠ j ∧ e = Pi.single i 1 - Pi.single j 1)) →
    ∀ σ₀ : (Fin d → ℤ) → ℤ, σ₀ ∘ zdReflection e = σ₀ → IsDecreasingOn σ₀ (zdHalfSpace e) e →
      ∀ t : ℕ, (zd d).parallelToppleOdometer σ₀ t ∘ zdReflection e = (zd d).parallelToppleOdometer σ₀ t ∧
        IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) (zdHalfSpace e) e

/-- `p.compact-growth-sandpile` (65beea4 line 1609): for every `d ≥ 1` and every integer `b` with `0 ≤ b ≤ 2d - 2` there are
constants `c = c(d) > 0` and `C = C(d, b) < ∞` with the following property. Let `η : ℤ^d → ℤ` satisfy `η ≤ b`. (a) For every
integer `n ≥ 0` the sandpile `η + n δ_0` stabilizes. (b) For every sufficiently large integer `n`, the final odometer
`u_∞^{(n)}` of `η + n δ_0` satisfies `{u_∞^{(n)} > 0} ⊆ {x : |x|_∞ ≤ C n^{1/d}}`. (c) If `η ≥ 0`, then for every sufficiently
large `n`, `{x : |x|_1 < c n^{1/d}} ⊆ {u_∞^{(n)} > 0}`. -/
def p_compact_growth_sandpile : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ b : ℤ, 0 ≤ b → b ≤ 2 * (d : ℤ) - 2 → ∃ C : ℝ,
    ∀ η : (Fin d → ℤ) → ℤ, (∀ x, η x ≤ b) →
      (∀ n : ℕ, (zd d).Stabilizes (zdSandpile (η + Pi.single 0 (n : ℤ)))) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : List (zd d).NonSink,
        (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l →
        (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) l) →
          ∀ v : (zd d).NonSink, 0 < (zd d).odometer l v →
            ∀ i : Fin d, ((|v.1 i| : ℤ) : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / d)) ∧
      ((∀ x, 0 ≤ η x) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : List (zd d).NonSink,
          (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l →
          (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) l) →
            ∀ v : (zd d).NonSink, ((∑ i, |v.1 i| : ℤ) : ℝ) < c * (n : ℝ) ^ ((1 : ℝ) / d) →
              0 < (zd d).odometer l v)

/-- `p.cubic-limitshape-redig` (65beea4 line 1793): let `d ≥ 1` and `n ≥ 2` be integers. The sandpile `(2d - 2) + n δ_0` on
`ℤ^d` stabilizes. If `u_∞^{(n)}` is its final odometer, then there exists a nonnegative integer `K_n` such that
`{u_∞^{(n)} > 0} = {x : |x|_∞ ≤ K_n}`. -/
def p_cubic_limitshape_redig : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 2 ≤ n →
    (zd d).Stabilizes (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) ∧
    ∀ l : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) l) →
        ∃ K : ℕ, ∀ v : (zd d).NonSink, 0 < (zd d).odometer l v ↔ ∀ i : Fin d, |v.1 i| ≤ (K : ℤ)

/-- `l.lemma:robust-test` (65beea4 line 1872): let `G` be a strongly connected, locally finite digraph, and let `v` be a
non-sink vertex of `G`. (a) Let `η` be a sandpile on `G`, and let `ξ ≥ 0` be finitely supported. There is an integer `n ≥ 0`
and a finite legal toppling sequence from `η + n δ_v` whose final sandpile is at least `η + ξ`. (b) A sandpile `η` on `G` is
robust if and only if `η + n δ_v` stabilizes for every integer `n ≥ 0`. -/
def l_lemma_robust_test : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsStronglyConnected → G.IsLocallyFinite → ∀ v : G.NonSink,
    (∀ η ξ : G.Sandpile, 0 ≤ ξ → (Function.support ξ).Finite →
      ∃ n : ℕ, ∃ l : List G.NonSink, G.IsLegal (η + Pi.single v (n : ℤ)) l ∧
        η + ξ ≤ G.toppleList (η + Pi.single v (n : ℤ)) l) ∧
    (∀ η : G.Sandpile, G.IsRobust η ↔ ∀ n : ℕ, G.Stabilizes (η + Pi.single v (n : ℤ)))

/-- `l.robust-low-background` (65beea4 line 1945): let `d ≥ 1`. If a sandpile `η` on `ℤ^d` is bounded from above pointwise by
`2d - 2`, then `η` is robust. -/
def l_robust_low_background : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ η : (Fin d → ℤ) → ℤ, (∀ x, η x ≤ 2 * (d : ℤ) - 2) → (zd d).IsRobust (zdSandpile η)

/-- `l.lemma:iid-exploding-2d` (65beea4 line 2028): let `p ∈ (0, 1]` and let `η` be the i.i.d. random background on `ℤ^2`
with `η(x) = 3` with probability `p` and `η(x) = 2` otherwise. Then `η` is explosive with probability one. Here the i.i.d.
background is the canonical one: the coordinate process under the product measure `Measure.infinitePi` of copies of
`threeTwoLaw p`. -/
def l_lemma_iid_exploding_2d : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ᵐ η ∂(MeasureTheory.Measure.infinitePi fun _ : Fin 2 → ℤ => threeTwoLaw p), (zd 2).IsExplosive (zdSandpile η)

/-- `l.lemma:robust-criteria` (65beea4 line 2087): let `d ≥ 1`, let `η` be a stable sandpile on `ℤ^d`, and let
`1 ≤ n_1 < n_2 < ⋯` be integers. Suppose `η(x) ≤ 2d - 2` when `|x|_∞ = n_i` for some `i ≥ 1`. Then `η` is robust. -/
def l_lemma_robust_criteria : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ η : (Fin d → ℤ) → ℤ, (zd d).IsStable (zdSandpile η) →
    ∀ n : ℕ → ℕ, 1 ≤ n 0 → StrictMono n →
      (∀ x : Fin d → ℤ, ∀ i : ℕ, ((∀ k, |x k| ≤ (n i : ℤ)) ∧ ∃ k, |x k| = (n i : ℤ)) → η x ≤ 2 * (d : ℤ) - 2) →
        (zd d).IsRobust (zdSandpile η)

/-- `l.lemma:toppling-inf-often-criteria` (65beea4 line 2131). A first encoding without `[Nonempty V]`
(which fails for the empty vertex type) was replaced by this one before it was frozen: the book's digraphs have a vertex. Let `σ` be a sandpile on a locally finite Eulerian digraph `G`.
(a) If `σ` stabilizes, then some vertex of `G` never topples. (b) If, under the parallel toppling procedure, every vertex
eventually topples, then all vertices topple infinitely often. -/
def l_lemma_toppling_inf_often_criteria_v2 : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Nonempty V] (G : Digraph V), G.IsEulerianLF → ∀ σ : G.Sandpile,
    (∀ l : List G.NonSink, G.IsLegal σ l → G.IsStable (G.toppleList σ l) →
      ∃ v : V, ∀ hv : G.deg v ≠ 0, G.odometer l ⟨v, hv⟩ = 0) ∧
    ((∀ v : V, ∃ t : ℕ, 0 < G.parallelToppleOdometer (G.toHeights σ) t v) →
      ∀ v : V, ∀ k : ℕ, ∃ t : ℕ, k < G.parallelToppleOdometer (G.toHeights σ) t v)

/-- `l.lemma:large-deviation-bp` (65beea4 line 2184): for every integer `d ≥ 1` and every `p ∈ (0, 1]` there exists
`c = c(d, p) > 0` with the following property. Let `n ≥ 1` be an integer and let `n_1, …, n_d` be integers in `{n, n + 1}`.
If the sites of the box `{1, …, n_1} × ⋯ × {1, …, n_d}` are initially infected independently with probability `p`, then the
probability that this box is not internally spanned (under bootstrap percolation of threshold `d` in the box) is at most
`exp (-c n)`. The initial state is the coordinate process under the product measure `Measure.infinitePi` of copies of
`bernoulliLaw p` on all of `ℤ^d`; the event depends only on the sites of the box. -/
def l_lemma_large_deviation_bp : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ p : ℝ, 0 < p → p ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → ∀ m : Fin d → ℕ, (∀ i, m i = n ∨ m i = n + 1) →
      MeasureTheory.Measure.infinitePi (fun _ : Fin d → ℤ => bernoulliLaw p)
          {ω : (Fin d → ℤ) → Bool | ¬ IsInternallySpanned d (bpBox m) {x | ω x = true}} ≤
        ENNReal.ofReal (Real.exp (-c * n))

/-- `p.higherd-exploding` (65beea4 line 2315): let `d ≥ 2` be an integer, let `p ∈ (0, 1]`, and let `η` be an i.i.d. random
background on `ℤ^d` such that, for every `x`, `d ≤ η(x) ≤ 2d - 1` and `ℙ{η(x) = 2d - 1} = p`. Then `η` is explosive almost
surely. The i.i.d. background is the canonical one: the coordinate process under `Measure.infinitePi` of copies of a
probability law `ν` on `ℤ` which is carried by `{d, …, 2d - 1}` and gives mass `p` to `2d - 1` (the book leaves the rest of
the law arbitrary, so `ν` is universally quantified). -/
def p_higherd_exploding : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ ν : MeasureTheory.Measure ℤ, MeasureTheory.IsProbabilityMeasure ν →
      ν (Set.Icc (d : ℤ) (2 * d - 1))ᶜ = 0 → ν {2 * (d : ℤ) - 1} = ENNReal.ofReal p →
        ∀ᵐ η ∂(MeasureTheory.Measure.infinitePi fun _ : Fin d → ℤ => ν), (zd d).IsExplosive (zdSandpile η)

end LaplacianGrowth.Book.Statement
