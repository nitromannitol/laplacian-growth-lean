import LaplacianGrowth.Rotor.Basic
import LaplacianGrowth.Rotor.Routing
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.Range
import LaplacianGrowth.Rotor.LivePath
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Rotor.DirectedLattice
import LaplacianGrowth.Rotor.HalfDual
import LaplacianGrowth.Rotor.MirrorWalk
import LaplacianGrowth.Rotor.Experiments
import LaplacianGrowth.Rotor.SquareLattice
import LaplacianGrowth.Rotor.Comb
import LaplacianGrowth.Sandpile.Recurrent

/-!
# Frozen statements: `chapter-rotor-basic.tex`

One `Prop` per book `\label`, as in `Statements/Sandpile.lean`. Book pin `65beea4` (re-pinned from `202e94f` through `e62dbdb`; docstring line numbers refer to `65beea4`). A sequence of particle-and-rotor states,
each a successor of the one before, is a legal actuation list (`IsLegalAct`), and the number of times a vertex actuates is
its count in the list.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `l.rotor-hits-absorbing-set` (65beea4 line 107): on a finite digraph, if `Z` is nonempty and every vertex outside `Z` has a
directed path to `Z`, every rotor walk stopped on first entering `Z` stops after finitely many steps. -/
def l_rotor_hits_absorbing_set : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (Z : Set V), Z.Nonempty →
    (∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) →
      ∀ (ρ : G.RotorConfig Z) (x : V), ∃ n, (G.walkStep^[n] (ρ, x)).2 ∈ Z

/-- `l.abelian-rotor` (65beea4 line 150): with `Z` as above and a fixed mechanism, for two legal actuation sequences from the same
state: (a) if the first ends stable, each vertex actuates at most as often in the second; (b) if both end stable, they end
at the same state, and each vertex actuates equally often. -/
def l_abelian_rotor : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (Z : Set V), Z.Nonempty →
    (∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) →
      ∀ (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z}), G.IsLegalAct s xs → G.IsLegalAct s ys →
        ((G.actuateList s xs).IsStable → ∀ v, ys.count v ≤ xs.count v) ∧
        ((G.actuateList s xs).IsStable → (G.actuateList s ys).IsStable →
          G.actuateList s xs = G.actuateList s ys ∧ ∀ v, ys.count v = xs.count v)

/-- `l.bij` (65beea4 line 400): on a finite digraph with global sink `s` and `v ≠ s`, the particle addition operator `E_v` is a
permutation of the acyclic rotor configurations (rotors on `V ∖ {s}`). -/
def l_bij : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s → ∀ v, v ≠ s →
    ∃ e : {ρ : G.RotorConfig {s} // G.IsAcyclic ρ} ≃ {ρ : G.RotorConfig {s} // G.IsAcyclic ρ},
      ∀ ρ, G.RoutesTo (Pi.single v 1) ρ.1 (e ρ).1

/-- `l.rotor-action-equivalence` (65beea4 line 426): for an acyclic `ρ`, particle configurations equivalent modulo `Δ'` route `ρ` to the
same configuration. -/
def l_rotor_action_equivalence : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ : G.RotorConfig {s}, G.IsAcyclic ρ → ∀ σ₁ σ₂ : V → ℕ,
      (fun u : G.NonSink => (σ₁ u.1 : ℤ) - σ₂ u.1) ∈ G.rowLattice →
        ∀ ρ₁ ρ₂, G.RoutesTo σ₁ ρ ρ₁ → G.RoutesTo σ₂ ρ ρ₂ → ρ₁ = ρ₂

/-- `l.rotor-action-transitive` (65beea4 line 454): any acyclic `ρ₁` is reached from any acyclic `ρ` by routing some particle
configuration. -/
def l_rotor_action_transitive : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ ρ₁ : G.RotorConfig {s}, G.IsAcyclic ρ → G.IsAcyclic ρ₁ → ∃ σ : V → ℕ, G.RoutesTo σ ρ ρ₁

/-- `l.recurrent-rotors-acyclic` (65beea4 line 496): a rotor configuration is reachable from every rotor configuration iff it is
acyclic. -/
def l_recurrent_rotors_acyclic : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ : G.RotorConfig {s}, (∀ ρ₀, G.RotorReachable ρ₀ ρ) ↔ G.IsAcyclic ρ

/-- `p.acyclic-reachability` (65beea4 line 521): for a rotor configuration `ρ`, these are equivalent: (1) `ρ` is acyclic; (2) `ρ` is
reachable from every rotor configuration; (3) if `ρ₀` is reachable from `ρ`, then `ρ` is reachable from `ρ₀`; (4) `ρ` is
reachable from every `E_v(ρ)`, `v ≠ s`; (5) each strongly connected component of `V ∖ {s}` contains a `v` with `ρ` reachable
from `E_v(ρ)`. -/
def p_acyclic_reachability : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ ρ : G.RotorConfig {s},
      List.TFAE
        [G.IsAcyclic ρ,
         ∀ ρ₀, G.RotorReachable ρ₀ ρ,
         ∀ ρ₀, G.RotorReachable ρ ρ₀ → G.RotorReachable ρ₀ ρ,
         ∀ v, v ≠ s → ∀ ρ', G.RoutesTo (Pi.single v 1) ρ ρ' → G.RotorReachable ρ' ρ,
         ∀ w, w ≠ s → ∃ v, v ≠ s ∧ G.ReachesAvoiding s v w ∧ G.ReachesAvoiding s w v ∧
           ∀ ρ', G.RoutesTo (Pi.single v 1) ρ ρ' → G.RotorReachable ρ' ρ]

/-- `l.rotor-action-free` (65beea4 line 563): recurrent sandpiles `σ₁, σ₂` with `σ₁(ρ) = σ₂(ρ)` for an acyclic `ρ` are equal. -/
def l_rotor_action_free : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ σ₁ σ₂ : G.Sandpile, G.IsRecurrent σ₁ → G.IsRecurrent σ₂ → ∀ ρ : G.RotorConfig {s}, G.IsAcyclic ρ →
      (∃ ρ', G.RoutesTo (Sandpile.toParticles G σ₁) ρ ρ' ∧ G.RoutesTo (Sandpile.toParticles G σ₂) ρ ρ') → σ₁ = σ₂

/-- `p.mat` (65beea4 line 595, Matrix Tree Theorem): the number of oriented spanning trees rooted at `v` equals the determinant of the
matrix `−L(G)` with row and column `v` deleted; `Digraph.lap` is the book's `−L = diag(deg) − A`. -/
def p_mat : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (v : V),
    (Nat.card (G.OrientedSpanningTree v) : ℤ) = Matrix.det (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1)

/-- `l.rotor-last-departures` (65beea4 line 330): on a finite digraph with global sink `s`, every directed cycle of the rotor
configuration `σ(ρ)` consists of vertices from which no particle departs while `σ` is routed. -/
def l_rotor_last_departures : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
    ∀ (σ : V → ℕ) (ρ : G.RotorConfig {s}) (l : List {v : V // v ∉ ({s} : Set V)}),
      G.IsLegalAct ⟨σ, ρ⟩ l → (G.actuateList ⟨σ, ρ⟩ l).IsStable →
        ∀ (u : V) (n : ℕ), 1 ≤ n → (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[n] u = u →
          ∀ w ∈ l, ∀ k < n, w.1 ≠ (G.rotorNext (G.actuateList ⟨σ, ρ⟩ l).ρ)^[k] u

/-- `l.rotor-cycle-reversal` (65beea4 line 359): on a finite digraph in which every vertex has positive out-degree, consider the
pairs `(ρ, x)` where the rotor edges of `ρ` contain exactly one directed cycle and `x` lies on it (equivalently: `x` is
periodic under following the rotors, and every vertex reaches `x`). One step of rotor walk from `x` permutes these pairs. -/
def l_rotor_cycle_reversal : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), (∀ v, G.deg v ≠ 0) →
    let P := {p : G.RotorConfig (∅ : Set V) × V //
      (∃ n, 1 ≤ n ∧ (G.rotorNext p.1)^[n] p.2 = p.2) ∧ ∀ u, ∃ n, (G.rotorNext p.1)^[n] u = p.2}
    ∃ e : P ≃ P, ∀ p, (e p).1 = G.walkStep p.1

/-- `l.rotor-recurrence-start-independent` (65beea4 line 650): on a connected, locally finite undirected graph with each edge doubled,
with a fixed mechanism and initial rotors, the rotor walk is recurrent from every starting vertex or transient from every
starting vertex. -/
def l_rotor_recurrence_start_independent : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ ρ : G.RotorConfig (∅ : Set V), (∀ x, G.IsRecurrentWalk ρ x) ∨ (∀ x, ¬ G.IsRecurrentWalk ρ x)

/-- `l.rotor-recurrence-finite-change` (65beea4 line 688): rotor configurations that differ at finitely many vertices are both
recurrent or both transient. -/
def l_rotor_recurrence_finite_change : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ ρ ρ' : G.RotorConfig (∅ : Set V), {v | ρ v ≠ ρ' v}.Finite →
      ∀ x, (G.IsRecurrentWalk ρ x ↔ G.IsRecurrentWalk ρ' x)

/-- `l.reflecting-boundary-return` (65beea4 line 742): if a finite `S` has reflecting boundary and `x ∈ S` has `deg x ≥ 1`, the rotor
walk from `x` returns to `x` before making a step from `∂S` to `V ∖ S`. -/
def l_reflecting_boundary_return : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ (ρ : G.RotorConfig (∅ : Set V)) (S : Set V), S.Finite → G.HasReflectingBoundary S ρ →
      ∀ x ∈ S, 1 ≤ G.deg x →
        ∃ n, 1 ≤ n ∧ G.rotorWalk ρ x n = x ∧
          ∀ m < n, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S)

/-- `p.reflecting-boundary-one-step` (65beea4 line 765): on an infinite connected locally finite undirected graph, if every finite set
of vertices lies in a finite set with reflecting boundary, the rotor walk from every vertex is recurrent. -/
def p_reflecting_boundary_one_step : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Infinite V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ ρ : G.RotorConfig (∅ : Set V),
      (∀ F : Set V, F.Finite → ∃ S, F ⊆ S ∧ S.Finite ∧ G.HasReflectingBoundary S ρ) → ∀ x, G.IsRecurrentWalk ρ x

/-- `l.zd-recurrent-rotor` (65beea4 line 789): for every `d ≥ 1` and every rotor mechanism on `ℤ^d` (a simple digraph on `ℤ^d` whose
edges are the lattice edges, numbered arbitrarily), some rotor configuration makes the rotor walk recurrent. -/
def l_zd_recurrent_rotor : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ G : Digraph (Fin d → ℤ), G.IsSimple → (∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) →
    ∃ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)), ∀ x, G.IsRecurrentWalk ρ x

/-- `l.first-repeated-edge` (65beea4 line 241): on a locally finite Eulerian digraph, if the rotor walk from `x` traverses some directed
edge twice, the first directed edge to be traversed twice is an edge from `x`. -/
def l_first_repeated_edge : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (x : V) (m n : ℕ),
    m < n → G.rotorEdge ρ x m = G.rotorEdge ρ x n → (∀ n' < n, ∀ m' < n', G.rotorEdge ρ x m' ≠ G.rotorEdge ρ x n') →
      (G.rotorEdge ρ x n).1 = x

/-- `l.circuit-visit-upper` (65beea4 line 872): every circuit of the rotor walk from `o`, complete or incomplete, has at most
`deg x` departures from each vertex `x`. -/
def l_circuit_visit_upper : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → ∀ n, 1 ≤ n → ∀ x, G.circuitDepartures ρ o n x ≤ G.deg x

/-- `l.circuit-rotor-path` (65beea4 line 894): if the first circuit from `o` is complete and the path of rotors of `ρ` from `x`
reaches `o`, then the first circuit has exactly `deg x` departures from `x`. -/
def l_circuit_rotor_path : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → G.circuitTime ρ o 1 < ⊤ → ∀ x, (∃ k, (G.rotorNext ρ)^[k] x = o) →
      G.circuitDepartures ρ o 1 x = G.deg x

/-- `l.incomplete-circuit` (65beea4 line 924): if distinct `x₀, x₁, …` have `deg x₀ ≥ 1` and the rotor at each `x_{k+1}` points to
`x_k`, the first circuit of the rotor walk from `x₀` is incomplete. -/
def l_incomplete_circuit : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (x : ℕ → V),
    Function.Injective x → 1 ≤ G.deg (x 0) → (∀ k, G.rotorNext ρ (x (k + 1)) = x k) → G.circuitTime ρ (x 0) 1 = ⊤

/-- `l.circuit-growth` (65beea4 line 948): if the `(n+1)`st circuit is complete, it has (i) at most `deg x` departures from every
`x`, and (ii) exactly `deg x` departures from every `x ∈ A_n`. -/
def l_circuit_growth : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → ∀ n, G.circuitTime ρ o (n + 1) < ⊤ →
      (∀ x, G.circuitDepartures ρ o (n + 1) x ≤ G.deg x) ∧
        ∀ x ∈ G.circuitRange ρ o n, G.circuitDepartures ρ o (n + 1) x = G.deg x

/-- `p.circuit-time` (65beea4 line 1007): if every circuit is complete,
`∑_{x ∈ A_n} deg x ≤ T(n+1) - T(n) ≤ ∑_{x ∈ A_{n+1}} deg x`. -/
def p_circuit_time : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → (∀ n, G.circuitTime ρ o n < ⊤) → ∀ n,
      ((∑ᶠ x ∈ G.circuitRange ρ o n, G.deg x : ℕ) : ℕ∞) ≤ G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n ∧
        G.circuitTime ρ o (n + 1) - G.circuitTime ρ o n ≤ ((∑ᶠ x ∈ G.circuitRange ρ o (n + 1), G.deg x : ℕ) : ℕ∞)

/-- `l.circuit-balls` (65beea4 line 1062): if `T(n) < ∞`, then `B(o, n) ⊆ A_n`. -/
def l_circuit_balls : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → ∀ n, G.circuitTime ρ o n < ⊤ → G.ballOut o n ⊆ G.circuitRange ρ o n

/-- `p.rotorstabilize` (65beea4 line 1082): if every circuit is complete, then `ρ_{T(N)}(x) = ρ_{T(n)}(x)` for `n ≤ N` and
`x ∈ A_n`. -/
def p_rotorstabilize : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → (∀ n, G.circuitTime ρ o n < ⊤) → ∀ n N, n ≤ N → ∀ x ∈ G.circuitRange ρ o n,
      G.rotorAt ρ o (G.circuitTime ρ o N).toNat ⟨x, by simp⟩ = G.rotorAt ρ o (G.circuitTime ρ o n).toNat ⟨x, by simp⟩

open Classical in
/-- `p.circuitconverse` (65beea4 line 1110): on a connected undirected graph (edges doubled), for finite connected sets
`S₁ ⊆ S₂ ⊆ ⋯` with `S_{n+1} ⊇ S_n ∪ ∂S_n` and `o ∈ S₁`, some rotor mechanism (a digraph `G'` with the same degrees and
edges) and initial rotors make the `n`th circuit from `o` complete and traverse each directed edge with an endpoint in `S_n`
exactly once, and no other edge. -/
def p_circuitconverse : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ S : ℕ → Set V, (∀ n, 1 ≤ n → (S n).Finite ∧ G.IsConnectedSet (S n)) →
      (∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) → ∀ o ∈ S 1, 1 ≤ G.deg o →
        ∃ G' : Digraph V, G'.deg = G.deg ∧ (∀ v w, G'.Adj v w ↔ G.Adj v w) ∧
          ∃ ρ : G'.RotorConfig (∅ : Set V), ∀ n, 1 ≤ n → G'.circuitTime ρ o n < ⊤ ∧
            ∀ p : (u : V) × Fin (G'.deg u),
              {r : ℕ | G'.circuitTime ρ o (n - 1) ≤ r ∧ (r : ℕ∞) < G'.circuitTime ρ o n ∧ G'.rotorEdge ρ o r = p}.encard =
                if p.1 ∈ S n ∨ G'.head p.1 p.2 ∈ S n then 1 else 0

/-- `t.rotor-lowerbound-range` (65beea4 line 1200): on an infinite locally finite Eulerian digraph, for every `t ≥ 1`,
(i) `u_t(o) ≤ deg(o) W⁻¹(t)`, (ii) `u_t(x) ≤ deg(x) W⁻¹(t)` for every `x`, (iii) `#R_t ≥ t / (W⁻¹(t) deg_max(t))`. -/
def t_rotor_lowerbound_range : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → Infinite V → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o → ∀ t : ℕ, 1 ≤ t →
      G.rotorOdometer ρ o t o ≤ G.deg o * G.ballDegAccInv o t ∧
      (∀ x, G.rotorOdometer ρ o t x ≤ G.deg x * G.ballDegAccInv o t) ∧
      (t : ℝ) / ((G.ballDegAccInv o t : ℝ) * G.ballMaxDeg o t) ≤ (G.rotorRange ρ o t).ncard

/-- `t.rotor-lowerbound-range-main` (65beea4 line 1173): if every degree is at most `M` and `#B(x, r) ≥ c r^d` for all `x` and
integers `r ≥ 1`, then `#R_t ≥ c₁ t^{d/(d+1)}` for every `t ≥ 1`, with `c₁ = c₁(c, d, M) > 0` independent of the graph,
the start, the rotors and the mechanism. -/
def t_rotor_lowerbound_range_main : Prop :=
  ∀ c d M : ℝ, 0 < c → 0 < d → 1 ≤ M → ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → Infinite V → (∀ x, (G.deg x : ℝ) ≤ M) →
      (∀ x (r : ℕ), 1 ≤ r → c * (r : ℝ) ^ d ≤ (G.ballOut x r).ncard) →
        ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ), 1 ≤ t →
          c₁ * (t : ℝ) ^ (d / (d + 1)) ≤ (G.rotorRange ρ o t).ncard

/-- `t.transient-range` (65beea4 line 1283): on an infinite locally finite Eulerian digraph, (i) if distinct `x₀ = o, x₁, …` have
the rotor at each `x_{k+1}` pointing to `x_k`, the walk from `o` is transient; (ii) if the first circuit is not complete by
time `t ≥ 1`, then `#R_t ≥ t / deg_max(t)`; (iii) if the walk is transient, `#R_t ≥ (t - t₀) / deg_max(t)` for some `t₀`
and all `t ≥ 1`. -/
def t_transient_range : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsEulerianLF → Infinite V → ∀ (ρ : G.RotorConfig (∅ : Set V)) (o : V),
    1 ≤ G.deg o →
      (∀ x : ℕ → V, Function.Injective x → x 0 = o → (∀ k, G.rotorNext ρ (x (k + 1)) = x k) →
        ¬ G.IsRecurrentWalk ρ o) ∧
      (∀ t : ℕ, 1 ≤ t → (t : ℕ∞) < G.circuitTime ρ o 1 →
        (t : ℝ) / G.ballMaxDeg o t ≤ (G.rotorRange ρ o t).ncard) ∧
      (¬ G.IsRecurrentWalk ρ o → ∃ t₀ : ℕ, ∀ t : ℕ, 1 ≤ t →
        ((t : ℝ) - t₀) / G.ballMaxDeg o t ≤ (G.rotorRange ρ o t).ncard)

/-- `p.live-path-recurrence` (65beea4 line 1840): on a connected, locally finite, simple undirected graph with at least two vertices,
if there is no infinite live path, rotor walk from every vertex is recurrent and completes every circuit. -/
def p_live_path_recurrence : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ ρ : G.RotorConfig (∅ : Set V), (¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) →
      ∀ o, G.IsRecurrentWalk ρ o ∧ ∀ n, G.circuitTime ρ o n < ⊤

open Classical in
/-- `p.hp` (65beea4 line 188): on a finite digraph with `Y ⊆ Z`, `Z` nonempty and a path to `Z` from every vertex, the number
`H_ρ(σ, Y)` of particles of `σ` that rotor walks from `ρ`, stopped on hitting `Z`, leave in `Y` differs from the expected
number `H(σ, Y) = ∑_v σ(v) h(v)` for independent simple random walks (linearity of expectation) by at most
`(1/2) ∑_{(w,v) ∈ E, w ∉ Z} |h(w) - h(v)|`. The rotor walks are any legal actuation list from `(σ, ρ)` that ends stable. -/
def p_hp : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (Y Z : Set V), Y ⊆ Z → Z.Nonempty →
    (∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) → ∀ (σ : V → ℕ) (ρ : G.RotorConfig Z) (l : List {v : V // v ∉ Z}),
      G.IsLegalAct ⟨σ, ρ⟩ l → (G.actuateList ⟨σ, ρ⟩ l).IsStable →
        |(∑ y ∈ Y.toFinset, ((G.actuateList ⟨σ, ρ⟩ l).σ y : ℝ)) - ∑ v, (σ v : ℝ) * G.hitProbIn Z Y v| ≤
          (1 / 2) * ∑ w ∈ Zᶜ.toFinset, ∑ i : Fin (G.deg w), |G.hitProbIn Z Y w - G.hitProbIn Z Y (G.head w i)|

open MeasureTheory in
/-- `l.mirror-rotor-coupling` (65beea4 line 1408): with the mirror assignments described above, uniform rotor walk started at
`0` on the Manhattan lattice or the `F`-lattice has the same law as the first-glance mirror walk. The law of a path is
determined by the probabilities of the cylinders `{X_t = w_t, t ≤ n}`, which is how equality of laws is stated (this avoids
the measurability side conditions of `Measure.map`). Uniform rotor walk: `uniformRotorLaw`, the rotors independent and uniform;
first-glance mirror walk: the first out-edge `a` of the origin uniform on `Fin 2` and independent of the mirrors, the edges of
the half-dual lattice independently closed (`true`) with probability `1/2`, the lattice vertex `v` standing for the edge `e_v`. -/
def l_mirror_rotor_coupling : Prop :=
  ∀ (L : DirectedLattice) (n : ℕ) (w : ℕ → Fin 2 → ℤ),
    L.digraph.uniformRotorLaw {ρ | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} =
      ((uniformLaw 2).prod (Measure.infinitePi fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2)))
        {x | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t}

open MeasureTheory in
/-- `l.cycle` (65beea4 line 1433): let `Λ_1, …, Λ_m` be disjoint cycles of closed edges in the half-dual lattice that surround
`0`, with `Λ_j` enclosed by `Λ_{j+1}` for `1 ≤ j < m`. If the first-glance mirror walk visits a vertex of `ℤ^2` in the unbounded
component of `ℝ^2 ∖ Λ_m`, then it completes at least `m` circuits before that visit. The statement holds for every state `ω` of
the edges, every first out-edge `a`, and both lattices. "Completes `m` circuits before time `t`" is `T(m) < t`
(`pathCircuitTime`, the circuit time `T` of the path, with `deg 0 = 2`). -/
def l_cycle : Prop :=
  ∀ (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (m : ℕ) (Λ : ℕ → HalfCycle), 1 ≤ m →
    (∀ j, 1 ≤ j → j ≤ m → (Λ j).IsClosedFor ω ∧ (Λ j).Surrounds) →
    (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → Disjoint (Λ i).curve (Λ j).curve) →
    (∀ j, 1 ≤ j → j < m → (Λ j).EnclosedBy (Λ (j + 1))) →
    ∀ t : ℕ, (Λ m).InUnboundedComponent (((mirrorPath L ω a t 0 : ℤ) : ℝ), ((mirrorPath L ω a t 1 : ℤ) : ℝ)) →
      pathCircuitTime 2 (mirrorPath L ω a) 0 m < t

open MeasureTheory in
/-- `t.layer` (65beea4 line 1474): there is a constant `δ > 0` such that, for every integer `ℓ ≥ 1`, critical bond percolation
on the half-dual lattice contains a cycle of closed edges surrounding the origin in `ccube(0, 3ℓ) ∖ ccube(0, ℓ)` with
probability at least `δ`. Critical bond percolation: the edges `e_v`, `v ∈ ℤ^2`, are independently closed (`true`) with
probability `1/2` (`Measure.infinitePi` of `bernoulliLaw (1/2)`); the event is a countable union of cylinder events, hence
measurable. -/
def t_layer : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ENNReal.ofReal δ ≤ Measure.infinitePi (fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2))
      {ω | ∃ Λ : HalfCycle, Λ.IsClosedFor ω ∧ Λ.Surrounds ∧ Λ.curve ⊆ ccube (3 * ℓ) \ ccube ℓ}

open MeasureTheory in
/-- `t.directed-recurrent` (65beea4 line 1491): uniform rotor walk on the Manhattan lattice and on the `F`-lattice is
recurrent almost surely (started at `0`; recurrent means that some vertex is visited infinitely often). -/
def t_directed_recurrent : Prop :=
  ∀ L : DirectedLattice, ∀ᵐ ρ ∂L.digraph.uniformRotorLaw, L.digraph.IsRecurrentWalk ρ 0

open MeasureTheory in
/-- `t.quant-recurrence` (65beea4 line 1511): there are constants `a, c > 0` and `t₀ ≥ 1` such that, for uniform rotor walk
started at `0` on the Manhattan lattice or on the `F`-lattice (the same constants for both), and for every integer
`t ≥ t₀`, `ℙ{u_t(0) < c log t} ≤ t^{-a}`, where `u_t(0)` is the number of departures from `0` in the first `t` steps. -/
def t_quant_recurrence : Prop :=
  ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ L : DirectedLattice, ∀ t : ℕ, t₀ ≤ t →
    L.digraph.uniformRotorLaw {ρ | ((L.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t} ≤
      ENNReal.ofReal ((t : ℝ) ^ (-a))

open MeasureTheory in
/-- `t.schramm-rotor-bound` (65beea4 line 1607): let `G` be a strongly connected digraph with at least two vertices and with
finite in-degree and out-degree at every vertex, and fix a vertex `o`, a rotor mechanism and an initial rotor configuration
`ρ`. Let `(X_k)` be simple random walk on `G` started at `o`. Then `limsup_{n → ∞} I(ρ, n) / n ≤ ℙ_o{X_k ≠ o for every k ≥ 1}`.
The limsup is taken in `ℝ≥0∞` (where it always exists); `I(ρ, n)` is `expEscapes`, the random walk is `walkPath` under
`driverLaw`. -/
def t_schramm_rotor_bound : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsStronglyConnected → Nontrivial V → G.IsLocallyFinite →
    ∀ (o : V) (ρ : G.RotorConfig (∅ : Set V)),
      Filter.limsup (fun n : ℕ => (G.expEscapes o ρ n : ENNReal) / n) Filter.atTop ≤
        driverLaw {ω | ∀ k, 1 ≤ k → G.walkPath o ω k ≠ o}

open MeasureTheory in
/-- `l.rotor-stopped-odometer` (65beea4 line 1722): let `G` be a strongly connected digraph with at least two vertices and with
finite in-degree and out-degree at every vertex, and fix a vertex `o`, a rotor mechanism and an initial rotor configuration
`ρ`. For all integers `n, r ≥ 1`, the numbers of departures in the finite and the infinite experiment satisfy
`N_{n,r} ≤ N_n` at every vertex. -/
def l_rotor_stopped_odometer : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsStronglyConnected → Nontrivial V → G.IsLocallyFinite →
    ∀ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n r : ℕ), 1 ≤ n → 1 ≤ r → ∀ x : V,
      G.expDepartures (G.finiteStopSet o r) o ρ n x ≤ G.expDepartures {o} o ρ n x

open MeasureTheory in
/-- `l.rotor-local-stabilization` (65beea4 line 1761): the same hypotheses on `G, o, ρ`. For every integer `n ≥ 0` and every
finite set `K ⊆ V`, the numbers of departures in the finite and the infinite experiment satisfy `N_{n,r} = N_n` on `K` for
all sufficiently large `r`. -/
def l_rotor_local_stabilization : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsStronglyConnected → Nontrivial V → G.IsLocallyFinite →
    ∀ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (K : Set V), K.Finite →
      ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ x ∈ K, G.expDepartures (G.finiteStopSet o r) o ρ n x = G.expDepartures {o} o ρ n x

open MeasureTheory in
/-- `l.rotor-finite-ball-limit` (65beea4 line 1786): let `G` be a strongly connected digraph with at least two vertices and with
finite in-degree and out-degree at every vertex, and fix a vertex `o`, a rotor mechanism and an initial rotor configuration `ρ`.
For every integer `n ≥ 1`, `I_r(ρ, n) = I(ρ, n)` for all sufficiently large `r`. -/
def l_rotor_finite_ball_limit : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsStronglyConnected → Nontrivial V → G.IsLocallyFinite →
    ∀ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ), 1 ≤ n →
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → G.expExits o ρ r n = G.expEscapes o ρ n

open MeasureTheory in
/-- `c.degree-three-recurrence` (65beea4 line 1909): let `G` be a connected, simple undirected graph with at least two vertices and
maximum degree at most three. Fix a rotor mechanism and take independent uniform initial rotors. Then almost surely there is no
infinite live path, and rotor walk from every vertex is recurrent. -/
def c_degree_three_recurrence : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    (∀ v, G.deg v ≤ 3) →
      ∀ᵐ ρ ∂G.uniformRotorLaw, (¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) ∧ ∀ o, G.IsRecurrentWalk ρ o

open MeasureTheory in
/-- `t.square-recurrence` (65beea4 line 1990): equip `ℤ^2` with the clockwise rotor mechanism and independent uniform initial
rotors. Then almost surely there is no infinite live path, and rotor walk from every vertex is recurrent. -/
def t_square_recurrence : Prop :=
  ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, (¬ ∃ x : ℕ → (Fin 2 → ℤ), squareClockwise.IsInfiniteLivePath ρ x) ∧
    ∀ o, squareClockwise.IsRecurrentWalk ρ o

open MeasureTheory in
/-- `l.comb-circuits` (65beea4 line 2160): let `d ≥ 2`. Fix a rotor mechanism and initial rotors on the comb in `ℤ^d`, and let
`n ≥ 1` be an integer such that `{x : h(x) ≤ n}` is finite. Then the first `n` circuits are complete, `A_k = {x : h(x) ≤ k}` for
`0 ≤ k ≤ n`, at the completion of circuit `n` every visited vertex other than the root has its rotor pointing to its parent, and
`T(n) = 2 ∑_{k=1}^n (#A_k - 1)`. -/
def l_comb_circuits : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G → ∀ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)),
    ∀ n : ℕ, 1 ≤ n → {x | G.combLabel ρ x ≤ n}.Finite →
      (∀ k : ℕ, 1 ≤ k → k ≤ n → G.circuitTime ρ 0 k < ⊤) ∧
      (∀ k : ℕ, k ≤ n → G.circuitRange ρ 0 k = {x | G.combLabel ρ x ≤ k}) ∧
      (∀ x : Fin d → ℤ, x ≠ 0 → x ∈ G.rotorRange ρ 0 (G.circuitTime ρ 0 n).toNat →
        G.head x (G.rotorAt ρ 0 (G.circuitTime ρ 0 n).toNat ⟨x, by simp⟩) = combPar x) ∧
      G.circuitTime ρ 0 n = ((2 * ∑ k ∈ Finset.Icc 1 n, ((G.circuitRange ρ 0 k).ncard - 1) : ℕ) : ℕ∞)

open MeasureTheory in
/-- `l.comb-concentration` (Hoeffding's inequality, 65beea4 line 2220): let `Y` be a sum of `N ≥ 1` independent random variables
with values in `[0, 1]`. Then, for every `u ≥ 0`, `ℙ{|Y - 𝔼Y| > u} ≤ 2 exp(-2u²/N)`. The coefficient `2` in the exponent cannot be
increased uniformly over `N`, `u`, and the distributions of the summands. -/
def l_comb_concentration : Prop :=
  HoeffdingWith.{u} 2 ∧ ∀ c : ℝ, 2 < c → ¬ HoeffdingWith.{u} c

open MeasureTheory in
/-- `t.comb-diamond` (65beea4 line 2281, Shape Theorem on the Comb): let `d ≥ 2` and `a > 0`. Run rotor walk on the comb in `ℤ^d`
from the root, with independent uniform initial rotors, and suppose that at each vertex `x ≠ 0` the edges `(x, par x)` and
`(x, 2x - par x)` are half a turn apart in the cyclic order. Then (a) almost surely every circuit is complete; (b) there are
constants `c, C > 0`, depending only on `d` and `a`, such that for every integer `n ≥ 2`, with probability at least `1 - C n^{-a}`,
`B(0, 2n - c √(n log n)) ⊆ A_n ⊆ B(0, 2n + c √(n log n))` and `|T(n) - 2^{2d+1}/(d+1)! n^{d+1}| ≤ c n^{d+1/2} √(log n)`.
The probability bound is stated for the complement of the event. -/
def t_comb_diamond : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G → IsCombHalfTurn G →
      (∀ᵐ ρ ∂G.uniformRotorLaw, ∀ n : ℕ, G.circuitTime ρ 0 n < ⊤) ∧
      ∀ n : ℕ, 2 ≤ n →
        G.uniformRotorLaw {ρ | ¬ (
          combBall d (2 * n - c * Real.sqrt (n * Real.log n)) ⊆ G.circuitRange ρ 0 n ∧
          G.circuitRange ρ 0 n ⊆ combBall d (2 * n + c * Real.sqrt (n * Real.log n)) ∧
          G.circuitTime ρ 0 n < ⊤ ∧
          |((G.circuitTime ρ 0 n).toNat : ℝ) - 2 ^ (2 * d + 1) / ((d + 1).factorial : ℝ) * (n : ℝ) ^ (d + 1)| ≤
            c * (n : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt (Real.log n))} ≤
          ENNReal.ofReal (C * (n : ℝ) ^ (-a))

open MeasureTheory in
/-- `c.comb-range-growth` (65beea4 line 2387): let `d ≥ 2`. Run rotor walk on the comb in `ℤ^d` from the root, with independent
uniform initial rotors, and suppose that at each vertex `x ≠ 0` the edges `(x, par x)` and `(x, 2x - par x)` are half a turn apart
in the cyclic order. Then, almost surely, `#R_t / t^{d/(d+1)} → (2 (d+1)!)^{d/(d+1)} / d!` as `t → ∞`. -/
def c_comb_range_growth : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G → IsCombHalfTurn G →
    ∀ᵐ ρ ∂G.uniformRotorLaw,
      Filter.Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) Filter.atTop
        (nhds ((2 * ((d + 1).factorial : ℝ)) ^ ((d : ℝ) / (d + 1)) / (d.factorial : ℝ)))

end LaplacianGrowth.Book.Statement
