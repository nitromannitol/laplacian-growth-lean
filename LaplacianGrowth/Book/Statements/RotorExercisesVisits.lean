import LaplacianGrowth.Rotor.Basic
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.Routing
import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Walk.HitTime

/-!
# Statements: visits of rotor walks against simple random walk (`chapter-rotor-basic.tex`)

Exercise `x.swee.hong.lemma35` of `chapter-rotor-basic.tex`, book pin `65beea4` (docstring line numbers refer to this
pin). As in `Statements/Rotor.lean`: a finite connected undirected graph is a simple, symmetric, strongly connected
digraph (`IsSimple`, `IsSymmetric`, `IsStronglyConnected`); the rotors live on the non-sink vertices
(`RotorConfig {s}`), walks stop on reaching `s`, and a complete run of rotor walks is a legal actuation list
(`IsLegalAct`) ending in a stable state, in which the number of visits to a non-sink vertex is its number of actuations.
Simple random walk is `walkPath` under `driverLaw`, `hitTime` and `expHitTime` as in `Walk/Basic.lean`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory

/-- The expected number of visits `𝔼_o ∑_{k=0}^{τ_s-1} 1{X_k = x}` of simple random walk from `o` to `x` before it hits
`s` (book, `x.swee.hong.lemma35`, line 2445), computed in `[0, ∞]` and read as a real number. -/
noncomputable def expVisitsBeforeHit {V : Type*} (G : Digraph V) (s o x : V) : ℝ :=
  (∫⁻ ω, ∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath o ω) ∧ G.walkPath o ω k = x}
    (fun _ => (1 : ENNReal)) k ∂driverLaw).toReal

/-- Sanity: from `o = s` the walk has hit `s` at time `0`, so it makes no visit before. -/
theorem expVisitsBeforeHit_self {V : Type*} (G : Digraph V) (s x : V) : expVisitsBeforeHit G s s x = 0 := by
  unfold expVisitsBeforeHit
  have h : ∀ ω, hitTime {s} (G.walkPath s ω) = 0 := fun ω => le_antisymm
    (by simpa using hitT_le_of_mem {s} (G.walkPath s ω) 0 (by simp [walkPath])) bot_le
  simp [h]

/-- `x.swee.hong.lemma35` (65beea4 line 2442): let `G` be a finite connected undirected graph (a simple, symmetric,
strongly connected digraph), `s` a vertex designated as the sink, `ρ` a rotor configuration on the non-sink vertices,
`o ≠ s`. For `n ≥ 1` and `x ≠ s`, `ℓ_n(ρ, x)` is the number of visits to `x` before absorption made by `n` rotor walks
from `o`, the rotors not reset between runs. Then
(1) `|ℓ_n(ρ, x) - n 𝔼_o ∑_{k<τ_s} 1{X_k = x}| ≤ deg(x) 𝔼_x τ_s` for every `n ≥ 1` and `x ≠ s`;
(2) `ℓ_n(ρ, x) / n → 𝔼_o ∑_{k<τ_s} 1{X_k = x}`.
Reading choices: the `n` walks are the routing of `n` particles placed at `o`; `ℓ_n(ρ, x)` is the number of actuations
of `x` in a legal actuation list from `(n·1_o, ρ)` ending stable (each visit to `x ≠ s` is followed by one departure);
the statement is made for every such list, which covers the `n` successive walks (all such lists have the same counts by
`l.abelian-rotor`). In (2), the lists for different `n` are any choice of such lists. `𝔼_x τ_s` is `expHitTime {s} x`
and the expected number of visits is `expVisitsBeforeHit`, both computed in `[0, ∞]` and read as real numbers. -/
def x_swee_hong_lemma35 : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ (s o : V), o ≠ s → ∀ ρ : G.RotorConfig {s},
      (∀ n : ℕ, 1 ≤ n → ∀ l : List {v : V // v ∉ ({s} : Set V)},
        G.IsLegalAct ⟨Pi.single o n, ρ⟩ l → (G.actuateList ⟨Pi.single o n, ρ⟩ l).IsStable →
          ∀ x : {v : V // v ∉ ({s} : Set V)},
            |(l.count x : ℝ) - n * expVisitsBeforeHit G s o x.1| ≤ G.deg x.1 * (G.expHitTime {s} x.1).toReal) ∧
      (∀ L : ℕ → List {v : V // v ∉ ({s} : Set V)},
        (∀ n, G.IsLegalAct ⟨Pi.single o n, ρ⟩ (L n) ∧ (G.actuateList ⟨Pi.single o n, ρ⟩ (L n)).IsStable) →
          ∀ x : {v : V // v ∉ ({s} : Set V)},
            Filter.Tendsto (fun n : ℕ => ((L n).count x : ℝ) / n) Filter.atTop
              (nhds (expVisitsBeforeHit G s o x.1)))

end LaplacianGrowth.Book.Statement
