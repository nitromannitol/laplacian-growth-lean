import LaplacianGrowth.Graph.Digraph

/-!
# Distance to a global sink

`ℓ(v)`, the length of a shortest directed path from `v` to the sink, as in the proof of `l.finite-sandpile-stabilizes`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-- There is a directed path of length `n` from `v` to `u`. -/
inductive ReachesIn (G : Digraph V) : ℕ → V → V → Prop
  | refl (v : V) : ReachesIn G 0 v v
  | step {n : ℕ} {v w u : V} : G.Adj v w → ReachesIn G n w u → ReachesIn G (n + 1) v u

theorem reaches_iff_exists_reachesIn {v u : V} : G.Reaches v u ↔ ∃ n, G.ReachesIn n v u := by
  unfold Reaches
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .refl _⟩
    | head h' _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .step h' hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl v => exact Relation.ReflTransGen.refl
    | step h _ ih => exact Relation.ReflTransGen.head h ih

/-- The length of a shortest directed path from `v` to `s` (`0` if there is none). -/
noncomputable def distTo (s v : V) : ℕ := sInf {n | G.ReachesIn n v s}

theorem distTo_self (s : V) : G.distTo s s = 0 := by
  unfold distTo
  exact Nat.le_zero.1 (Nat.sInf_le (ReachesIn.refl s))

theorem reachesIn_distTo {s v : V} (h : G.Reaches v s) : G.ReachesIn (G.distTo s v) v s := by
  have hne : ({n | G.ReachesIn n v s} : Set ℕ).Nonempty := (G.reaches_iff_exists_reachesIn).1 h
  unfold distTo
  exact Nat.sInf_mem hne

theorem distTo_le_succ {s : V} (hs : G.IsGlobalSink s) (v : V) (i : Fin (G.deg v)) :
    G.distTo s v ≤ G.distTo s (G.head v i) + 1 := by
  have hadj : G.Adj v (G.head v i) := ⟨i, rfl⟩
  have hp : G.ReachesIn (G.distTo s (G.head v i)) (G.head v i) s :=
    G.reachesIn_distTo (hs.2 _)
  have hq : G.ReachesIn (G.distTo s (G.head v i) + 1) v s := ReachesIn.step hadj hp
  exact Nat.sInf_le hq

/-- A vertex other than the global sink is not a sink. -/
theorem deg_ne_zero_of_ne {s : V} (hs : G.IsGlobalSink s) {v : V} (hv : v ≠ s) : G.deg v ≠ 0 := by
  obtain ⟨n, hn⟩ := (G.reaches_iff_exists_reachesIn).1 (hs.2 v)
  cases hn with
  | refl => exact absurd rfl hv
  | step h _ =>
    obtain ⟨i, _⟩ := h
    exact (Fin.pos i).ne'

/-- A vertex other than the global sink has an out-edge to a vertex one step closer to the sink. -/
theorem exists_head_distTo {s : V} (hs : G.IsGlobalSink s) {v : V} (hv : v ≠ s) :
    ∃ i : Fin (G.deg v), G.distTo s (G.head v i) + 1 = G.distTo s v := by
  have key : ∀ n, G.ReachesIn n v s → G.distTo s v = n →
      ∃ i : Fin (G.deg v), G.distTo s (G.head v i) + 1 = G.distTo s v := by
    intro n hr hn
    cases hr with
    | refl => exact absurd rfl hv
    | step h hrest =>
      obtain ⟨i, rfl⟩ := h
      have h1 : G.distTo s (G.head v i) ≤ _ := Nat.sInf_le hrest
      have h2 := G.distTo_le_succ hs v i
      exact ⟨i, by omega⟩
  exact key _ (G.reachesIn_distTo (hs.2 v)) rfl

theorem distTo_pos {s : V} (hs : G.IsGlobalSink s) {v : V} (hv : v ≠ s) : 0 < G.distTo s v := by
  obtain ⟨i, hi⟩ := G.exists_head_distTo hs hv
  omega

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/Circuit.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The ball `B(x, r)` (`chapter-rotor-basic.tex` lines 1058-1059): the vertices reachable from `x` by a directed path of length at most `r`. -/
def ballOut (x : V) (r : ℕ) : Set V := {y | ∃ k ≤ r, G.ReachesIn k x y}

end

end LaplacianGrowth.Digraph

/-! Moved from `Divisible/RandomWalkRep.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
theorem rwRep_mem_ball_self (x : V) (N : ℕ) : x ∈ G.ballOut x N :=
  ⟨0, Nat.zero_le _, Digraph.ReachesIn.refl x⟩

end

end LaplacianGrowth.Digraph
