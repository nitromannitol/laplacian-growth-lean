import Mathlib

/-!
# Digraphs

The digraphs of Volume I, Chapter `chap.asandpile` (`chapter-sandpile.tex`, Section `s.sec:basic-properties`): finite or
infinite vertex sets, multiple edges and self-loops allowed, every out-degree finite. The out-edges of `v` are indexed by
`Fin (G.deg v)`, and `G.head v i` is the head of the `i`-th one. Any digraph with finite out-degrees is isomorphic to one
of this form, by numbering the out-edges of each vertex.
-/

namespace LaplacianGrowth

/-- A digraph with finite out-degrees: `deg v` out-edges at `v`, the `i`-th pointing to `head v i`. -/
structure Digraph (V : Type*) where
  /-- The out-degree of a vertex. -/
  deg : V → ℕ
  /-- The head of the `i`-th out-edge of `v`. -/
  head : (v : V) → Fin (deg v) → V

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The number `a_{vw}` of edges from `v` to `w`. -/
def adj [DecidableEq V] (v w : V) : ℕ :=
  (Finset.univ.filter fun i : Fin (G.deg v) => G.head v i = w).card

/-- There is an edge from `v` to `w`. -/
def Adj (v w : V) : Prop := ∃ i, G.head v i = w

/-- There is a directed path from `v` to `w` (possibly of length zero). -/
def Reaches (v w : V) : Prop := Relation.ReflTransGen G.Adj v w

/-- A sink is a vertex of out-degree zero. -/
def IsSink (v : V) : Prop := G.deg v = 0

/-- A global sink: a sink reachable by a directed path from every vertex. -/
def IsGlobalSink (s : V) : Prop := G.IsSink s ∧ ∀ v, G.Reaches v s

/-- The matrix `diag(deg) - A`. At book pin `65beea4` the book's graph Laplacian is `L = A - diag(deg)` (chapters on the
sandpile and rotor walk), so `lap = -L`; on a simple undirected graph `u L = Δ u` with `Δ` the operator `Digraph.laplacian`.
Book statements that show the sign of `L` use `Book.Statement.graphLaplacian = -lap`. -/
def lap [DecidableEq V] : Matrix V V ℤ := fun v w => (if v = w then (G.deg v : ℤ) else 0) - G.adj v w

end Digraph

end LaplacianGrowth

/-! Moved from `Walk/Basic.lean` (shared by several modules). -/

namespace LaplacianGrowth

noncomputable section

open MeasureTheory

/-- The law of one instruction: uniform on `[0, 1)`. -/
noncomputable def stepLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

end

end LaplacianGrowth

/-! Moved from `Rotor/LivePathNoReturn.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- Two directed edges with the same tail and the same index are equal. -/
theorem lpNR_sigma_ext {p q : (u : V) × Fin (G.deg u)} (h1 : p.1 = q.1) (h2 : (p.2 : ℕ) = (q.2 : ℕ)) : p = q := by
  obtain ⟨u, a⟩ := p
  obtain ⟨w, b⟩ := q
  dsimp only at h1 h2
  subst h1
  rw [Fin.ext h2]

end

end LaplacianGrowth.Digraph

/-! Moved from `Walk/Basic.lean` (shared by several modules). -/

namespace LaplacianGrowth

noncomputable section

open MeasureTheory

instance : IsProbabilityMeasure stepLaw := ⟨by simp [stepLaw]⟩

end

end LaplacianGrowth

/-! Moved from `Rotor/DegreeThreeQueue.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph.Expl

noncomputable section

open scoped Classical
variable {V : Type*} [DecidableEq V]
variable (G : Digraph V)

/-- The neighbors of `v`. -/
def nbrs (v : V) : Finset V := Finset.univ.image (G.head v)

end

end LaplacianGrowth.Digraph.Expl

/-! Moved from `Sandpile/Nonsingular.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The out-edges of `x` counted by their heads: `∑_{w ∈ V} a_{xw} = deg(x)`. -/
theorem sum_adj_univ_eq_deg (x : V) : ∑ w, G.adj x w = G.deg x := by
  unfold adj
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (G.deg x))))
    (t := Finset.univ) (f := G.head x) (fun _ _ => by simp)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

end

end LaplacianGrowth.Digraph

/-! Moved from `Rotor/DegreeThreeQueue.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph.Expl

noncomputable section

open scoped Classical
variable {V : Type*} [DecidableEq V]
variable (G : Digraph V)
variable {G}

theorem mem_nbrs {v w : V} : w ∈ nbrs G v ↔ G.Adj v w := by
  simp [nbrs, Digraph.Adj]

end

end LaplacianGrowth.Digraph.Expl

/-! Moved from `Sandpile/AccessibleSeq.lean` (shared by several modules). -/

namespace LaplacianGrowth.Sandpile.AccessibleSeq

noncomputable section

open LaplacianGrowth Digraph

/-- A chain of `R`-steps is a sequence `η 0 = a, …, η n = b` with `R (η i) (η (i+1))` for `i < n`. -/
theorem exists_seq_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (η : ℕ → α), η 0 = a ∧ η n = b ∧ ∀ i < n, R (η i) (η (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, η, h0, hn, hstep⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then η i else d, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases hin : i + 1 ≤ n
    · simp only [hin, if_true, show i ≤ n by omega]
      exact hstep i (by omega)
    · have hi' : i = n := by omega
      subst hi'
      simp only [le_refl, if_true, hin, if_false, hn]
      exact hcd

end

end LaplacianGrowth.Sandpile.AccessibleSeq

/-! Moved from `Divisible/OdometerSupport.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

open Filter Topology
open scoped ENNReal
variable {V : Type*} [DecidableEq V] (G : Digraph V)

theorem divSupp_adj_eq_zero (a b : V) (h : ¬ G.Adj a b) : G.adj a b = 0 := by
  unfold adj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h (Exists.intro i hi)

end

end LaplacianGrowth.Digraph
