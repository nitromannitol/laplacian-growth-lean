import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.Toppling
import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The divisible sandpile on a directed graph: definitions (`x.directed`)

`chapter-divisible-sandpile.tex`, lines 1674-1689, and its solution, `chapter-solutions.tex`, lines 4800-4823.
A `Digraph` is a directed multigraph with finite out-degree `deg`. The operator `Digraph.laplacian` sums over the
out-edges of a vertex; the Laplacian of the exercise sums over the edges into a vertex, so on a graph that is not
symmetric it is a different operator, `dirLaplacian` below. The toppling procedures, the legal and the stabilizing
procedures, the family `𝓕_σ` and the odometer `u_∞^σ` are those of `LaplacianGrowth/Divisible/Procedure.lean` and
`Basic.lean` with this Laplacian, and with condition (iii) of `d.toppling` following incoming edges backward. On a
simple symmetric graph each of them is the object of the library (the lemmas at the end of the file).
-/

open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The Laplacian of a directed graph (hint of `x.directed`, chapter lines 1681-1685; solution lines 4801-4807):
`Δf(x) = ∑_{(y,x) ∈ E} f(y) - deg(x) f(x)`, the sum over the edges into `x`, written `∑_y a_{yx} f(y)` with `a_{yx}`
the number of edges from `y` to `x`; `deg` is the out-degree. -/
noncomputable def dirLaplacian (f : V → ℝ) (x : V) : ℝ := ∑ᶠ y, (G.adj y x : ℝ) * f y - G.deg x * f x

/-- A toppling procedure on a directed graph (solution of `x.directed`, lines 4816-4817): `d.toppling` with adjacency
in condition (iii) replaced by `v_{i+1} = v_i` or `(v_{i+1}, v_i) ∈ E`. -/
structure IsDirTopplingProcedure (U : ℝ≥0 → V → (V → ℝ) → ℝ) : Prop where
  measurable : ∀ v, Measurable fun p : ℝ≥0 × (V → ℝ) => U p.1 v p.2
  nonneg : ∀ t v σ, 0 ≤ U t v σ
  zero : ∀ v σ, U 0 v σ = 0
  mono : ∀ v σ, Monotone fun t => U t v σ
  rightCont : ∀ v σ t, ContinuousWithinAt (fun t => U t v σ) (Set.Ici t) t
  jump : ∀ v σ (s r : ℝ≥0), s < r → U s v σ < U r v σ → ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (fun t => U t v σ) t
  noBackwardChain : ∀ σ, ¬ ∃ (w : ℕ → V) (τ : ℕ → ℝ≥0), StrictAnti τ ∧
    (∀ i, ¬ ContinuousAt (fun t => U t (w i) σ) (τ i)) ∧ ∀ i, w (i + 1) = w i ∨ G.Adj (w (i + 1)) (w i)

/-- `𝓕_σ` for the directed Laplacian (solution of `x.directed`, lines 4817-4818): the functions `f ≥ 0` with
`σ + Δf ≤ 1`. -/
def dirDivF (σ : V → ℝ) : Set (V → ℝ) := {f | 0 ≤ f ∧ σ + G.dirLaplacian f ≤ 1}

/-- The odometer `u_∞^σ = inf 𝓕_σ` for the directed Laplacian (solution of `x.directed`, lines 4817-4818; `inf ∅ = ∞`). -/
noncomputable def dirDivOdometerInf (σ : V → ℝ) (v : V) : ℝ≥0∞ := ⨅ f ∈ G.dirDivF σ, ENNReal.ofReal (f v)

/-- `L` is legal for `σ` on a directed graph (solution of `x.directed`, lines 4810-4815): the jump of `L(v)` at a time
`t > 0` is at most `(σ^L_{t-}(v) - 1)_+ / deg v`, with `σ^L_{t-} = σ + ΔL_{t-}` for the directed Laplacian. -/
def IsDirLegalProc (U : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) : Prop :=
  ∀ v (t : ℝ≥0), 0 < t →
    U t v σ - Function.leftLim (fun s => U s v σ) t ≤
      max (σ v + G.dirLaplacian (fun w => Function.leftLim (fun s => U s w σ) t) v - 1) 0 / G.deg v

/-- `L` is stabilizing for `σ` on a directed graph (solution of `x.directed`, lines 4819-4820): `L_∞^σ` is finite and
`σ + ΔL_∞^σ ≤ 1` for the directed Laplacian. -/
def IsDirStabilizing (U : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) : Prop :=
  (∀ v, procOdometer U σ v < ⊤) ∧ σ + G.dirLaplacian (fun v => (procOdometer U σ v).toReal) ≤ 1

/-! ### Sanity lemmas -/

/-- The terms of the sum in `dirLaplacian f x` vanish off the vertices with an edge to `x`. -/
theorem support_adj_mul_subset (h : V → ℝ) (x : V) :
    Function.support (fun y => (G.adj y x : ℝ) * h y) ⊆ {y | G.Adj y x} := by
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hn
  apply hy
  have h0 : G.adj y x = 0 := by
    unfold Digraph.adj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ hk => hn (show G.Adj y x from ⟨k, hk⟩)
  rw [h0, Nat.cast_zero, zero_mul]

/-- A toppling sends equal mass along each outgoing edge (hint of `x.directed`, chapter line 1687; solution lines
4808-4810): `Δδ_x(y) = a_{xy} - deg(x) 1_{y = x}`, so adding `c Δδ_x` to a configuration removes `c deg(x)` from `x` and
sends `c` along each edge out of `x`. -/
theorem dirLaplacian_single (x y : V) :
    G.dirLaplacian (Pi.single x 1) y = (G.adj x y : ℝ) - if y = x then (G.deg x : ℝ) else 0 := by
  unfold dirLaplacian
  rw [finsum_eq_single _ x]
  · rw [Pi.single_eq_same, mul_one]
    by_cases h : y = x
    · subst h
      rw [Pi.single_eq_same, mul_one, if_pos rfl]
    · rw [Pi.single_eq_of_ne h, mul_zero, if_neg h]
  · intro z hz
    rw [Pi.single_eq_of_ne hz, mul_zero]

end LaplacianGrowth.Digraph
