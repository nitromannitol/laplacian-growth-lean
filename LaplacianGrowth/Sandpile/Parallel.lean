import LaplacianGrowth.Sandpile.Basic
import LaplacianGrowth.Sandpile.FiniteStabilization
import LaplacianGrowth.Sandpile.NoSinkExample
import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Lattice.Properties

/-!
# Robust sandpiles, the parallel toppling procedure on `ℤ^d`, reflections and directional monotonicity

Book `chapter-sandpile.tex` at `65beea4`, lines 1237-1608: Example `E.zero-one-robust`, the parallel toppling procedure,
Lemmas `l.parallel-dominates`, `l.symmetry_lemma`, `l.lemma:monotonicity_lemma`: the definitions their statements use.

Conventions.
* `ℤ^d` is `zd d`, with vertex type `Fin d → ℤ`; for `d ≥ 1` every vertex is a non-sink (out-degree `2d`).
* A sandpile on `ℤ^d` in the parallel toppling procedure is a plain function `σ₀ : (Fin d → ℤ) → ℤ`, as in the book
  (`σ₀ : ℤ^d → ℤ`); `zdSandpile σ₀` is the same function viewed as an element of `(zd d).Sandpile`, which is how the
  library states legality, stability and odometers of toppling sequences.
-/

namespace LaplacianGrowth

/-! ### The integer Laplacian -/

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The Laplacian `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))` of an integer-valued function, one term per out-edge of `v`
(book `chapter-discrete-potential-theory.tex` line 37, eq. `general-laplace-graph`, and `chapter-sandpile.tex` line 1347,
`dDelta`). This is `Digraph.laplacian` for `ℤ`-valued functions; the two agree after casting (`laplacianZ_cast` below). -/
def laplacianZ (f : V → ℤ) (v : V) : ℤ := ∑ i : Fin (G.deg v), (f (G.head v i) - f v)

/-- `laplacianZ` is `laplacian` of the cast function. -/
example (f : V → ℤ) (v : V) :
    ((G.laplacianZ f v : ℤ) : ℝ) = G.laplacian (fun w => (f w : ℝ)) v := by
  simp [laplacianZ, laplacian]

/-- Sanity: on `ℤ`, the Laplacian of `x ↦ x²` at the origin is `1 + 1 = 2` (the two neighbours are `±1`). -/
example : (zd 1).laplacianZ (fun x => x 0 ^ 2) 0 = 2 := by decide

/-! ### Robust sandpiles -/

/-- A sandpile `σ` on `G` is *robust* if `σ + ξ` stabilizes for every finitely supported sandpile `ξ ≥ 0`
(`chapter-sandpile.tex` line 1277, repeated at line 1856). `σ` may have infinitely many grains and negative entries. -/
def IsRobust [DecidableEq V] (σ : G.Sandpile) : Prop :=
  ∀ ξ : G.Sandpile, 0 ≤ ξ → (Function.support ξ).Finite → G.Stabilizes (σ + ξ)

/-- Sanity: on a finite digraph with a global sink every sandpile stabilizes, hence every sandpile is robust. -/
example [DecidableEq V] [Finite V] {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile) : G.IsRobust σ :=
  fun ξ _ _ => G.stabilizes_of_finite hs (σ + ξ)

/-- Sanity: the empty sandpile on a finite connected graph with at least two vertices and no sink is not robust: some
finite `ξ ≥ 0` (with `|E|` grains) never stabilizes. -/
example {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : H.Connected) (h2 : 2 ≤ Fintype.card W) : ¬ H.toDigraph.IsRobust 0 := by
  intro hr
  obtain ⟨ξ, hξ, -, hns⟩ := H.exists_not_stabilizes hc h2
  exact hns (by simpa using hr ξ hξ (Set.toFinite _))

/-! ### Graph automorphisms -/

/-- A graph automorphism of `G`: a bijection of the vertices with `v → w` an edge iff `φ v → φ w` is an edge
(`chapter-sandpile.tex` line 1457, `l.symmetry_lemma`). For the simple symmetric digraph `zd d`, the book's `ℤ^d`, this is the
usual notion of automorphism of the undirected simple graph. -/
def IsAutomorphism (φ : V ≃ V) : Prop := ∀ v w : V, G.Adj v w ↔ G.Adj (φ v) (φ w)

end Digraph

/-- Sanity: the translation `x ↦ x + a` is an automorphism of `ℤ^d`. -/
example (d : ℕ) (a : Fin d → ℤ) : (zd d).IsAutomorphism (Equiv.addRight a) := by
  intro x y
  simp only [zd_adj_iff, Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]

/-! ### The parallel toppling procedure on a digraph -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The indicator, with values in `ℕ`, that `v` is unstable for the height function `σ : V → ℤ`: `v` is not a sink and
holds at least `deg v` grains (book `chapter-sandpile.tex` lines 1367-1378, `𝟙_{σ ≥ 2d}` on `ℤ^d`; line 1857, "every unstable
vertex topples once in each round", on any digraph). Sinks never topple. -/
def unstableInd (σ : V → ℤ) (v : V) : ℕ := if 0 < G.deg v ∧ (G.deg v : ℤ) ≤ σ v then 1 else 0

/-- One round of the parallel toppling procedure on `(σ, u)`: every unstable vertex topples once, so
`u ↦ u + 𝟙_unstable` and `σ ↦ σ + ∑_w 𝟙_unstable(w) a_{w·} - 𝟙_unstable deg` (the formula of `toppleBy`, on all of `V`; the
`finsum` is a finite sum when every vertex has finitely many incoming edges, which is the setting of the book). -/
noncomputable def parallelStep (p : (V → ℤ) × (V → ℕ)) : (V → ℤ) × (V → ℕ) :=
  (fun x => p.1 x + ∑ᶠ w, (G.unstableInd p.1 w : ℤ) * G.adj w x - (G.unstableInd p.1 x : ℤ) * G.deg x,
   fun x => p.2 x + G.unstableInd p.1 x)

/-- The parallel toppling process `(σ_t, u_t)_{t ≥ 0}` from the height function `σ₀ : V → ℤ`, in which every unstable
vertex topples once in each round (`chapter-sandpile.tex` lines 1367-1378, eq. `parallel_toppling`, on `ℤ^d`; used on every
locally finite digraph at lines 1854-1861 and in `l.lemma:toppling-inf-often-criteria`): `u_0 ≡ 0`. -/
noncomputable def parallelToppling (σ₀ : V → ℤ) : ℕ → (V → ℤ) × (V → ℕ)
  | 0 => (σ₀, fun _ => 0)
  | t + 1 => G.parallelStep (parallelToppling σ₀ t)

/-- The sandpile `σ_t` of the parallel toppling process started from `σ₀`. -/
noncomputable def parallelSandpile (σ₀ : V → ℤ) (t : ℕ) : V → ℤ := (G.parallelToppling σ₀ t).1

/-- The parallel toppling odometer `u_t` started from `σ₀` (the divisible sandpile has its own `Digraph.parallelOdometer`;
this is the integer sandpile's). -/
noncomputable def parallelToppleOdometer (σ₀ : V → ℤ) (t : ℕ) : V → ℕ := (G.parallelToppling σ₀ t).2

/-- Summing a function against the edge counts `a_{v ·}` is summing it over the out-edges of `v`. -/
theorem finsum_mul_adj (f : V → ℤ) (v : V) :
    ∑ᶠ w, f w * (G.adj v w : ℤ) = ∑ i : Fin (G.deg v), f (G.head v i) := by
  classical
  have h1 : ∑ i : Fin (G.deg v), f (G.head v i)
      = ∑ w ∈ (Finset.univ : Finset (Fin (G.deg v))).image (G.head v),
          ((Finset.univ.filter fun i : Fin (G.deg v) => G.head v i = w).card) • f w :=
    Finset.sum_comp f (G.head v)
  have hsub : Function.support (fun w => f w * (G.adj v w : ℤ)) ⊆
      ↑((Finset.univ : Finset (Fin (G.deg v))).image (G.head v)) := by
    intro w hw
    rw [Function.mem_support] at hw
    have hne : G.adj v w ≠ 0 := fun h => hw (by simp [h])
    unfold adj at hne
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨i, hi⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [nsmul_eq_mul, mul_comm]
  rfl

open Classical in
/-- In a simple digraph the edge count is the adjacency indicator. -/
theorem adj_eq_ite_of_simple (hs : G.IsSimple) (a b : V) : G.adj a b = if G.Adj a b then 1 else 0 := by
  by_cases h : G.Adj a b
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    unfold adj
    rw [Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => hs.2 a (hj.trans hi.symm), fun hj => hj ▸ hi⟩
  · rw [if_neg h]
    unfold adj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact h ⟨i, hi⟩

end Digraph

/-- A sandpile `σ₀ : ℤ^d → ℤ` viewed as a sandpile on the digraph `zd d` (a function on its non-sink vertices; for `d ≥ 1`
every vertex is a non-sink, so this loses nothing). -/
def zdSandpile {d : ℕ} (σ₀ : (Fin d → ℤ) → ℤ) : (zd d).Sandpile := fun v => σ₀ v.1

/-- On `ℤ^d`, `d ≥ 1`, the unstable indicator is the book's `𝟙_{σ ≥ 2d}`. -/
theorem zd_unstableInd {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (x : Fin d → ℤ) :
    (zd d).unstableInd σ x = if (2 * d : ℤ) ≤ σ x then 1 else 0 := by
  have hpos : 0 < (zd d).deg x := by show 0 < 2 * d; omega
  unfold Digraph.unstableInd
  have h2 : ((zd d).deg x : ℤ) = 2 * d := by show ((2 * d : ℕ) : ℤ) = 2 * d; push_cast; ring
  simp [hpos, h2]

/-- On `ℤ^d`, one round of parallel toppling is the book's `σ ↦ σ + Δ 𝟙_unstable`
(eq. `parallel_toppling`, with `Δ = laplacianZ`). -/
theorem zd_parallelStep_fst {d : ℕ} (p : ((Fin d → ℤ) → ℤ) × ((Fin d → ℤ) → ℕ)) (x : Fin d → ℤ) :
    ((zd d).parallelStep p).1 x = p.1 x + (zd d).laplacianZ (fun y => ((zd d).unstableInd p.1 y : ℤ)) x := by
  have hsym : ∀ w : Fin d → ℤ, (zd d).adj w x = (zd d).adj x w := fun w => by
    rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), Digraph.adj_eq_ite_of_simple _ (zd_isSimple d)]
    by_cases h : (zd d).Adj w x
    · rw [if_pos h, if_pos ((zd_isSymmetric d w x).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((zd_isSymmetric d w x).2 h'))]
  simp only [Digraph.parallelStep, hsym]
  rw [Digraph.finsum_mul_adj, Digraph.laplacianZ, Finset.sum_sub_distrib]
  simp
  ring

/-- The book's recursion on `ℤ^d` (eq. `parallel_toppling`, `chapter-sandpile.tex` lines 1370-1377), written with the
discrete Laplacian: `(σ, u) ↦ (σ + Δ 𝟙_{σ ≥ 2d}, u + 𝟙_{σ ≥ 2d})`. -/
def zdRound (d : ℕ) (p : ((Fin d → ℤ) → ℤ) × ((Fin d → ℤ) → ℕ)) : ((Fin d → ℤ) → ℤ) × ((Fin d → ℤ) → ℕ) :=
  (fun x => p.1 x + (zd d).laplacianZ (fun y => if (2 * d : ℤ) ≤ p.1 y then 1 else 0) x,
   fun x => p.2 x + if (2 * d : ℤ) ≤ p.1 x then 1 else 0)

/-- On `ℤ^d`, `d ≥ 1`, one round of the parallel toppling process on a digraph is the book's recursion `zdRound`. -/
theorem zd_parallelStep_eq {d : ℕ} (hd : 1 ≤ d) (p : ((Fin d → ℤ) → ℤ) × ((Fin d → ℤ) → ℕ)) :
    (zd d).parallelStep p = zdRound d p := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · rw [zd_parallelStep_fst]
    simp only [zdRound, zd_unstableInd hd]
    congr 2
    funext y
    split_ifs <;> simp
  · simp only [Digraph.parallelStep, zdRound, zd_unstableInd hd]

/-- On `ℤ^d`, `d ≥ 1`, the parallel toppling process is the iterate of the book's recursion from `(σ₀, 0)`. -/
theorem zd_parallelToppling_succ {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) :
    (zd d).parallelToppling σ₀ (t + 1) = zdRound d ((zd d).parallelToppling σ₀ t) := by
  show (zd d).parallelStep _ = _
  exact zd_parallelStep_eq hd _

/-- Sanity: on `ℤ` start from two grains at the origin. Round one topples the origin once: `u_1(0) = 1`, `u_1(±1) = 0`,
and `σ_1 = σ_0 + Δ u_1` is `0` at the origin and `1` at `±1`; this is stable, so nothing topples in round two. -/
example :
    let σ₀ : (Fin 1 → ℤ) → ℤ := fun x => if x = 0 then 2 else 0
    (zd 1).parallelToppleOdometer σ₀ 0 0 = 0 ∧ (zd 1).parallelToppleOdometer σ₀ 1 0 = 1 ∧
    (zd 1).parallelToppleOdometer σ₀ 1 (Pi.single 0 1) = 0 ∧
    (zd 1).parallelSandpile σ₀ 1 0 = 0 ∧ (zd 1).parallelSandpile σ₀ 1 (Pi.single 0 1) = 1 ∧
    (zd 1).parallelSandpile σ₀ 1 (Pi.single 0 (-1)) = 1 ∧ (zd 1).parallelToppleOdometer σ₀ 2 0 = 1 := by
  intro σ₀
  have h0 : (zd 1).parallelToppling σ₀ 0 = (σ₀, fun _ => 0) := rfl
  have h1 : (zd 1).parallelToppling σ₀ 1 = zdRound 1 (σ₀, fun _ => 0) := by
    rw [← h0]; exact zd_parallelToppling_succ (le_refl 1) σ₀ 0
  have h2 : (zd 1).parallelToppling σ₀ 2 = zdRound 1 (zdRound 1 (σ₀, fun _ => 0)) := by
    rw [← h1]; exact zd_parallelToppling_succ (le_refl 1) σ₀ 1
  simp only [Digraph.parallelSandpile, Digraph.parallelToppleOdometer, h0, h1, h2]
  decide

/-! ### Reflections and directional monotonicity -/

/-- The reflection `φ_e` across the hyperplane `{x ∈ ℤ^d : x · e = 0}`: `φ_e(x) = x - (2 (x·e) / (e·e)) e`
(`chapter-sandpile.tex` lines 1480-1482). The integer division is exact for the vectors `e = 𝐞_i` (`e·e = 1`) and
`e = 𝐞_i - 𝐞_j`, `i ≠ j` (`e·e = 2`, and `2 (x·e) / 2 = x·e`) that the book uses; for `e = 0` it returns `x`. -/
def zdReflection {d : ℕ} (e x : Fin d → ℤ) : Fin d → ℤ := x - (2 * (x ⬝ᵥ e) / (e ⬝ᵥ e)) • e

/-- Sanity: `φ_{𝐞_0}` on `ℤ²` changes the sign of the first coordinate; `φ_{𝐞_0 - 𝐞_1}` swaps the two coordinates. -/
example :
    zdReflection (Pi.single 0 1 : Fin 2 → ℤ) ![3, 5] = ![-3, 5] ∧
    zdReflection (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℤ) ![3, 5] = ![5, 3] := by
  decide

/-- The half-space `{x ∈ ℤ^d : x · e ≥ 0}` (`chapter-sandpile.tex` line 1493, in `l.lemma:monotonicity_lemma`). -/
def zdHalfSpace {d : ℕ} (e : Fin d → ℤ) : Set (Fin d → ℤ) := {x | 0 ≤ x ⬝ᵥ e}

/-- A function `f` is *decreasing* on a set `A` in direction `e` if `f(x) ≥ f(x + e)` whenever `x ∈ A` and `x + e ∈ A`
(`chapter-sandpile.tex` line 1471). The book takes `f : ℤ^d → ℝ`; this definition is for any ordered codomain, which
contains the `ℤ`- and `ℕ`-valued functions `σ₀`, `u_t` to which the book applies it. -/
def IsDecreasingOn {X β : Type*} [Add X] [LE β] (f : X → β) (A : Set X) (e : X) : Prop :=
  ∀ x ∈ A, x + e ∈ A → f (x + e) ≤ f x

/-- Sanity: `x ↦ -x₀` is decreasing on `ℤ` in the direction `𝐞_0`. -/
example : IsDecreasingOn (fun x : Fin 1 → ℤ => -(x 0)) Set.univ (Pi.single 0 1) := by
  intro x _ _
  simp

/-- Sanity: `x ↦ x₀` is not decreasing on `ℤ` in the direction `𝐞_0`. -/
example : ¬ IsDecreasingOn (fun x : Fin 1 → ℤ => x 0) Set.univ (Pi.single 0 1) := by
  intro h
  have := h 0 trivial trivial
  simp at this

end LaplacianGrowth
