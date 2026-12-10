import LaplacianGrowth.Potential.FiniteMaximum
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Graph.Eulerian
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The image of the Laplacian of a finite connected graph (`x.laplacian.finitegraph` (a))

`chapter-discrete-potential-theory.tex` (65beea4), line 2612; solution `chapter-solutions.tex`, lines 1684-1692. This is the result that the solution of
`x.periodic` (lines 2557-2564) applies to the discrete torus: on a finite connected simple graph, the image of `Δ` is the set of functions that sum to
zero. The steps of the solution: the sum of `Δf` over `V` is zero (`sum_laplacian_eq_sum_adj`, `sum_laplacian_eq_zero`); the kernel consists of the constant functions
(`eq_const_of_laplacian_eq_zero`); rank--nullity (`exists_laplacian_eq_of_sum_eq_zero`).
-/

namespace LaplacianGrowth.ExercisesPeriodic

open LaplacianGrowth Digraph Module

/-- The Laplacian `Δ` of a graph as a linear map on the functions on the vertices. -/
noncomputable def lapLin {V : Type*} (G : Digraph V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := G.laplacian f
  map_add' f g := by
    funext v
    simp only [laplacian, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    funext v
    simp only [laplacian, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem lapLin_apply {V : Type*} (G : Digraph V) (f : V → ℝ) : lapLin G f = G.laplacian f := rfl

/-- The sum of a function over a finite vertex set, as a linear map. -/
noncomputable def sumLin (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ v, f v
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

theorem sumLin_apply {V : Type*} [Fintype V] (f : V → ℝ) : sumLin V f = ∑ v, f v := rfl

open scoped Classical in
/-- The sum `∑_v Δf(v)` written over oriented edges: one term `f(w) - f(v)` for each ordered pair `(v, w)` of neighbours (the out-edges of `v` go to
distinct vertices, `G.IsSimple`). -/
theorem sum_laplacian_eq_sum_adj {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hs : G.IsSimple) (f : V → ℝ) :
    ∑ v, G.laplacian f v = ∑ v, ∑ w, if G.Adj v w then f w - f v else 0 := by
  refine Finset.sum_congr rfl fun v _ => ?_
  exact G.divHM_sum_head v (hs.2 v) Finset.univ (fun w => f w - f v) (fun w _ hw => absurd (Finset.mem_univ w) hw)

open scoped Classical in
/-- Solution lines 1685-1687: summing `Δf` over `V` cancels the two oriented contributions from each edge, so the image of `Δ` lies in the mean-zero
functions. Written over oriented edges (`sum_laplacian_eq_sum_adj`), the sum `S` is unchanged when the two orientations of each edge are exchanged
(`Finset.sum_comm` and `G.IsSymmetric`), and the exchange changes the sign of each term: `S = -S`, so `S = 0`. -/
theorem sum_laplacian_eq_zero {V : Type*} [Fintype V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric) (f : V → ℝ) :
    ∑ v, G.laplacian f v = 0 := by
  have hS := sum_laplacian_eq_sum_adj G hs f
  have hswap : (∑ v, ∑ w, if G.Adj v w then f w - f v else 0) = -∑ v, ∑ w, if G.Adj v w then f w - f v else 0 := by
    calc (∑ v, ∑ w, if G.Adj v w then f w - f v else 0) = ∑ w, ∑ v, if G.Adj v w then f w - f v else 0 := Finset.sum_comm
      _ = ∑ v, ∑ w, if G.Adj w v then f v - f w else 0 := rfl
      _ = ∑ v, ∑ w, -(if G.Adj v w then f w - f v else 0) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          by_cases h : G.Adj v w
          · rw [if_pos ((hsym v w).1 h), if_pos h]; ring
          · rw [if_neg (fun h' => h ((hsym w v).1 h')), if_neg h, neg_zero]
      _ = -∑ v, ∑ w, if G.Adj v w then f w - f v else 0 := by
          simp only [Finset.sum_neg_distrib]
  rw [hS]
  linarith

/-- Solution lines 1687-1690: by the argument of `l.discreteMP`, the kernel of `Δ` consists of the constant functions: if `Δf = 0`, then every neighbour of
a vertex where `f` is minimal has the same value, so by connectedness `f` is constant. The argument of `l.discreteMP` is the library lemma
`Digraph.fmax_closed` (stated for a maximum), applied to `-f` at a vertex `x₀` where `f` is minimal. -/
theorem eq_const_of_laplacian_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hc : G.IsStronglyConnected)
    (f : V → ℝ) (hf : ∀ v, G.laplacian f v = 0) (v₀ : V) : ∃ a : ℝ, ∀ w, f w = a := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ f ⟨v₀, Finset.mem_univ v₀⟩
  have hneg : ∀ x, G.laplacian (fun v => -f v) x = -G.laplacian f x := by
    intro x
    simp only [laplacian]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨f x₀, fun w => ?_⟩
  have h := (G.fmax_closed Set.univ (fun v => -f v) (fun x _ => by rw [hneg, hf, neg_zero]) x₀ (Set.mem_univ x₀)
    (fun y _ => neg_le_neg (hx₀ y (Finset.mem_univ y)))
    (fun y hy => absurd (Set.mem_univ y) (G.fmax_not_mem_of_outer hy)) w (hc x₀ w)).2
  exact neg_injective h

/-- `x.laplacian.finitegraph` (a), the inclusion used by `x.periodic` (solution lines 1690-1692): by rank--nullity the image of `Δ` has dimension
`|V| - 1`, so it is the entire mean-zero subspace; every function that sums to zero is `ΔF` for some `F`. -/
theorem exists_laplacian_eq_of_sum_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hs : G.IsSimple)
    (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (g : V → ℝ) (hg : ∑ v, g v = 0) : ∃ F : V → ℝ, G.laplacian F = g := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨g, funext fun v => isEmptyElim v⟩
  have hle : LinearMap.range (lapLin G) ≤ LinearMap.ker (sumLin V) := by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.2 (sum_laplacian_eq_zero G hs hsym f)
  have hker : LinearMap.ker (lapLin G) ≤ Submodule.span ℝ {fun _ : V => (1 : ℝ)} := by
    intro f hf
    obtain ⟨a, ha⟩ := eq_const_of_laplacian_eq_zero G hc f (fun v => congrFun (LinearMap.mem_ker.1 hf) v) v₀
    rw [Submodule.mem_span_singleton]
    exact ⟨a, funext fun w => by simp [ha w]⟩
  have hk1 : finrank ℝ (LinearMap.ker (lapLin G)) ≤ 1 := by
    refine (Submodule.finrank_mono hker).trans ?_
    exact (finrank_span_singleton (K := ℝ) (v := fun _ : V => (1 : ℝ)) (fun h => one_ne_zero (congrFun h v₀))).le
  have hrn := LinearMap.finrank_range_add_finrank_ker (lapLin G)
  have hsurj : Function.Surjective (sumLin V) := fun c => ⟨Pi.single v₀ c, by rw [sumLin_apply]; simp⟩
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (sumLin V)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self] at hrn2
  have heq : LinearMap.range (lapLin G) = LinearMap.ker (sumLin V) := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : g ∈ LinearMap.range (lapLin G) := by rw [heq]; exact LinearMap.mem_ker.2 hg
  obtain ⟨F, hF⟩ := hmem
  exact ⟨F, hF⟩

end LaplacianGrowth.ExercisesPeriodic
