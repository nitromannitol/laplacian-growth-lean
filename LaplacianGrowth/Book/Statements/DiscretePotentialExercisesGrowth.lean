import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Potential.DiscretePolynomial

/-!
# Statements: exercises of `chapter-discrete-potential-theory.tex` on functions of polynomial growth, recurrent graphs and the planar capacity

One `Prop` per book `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4` (docstring line numbers refer to `65beea4`).
The objects are those of `DiscretePotential.lean` and `DiscretePotentialExercisesPeriodic.lean`: the discrete Laplacian `Δ^∙` on `ℤ^d` is `(zd d).laplacian`,
a polynomial is a `MvPolynomial (Fin d) ℝ` with function `mvPolyFun d p` on `ℤ^d`, a function `f : ℤ^d → ℝ` is periodic when there is a positive integer `m`
with `f(x + m y) = f(x)` for all `x, y ∈ ℤ^d` (line 3201), and `|x| → ∞` is the cofinite filter of `ℤ^d`. A function `u : ℤ^d → ℝ` has polynomial growth when
there is an integer `n ≥ 0` with `|u(x)|/|x|^n → 0` as `|x| → ∞` (the hypothesis of `t.polynomialgrowth`, line 1656, which the section calls "of polynomial
growth", line 1635). A locally finite connected graph is a simple symmetric strongly connected `Digraph`, with the Laplacian `Digraph.laplacian` (book eq.
`general-laplace-graph`), as in `l_finite_graph_maximum`; it is recurrent when simple random walk from every vertex is recurrent (`Digraph.IsRecurrentAt`,
line 430). The harmonic measure from infinity `ℋ_K` is `extHarmonicMeasure`, the potential kernel `a` is `potentialKernel 2`, and the potential of a measure
`ν` on `K` is `(a * ν)(x) = ∑_{v ∈ K} ν(v) a(x - v)`, as in `l_external_harmonic_measure_exists`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MvPolynomial Filter Topology

/-- `x.periodiclaplacian` (65beea4 line 3222): let `d ≥ 2`. If `u : ℤ^d → ℝ` has polynomial growth (there is an integer `n ≥ 0` with `|u(x)|/|x|^n → 0` as
`|x| → ∞`) and `Δ^∙ u` is periodic (in the sense of `x.periodic`: there is a positive integer `m` with `Δ^∙ u(x + m y) = Δ^∙ u(x)` for all `x, y ∈ ℤ^d`), then
there are a periodic function `F` and a polynomial `P` such that `u = F + P`. Moreover `P(x) = c |x|² + h(x)` for a constant `c ∈ ℝ` and a discrete harmonic
polynomial `h` (a polynomial whose function has `Δ^∙ = 0` at every site); the equalities are equalities of functions on `ℤ^d`, and `|x|² = ∑_i x_i²` is the
square of `zdNorm`. -/
def x_periodiclaplacian : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : (Fin d → ℤ) → ℝ, (∃ n : ℕ, Tendsto (fun x => |u x| / zdNorm x ^ n) cofinite (𝓝 0)) →
    (∃ m : ℕ, 0 < m ∧ ∀ x y : Fin d → ℤ, (zd d).laplacian u (x + (m : ℤ) • y) = (zd d).laplacian u x) →
    ∃ (F : (Fin d → ℤ) → ℝ) (P : MvPolynomial (Fin d) ℝ), (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      (∀ x : Fin d → ℤ, u x = F x + mvPolyFun d P x) ∧
      ∃ (c : ℝ) (h : MvPolynomial (Fin d) ℝ), (∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d h) x = 0) ∧
        ∀ x : Fin d → ℤ, mvPolyFun d P x = c * zdNorm x ^ 2 + mvPolyFun d h x

/-- `x.Laplacianpoly` (65beea4 line 3235): let `d ≥ 2`. If `f : ℤ^d → ℝ` has polynomial growth (there is an integer `n ≥ 0` with `|f(x)|/|x|^n → 0` as
`|x| → ∞`) and `Δ^∙ f` is a polynomial (the function of a polynomial `q ∈ ℝ[x_1, …, x_d]`), then `f` is a polynomial (the function of a polynomial `p`).
The words "Using `l.dimension`" of the exercise name the route of the proof. -/
def x_Laplacianpoly : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f : (Fin d → ℤ) → ℝ, (∃ n : ℕ, Tendsto (fun x => |f x| / zdNorm x ^ n) cofinite (𝓝 0)) →
    (∃ q : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℤ, (zd d).laplacian f x = mvPolyFun d q x) →
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℤ, f x = mvPolyFun d p x

/-- `x.vanishing-sum-recurrent` (65beea4 line 3265): let `G = (V, E)` be a connected recurrent locally finite graph with the Laplacian `Δ` of
`eq:general-laplace-graph` (a simple symmetric strongly connected digraph on which simple random walk from every vertex returns to its starting point almost
surely). (a) If `v ∈ V` and `h : V → ℝ` is bounded and harmonic on `V ∖ {v}`, then `h` is constant. (b) If `K ⊂ V` is finite and nonempty and `h : V → ℝ` is
bounded and harmonic on `V ∖ K`, then `∑_{w ∈ K} Δh(w) = 0`. The hint of the exercise (the identities for the first return to `K`) is the route of the proof
and not part of the statement. -/
def x_vanishing_sum_recurrent : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → (∀ o : V, G.IsRecurrentAt o) →
    (∀ (v : V) (h : V → ℝ), (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ x, x ≠ v → G.laplacian h x = 0) → ∀ x y : V, h x = h y) ∧
    ∀ K : Finset V, K.Nonempty → ∀ h : V → ℝ, (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ x, x ∉ K → G.laplacian h x = 0) →
      ∑ w ∈ K, G.laplacian h w = 0

/-- `x.planar-capacity-increment` (65beea4 line 3318): let `K ⊂ L ⊂ ℤ²` be finite and nonempty, and let `U_K` be as in
`l.external-harmonic-measure-exists`(b) (the potential of `ℋ_K` minus its value on `K`). Then the value of the potential of `ℋ_L` on `L`, minus the value of
the potential of `ℋ_K` on `K`, is equal to `∑_{y ∈ L} ℋ_L(y) U_K(y) ≥ 0`, which is `ℋ_L(z) U_K(z)` if `L = K ∪ {z}`. As in
`l_external_harmonic_measure_exists`, the "value of the potential on `K`" is its value at any `z₀ ∈ K`, and the value on `L` its value at any `z₁ ∈ L`
(the potentials are constant there by part (a) of that lemma); `L` is nonempty since `K ⊂ L`; `z` is any site of `ℤ²` with `L = K ∪ {z}`. -/
def x_planar_capacity_increment : Prop :=
  ∀ K L : Finset (Fin 2 → ℤ), K.Nonempty → K ⊆ L → ∀ z₀ ∈ K, ∀ z₁ ∈ L, ∀ U : (Fin 2 → ℤ) → ℝ,
    (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
    (∑ v ∈ L, extHarmonicMeasure (L : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₁ - v) -
        ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v) =
      ∑ y ∈ L, extHarmonicMeasure (L : Set (Fin 2 → ℤ)) y * U y) ∧
    0 ≤ ∑ y ∈ L, extHarmonicMeasure (L : Set (Fin 2 → ℤ)) y * U y ∧
    ∀ z : Fin 2 → ℤ, L = insert z K →
      ∑ y ∈ L, extHarmonicMeasure (L : Set (Fin 2 → ℤ)) y * U y = extHarmonicMeasure (L : Set (Fin 2 → ℤ)) z * U z

end LaplacianGrowth.Book.Statement
