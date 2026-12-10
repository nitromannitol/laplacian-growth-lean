import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Potential.ExercisesEnergyDefs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex`

One `Prop` per book `\label` of an exercise. Book pin `65beea4`; docstring line numbers refer to
`chapter-discrete-potential-theory.tex` at this pin. As in `LaplacianGrowth.Book.Statements.DiscretePotential`: a
connected simple graph is a simple symmetric strongly connected `Digraph`, `Δ` is `Digraph.laplacian` (book eq.
`general-laplace-graph`), `ℤ^d` is `zd d` with `d ≥ 1`, `∂A` is `Digraph.outerBoundary` and `Ā = A ∪ ∂A`. A function on
a subset of the vertices is written as a function on all vertices of which only the values on the subset enter.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.dirichlet-energy` (65beea4 line 2601): let `A ⊂ ℤ^d` be finite and nonempty, and let the energy of `u : Ā → ℝ`
be the sum of `(u(x) - u(y))²` over the edges `{x, y}` of `ℤ^d` that meet `A` (`zdEnergy`). If `h` is discrete harmonic
in `A`, then (first part) for every `v` that vanishes on `∂A` the energy of `h + v` is that of `h` plus that of `v`, and
(second part) `h` is the unique function of least energy with its values on `∂A`: every `u` that agrees with `h` on
`∂A` has at least the energy of `h`, and if it has the energy of `h` then `u = h` on `Ā`. Reading choices: `A` is a
`Finset`; `d ≥ 1`; `h`, `v`, `u` are functions on all of `ℤ^d` (the energy and the Laplacian on `A` read only their
values on `Ā`), so equality of functions on `Ā` is equality at every site of `A ∪ ∂A`. -/
def x_dirichlet_energy : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Finset (Fin d → ℤ), A.Nonempty → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ x ∈ A, (zd d).laplacian h x = 0) →
      (∀ v : (Fin d → ℤ) → ℝ, (∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) →
        zdEnergy d A (h + v) = zdEnergy d A h + zdEnergy d A v) ∧
      ∀ u : (Fin d → ℤ) → ℝ, (∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), u y = h y) →
        zdEnergy d A h ≤ zdEnergy d A u ∧
          (zdEnergy d A u = zdEnergy d A h →
            ∀ x ∈ (A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ)), u x = h x)

/-- `x.laplacian.finitegraph` (65beea4 line 2611): let `G = (V, E)` be a finite connected simple graph and `Δ` its
Laplacian. (a) The image of `Δ` is the set of functions on `V` that sum to zero. (b) Given `v, w ∈ V`, there is a
function `f : V → ℝ` with `Δf = δ_v - δ_w`; and the function the solution describes is one for `v ≠ w`: with
`N(x) = E_x ∑_{k < τ_w} 1{X_k = v}` for simple random walk on `G` (`τ_w` the hitting time of `w`), `N` is finite and
`f = -N / deg(v)` satisfies `Δf = δ_v - δ_w`. Reading choices: the exercise asks to describe a function, which is
stated as the existence of one, together with the description of the solution; `N(x) / deg(v)` is written as the
killed Green function `𝒢_{V ∖ {w}}(x, v) = (1 / deg v) ∑_k P_x{X_k = v, k < τ_w}` (`Digraph.killedGreen`, with values
in `[0, ∞]`; the expectation of the sum is the sum of the probabilities); `δ_v(x)` is `if x = v then 1 else 0`. -/
def x_laplacian_finitegraph : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    Set.range G.laplacian = {g : V → ℝ | ∑ x, g x = 0} ∧
    (∀ v w : V, ∃ f : V → ℝ, ∀ x, G.laplacian f x = (if x = v then 1 else 0) - (if x = w then 1 else 0)) ∧
    ∀ v w : V, v ≠ w → (∀ x, G.killedGreen {w}ᶜ x v ≠ ⊤) ∧
      ∀ x, G.laplacian (fun y => -(G.killedGreen {w}ᶜ y v).toReal) x =
        (if x = v then 1 else 0) - (if x = w then 1 else 0)

/-- `x.laplacian-extension` (65beea4 line 2711): let `f : ℤ^d → ℝ` be a function. For every real-valued function `F`
defined on `{x ∈ ℤ^d : x_1 ∈ {0, 1}}` there is a unique extension of `F` to all of `ℤ^d` satisfying `ΔF = f`. Reading
choices: `d ≥ 1` (there is a first coordinate, the coordinate of index `0`); the function on the two layers is `F₀`,
written as a function on all of `ℤ^d` of which only the values on the two layers enter; an extension is an `F` that
agrees with `F₀` on the two layers. -/
def x_laplacian_extension : Prop :=
  ∀ d : ℕ, ∀ hd : 1 ≤ d, ∀ f F₀ : (Fin d → ℤ) → ℝ,
    ∃! F : (Fin d → ℤ) → ℝ, (∀ x : Fin d → ℤ, x ⟨0, hd⟩ = 0 ∨ x ⟨0, hd⟩ = 1 → F x = F₀ x) ∧
      ∀ x, (zd d).laplacian F x = f x

/-- `x.odd-harmonic-sum` (65beea4 line 2725): the sum in `l.diagonal-potential` satisfies, as `n → ∞`,
`∑_{j=1}^n 1/(2j - 1) = (1/2) log n + log 2 + γ_E/2 + O(n^{-2})`, with Euler's constant `γ_E`. Reading choices: the sum
is written as in `l_diagonal_potential`; `O(n^{-2})` as `n → ∞` is stated with one constant for all `n ≥ 1`
(equivalent to a bound for all large `n`, since finitely many `n` are left out). -/
def x_odd_harmonic_sum : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) -
        (1 / 2 * Real.log n + Real.log 2 + Real.eulerMascheroniConstant / 2)| ≤ C / (n : ℝ) ^ 2

end LaplacianGrowth.Book.Statement
