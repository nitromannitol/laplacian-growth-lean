import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd

/-!
# Statements of exercises: `chapter-discrete-potential-theory.tex` (Green kernel, image of the Laplacian)

One `Prop` per exercise `\label`. Book pin `65beea4` (docstring line numbers refer to `65beea4`). The objects are those of
`LaplacianGrowth/Book/Statements/DiscretePotential.lean`: `Δ^∙` is `(zd d).laplacian`, `∂A` is `(zd d).outerBoundary A`,
`𝒢` is `zdGreen d` (for `d = 2` it is `-a`), `𝒢_A` is `zdKilledGreen d A` (in `ℝ≥0∞`, read through `toReal`), simple random
walk from `x` is `(zd d).walkPath x ω` under `driverLaw`, and `τ_S` is `Digraph.hitTime S`. A finite connected simple
graph is a simple symmetric strongly connected `Digraph` on a `Fintype`; its Laplacian (book eq.
`general-laplace-graph`) is `Digraph.laplacian`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.laplacianofgreenkernel` (65beea4 line 2774): let `A ⊂ ℤ^d` be finite and `x ∈ A`, and let `μ_x` be the harmonic
measure seen from `x`, extended by zero off `∂A`: `μ_x(z) = P_x{X_{τ_{∂A}} = z}` for `z ∈ ∂A` and `μ_x(z) = 0` for
`z ∉ ∂A`. Then `Δ^∙ 𝒢_A(x, ·) = μ_x - δ_x` at every site of `ℤ^d`.
Reading choices: `d ≥ 1`; `𝒢_A(x, ·)` is the real function `z ↦ (zdKilledGreen d A x z).toReal` (the sum of
`eq:thegreenkernel` is finite for finite `A`); `μ_x` is `Set.indicator` of `∂A` applied to
`z ↦ P_x{X_{τ_{∂A}} = z}`, the probability under `driverLaw` that the walk from `x`, read at the time
`τ_{∂A} = Digraph.hitTime ∂A` (through `toNat`; the time is almost surely finite), is at `z`; `δ_x(y)` is
`if y = x then 1 else 0`. -/
def x_laplacianofgreenkernel : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ x ∈ A, ∀ y : Fin d → ℤ,
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y =
      ((zd d).outerBoundary A).indicator
        (fun z => (driverLaw {ω | (zd d).walkPath x ω
          (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = z}).toReal) y -
        (if y = x then 1 else 0)

/-- `x.probecoordinates` (65beea4 line 2844): for `d ≥ 2` and `z ∈ ℤ^d` write `h_z(x) = 𝒢(x - z)`, and for finitely
supported `f : ℤ^d → ℝ` write `(f, h_z) = ∑_{x ∈ ℤ^d} f(x) h_z(x)`. The numbers `(f, h_z)`, `z ∈ ℤ^d`, determine `f`
uniquely.
Reading choices: `(f, h_z)` is the finite sum `∑ᶠ x, f x * zdGreen d (x - z)` over all sites (the summand has finite
support); "determine `f` uniquely" is: two finitely supported functions with the same numbers `(f, h_z)` for every `z`
are equal. The sentence "so that `Δ^∙ h_z = -δ_z` by `eq:laplacianofgreen`" is a remark on `h_z`, not part of what
is to be shown. -/
def x_probecoordinates : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f g : (Fin d → ℤ) → ℝ, (Function.support f).Finite → (Function.support g).Finite →
    (∀ z : Fin d → ℤ, ∑ᶠ x, f x * zdGreen d (x - z) = ∑ᶠ x, g x * zdGreen d (x - z)) → f = g

/-- `x.imageoflaplacian` (65beea4 line 2856): let `d ≥ 2`, let `f : ℤ^d → ℝ` be finitely supported, and let `h_z` and
`(f, h_z)` be as in `x.probecoordinates`. The following are equivalent: (a) there is a finitely supported function `F`
with `f = Δ^∙ F`; (b) the number `(f, h_z)` vanishes for all but finitely many `z ∈ ℤ^d`.
Reading choices: `(f, h_z)` is `∑ᶠ x, f x * zdGreen d (x - z)` as in `x_probecoordinates`; (b) is: the set of `z` with
`(f, h_z) ≠ 0` is finite. -/
def x_imageoflaplacian : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f : (Fin d → ℤ) → ℝ, (Function.support f).Finite →
    ((∃ F : (Fin d → ℤ) → ℝ, (Function.support F).Finite ∧ ∀ x, f x = (zd d).laplacian F x) ↔
      {z : Fin d → ℤ | ∑ᶠ x, f x * zdGreen d (x - z) ≠ 0}.Finite)

/-- `x.finite-resistance-escape` (65beea4 line 2869): let `G = (V, E)` be a finite connected simple graph with
Laplacian `Δ` (`eq:general-laplace-graph`), and let `g : V × V → ℝ` be the symmetric function with zero row sums and
`Δ_y g(x, y) = |V|⁻¹ - 1{x = y}`. For distinct vertices `u, v` let `R(u, v) = g(u, u) + g(v, v) - 2 g(u, v)`. Let `X` be
simple random walk on `G`, `τ_w = inf {t ≥ 0 : X_t = w}` and `τ_w^+ = inf {t ≥ 1 : X_t = w}`. Then
`R(u, v) = 1 / (deg(u) P_u{τ_v < τ_u^+})`, and `deg(u) P_u{τ_v < τ_u^+} = deg(v) P_v{τ_u < τ_v^+}`.
Reading choices: the graph is a simple symmetric strongly connected `Digraph` on a `Fintype` (`deg` is its out-degree,
the number of neighbours); `g` is any function with the three stated properties (symmetric, zero row sums, the
equation for `Δ_y g(x, y)`), so the statement is for every such `g`; `τ_w` is `Digraph.hitTime {w}` of the path and
`τ_w^+` is one plus the hitting time of `{w}` by the path shifted by one step (both in `ℕ∞`); the first displayed
equation is written without division, as `R(u, v) · (deg(u) · P_u{τ_v < τ_u^+}) = 1`, which is the displayed equation
together with the nonvanishing of its denominator. -/
def x_finite_resistance_escape : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ g : V → V → ℝ, (∀ x y, g x y = g y x) → (∀ x, ∑ y, g x y = 0) →
      (∀ x y, G.laplacian (fun w => g x w) y = (Fintype.card V : ℝ)⁻¹ - (if x = y then 1 else 0)) →
      ∀ u v : V, u ≠ v →
        (g u u + g v v - 2 * g u v) *
            ((G.deg u : ℝ) * (driverLaw {ω | Digraph.hitTime ({v} : Set V) (G.walkPath u ω) <
              Digraph.hitTime ({u} : Set V) (fun k => G.walkPath u ω (k + 1)) + 1}).toReal) = 1 ∧
          (G.deg u : ℝ) * (driverLaw {ω | Digraph.hitTime ({v} : Set V) (G.walkPath u ω) <
              Digraph.hitTime ({u} : Set V) (fun k => G.walkPath u ω (k + 1)) + 1}).toReal =
            (G.deg v : ℝ) * (driverLaw {ω | Digraph.hitTime ({u} : Set V) (G.walkPath v ω) <
              Digraph.hitTime ({v} : Set V) (fun k => G.walkPath v ω (k + 1)) + 1}).toReal

end LaplacianGrowth.Book.Statement
