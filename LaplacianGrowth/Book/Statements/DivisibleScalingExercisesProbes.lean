import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Statement: the exercise `x.divsandprobes` of `chapter-divisible-zd-scaling.tex` (book pin `65beea4`)

Docstring line numbers are lines of `chapter-divisible-zd-scaling.tex` at that pin. The graph is read as in
`Book/Statements/DivisibleFoundations.lean`: `G : Digraph V` (locally finite by construction), undirected (`G.IsSimple`
and `G.IsSymmetric`), connected (`G.IsStronglyConnected`); `Δ` is `G.laplacian`, `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))`. The
family `𝓢_γ` of superharmonic majorants of `γ` is `G.superMajorants γ`, as in the frozen `l_twofamilies`. No object is
new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.divsandprobes` (65beea4 line 730): let `G` be an infinite locally finite connected graph, `σ : V → ℝ`, and let
`γ : V → ℝ` satisfy `Δγ = σ - 1` and have a superharmonic majorant. Let `s` be the least superharmonic majorant of
`γ` (`eq:themajorant`: `s(v) = inf_{φ ∈ 𝓢_γ} φ(v)`), `u_∞ = s - γ` and `σ_∞ = σ + Δu_∞`. (a) `s` is superharmonic,
and `Δs(x) = 0` whenever `s(x) > γ(x)`. (b) `σ_∞ ≤ 1` on `V`, and `σ_∞ = 1` on `{u_∞ > 0}`.

Readings: "has a superharmonic majorant" is `(G.superMajorants γ).Nonempty`; `s` is any function with
`s x = ⨅ φ : G.superMajorants γ, φ x` for every `x`, the infimum of real numbers over a nonempty family bounded below
by `γ x`, hence the infimum of `eq:themajorant` and not a default value; superharmonic is `Δs ≤ 0` at every vertex;
`u_∞` is the function `s - γ` and `σ_∞(x)` is `σ x + G.laplacian (s - γ) x`. "Infinite" is `Infinite V` (which gives
the two vertices of the standing assumptions). "Show directly from the definition" and the closing sentence of the
exercise (on `l.twofamilies` and `t.LAP`) are about the proof and the context, not claims to show. -/
def x_divsandprobes : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    ∀ σ γ : V → ℝ, G.laplacian γ = σ - 1 → (G.superMajorants γ).Nonempty →
      ∀ s : V → ℝ, (∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) →
        ((∀ x, G.laplacian s x ≤ 0) ∧ ∀ x, γ x < s x → G.laplacian s x = 0) ∧
        ((∀ x, σ x + G.laplacian (s - γ) x ≤ 1) ∧ ∀ x, 0 < (s - γ) x → σ x + G.laplacian (s - γ) x = 1)

end LaplacianGrowth.Book.Statement
