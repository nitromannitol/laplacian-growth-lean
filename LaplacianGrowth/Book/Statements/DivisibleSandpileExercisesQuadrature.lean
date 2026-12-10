import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Statements: exercises of `chapter-divisible-sandpile.tex` on the summation identities and the quadrature inequality

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers refer to `chapter-divisible-sandpile.tex` at
that pin. A graph is read as in the statements of the chapter (`DivisibleSandpile.lean`, `DivisibleFoundations.lean`):
`G : Digraph V` (locally finite by construction), undirected (`G.IsSimple` and `G.IsSymmetric`); "connected" is
`G.IsStronglyConnected` together with `Nontrivial V`. The Laplacian is `G.laplacian`,
`Δf(v) = ∑_{w ∼ v} (f(w) - f(v))`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph
open scoped ENNReal

/-- `x.sum-laplacian-zero` (65beea4 line 1496): let `G` be a locally finite graph (undirected: simple and symmetric;
connectedness is not assumed, as in the text). (a) If `f : V → ℝ` has finite support, then `∑_{v ∈ V} Δf(v) = 0`,
read as: the family `(Δf(v))_{v ∈ V}` is unconditionally summable with sum `0` (`HasSum`; for real families this is
absolute convergence), so that the sum is not a default value. (b) If `f, h : V → ℝ` and at least one of them has
finite support, then both sums `∑_v (Δf)(v) h(v)` and `∑_v f(v) (Δh)(v)` converge absolutely (summability of the
absolute values) and they are equal (as `tsum`s). -/
def x_sum_laplacian_zero : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric →
    (∀ f : V → ℝ, (Function.support f).Finite → HasSum (fun v => G.laplacian f v) 0) ∧
    ∀ f h : V → ℝ, (Function.support f).Finite ∨ (Function.support h).Finite →
      Summable (fun v => |G.laplacian f v * h v|) ∧ Summable (fun v => |f v * G.laplacian h v|) ∧
        ∑' v, G.laplacian f v * h v = ∑' v, f v * G.laplacian h v

/-- `x.topplinginv` (65beea4 line 1519): let `G` be a locally finite connected graph and `σ : V → ℝ` a divisible
sandpile with finite support; `⟨σ, h⟩ = ∑_{v ∈ V} σ(v) h(v)` is written `∑ᶠ v, σ v * h v`, as in `t_divsandquadrature`
(all the configurations below have finite support, so these are sums of finitely many nonzero terms). (a) If `σ_1` is
obtained from `σ` by a toppling at `x` (`G.divTopple σ x`, the toppling of the chapter: the excess `(σ(x) - 1)_+` is
divided among the neighbours), then `⟨σ_1, h⟩ ≤ ⟨σ, h⟩` for all `h : V → ℝ` with `Δh(x) ≤ 0`. (b) If `σ` stabilizes
(`G.DivStabilizes σ`) to `σ_∞` with odometer `u_∞` (the final configuration `G.divFinal σ v` and the odometer
`G.divOdometerLim σ v` of any thorough toppling sequence `v`, as in `t_LAP` and `l_odom_support`), then
`⟨σ_∞, h⟩ ≤ ⟨σ, h⟩` for all `h : V → ℝ` with `Δh ≤ 0` on `{u_∞ > 0}`. -/
def x_topplinginv : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, (Function.support σ).Finite →
      (∀ (x : V) (h : V → ℝ), G.laplacian h x ≤ 0 → ∑ᶠ v, G.divTopple σ x v * h v ≤ ∑ᶠ v, σ v * h v) ∧
      (G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v →
        ∀ h : V → ℝ, (∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x ≤ 0) →
          ∑ᶠ x, G.divFinal σ v x * h x ≤ ∑ᶠ x, σ x * h x)

end LaplacianGrowth.Book.Statement
