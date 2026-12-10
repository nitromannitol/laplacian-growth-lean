import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Divisible.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Statements: two exercises of `chapter-divisible-zd-scaling.tex` (book pin `65beea4`)

`x.divisible-quadrature` (line 656) and `x.boundarypath` (line 777). Docstring line numbers are lines of
`chapter-divisible-zd-scaling.tex` at that pin. The readings are those of `Book/Statements/DivisibleScaling.lean`:
`ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `Δ` is `(zd d).laplacian` (`∑_{y∼x} (f(y) - f(x))`, no `1/2d`); the
divisible sandpile from `σ` is `(zd d).divOdometerLim σ v` (odometer `u_∞`, in `[0, ∞]`) and `(zd d).divFinal σ v` (final
configuration `σ_∞`) for a thorough toppling sequence `v`, quantified over every thorough `v`; a real-valued claim reads
the odometer through `.toReal` together with its finiteness. No object is new.
-/

open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.divisible-quadrature` (65beea4 line 656): let `σ` be a finitely supported nonnegative divisible sandpile on `ℤ^d`
with final configuration `σ_∞`, and let `h : ℤ^d → ℝ` be discrete superharmonic (`Δh ≤ 0` everywhere). The total weight
of a configuration `μ` is `∑_x h(x) μ(x)`. (1) A single toppling cannot increase the total weight: for every finitely
supported configuration `μ` and every site `x`, the total weight of `μ` toppled at `x` is at most that of `μ`. (2) The
quadrature inequality: the total weight of `σ_∞` is at most that of `σ`. (3) The two total weights are equal when `h`
is discrete harmonic (`Δh = 0` everywhere).

Readings: `d ≥ 1` (the lattice `ℤ^0` is one point without neighbours); the total weight is `∑ᶠ x, h x * μ x`, a sum of
finitely many nonzero terms for each configuration that occurs (`μ`, its toppling, `σ` and `σ_∞` have finite support, the
last by `l.odom-support` (ii)); a toppling at `x` is `divTopple μ x`, the toppling of the chapter (the excess
`(μ(x) - 1)_+` is divided among the `2d` neighbours), and "a configuration `μ`" is every finitely supported `μ`, of any
sign, so in particular every configuration `σ_k` of a toppling sequence from `σ`; `σ_∞` is `divFinal σ v` for every
thorough toppling sequence `v`. -/
def x_divisible_quadrature : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ : (Fin d → ℤ) → ℝ, (Function.support σ).Finite → (∀ x, 0 ≤ σ x) →
    (∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x ≤ 0) →
      (∀ μ : (Fin d → ℤ) → ℝ, (Function.support μ).Finite → ∀ x,
        ∑ᶠ y, h y * (zd d).divTopple μ x y ≤ ∑ᶠ y, h y * μ y) ∧
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → ∑ᶠ x, h x * (zd d).divFinal σ v x ≤ ∑ᶠ x, h x * σ x) ∧
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x = 0) →
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → ∑ᶠ x, h x * (zd d).divFinal σ v x = ∑ᶠ x, h x * σ x

/-- `x.boundarypath` (65beea4 line 777): in the setting of `x.supportofdivisiblesandpile` (`σ = m δ₀` in `ℤ^d`, with
final configuration `σ_∞` and odometer `u_∞`), let `D_m = {σ_∞ = 1}`. For every `x ∈ D_m ∖ {0}` there is a simple path
`x = x_0, …, x_k = 0` in `D_m` such that `u_∞(x_{i+1}) ≥ u_∞(x_i) + 1/(2d)` for `0 ≤ i < k`; and `D_m` is empty or
nearest-neighbour connected.

Readings: `d ≥ 2` and `m > 0`, the setting of the chapter (line 87, `t.divsandcirc`); every thorough toppling sequence `v`; the first
conjunct is the finiteness of `u_∞`, which makes `.toReal` in the inequality the real odometer; a path is a sequence
`p 0, …, p k` of sites with `p 0 = x`, `p k = 0`, all in `D_m`, consecutive sites adjacent in `ℤ^d`; simple is: no site
is repeated (`p` is injective on `{0, …, k}`); nearest-neighbour connected is `IsZdConnected` (the subgraph of `ℤ^d`
induced on the set is connected, which includes that the set is nonempty). -/
def x_boundarypath : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤) ∧
    (∀ x ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}, x ≠ 0 →
      ∃ (k : ℕ) (p : ℕ → (Fin d → ℤ)), p 0 = x ∧ p k = 0 ∧
        (∀ i ≤ k, p i ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}) ∧
        (∀ i < k, (zd d).Adj (p i) (p (i + 1))) ∧
        (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧
        ∀ i < k, ((zd d).divOdometerLim (Pi.single 0 m) v (p i)).toReal + 1 / (2 * d) ≤
          ((zd d).divOdometerLim (Pi.single 0 m) v (p (i + 1))).toReal) ∧
    ({x | (zd d).divFinal (Pi.single 0 m) v x = 1} = ∅ ∨
      IsZdConnected {x | (zd d).divFinal (Pi.single 0 m) v x = 1})

end LaplacianGrowth.Book.Statement
