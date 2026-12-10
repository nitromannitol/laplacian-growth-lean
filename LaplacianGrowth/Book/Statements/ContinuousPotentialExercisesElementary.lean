import LaplacianGrowth.Continuum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LocalExtr

/-!
# Statements: five exercises of `chapter-continuous-potential-theory.tex` (bounded Hessian, the form of the Green kernel, Earnshaw, the circle product, one dimension)

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring
line numbers are lines of `chapter-continuous-potential-theory.tex` at that pin. Objects of
`LaplacianGrowth/Continuum/Basic.lean`, as in `Book/Statements/ContinuousPotential.lean`. The proofs are the theorems of
the same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Potential/ContinuousExercisesElementary.lean`).

Readings common to the statements:

* `ℝ^d` is `EucSpace d`; the unit circle of `ℝ²` is the unit circle of `ℂ` (as in `l_harmonic_holomorphic_composition`);
  `ℝ` is `ℝ` itself, with Lebesgue measure.
* A function on a set is a function on the whole space of which only the values on that set are read.
* Harmonic is the mean value property `IsMVHarmonicOn` (`d.harmonic`, line 37); superharmonic is `IsSuperharmonicOn`
  (`d.superharmonic`, line 155), for functions with values in `[-∞, +∞]`. The Green kernel `𝒢` is `contGreen`
  (`eq:greenkernel`, line 971).
* The second derivative `D²f(x)` is `iteratedFDeriv ℝ 2 f x`, so `vᵀ D²f(x) v` is `iteratedFDeriv ℝ 2 f x ![v, v]` (as in
  `euclLaplacian`, the sum of these over the coordinate vectors).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.boundedhessian` (65beea4 line 2622, statement lines 2624-2628): "Let `d ≥ 1`, let `I` be the `d × d` identity
matrix, and write `D²f` for the Hessian matrix of a function `f`. [The book asks whether the following holds:] if `f ∈ C²(𝔹(0, 1))` is nonnegative with
`f(0) = 0`, and `I - D²f` is nonnegative definite in `𝔹(0, 1)`, then `f(x) ≤ ½|x|²` for every `x ∈ 𝔹(0, 1)`."

The answer is "true" (solution, `chapter-solutions.tex` lines 1078-1091), and the statement is the implication.

Reading choices. `f ∈ C²(𝔹(0, 1))` is `ContDiffOn ℝ 2 f (𝔹(0, 1))`. "`I - D²f` is nonnegative definite in `𝔹(0, 1)`": at
every `x ∈ 𝔹(0, 1)` and for every vector `v`, `vᵀ (I - D²f(x)) v ≥ 0`, written `D²f(x)(v, v) ≤ |v|²` (the Hessian of
a `C²` function is symmetric, so nothing else is contained in the words). -/
def x_boundedhessian : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ f : EucSpace d → ℝ, ContDiffOn ℝ 2 f (Metric.ball (0 : EucSpace d) 1) →
    (∀ x ∈ Metric.ball (0 : EucSpace d) 1, 0 ≤ f x) → f 0 = 0 →
    (∀ x ∈ Metric.ball (0 : EucSpace d) 1, ∀ v : EucSpace d, iteratedFDeriv ℝ 2 f x ![v, v] ≤ ‖v‖ ^ 2) →
      ∀ x ∈ Metric.ball (0 : EucSpace d) 1, f x ≤ 1 / 2 * ‖x‖ ^ 2

/-- `x.derivation-of-green` (65beea4 line 2633, statement lines 2634-2649): "Let `d ≥ 2`, and suppose
`f : (0, ∞) → ℝ` is twice continuously differentiable. Show that `x ↦ f(|x|²)` is harmonic in `ℝ^d ∖ {0}` if and only if
`2 s f''(s) + d f'(s) = 0` for all `s > 0`. Check that the solution to this ODE is `f'(s) = c s^{-d/2}` and deduce that
`f(s) = c₁ log s + c₂` for `d = 2` and `f(s) = c₃ / s^{(d-2)/2} + c₄` for `d ≥ 3`."

The statement is the conjunction of the three parts, for every `d ≥ 2` and every `f` that is `C²` on `(0, ∞)`:
the equivalence; the solutions of the equation are the `f` with `f'(s) = c s^{-d/2}` on `(0, ∞)` for a constant `c`
(an equivalence: "the solution to this ODE is"); and a solution has the stated form with constants `c₁, c₂` (`d = 2`),
`c₃, c₄` (`d ≥ 3`) (an implication: "deduce that").

Reading choices. `f` twice continuously differentiable on `(0, ∞)` is `ContDiffOn ℝ 2 f (Set.Ioi 0)`; `f'` and `f''`
are `deriv f` and `deriv (deriv f)`, read at points `s > 0` only (there they depend only on the values of `f` on
`(0, ∞)`). Harmonic is `IsMVHarmonicOn` on `{0}ᶜ`. The powers of `s > 0` with real exponents are `Real.rpow`. -/
def x_derivation_of_green : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Ioi 0) →
    (IsMVHarmonicOn ({0}ᶜ : Set (EucSpace d)) (fun x => f (‖x‖ ^ 2)) ↔
      ∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) ∧
    ((∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) ↔
      ∃ c : ℝ, ∀ s : ℝ, 0 < s → deriv f s = c * s ^ (-(d : ℝ) / 2)) ∧
    ((∀ s : ℝ, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) →
      (d = 2 → ∃ c₁ c₂ : ℝ, ∀ s : ℝ, 0 < s → f s = c₁ * Real.log s + c₂) ∧
      (3 ≤ d → ∃ c₃ c₄ : ℝ, ∀ s : ℝ, 0 < s → f s = c₃ / s ^ (((d : ℝ) - 2) / 2) + c₄))

/-- `x.earnshaw` (65beea4 line 2654, statement lines 2655-2660): "Prove Earnshaw's theorem: given `n ≥ 2` static point
charges `q₁, …, q_n` at distinct locations `y₁, …, y_n` in `ℝ^d`, where `d ≥ 2`, no charge can be in stable
equilibrium. Here a charge `q_i ≠ 0` at `y_i` is in stable equilibrium if `q_i ∑_{j ≠ i} q_j 𝒢(x - y_j)` has a local
minimum at `x = y_i`, and we assume that `q_j ≠ 0` for at least one `j ≠ i`."

Reading choices. The charges and locations are families indexed by `Fin n`; "distinct locations" is the injectivity
of `y`. "No charge can be in stable equilibrium": for every `i` with `q_i ≠ 0`, and such that `q_j ≠ 0` for some
`j ≠ i`, the function `x ↦ q_i ∑_{j ≠ i} q_j 𝒢(x - y_j)` does not have a local minimum at `y_i` (`IsLocalMin`: the
value at `y_i` is at most the values in a neighbourhood of `y_i`). Near `y_i` the points `x - y_j`, `j ≠ i`, are not
`0`, so the value of `contGreen` at its pole is not read. The sentence on the identity theorem is a permission for the
proof, not part of the statement. -/
def x_earnshaw : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, 2 ≤ n → ∀ (q : Fin n → ℝ) (y : Fin n → EucSpace d), Function.Injective y →
    ∀ i : Fin n, q i ≠ 0 → (∃ j, j ≠ i ∧ q j ≠ 0) →
      ¬ IsLocalMin (fun x => q i * ∑ j ∈ Finset.univ.erase i, q j * contGreen d (x - y j)) (y i)

/-- `x.circleproduct` (65beea4 line 2665, statement lines 2666-2671): "Let `n` be a positive integer. (a) Prove that
for every set of points `z₁, …, z_n` on the unit circle in `ℝ²`, there exists a point `z` on the unit circle such that
`∏_{k=1}^n |z - z_k| ≥ 1`. (b) Show that for every `n`, the lower bound can be improved to 2. (c) Show that the lower
bound of 2 is sharp."

The statement is the conjunction of (a), (b), (c) for every `n ≥ 1`.

Reading choices. `ℝ²` is `ℂ`, and the unit circle is `{w : |w| = 1}`. The points `z₁, …, z_n` are a family indexed by
`Fin n` (repetitions allowed, as the product counts them). (c), sharpness: there are points `z₁, …, z_n` on the unit
circle for which `∏_k |w - z_k| ≤ 2` at every point `w` of the unit circle, so that no bound larger than `2` holds in
(b) (the solution's example: the `n`-th roots of unity). -/
def x_circleproduct : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) → ∃ w : ℂ, ‖w‖ = 1 ∧ 1 ≤ ∏ k, ‖w - z k‖) ∧
    (∀ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) → ∃ w : ℂ, ‖w‖ = 1 ∧ 2 ≤ ∏ k, ‖w - z k‖) ∧
    ∃ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) ∧ ∀ w : ℂ, ‖w‖ = 1 → ∏ k, ‖w - z k‖ ≤ 2

/-- `x.superharmonicinonedimension` (65beea4 line 2701, statement lines 2703-2705): "Prove that every lower
semicontinuous superharmonic function on `ℝ` is continuous, and that the set of points where it is not differentiable
is at most countable. Show by example that such a function need not be differentiable."

The statement is the conjunction of two parts. First part: a lower semicontinuous superharmonic function `u` on `ℝ`
is finite at every point, is continuous, and the set of points where it is not differentiable is countable. Second
part, the example: there is a lower semicontinuous superharmonic function on `ℝ`, finite at every point, that is not
differentiable at some point (the solution's example is `u(x) = -|x|`).

Reading choices. A superharmonic function on `ℝ` is `u : ℝ → [-∞, +∞]` with `IsSuperharmonicOn Set.univ u`
(`d.superharmonic` on `ℝ` with Lebesgue measure; `u ≠ -∞`, and `+∞` is allowed by the definition). "Continuous" is
continuity of `u` as a map into `[-∞, +∞]`, together with `u(x) ≠ +∞` for all `x` (which the solution proves, and
which the words on differentiability presuppose); so `u` is a continuous real function. "Differentiable at `x`" is
`DifferentiableAt` of the real function `y ↦ (u y).toReal`, which is `u`, as `u` is finite everywhere. "At most
countable" is `Set.Countable` (finite or countably infinite). -/
def x_superharmonicinonedimension : Prop :=
  (∀ u : ℝ → EReal, IsSuperharmonicOn (Set.univ : Set ℝ) u → LowerSemicontinuous u →
    (∀ x, u x ≠ ⊤) ∧ Continuous u ∧ {x : ℝ | ¬ DifferentiableAt ℝ (fun y => (u y).toReal) x}.Countable) ∧
  ∃ u : ℝ → EReal, IsSuperharmonicOn (Set.univ : Set ℝ) u ∧ LowerSemicontinuous u ∧ (∀ x, u x ≠ ⊤) ∧
    ∃ x : ℝ, ¬ DifferentiableAt ℝ (fun y => (u y).toReal) x

end LaplacianGrowth.Book.Statement
