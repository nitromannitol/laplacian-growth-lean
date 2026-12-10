import LaplacianGrowth.Continuum.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Statements: four exercises of `chapter-continuous-potential-theory.tex` on the Laplacian and the minimum principle

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring
line numbers are lines of `chapter-continuous-potential-theory.tex` at that pin. Objects of
`LaplacianGrowth/Continuum/Basic.lean`, as in `Book/Statements/ContinuousPotential.lean`. The proofs are the theorems of
the same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/Potential/ContinuousExercisesLaplacian.lean`).

Readings common to the statements:

* `ℝ^d` is `EucSpace d`, with `d ≥ 1` (as in the statements of the body of the chapter); `ℝ²` is `EucSpace 2`.
* A function on `Ω` or on `Ω̄` is a function on `ℝ^d` of which only the values on that set are read.
* "Domain" is a connected open set (`IsOpen`, `IsPreconnected`, as in `l_allsmallballs`); `∂Ω` is `frontier Ω`, and
  `Ω̄` is `closure Ω`.
* Superharmonic at a point, superharmonic and subharmonic on an open set are `IsSuperharmonicAt`, `IsSuperharmonicOn`,
  `IsSubharmonicOn` (`d.superharmonic`, line 155), for functions with values in `[-∞, +∞]`; a real function is
  read through the coercion `ℝ → EReal`. `Δ` is `euclLaplacian`, and `Avg_r u(x)` is `eBallAvg u x r`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.pointwise-laplacian-counterexample` (65beea4 line 2257, statement line 2259): "Let `Ω ⊂ ℝ^d` be open, and let
`u : Ω → ℝ` be locally integrable. Prove or disprove the following local version of Lemma `l.equivalentdefs`: if `u` is
twice differentiable at `x ∈ Ω`, then `u` is superharmonic at `x` if and only if `Δu(x) ≤ 0`."

The answer (solution lines 326-346) has two parts, and the statement is their conjunction. First part: the implication
from left to right holds, that is, if `u` is superharmonic at `x` then `Δu(x) ≤ 0`. Second part: the implication from
right to left does not hold, so the local version is disproved; this is the existence, in every dimension `d ≥ 1`, of
an open set `Ω`, a locally integrable `u`, and a point `x ∈ Ω` at which `u` is twice differentiable, with `Δu(x) ≤ 0`,
and at which `u` is not superharmonic (the solution's example is `u(y) = |y - x|⁴`).

Reading choices. "Locally integrable" is Mathlib's `LocallyIntegrableOn u Ω`. "Twice differentiable at `x`": `u` is
differentiable at every point of a neighbourhood of `x`, and its derivative `Du` is differentiable at `x`; then
`Δu(x) = ∑_i D²u(x)(𝐞_i, 𝐞_i)` is the value of `euclLaplacian d u x`. "Superharmonic at `x`" is `IsSuperharmonicAt`
(its neighbourhood `W` is not asked to lie in `Ω`, which is no restriction for an open `Ω`, see `IsMVHarmonicAt`). -/
def x_pointwise_laplacian_counterexample : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, LocallyIntegrableOn u Ω →
    ∀ x ∈ Ω, (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) → DifferentiableAt ℝ (fderiv ℝ u) x →
      IsSuperharmonicAt (fun y => (u y : EReal)) x → euclLaplacian d u x ≤ 0) ∧
  ∀ d : ℕ, 1 ≤ d → ∃ Ω : Set (EucSpace d), IsOpen Ω ∧ ∃ u : EucSpace d → ℝ, LocallyIntegrableOn u Ω ∧
    ∃ x ∈ Ω, (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
      euclLaplacian d u x ≤ 0 ∧ ¬ IsSuperharmonicAt (fun y => (u y : EReal)) x

/-- `x.comparison-with-laplacian` (65beea4 line 2263, statement lines 2264-2265): "Let `Ω ⊂ ℝ^d` be a bounded domain
and let `u ∈ C²(Ω) ∩ C(Ω̄)` satisfy `Δu ≤ 0`. Show without using Lemmas `l.minimumprinciple` and `l.equivalentdefs`
that `min_{Ω̄} u = min_{∂Ω} u`."

Reading choices. `u ∈ C²(Ω)` is `ContDiffOn ℝ 2 u Ω`, `u ∈ C(Ω̄)` is `ContinuousOn u (closure Ω)`, and `Δu ≤ 0` holds
at every point of `Ω`. The equality of the two minima is written as in `l_minimumprinciple` (a): if `Ω̄` is nonempty,
the minimum of `u` over `Ω̄` is attained at a point of `∂Ω` (as `∂Ω ⊂ Ω̄`, this says that both minima exist and are
equal). The words "without using" restrict the proof, not the statement. -/
def x_comparison_with_laplacian : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω →
    ∀ u : EucSpace d → ℝ, ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) →
      (∀ x ∈ Ω, euclLaplacian d u x ≤ 0) →
        (closure Ω).Nonempty → ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x

/-- `x.two-dimensional-maximum-principle` (65beea4 line 2296, statement lines 2297-2298): "Let `Ω ⊂ ℝ²` be a domain
which is not necessarily bounded but not equal to all of `ℝ²`. Suppose `h` is subharmonic on `Ω`, upper semicontinuous
on `Ω̄`, and satisfies `h(x) = o(log|x|)` as `x → ∞`. Show that `sup_Ω h ≤ sup_{∂Ω} h`."

Reading choices. `h` takes values in `ℝ ∪ {-∞}` on `Ω̄` (`h ≠ +∞` there; on `Ω` this is part of `IsSubharmonicOn`,
line 162). `h(x) = o(log|x|)` as `x → ∞`, for the points `x` of `Ω̄`, where `h` is defined: for every `ε > 0` there is
`R` with `-ε log|x| ≤ h(x) ≤ ε log|x|` for all `x ∈ Ω̄` with `|x| ≥ R` (if `Ω` is bounded this asks nothing). The two
suprema are taken in `[-∞, +∞]`; `∂Ω` is nonempty when `Ω` is nonempty, as `Ω ≠ ℝ²`. -/
def x_two_dimensional_maximum_principle : Prop :=
  ∀ Ω : Set (EucSpace 2), IsOpen Ω → IsPreconnected Ω → Ω ≠ Set.univ → ∀ h : EucSpace 2 → EReal,
    (∀ x ∈ closure Ω, h x ≠ ⊤) → IsSubharmonicOn Ω h → UpperSemicontinuousOn h (closure Ω) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ closure Ω, R ≤ ‖x‖ →
      ((-(ε * Real.log ‖x‖) : ℝ) : EReal) ≤ h x ∧ h x ≤ ((ε * Real.log ‖x‖ : ℝ) : EReal)) →
      ⨆ x ∈ Ω, h x ≤ ⨆ y ∈ frontier Ω, h y

/-- `x.allsmallballs` (65beea4 line 2494, statement line 2496): "Use a compactness argument to prove Lemma
`l.allsmallballs`." The lemma (lines 583-586): "If `Ω` is a bounded domain and `u` is superharmonic in a neighborhood
of `Ω̄`, then there exists `δ > 0` such that `Avg_r u ≤ u` on `Ω̄` for all `0 < r ≤ δ`."

Reading choices: those of `l_allsmallballs`, of which this is the statement word for word. The neighbourhood of `Ω̄` is
an open set `U ⊃ Ω̄`; `u` has values in `[-∞, +∞]`, and `Avg_r u(x)` is `eBallAvg u x r` (for `r ≤ δ` small the ball
lies in the open set where `u` is locally in `L¹`). -/
def x_allsmallballs : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω →
    ∀ (U : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen U → closure Ω ⊆ U → IsSuperharmonicOn U u →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ δ → (eBallAvg u x r : EReal) ≤ u x

end LaplacianGrowth.Book.Statement
