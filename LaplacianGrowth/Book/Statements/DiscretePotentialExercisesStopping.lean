import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Walk.StrongMarkov
import LaplacianGrowth.Potential.ExercisesStoppingDefs
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements of exercises on martingales and stopping times: `chapter-discrete-potential-theory.tex`

One `Prop` per book `\label` of an exercise. Book pin `65beea4`; docstring line numbers refer to
`chapter-discrete-potential-theory.tex` at this pin. As in `LaplacianGrowth.Book.Statements.DiscretePotential`:
martingales and filtrations are Mathlib's; simple random walk on `ℤ` from `x` is `(zd 1).walkPath x` under
`driverLaw` (a site of `ℤ` is a function `Fin 1 → ℤ`); the hitting time `τ_B` is `Digraph.hitTime B` of the path, with
values in `ℕ∞`.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MeasureTheory

/-- `x.natural.filtration` (65beea4 line 2623): if `(X_n)_{n ≥ 0}` is a supermartingale with respect to some
filtration, then it is also a supermartingale with respect to its natural filtration `σ(X_0, …, X_n)`. Reading
choices: a supermartingale is Mathlib's `Supermartingale` (adapted, integrable, `E[X_j | ℱ_i] ≤ X_i` almost surely for
`i ≤ j`; the book's definition, lines 149-154, asks this for `j = i + 1`, which is equivalent), real valued, on a
probability space; the natural filtration is Mathlib's `Filtration.natural`, which takes the measurability of each
`X_n`, here a consequence of the hypothesis. -/
def x_natural_filtration : Prop :=
  ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (X : ℕ → Ω → ℝ) (hX : Supermartingale X ℱ μ),
    Supermartingale X (Filtration.natural X fun n => (hX.1 n).mono (ℱ.le n)) μ

/-- `x.optional.stopping.simple` (65beea4 line 2630): for positive integers `ℓ` and `r`, consider a random walk
`(X_t)` on `ℤ` started at zero, and let `τ` be its hitting time of `{-ℓ, r}`. (a) For simple random walk,
`P_0{X_τ = r} = ℓ / (ℓ + r)`. (b) When each increment equals `1` with probability `p ∈ (1/2, 1)` and `-1` with
probability `1 - p`, independently, `P_0{X_τ = r} = (1 - ρ^ℓ) / (1 - ρ^{ℓ+r})` with `ρ = (1 - p)/p`. Reading choices:
"compute" is stated with the answers of the solution; the event `{X_τ = r}` is "the walk is at `r` at some time
before which it was never in `{-ℓ, r}`" (for (a) this is the library's `Digraph.hitProbIn`, the probability that the
walk stopped on first hitting `{-ℓ, r}` stops in `{r}`); the walk of (b) is `biasedWalk p`. -/
def x_optional_stopping_simple : Prop :=
  ∀ ℓ r : ℕ, 1 ≤ ℓ → 1 ≤ r →
    (zd 1).hitProbIn {fun _ => -(ℓ : ℤ), fun _ => (r : ℤ)} {fun _ => (r : ℤ)} 0 = (ℓ : ℝ) / ((ℓ : ℝ) + r) ∧
    ∀ p : ℝ, 1 / 2 < p → p < 1 →
      (driverLaw {ω | ∃ n, biasedWalk p ω n = r ∧
        ∀ k < n, biasedWalk p ω k ≠ -(ℓ : ℤ) ∧ biasedWalk p ω k ≠ r}).toReal =
        (1 - ((1 - p) / p) ^ ℓ) / (1 - ((1 - p) / p) ^ (ℓ + r))

/-- `x.hitting-generating-function` (65beea4 line 2646): let `(U_k)` be simple random walk from zero on `ℤ`, and let
`τ_b` be its hitting time of an integer `b ≥ 1`. Then, for `0 < s < 1`,
`E[s^{τ_b}] = ((1 - √(1 - s²)) / s)^b`. Reading choice: `s^{τ_b}` is `0` where `τ_b = ∞` (the limit of `s^n`; this
event has probability zero). -/
def x_hitting_generating_function : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ s : ℝ, 0 < s → s < 1 →
    ∫ ω, (if Digraph.hitTime ({fun _ => (b : ℤ)} : Set (Fin 1 → ℤ)) ((zd 1).walkPath 0 ω) = ⊤ then 0
      else s ^ (Digraph.hitTime ({fun _ => (b : ℤ)} : Set (Fin 1 → ℤ)) ((zd 1).walkPath 0 ω)).toNat) ∂driverLaw =
      ((1 - Real.sqrt (1 - s ^ 2)) / s) ^ b

/-- `x.stoppingtimeintegrable` (65beea4 line 2661): let `(X_n)` be simple random walk on `ℤ` started at zero. There is
a stopping time `T` with respect to the natural filtration so that `X_T` is not integrable. Reading choices: "find" is
stated as existence (the solution's `T = 2 min{n ≥ 1 : X_n = 0}` is the witness in the proof); a stopping time for
the natural filtration of the walk is a function `T` of the path with values in `ℕ∞` such that whether `T = k` is
decided by the first `k + 1` positions (`IsPathStoppingTimeENat`); `T` is finite almost surely, as in `t.DOST`, so
that `X_T` is defined almost surely. -/
def x_stoppingtimeintegrable : Prop :=
  ∃ T : (ℕ → (Fin 1 → ℤ)) → ℕ∞, IsPathStoppingTimeENat T ∧
    (∀ᵐ ω ∂driverLaw, T ((zd 1).walkPath 0 ω) ≠ ⊤) ∧
    ¬ Integrable (fun ω => (((zd 1).walkPath 0 ω (T ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)) driverLaw

end LaplacianGrowth.Book.Statement
