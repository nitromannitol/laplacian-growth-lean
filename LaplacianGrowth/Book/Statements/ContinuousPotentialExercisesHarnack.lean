import LaplacianGrowth.Continuum.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements: four exercises around the Harnack inequality of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

One `Prop` per exercise, in book order: `x.harnackpoisson` (line 2576), `x.harnackotherdomains` (line 2585),
`x.nonnegharmonic` (line 2597), `x.harmonic-polynomial-growth` (line 2604). Line numbers are the `\label` lines. The
solutions are in `chapter-solutions.tex`, lines 968-1048.

Objects, as in `LaplacianGrowth/Book/Statements/ContinuousPotential.lean`: `EucSpace d = ℝ^d`; harmonic is
`IsMVHarmonicOn` (`d.harmonic`); a domain is a connected open set (`IsOpen` and `IsPreconnected`, as in
`l_allsmallballs`); a polynomial function of `x_1, …, x_d` is the evaluation of an `MvPolynomial (Fin d) ℝ`, as in
`l_harmonicextensionofpolynomial`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.harnackpoisson` (65beea4 line 2576): let `d ≥ 1` and `0 ≤ r < 1`. The constants `(1 - r)/(1 + r)^{d-1}` and
`(1 + r)/(1 - r)^{d-1}` in the bounds `eq:harnack-center-bounds` (line 879:
`(1 - r)/(1 + r)^{d-1} h(0) ≤ h(w) ≤ (1 + r)/(1 - r)^{d-1} h(0)` for `h ≥ 0` harmonic in `𝔹(0, 1)` and `w ∈ 𝔹̄(0, r)`)
are optimal. Reading choice: "optimal" is stated as attainment: there is a positive harmonic function `h` on `𝔹(0, 1)`
with `h(0) = 1` (so that the bounds are not the trivial `0 ≤ 0 ≤ 0`) and points `w, w' ∈ 𝔹̄(0, r)` at which the upper
and the lower bound are equalities; hence neither constant can be replaced by a better one. One function serves both
bounds, as in the solution. -/
def x_harnackpoisson : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 ≤ r → r < 1 →
    ∃ h : EucSpace d → ℝ, (∀ x ∈ Metric.ball (0 : EucSpace d) 1, 0 < h x) ∧
      IsMVHarmonicOn (Metric.ball (0 : EucSpace d) 1) h ∧ h 0 = 1 ∧
      (∃ w ∈ Metric.closedBall (0 : EucSpace d) r, h w = (1 + r) / (1 - r) ^ (d - 1)) ∧
      ∃ w ∈ Metric.closedBall (0 : EucSpace d) r, h w = (1 - r) / (1 + r) ^ (d - 1)

/-- `x.harnackotherdomains` (65beea4 line 2585): let `d ≥ 2`, and let `Ω₁` and `Ω₂` be bounded domains in `ℝ^d` with
`Ω̄₁ ⊂ Ω₂`. There is `C` depending only on `Ω₁` and `Ω₂` such that for every positive harmonic function `h : Ω₂ → ℝ`,
`sup_{Ω₁} h ≤ C inf_{Ω₁} h`. Reading choices: `C` is a real number chosen before `h` (the quantifier order `∃ C ∀ h`
is "depending only on `Ω₁` and `Ω₂`"); `sup_{Ω₁} h ≤ C inf_{Ω₁} h` is written `h(x) ≤ C h(y)` for all `x, y ∈ Ω₁`
(the same thing for `C ≥ 0`, without the supremum of a set not yet known to be bounded); positive is `0 < h` on
`Ω₂`. -/
def x_harnackotherdomains : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Ω₁ Ω₂ : Set (EucSpace d), IsOpen Ω₁ → IsPreconnected Ω₁ → Bornology.IsBounded Ω₁ →
    IsOpen Ω₂ → IsPreconnected Ω₂ → Bornology.IsBounded Ω₂ → closure Ω₁ ⊆ Ω₂ →
      ∃ C : ℝ, ∀ h : EucSpace d → ℝ, (∀ x ∈ Ω₂, 0 < h x) → IsMVHarmonicOn Ω₂ h →
        ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, h x ≤ C * h y

/-- `x.nonnegharmonic` (65beea4 line 2597): "deduce from Theorem `t.harnack` that every nonnegative harmonic function
in `ℝ^d` is constant." Reading choices: `d ≥ 1`, as in `t_harnack`; constant is `h x = h y` for all `x`, `y` (the text
of the statement `cor_after_t_harnack` of the corollary after `t.harnack`). -/
def x_nonnegharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : EucSpace d → ℝ, (∀ x, 0 ≤ h x) → IsMVHarmonicOn Set.univ h → ∀ x y, h x = h y

/-- `x.harmonic-polynomial-growth` (65beea4 line 2604): let `d ≥ 1` and `k ≥ 0`. If `h` is harmonic in `ℝ^d` and
`h(x) = O(|x|^k)` as `|x| → ∞`, then `h` is a polynomial function of `x_1, …, x_d`, of degree at most `⌊k⌋`. Reading
choices: `k` is a real number (the book takes its integer part), `|x|^k` the real power; `O(·)` as `|x| → ∞` is
Mathlib's `IsBigO` along the filter `Bornology.cobounded` of `ℝ^d`; the degree is the total degree. -/
def x_harmonic_polynomial_growth : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℝ, 0 ≤ k → ∀ h : EucSpace d → ℝ, IsMVHarmonicOn Set.univ h →
    Asymptotics.IsBigO (Bornology.cobounded (EucSpace d)) h (fun x => ‖x‖ ^ k) →
      ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ ⌊k⌋₊ ∧ ∀ x, h x = MvPolynomial.eval (fun i => x i) p

end LaplacianGrowth.Book.Statement
