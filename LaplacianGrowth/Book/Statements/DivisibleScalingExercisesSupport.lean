import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Divisible.Basic

/-!
# Statements: exercises of `chapter-divisible-zd-scaling.tex` on the support of the point source sandpile

Book pin `65beea4`. Exercises `x.supportofdivisiblesandpile` (lines 766-775), `x.discreteharnack` (lines 791-806) and
`x.exact-lattice-mean-value` (lines 808-825); solutions in `chapter-solutions.tex` (lines 3019-3036, 3049-3088,
3090-3116).

Readings, those of the frozen statements of the chapter (`LaplacianGrowth/Book/Statements/DivisibleScaling.lean`):
`ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `Δ` is `(zd d).laplacian` (no `1/2d`); `𝔹^∙_r = {x : |x| < r}` is
`zdBall d r`; `r = (m/ω_d)^{1/d}` is `pointSourceRadius d m`; the odometer `u_∞` and the final configuration `σ_∞` of the
divisible sandpile from `m δ₀` are `(zd d).divOdometerLim (Pi.single 0 m) v` (in `[0, ∞]`) and
`(zd d).divFinal (Pi.single 0 m) v` for a thorough toppling sequence `v`, quantified over every thorough `v` as in the
frozen `t_divsandcirc`; "a constant `c = c(d)`" is `∃ c` after `d` and before every other datum. "`h` discrete harmonic on
`B`" is `Δh(x) = 0` for every `x ∈ B` (the reading of the chapter on discrete potential theory).
-/

open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- The conclusion of `x.supportofdivisiblesandpile` (65beea4 lines 772-774) for the constant `c` in `ℤ^d`: for every
`m > 0` and every thorough `v`, with `r = (m/ω_d)^{1/d}`, `𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ {σ_∞ > 0} ⊂ 𝔹^∙_{r+c}`, where `u_∞`
and `σ_∞` are the odometer and the final configuration of the divisible sandpile from `m δ₀`.

(reading: `{u_∞ > 0}` is read in `[0, ∞]`; named so that `x_discreteharnack` can take it as its hypothesis on `c`.) -/
def x_supportofdivisiblesandpile_holds (d : ℕ) (c : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ⊆ zdBall d (pointSourceRadius d m + c)

/-- `x.supportofdivisiblesandpile` (65beea4 line 766, statement lines 766-775): the inclusions of `t.divsandcirc` (i)
hold, after increasing `c = c(d)`, with `D_m` replaced by `{σ_∞ > 0}`: for `σ = m δ₀` in `ℤ^d`,
`𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ {σ_∞ > 0} ⊂ 𝔹^∙_{r+c}`.

(reading: the setting of `t.divsandcirc`, `d ≥ 2` and `m > 0`; "after increasing `c = c(d)`" is `∃ c > 0` after `d`, the
constant of `t.divsandcirc` being positive; the inclusions are `x_supportofdivisiblesandpile_holds d c`.) -/
def x_supportofdivisiblesandpile : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ x_supportofdivisiblesandpile_holds d c

/-- `x.discreteharnack` (65beea4 line 792, statement lines 791-806): let `d ≥ 2` and `c = c(d)` large enough that the
conclusion of `x.supportofdivisiblesandpile` holds. If `R > 0`, `0 ≤ r < R - 3c`, and `h : ℤ^d → ℝ_{≥0}` is discrete
harmonic on `𝔹^∙_R`, then `h(x) ≤ ((R - c)/(R - r - 3c))^d h(0)` for `x ∈ 𝔹^∙_r`.

(reading: "`c` large enough that the conclusion holds" is the hypothesis `x_supportofdivisiblesandpile_holds d c`, for
every real `c`; `h ≥ 0` everywhere; the hint and the remark that the proof does not use `l.discrete-harnack` concern
the proof.) -/
def x_discreteharnack : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c : ℝ, x_supportofdivisiblesandpile_holds d c →
    ∀ R r : ℝ, 0 < R → 0 ≤ r → r < R - 3 * c →
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x, 0 ≤ h x) → (∀ x ∈ zdBall d R, (zd d).laplacian h x = 0) →
      ∀ x ∈ zdBall d r, h x ≤ ((R - c) / (R - r - 3 * c)) ^ d * h 0

/-- `x.exact-lattice-mean-value` (65beea4 line 809, statement lines 808-825): let `d ≥ 2`. There is `c = c(d)` such that
for every `r > 0` there is `σ : ℤ^d → [0, 1]` with (i) `σ(x) = 1` for every `x ∈ 𝔹^∙_{r-c}`; (ii) `σ(x) = 0` for every
`x ∉ 𝔹^∙_r`; (iii) for every `h : ℤ^d → ℝ` discrete harmonic on `𝔹^∙_r`, `∑_{x ∈ ℤ^d} σ(x)(h(x) - h(0)) = 0`.

(reading: the codomain `[0, 1]` is `0 ≤ σ ≤ 1`; the sum of (iii) is `∑ᶠ`, a finite sum by (ii) since balls are finite;
"deduce from `x.supportofdivisiblesandpile` and `eq:divsandmeanvalue`" concerns the proof.) -/
def x_exact_lattice_mean_value : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, ∀ r : ℝ, 0 < r → ∃ σ : (Fin d → ℤ) → ℝ,
    (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) ∧
    (∀ x ∈ zdBall d (r - c), σ x = 1) ∧
    (∀ x, x ∉ zdBall d r → σ x = 0) ∧
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x ∈ zdBall d r, (zd d).laplacian h x = 0) →
      ∑ᶠ x, σ x * (h x - h 0) = 0

end LaplacianGrowth.Book.Statement
