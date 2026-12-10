import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Sandpile.GrowthInfinite

/-!
# Statements: exercise `x.quadraticgrowthexactconstant` of `chapter-divisible-zd-scaling.tex`

Book pin `65beea4`: exercise lines 827-842, solution `chapter-solutions.tex` lines 3118-3136.

Readings, those of the frozen statements of the chapter (`LaplacianGrowth/Book/Statements/DivisibleScaling.lean`):
`ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `Δ` is `(zd d).laplacian` (no `1/2d`); `|x|` is `zdNorm x`;
`𝔹^∙_r = {x : |x| < r}` is `zdBall d r`; `ω_d` is `unitBallVolume d`; `r = (m/ω_d)^{1/d}` is `pointSourceRadius d m`;
the odometer `u_∞` of the divisible sandpile from `m δ₀` is `(zd d).divOdometerLim (Pi.single 0 m) v` (in `[0, ∞]`) and
its final configuration `(zd d).divFinal (Pi.single 0 m) v`, for a thorough toppling sequence `v`, quantified over every
thorough `v` as in the frozen `t_divsandcirc`; a real-valued estimate reads `u_∞(x)` as `(u_∞ x).toReal`, finite here;
"a constant `c = c(d)`" is `∃ c` after `d` and before every other datum.

Normalization: the book's Laplacian has no `1/2d` (`|x|²` has Laplacian `2d`, chapter line 124), as the library's; the
printed coefficient `1/2` of `(r - |x|)²` is the value at `ξ = r` of the coefficient `(1/2d)[1 + (d-1)(r/ξ)^d]` of
`eq:taylorobstacle` (lines 184-189), in the normalization of `t.divsandcirc` (ii) (`(|x|² - r²)/(2d)`, line 104). The
statement is printed as the book prints it; no constant is adjusted.
-/

open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.quadraticgrowthexactconstant` (65beea4 line 828, statement lines 827-842): for `d ≥ 2` and `m > 0`, the odometer
`u_∞` of the divisible sandpile from `m δ₀` in `ℤ^d` satisfies `u_∞(x) = (r - |x|)²/2 + O(1 + |r - |x||³/r)` for
`x ∈ 𝔹^∙_{r+c} ∖ 𝔹^∙_{r/3}`, where `r = (m/ω_d)^{1/d}`, the constant `c = c(d)` is the one of `t.divsandcirc`, and the
implied constant depends only on `d`.

(reading: the `c` of `t.divsandcirc` is existential, so "the constant `c` of `t.divsandcirc`" is: there is `c > 0` for
which the conclusions of `t.divsandcirc` hold (the first conjunct, the body of the frozen `t_divsandcirc` with its own
`O(1)` constant `C'`), and for that same `c` the estimate holds. "The implied constant depends only on `d`" is `∃ C` after
`d` and `c`, before `m`, `v`, `x`; `O(1 + |r - |x||³/r)` is the absolute bound
`|u_∞(x) - (r - |x|)²/2| ≤ C (1 + |r - |x||³/r)`; `u_∞(x)` is `(u_∞ x).toReal`, finite by the first conjunct;
`𝔹^∙_{r+c} ∖ 𝔹^∙_{r/3}` is the set difference of the two open balls. "Use the Taylor expansion `eq:taylorobstacle`
together with `eq:pointsourceodomest2`" concerns the proof.) -/
def x_quadraticgrowthexactconstant : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c : ℝ, 0 < c ∧
    (∃ C' : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
        0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
      (zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
        {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
        {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c)) ∧
      ∀ x ∈ zdBall d (pointSourceRadius d m + c),
        |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
            (m * zdGreen d x -
                m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) +
              (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0))| ≤ C') ∧
    ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      ∀ x ∈ zdBall d (pointSourceRadius d m + c) \ zdBall d (pointSourceRadius d m / 3),
        |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal - (pointSourceRadius d m - zdNorm x) ^ 2 / 2| ≤
          C * (1 + |pointSourceRadius d m - zdNorm x| ^ 3 / pointSourceRadius d m)

end LaplacianGrowth.Book.Statement
