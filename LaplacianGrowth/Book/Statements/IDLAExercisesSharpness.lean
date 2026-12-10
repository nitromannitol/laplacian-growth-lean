import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-!
# Statements: exercises `x.quadraticexponent` and `x.sidereal` of `chapter-idla-single-source.tex`

Book pin `65beea4`; docstring line numbers are lines of `chapter-idla-single-source.tex` at that pin. The proofs are the
theorems of the same names in `LaplacianGrowth.Book` (`LaplacianGrowth/Book/IDLA/ExercisesSharpness.lean`).

The readings are those of the chapter's statements (`LaplacianGrowth/Book/Statements/IDLA.lean`, "Readings common to
all statements"): `ℤ^d` is `Fin d → ℤ`; `|x|` is `zdNorm x`; `𝔹_r` is `zdBall d r`; `ω_d` is `unitBallVolume d`; the
radius `(n/ω_d)^{1/d}` is `pointSourceRadius d n`, written `∀ r, r = pointSourceRadius d n → …`; the cube `𝒬(x, h)` is
`zdCube d x h`; constants depending only on `d` are existential right after `d`; a probability `P{E}` for the `n`
independent walks is `(walksLaw {ω | E}).toReal`; `A_n` is `idlaCluster d (fun _ => 0) ω n`; `P_y{E}` for one walk is
`(driverLaw {ω | E}).toReal`; `P_y{X_{τ_Π} = z}` is `zdHitProb d Π y z`; the first coordinate `x_1` is `x ⟨0, _⟩`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MeasureTheory

/-- `x.quadraticexponent` (65beea4 line 927, lines 926-941): let `d ≥ 3`, `r ≥ 1` real, `n = ⌊ω_d r^d⌋`, and `A_n` the
IDLA cluster of `n` particles started at `0`.
(a) There is `c = c(d) > 0` such that, for all sufficiently large `r` and every `z ∈ ℤ^d` with `|z - (r/2)𝐞_1| ≤ 1`,
`P{z ∉ A_n} ≥ exp(-c r²)`.
(b) The conclusion for `eq:deepinnerbound` (lines 412-420), in the form the solution proves it (solution lines
3325-3335): for even integers `r = 2m` large enough, with `r_n = (n/ω_d)^{1/d}` the radius of `eq:deepinnerbound` and
`ε = 1/2`, `P{𝔹_{(1-ε) r_n} ⊄ A_n} ≥ exp(-4c r_n²)`, with the `c` of (a).
(c) Hence the power `r²` in the exponent of `eq:deepinnerbound` cannot be increased (solution lines 3336-3338): for no
`α > 2` and `c' > 0` does `P{𝔹_{(1-ε) r_n} ⊄ A_n} ≤ exp(-c' r_n^α / ℓ(r_n))` hold for all large `n`, `ε = 1/2`.
Readings: `|z - (r/2)𝐞_1|` is the Euclidean distance in `ℝ^d` between `zdToEuc d z` and
`EuclideanSpace.single ⟨0, _⟩ (r/2)`; "for all sufficiently large `r`" is `∃ r₀, ∀ r ≥ r₀`, after `c`; `n = ⌊ω_d r^d⌋`
is the natural floor; `ℓ` is `idlaLogFactor`; "for all large `n`" is `∃ N, ∀ n ≥ N`. -/
def x_quadraticexponent : Prop :=
  ∀ d : ℕ, ∀ hd : 3 ≤ d, ∃ c : ℝ, 0 < c ∧
    (∃ r₀ : ℝ, ∀ r : ℝ, 1 ≤ r → r₀ ≤ r → ∀ z : Fin d → ℤ,
        ‖zdToEuc d z - EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (r / 2)‖ ≤ 1 →
          Real.exp (-(c * r ^ 2)) ≤
            (walksLaw {ω | z ∉ idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * r ^ d⌋₊}).toReal) ∧
    (∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ rn : ℝ,
        rn = pointSourceRadius d (⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊ : ℝ) →
          Real.exp (-(4 * c * rn ^ 2)) ≤
            (walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆
                ↑(idlaCluster d (fun _ => 0) ω ⌊unitBallVolume d * ((2 * m : ℕ) : ℝ) ^ d⌋₊)}).toReal) ∧
    ∀ α : ℝ, 2 < α → ∀ c' : ℝ, 0 < c' →
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ rn : ℝ, rn = pointSourceRadius d n →
          (walksLaw {ω | ¬ zdBall d ((1 - 1 / 2) * rn) ⊆ ↑(idlaCluster d (fun _ => 0) ω n)}).toReal ≤
            Real.exp (-(c' * rn ^ α / idlaLogFactor d rn))

/-- `x.sidereal` (65beea4 line 946, lines 945-955): let `d ≥ 2`, `h` a positive integer, `y ∈ ℤ^d` with `y_1 = h`, and
`Π = {x ∈ ℤ^d : x_1 = 0}`. Then `P_y{X_{τ_Π} = z} ≤ C h^{1-d}` for every `z ∈ Π ∩ 𝒬(y, h)`, where `C = C(d)`.
Readings: those of `l_boxshells` (the matching lower bound, line 955), with the inequality reversed:
`P_y{X_{τ_Π} = z}` is `zdHitProb d Π y z`, the probability that the walk from `y` hits `Π` and does so first at `z`;
`𝒬(y, h)` is `zdCube d y h`; `h^{1-d}` is the real power; `C = C(d)` is `∃ C, 0 < C` right after `d`, as `c` in
`l_boxshells`. The last sentence (line 955) is a remark and is not stated. -/
def x_sidereal : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ C : ℝ, 0 < C ∧
    ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z ≤ C * (h : ℝ) ^ (1 - (d : ℝ))

end LaplacianGrowth.Book.Statement
