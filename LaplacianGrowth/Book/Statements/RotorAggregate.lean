import LaplacianGrowth.Stack.Rotor
import LaplacianGrowth.Potential.GreenZd

/-!
# Statements: `chapter-rotor-router-single-source.tex` (frozen)

One `Prop` per labelled result of the chapter, in book order (book pin `65beea4`): `p.HPgeneral`,
`l.greengradient-local`, `l.greengradbound`, `l.stackodometer`, `t.boundeddiscrepancyinner`, `t.rotor-shape`. Docstring
line numbers are lines of `chapter-rotor-router-single-source.tex` ("RR") of `65beea4`: the `\label` line, then the lines
of the statement. No new definition is needed: every object is in the library.

Readings common to all statements:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `y ∼ x` is `y ∈ zdNbrs d x` (the `2d` neighbours of `x`), an
  edge `(x, y)` is `(zd d).Adj x y`, and `Δ = (zd d).laplacian`, `Δf(x) = ∑_{y∼x} (f(y) - f(x))` (RR 152-153).
* `|x|` is `zdNorm x`; `𝔹^∙(p, s) = {y : |y - p| < s}` is `zdBallAt d p s` and `𝔹^∙(0, s)` is `zdBall d s`
  (`chapter-discrete-potential-theory.tex` 44-46).
* The killed Green function `𝒢_A(x, y)` (`eq:thegreenkernel`) is `(zdKilledGreen d A x y).toReal`; it is finite for
  finite `A` (`killedGreen_lt_top`), and every `A` below is finite.
* `ω_d` is `unitBallVolume d` and `r = (n/ω_d)^{1/d}` is the real power `((n : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))`,
  introduced as `∀ r : ℝ, r = … → …` (the book's "let `r ≔ …`").
* Stacks of instructions, stack moves, the odometer and the discrepancy `Disc_ρ(x, y, m)` are those of `Stack.Basic`:
  `ρ : Stacks (zd d)`, the moves of a list `l` from the configuration `σ₀` give `moveList ρ (StackState.init σ₀) l`, whose
  particle counts are integers; the odometer of `l` is `odometer l` (the number of moves at each site) and
  `Disc_ρ(x, y, m) = stackDisc ρ x y m` (`stackDisc_zd`: it is the book's `#{…} - m/(2d)` for `y ∼ x`). The stacks are
  used from the top (`StackState.init`: no arrow used at the start). A move need not be legal.
* `nδ_0` is `Pi.single 0 (n : ℤ)`.
* The aggregate `A^R_n` obtained from `nδ_0` using `ρ` (RR 11-15, 169-171; IDLA 151-155) is read as follows
  (reading M5): a complete sequence of legal moves exists, and every complete sequence of legal
  moves leaves occupied a set with the stated property. `IsStackAggregate ρ σ₀ A v` says that some complete sequence of
  legal moves from `σ₀` leaves the set `A` occupied and has odometer `v`; by `c.abelianproperty` (`Stack.Abelian`) all
  such sequences give the same `A` and `v`.
* "For every initial rotor configuration and every rotor mechanism" (RR 515-516) is `∀ ρ, IsRotorStack ρ → …` on the
  fixed numbering of the out-edges of `zd d` (a rotor stack may cycle through the `2d` neighbours in any order and start
  at any arrow, site by site; `rotorStack_isRotorStack`).
* "A constant `C = C(d)`" is `∃ C : ℝ` after `∀ d` and before every other quantifier.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### Section `s.rotor-stack-discrepancy`: bounded discrepancy -/

/-- `p.HPgeneral` (65beea4 line 124, statement lines 125-138): let `d ≥ 1` and let `σ₀, ξ : ℤ^d → ℕ` have finite
support. Suppose that a finite sequence of stack moves with fixed stacks of instructions `ρ` converts `σ₀` into `ξ` with
odometer `v`. Then every `f : ℤ^d → ℝ` satisfies
`∑_x f(x)(ξ(x) - σ₀(x)) = (2d)⁻¹ ∑_{x : v(x) > 0} v(x) Δf(x) + ∑_{x : v(x) > 0} ∑_{y∼x} Disc_ρ(x, y, v(x)) (f(y) - f(x))`.

(reading: the finite sequence of stack moves is a list `l` of sites, applied from `StackState.init σ₀` (the stacks are used
from the top); "converts `σ₀` into `ξ`" is the equality of the final particle counts with `ξ`, and "with odometer `v`" is
`odometer l = v`. The moves need not be legal (RR 127-128 says "stack moves", not "legal moves"), and the intermediate
counts are integers. The sums over `x` are `finsum`s: the support of `f · (ξ - σ₀)` lies in the finite supports of `σ₀` and
`ξ`, and `{x | 0 < v x}` is the finite set of sites of `l`.) -/
def p_HPgeneral : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ₀ ξ : (Fin d → ℤ) → ℕ, (Function.support σ₀).Finite → (Function.support ξ).Finite →
    ∀ (ρ : Stacks (zd d)) (l : List (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ),
      (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l).σ = (fun x => (ξ x : ℤ)) → odometer l = v →
      ∀ f : (Fin d → ℤ) → ℝ,
        ∑ᶠ x, f x * ((ξ x : ℝ) - σ₀ x) =
          1 / (2 * d) * ∑ᶠ x ∈ {x | 0 < v x}, (v x : ℝ) * (zd d).laplacian f x +
            ∑ᶠ x ∈ {x | 0 < v x}, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (v x) * (f y - f x)

/-! ### Section `s.rotor.point.inner`: inner bound -/

/-- `l.greengradient-local` (65beea4 line 199, statement lines 200-209, `eq:local-green-gradient` 203-209): for each
`d ≥ 2` there is a constant `C = C(d) < ∞` with the following property. Let `A ⊂ ℤ^d` be finite, `x ∈ A`, `p ∈ ℤ^d` and
`s ≥ 1` real. Then `∑_{y ∈ 𝔹^∙(p, s)} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s`.

(reading: the outer sum is a `finsum` over the finite set `zdBallAt d p s` (`finite_zdBallAt`); `𝒢_A` is the real killed
Green function, finite since `A` is finite.) -/
def l_greengradient_local : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ A : Set (Fin d → ℤ), A.Finite → ∀ x ∈ A, ∀ p : Fin d → ℤ, ∀ s : ℝ, 1 ≤ s →
    ∑ᶠ y ∈ zdBallAt d p s, ∑ z ∈ zdNbrs d y,
        |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal| ≤ C * s

/-- `l.greengradbound` (65beea4 line 292, statement lines 293-301): for each `d ≥ 2` there is a constant `C = C(d) < ∞`
with the following property. Let `R > 0` be real, let `A ⊂ 𝔹^∙(0, R)`, let `x ∈ A`, and let `s ≔ 1 + R - |x|`. Then
`∑_{y ∈ A} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s (1 + log((R + 1)/s))`.

(reading: `A` is finite, being a subset of the finite ball (`finite_zdBall`), and the outer sum is a `finsum` over `A`;
`log` is `Real.log`, applied to `(R + 1)/s ≥ 1`.) -/
def l_greengradbound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ A : Set (Fin d → ℤ), A ⊆ zdBall d R → ∀ x ∈ A,
    ∀ s : ℝ, s = 1 + R - zdNorm x →
      ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal|
        ≤ C * s * (1 + Real.log ((R + 1) / s))

/-- `l.stackodometer` (65beea4 line 369, statement lines 370-389): for each `d ≥ 2` there is a constant `K = K(d) < ∞`
with the following property. Let `n ≥ 2`, let `ρ` be a family of stacks of instructions on `ℤ^d`, and let `b_ρ ≥ 1` be a
real number with `|Disc_ρ(x, y, m)| ≤ b_ρ` for every edge `(x, y)` and every integer `m ≥ 0`. Let `r ≔ (n/ω_d)^{1/d}` and
suppose that `r > 2`. Suppose that finitely many stack moves using `ρ` convert `nδ_0` into a configuration with at most one
particle at each site of `𝔹^∙(0, r - 2)`, and let `v` be their odometer. Then
`v(z) ≥ (r - |z|)²/4 - K b_ρ (r - |z|) log n` for every `z ∈ 𝔹^∙(0, r - 2)`.

(reading: the finitely many stack moves are a list `l` of sites, applied from `StackState.init (nδ_0)`; they need not be
legal (RR 362-366: "whether or not the moves are legal"), and the particle counts are integers, so "at most one particle"
is `≤ 1` of an integer count, which may be negative at a site where a move was made with no particle. The book's proof
(RR 392-449) uses only the identity of `p.HPgeneral` for integer counts (its proof RR 141-154 makes no sign assumption),
the per-site accounting RR 399-407, and `f ≥ 0` with `ξ ≤ 1` on the ball (RR 408-414), so it covers this generality.
`v = odometer l`.) -/
def l_stackodometer : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
    (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
    ∀ r : ℝ, r = ((n : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) → 2 < r →
    ∀ l : List (Fin d → ℤ),
      (∀ x ∈ zdBall d (r - 2), (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1) →
      ∀ z ∈ zdBall d (r - 2),
        (r - zdNorm z) ^ 2 / 4 - K * b * (r - zdNorm z) * Real.log n ≤ (odometer l z : ℝ)

/-- `t.boundeddiscrepancyinner` (65beea4 line 467, statement lines 468-481): let `d ≥ 2` and `n ≥ 2`. Let `ρ` be a family
of stacks of instructions on `ℤ^d`, and let `b_ρ ≥ 1` be a real number with `|Disc_ρ(x, y, m)| ≤ b_ρ` for every edge
`(x, y)` and every integer `m ≥ 0`. Let `A^R_n` be the aggregate obtained from `nδ_0` using `ρ`, and let
`r ≔ (n/ω_d)^{1/d}`. Then there is a constant `C = C(d) < ∞` such that `𝔹^∙(0, r - C b_ρ log n) ⊂ A^R_n`.

(reading: as in reading M5 of the file header: a complete sequence of legal moves from `nδ_0` using `ρ` exists (RR 181-185, with the particles
moved one at a time as in RR 540-542), and the set `A` occupied by every such sequence contains the ball. "`C = C(d)`"
puts `∃ C` after `∀ d` and before `n`, `ρ`, `b_ρ`.) -/
def t_boundeddiscrepancyinner : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
    (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
    ∀ r : ℝ, r = ((n : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) →
      (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
        zdBall d (r - C * b * Real.log n) ⊆ A

/-! ### Section `s.rotor.point.outer`: outer bound -/

/-- `t.rotor-shape` (65beea4 line 511, statement lines 512-525, `eq:rotor-shape` 519-525): for each `d ≥ 2` there are
constants `C = C(d) < ∞` and `r₀ = r₀(d) < ∞` with the following property. Let `n ≥ 1`, let `r ≔ (n/ω_d)^{1/d}`, and
suppose that `r ≥ r₀`. Then for every initial rotor configuration and every rotor mechanism on `ℤ^d`, the rotor aggregate
`A^R_n` formed from `n` particles started at `0` satisfies `𝔹^∙(0, r - C log r) ⊂ A^R_n ⊂ 𝔹^∙(0, r + C (log r)²)`.

(reading: the rotor aggregate of a rotor configuration and a rotor mechanism is the stack aggregate of its rotor stack
(RR 98-99), and every rotor stack arises so; hence "for every initial rotor configuration and every rotor mechanism" is
`∀ ρ, IsRotorStack ρ`. By reading M5: a complete sequence of legal moves from `nδ_0` using `ρ` exists (RR 15-20), and
the set `A` occupied by every such sequence lies between the two balls.) -/
def t_rotor_shape : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C r₀ : ℝ, ∀ n : ℕ, 1 ≤ n →
    ∀ r : ℝ, r = ((n : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) → r₀ ≤ r →
    ∀ ρ : Stacks (zd d), IsRotorStack ρ →
      (∃ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
        zdBall d (r - C * Real.log r) ⊆ A ∧ A ⊆ zdBall d (r + C * Real.log r ^ 2)

end LaplacianGrowth.Book.Statement
