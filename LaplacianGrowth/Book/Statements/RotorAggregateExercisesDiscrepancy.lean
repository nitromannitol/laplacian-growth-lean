import LaplacianGrowth.Stack.Rotor
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound
import Mathlib.Probability.Independence.Basic

/-!
# Statements: exercises of `chapter-rotor-router-single-source.tex` on the discrepancy of stacks

Book pin `65beea4`; docstring line numbers are lines of `chapter-rotor-router-single-source.tex` ("RR") at `65beea4`: the
`\label` line, then the lines of the exercise. The objects are those of the frozen statements of the chapter
(`LaplacianGrowth.Book.Statements.RotorAggregate`):

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `y ∼ x` is `y ∈ zdNbrs d x`.
* A stack at `x`, `ρ_1(x), ρ_2(x), …`, is the sequence `ρ x 0, ρ x 1, …` of a family `ρ : Stacks (zd d)` (the arrows are
  numbered from `0`); the arrow `ρ_j(x)` points to `(zd d).head x (ρ x (j - 1))`.
* `Disc_ρ(x, y, m)` (`eq:stack-discrepancy`, IDLA 140) is `stackDisc ρ x y m` (`stackDisc_zd`: the book's
  `#{1 ≤ j ≤ m : ρ_j(x) = (x, y)} - m/(2d)` for `y ∼ x`).
* Stack moves, the odometer and the killed Green function `𝒢_A(x, y) = (zdKilledGreen d A x y).toReal`
  (`eq:thegreenkernel`) as in the frozen statements; simple random walk from `x` is `(zd d).walkPath x` under
  `driverLaw`, and its number of visits to `z` before leaving `A` is `RotorAggregate.killedVisits A z`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `x.sharing-discrepancy` (65beea4 line 680, exercise lines 679-698): let `d ≥ 1`, `x ∈ ℤ^d`, let `ρ_1(x), ρ_2(x), …`
be a stack at `x`, each a directed edge from `x` to one of its neighbours, with discrepancy `Disc_ρ(x, y, m)`.
(a) `max_{y∼x} Disc_ρ(x, y, 1) = 1 - 1/(2d)` for every stack.
(b) A stack that runs through the `2d` neighbours of `x` in a fixed cyclic order minimizes
`sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)|` among all stacks.
(c) For a stack of independent arrows, each pointing to a uniformly random neighbour, and every neighbour `y` of `x`:
`E Disc_ρ(x, y, m) = 0` and `E[Disc_ρ(x, y, m)²] = m(2d - 1)/(2d)²` for every integer `m ≥ 1`, and
`sup_{m≥1} |Disc_ρ(x, y, m)| = ∞` almost surely.

(reading: (a) "the maximum equals" is `IsGreatest` of the set of the values `Disc_ρ(x, y, 1)`, `y ∼ x`. (b) "runs through
the `2d` neighbours of `x` in a fixed cyclic order" is the rotor stack condition of RR 98-99 (`IsRotorStack`) at the one site
`x`: the stack at `x` is periodic with period `2d = (zd d).deg x` and its first `2d` arrows are distinct, hence are the `2d`
out-edges of `x` once each. "Minimizes the quantity among all stacks" is: its value is at most the value of every stack
`ρ'` at `x`. The quantity `sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)|` is taken in `[0, ∞]` (`ℝ≥0∞`, through
`ENNReal.ofReal` of the absolute values), so a stack with unbounded discrepancy has the value `∞`, not a junk value.
(c) The stack is a random variable `ρ : Ω → Stacks (zd d)` on a probability space `(Ω, P)`; only the stack at `x` enters.
"Independent arrows" is `iIndepFun` of the arrows `ω ↦ ρ ω x j`, `j ≥ 0` (each measurable, `Fin (2d)` carrying the
discrete σ-algebra), and "each pointing to a uniformly random neighbour" is `P{ρ_j(x) points to y} = 1/(2d)` for each
`j` and each neighbour `y`. The expectation is the Bochner integral; the first identity also states the integrability of
`Disc_ρ(x, y, m)` (so the value `0` is not the value of a non-integrable function). "`sup_{m≥1} |Disc_ρ(x, y, m)| = ∞`
almost surely" is: for `P`-almost every `ω` the set `{|Disc_{ρ ω}(x, y, m)| : m ≥ 1}` is not bounded above.) -/
def x_sharing_discrepancy : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ x : Fin d → ℤ,
    -- (a)
    (∀ ρ : Stacks (zd d),
      IsGreatest ((fun y => stackDisc ρ x y 1) '' (zdNbrs d x : Set (Fin d → ℤ))) (1 - 1 / (2 * d))) ∧
    -- (b)
    (∀ ρ : Stacks (zd d), (∀ j, ρ x (j + (zd d).deg x) = ρ x j) →
      Function.Injective (fun i : Fin ((zd d).deg x) => ρ x i) →
      ∀ ρ' : Stacks (zd d),
        (⨆ m : ℕ, ⨆ (_ : 1 ≤ m), ⨆ y ∈ zdNbrs d x, ENNReal.ofReal |stackDisc ρ x y m|) ≤
          ⨆ m : ℕ, ⨆ (_ : 1 ≤ m), ⨆ y ∈ zdNbrs d x, ENNReal.ofReal |stackDisc ρ' x y m|) ∧
    -- (c)
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Ω → Stacks (zd d)),
      (∀ j, Measurable fun ω => ρ ω x j) →
      iIndepFun (fun j ω => ρ ω x j) P →
      (∀ j, ∀ y ∈ zdNbrs d x, P {ω | (zd d).head x (ρ ω x j) = y} = (2 * d : ℝ≥0∞)⁻¹) →
      ∀ y ∈ zdNbrs d x,
        (∀ m : ℕ, 1 ≤ m →
          (Integrable (fun ω => stackDisc (ρ ω) x y m) P ∧ ∫ ω, stackDisc (ρ ω) x y m ∂P = 0) ∧
          ∫ ω, stackDisc (ρ ω) x y m ^ 2 ∂P = m * (2 * d - 1) / (2 * d) ^ 2) ∧
        ∀ᵐ ω ∂P, ¬ BddAbove ((fun m => |stackDisc (ρ ω) x y m|) '' Set.Ici 1))

/-- `x.stack-local-time` (65beea4 line 711, exercise lines 710-730): let `d ≥ 1`, `A ⊂ ℤ^d` finite and `σ₀ : ℤ^d → ℕ`
supported in `A`; fix stacks of instructions `ρ` on `A`. Let `v_A^ρ(z)` be the number of visits to `z ∈ A` when `σ₀(x)`
particles start at each site `x` and follow the successive arrows of the stacks until exiting `A`, and suppose that this
ends after finitely many moves. Let `v_A(z)` be the expected number of visits to `z` if they instead perform independent
simple random walks stopped on exiting `A`. Then for every `z ∈ A`,
`v_A^ρ(z) - v_A(z) = 2d ∑_{x∈A} ∑_{y∼x} Disc_ρ(x, y, v_A^ρ(x)) (𝒢_A(y, z) - 𝒢_A(x, z))`.

(reading: the particles' moves are a finite list `l` of stack moves from `StackState.init σ₀` (the stacks are used from
the top, as in `p.HPgeneral`): every move is made at a site of `A` that holds a particle just before it ("follow the
successive arrows until exiting `A`": only particles inside `A` move), and at the end no particle is left in `A` ("until
exiting `A`"; "ends after finitely many moves" is the finiteness of the list). A particle at `z ∈ A` leaves `z` by a move
at `z`, so the number of visits to `z` is the number of moves made at `z`: `v_A^ρ(z) = odometer l z`. The stacks `ρ` are a
family on all of `ℤ^d`; only their arrows at sites of `A` are used. `v_A(z)` is, by linearity of expectation (the joint law
of the independent walks does not enter), `∑_{x∈A} σ₀(x) E_x[#visits to z before leaving A]`, the visits of the walk at
the times `n ≥ 0` before `τ_{A^c}` (`killedVisits`, the sum in `eq:thegreenkernel`), its expectation a lower integral
(finite since `A` is finite) read as a real number. The sums over `A` are `finsum`s over the finite set `A`.) -/
def x_stack_local_time : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ σ₀ : (Fin d → ℤ) → ℕ, (∀ x ∉ A, σ₀ x = 0) →
    ∀ (ρ : Stacks (zd d)) (l : List (Fin d → ℤ)),
      (∀ (i : ℕ) (hi : i < l.length), l[i] ∈ A ∧
        1 ≤ (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) (l.take i)).σ l[i]) →
      (∀ x ∈ A, (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l).σ x = 0) →
      ∀ z ∈ A,
        (odometer l z : ℝ) -
            ∑ᶠ x ∈ A, (σ₀ x : ℝ) *
              (∫⁻ ω, RotorAggregate.killedVisits A z ((zd d).walkPath x ω) ∂driverLaw).toReal =
          2 * d * ∑ᶠ x ∈ A, ∑ y ∈ zdNbrs d x,
            stackDisc ρ x y (odometer l x) *
              ((zdKilledGreen d A y z).toReal - (zdKilledGreen d A x z).toReal)

end LaplacianGrowth.Book.Statement
