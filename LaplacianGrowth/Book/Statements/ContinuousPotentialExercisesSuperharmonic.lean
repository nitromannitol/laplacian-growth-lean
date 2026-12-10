import LaplacianGrowth.Continuum.Basic

/-!
# Statements: four exercises on superharmonic functions of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

One `Prop` per exercise, in book order: `x.convexsubharmonic` (line 2191), `x.superharmonicboundedbelow` (line 2197),
`x.linearquadratic` (line 2206), `x.stepfunction` (line 2218). Line numbers are the `\label` lines. The solutions are in
`chapter-solutions.tex`, lines 204-287.

Objects, as in `LaplacianGrowth/Book/Statements/ContinuousPotential.lean`: `EucSpace d = ℝ^d` with `1 ≤ d`; harmonic is
`IsMVHarmonicOn` (`d.harmonic`), superharmonic and subharmonic are `IsSuperharmonicOn` and `IsSubharmonicOn`
(`d.superharmonic`), for functions with values in `[-∞, +∞]`; a real function is read there through the coercion. These
definitions are stated for any normed space with a measure, so "superharmonic on `ℝ`" (`x.stepfunction`) is
`IsSuperharmonicOn` on the space `ℝ` itself, where the balls are the intervals `(y - r, y + r)` and the measure is the
Lebesgue measure.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.convexsubharmonic` (65beea4 line 2191): if `h` is a harmonic function on an open set `Ω ⊂ ℝ^d`, then `|h|` and
`h²` are subharmonic on `Ω`; more generally `f ∘ h` is subharmonic on `Ω` for every convex function `f : ℝ → ℝ`.
Reading choices: the three assertions are a conjunction; a convex function `f : ℝ → ℝ` is `ConvexOn ℝ Set.univ f`; the
real functions `|h|`, `h²`, `f ∘ h` are read in `[-∞, +∞]` through the coercion. -/
def x_convexsubharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ h : EucSpace d → ℝ, IsMVHarmonicOn Ω h →
    IsSubharmonicOn Ω (fun x => ((|h x| : ℝ) : EReal)) ∧
    IsSubharmonicOn Ω (fun x => ((h x ^ 2 : ℝ) : EReal)) ∧
    ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → IsSubharmonicOn Ω (fun x => ((f (h x) : ℝ) : EReal))

/-- `x.superharmonicboundedbelow` (65beea4 line 2197). First part: a superharmonic function `u` on an open set
`Ω ⊂ ℝ^d` (not necessarily lower semicontinuous) is bounded below on every compact subset `K ⊂ Ω`. Second part ("show
by example that it need not be bounded above on `K`, even if it is real-valued"): there are an open set `Ω`, a
real-valued superharmonic function `u` on `Ω` and a compact `K ⊂ Ω` on which `u` is not bounded above. Reading
choices: bounded below on `K` is `c ≤ u` on `K` for a real `c`; the example is stated as an existence statement, in
every dimension `d ≥ 1` (the book's example lives in every `ℝ^d`); not bounded above on `K` is
`¬ BddAbove (u '' K)`. -/
def x_superharmonicboundedbelow : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, IsSuperharmonicOn Ω u →
    ∀ K : Set (EucSpace d), IsCompact K → K ⊆ Ω → ∃ c : ℝ, ∀ x ∈ K, (c : EReal) ≤ u x) ∧
  ∀ d : ℕ, 1 ≤ d → ∃ Ω : Set (EucSpace d), IsOpen Ω ∧ ∃ u : EucSpace d → ℝ,
    IsSuperharmonicOn Ω (fun x => (u x : EReal)) ∧
      ∃ K : Set (EucSpace d), IsCompact K ∧ K ⊆ Ω ∧ ¬ BddAbove (u '' K)

/-- `x.linearquadratic` (65beea4 line 2206): let `d ≥ 2`. Each of the functions `x₁`, `x₁ x₂`, `x₁² - x₂²` is harmonic
in `ℝ^d`; "use this to give a second proof of Lemma `l.linearquadratic`": for `L(x) = ∑_i b_i x_i` and
`Q(x) = ∑_{i,j} M_{ij} x_i x_j`, (a) `L` is harmonic on `ℝ^d`, (b) `Q` is harmonic on `ℝ^d` iff `∑_i M_{ii} = 0`,
(c) `Q` is superharmonic on `ℝ^d` iff `∑_i M_{ii} ≤ 0`. Reading choices: `x₁`, `x₂` are the coordinates of index `0`
and `1` of `Fin d`; the second sentence is stated as the conclusion of the lemma (the text of the frozen
`l_linearquadratic`), under the exercise's standing assumption `d ≥ 2`. -/
def x_linearquadratic : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d,
    (IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) ∧
      IsMVHarmonicOn (Set.univ : Set (EucSpace d))
        (fun x => x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ * x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩) ∧
      IsMVHarmonicOn (Set.univ : Set (EucSpace d))
        (fun x => x ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ ^ 2 -
          x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hd⟩ ^ 2)) ∧
    ∀ (b : Fin d → ℝ) (M : Fin d → Fin d → ℝ),
      IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => ∑ i, b i * x i) ∧
      (IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => ∑ i, ∑ j, M i j * x i * x j) ↔ ∑ i, M i i = 0) ∧
      (IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (fun x => ((∑ i, ∑ j, M i j * x i * x j : ℝ) : EReal)) ↔
        ∑ i, M i i ≤ 0)

/-- `x.stepfunction` (65beea4 line 2218): "is the function `f(x) = 1` for `x ≥ 0`, `f(x) = 0` for `x < 0`
superharmonic on `ℝ`? Why or why not?" The answer of the solution is the statement: `f` is not superharmonic on `ℝ`.
Reading choice: `ℝ` is the space `ℝ` itself (not `EucSpace 1`), with `d.superharmonic` read there: balls are intervals
and the measure is the Lebesgue measure. -/
def x_stepfunction : Prop :=
  ¬ IsSuperharmonicOn (Set.univ : Set ℝ) (fun x : ℝ => (((if 0 ≤ x then 1 else 0 : ℝ)) : EReal))

end LaplacianGrowth.Book.Statement
