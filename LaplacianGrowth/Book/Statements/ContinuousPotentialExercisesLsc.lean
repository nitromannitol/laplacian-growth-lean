import LaplacianGrowth.Continuum.Basic

/-!
# Statements: the exercises on lower semicontinuity of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

One `Prop` per exercise, in book order: `x.liminf` (line 2148), `x.openhalfline` (line 2159),
`x.lowersemiinfimumattained` (line 2165), `x.supremumoflsc` (line 2171), `x.supremumofcontinuous` (line 2177). The
solutions are in `chapter-solutions.tex`, lines 126-202.

Objects, as in `LaplacianGrowth/Book/Statements/ContinuousPotential.lean`: `EucSpace d = ℝ^d` with `1 ≤ d`; a function
with values in `ℝ ∪ {+∞}` on a set `S ⊂ ℝ^d` is a function `EucSpace d → EReal` with `u x ≠ ⊥` for `x ∈ S` (only its
values on `S` enter); a real function is a function `EucSpace d → ℝ`, read in `[-∞, +∞]` through the coercion where the
book's definition of lower semicontinuity (line 125, stated for values in `ℝ ∪ {+∞}`) is applied to it. Lower
semicontinuity at a point `x` of `S` is Mathlib's `LowerSemicontinuousWithinAt u S x`, and lower semicontinuity in `S`
(for a set that is not open: in the relative topology) is `LowerSemicontinuousOn u S`, which is by definition
`LowerSemicontinuousWithinAt u S x` for every `x ∈ S`. That this is the book's definition by sequences (line 125) is the
bridge at the end of the file. Continuous functions `K → ℝ` are functions `EucSpace d → ℝ` with `ContinuousOn f K`.
-/

open Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.liminf` (65beea4 line 2148): let `u` be a function on an open set `Ω ⊂ ℝ^d` with values in `ℝ`. Then `u` is lower
semicontinuous at `x ∈ Ω` if and only if for every `ε > 0` there is a neighbourhood `U ⊂ Ω` of `x` with
`u(y) ≥ u(x) - ε` for every `y ∈ U`. Reading choices: lower semicontinuity at `x` is written out as the book's
definition (line 125): `u(x) ≤ liminf u(x_n)` for all sequences `x_n → x` (sequences in `Ω`, where `u` is defined), the
`liminf` taken in `[-∞, +∞]`, where it is defined for every sequence; a neighbourhood of `x` is a set `U ∈ 𝓝 x` (not
required to be open). -/
def x_liminf : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, ∀ x ∈ Ω,
    ((∀ xs : ℕ → EucSpace d, (∀ n, xs n ∈ Ω) → Tendsto xs atTop (𝓝 x) →
        (u x : EReal) ≤ liminf (fun n => (u (xs n) : EReal)) atTop) ↔
      ∀ ε : ℝ, 0 < ε → ∃ U : Set (EucSpace d), U ⊆ Ω ∧ U ∈ 𝓝 x ∧ ∀ y ∈ U, u x - ε ≤ u y)

/-- `x.openhalfline` (65beea4 line 2159): prove Lemma `l.openhalfline` (line 137). Let `Ω ⊂ ℝ^d` be open and
`u : Ω → ℝ ∪ {+∞}`. Then `u` is lower semicontinuous in `Ω` if and only if `L_a = {x ∈ Ω : u(x) > a}` is open for
every `a ∈ ℝ`. The statement is that of `l_openhalfline`. -/
def x_openhalfline : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, (∀ x ∈ Ω, u x ≠ ⊥) →
    (LowerSemicontinuousOn u Ω ↔ ∀ a : ℝ, IsOpen {x | x ∈ Ω ∧ (a : EReal) < u x})

/-- `x.lowersemiinfimumattained` (65beea4 line 2165): if `u : K → ℝ ∪ {+∞}` is lower semicontinuous (in the relative
topology) on a nonempty compact set `K ⊂ ℝ^d`, then the infimum `inf_{x ∈ K} u(x)` is attained. Reading choice: "is
attained" is `u(x) = inf_K u` for some `x ∈ K`, the infimum taken in `[-∞, +∞]` (so that it is defined before it is
known to be finite). -/
def x_lowersemiinfimumattained : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ K : Set (EucSpace d), IsCompact K → K.Nonempty → ∀ u : EucSpace d → EReal,
    (∀ x ∈ K, u x ≠ ⊥) → LowerSemicontinuousOn u K → ∃ x ∈ K, u x = ⨅ y ∈ K, u y

/-- `x.lowersemiinfimumattained` (65beea4 line 2165). Successor of x_lowersemiinfimumattained (it adds the
conjunct that the infimum is > -infinity, solution line 164): if `u : K → ℝ ∪ {+∞}` is lower semicontinuous
(in the relative topology) on a nonempty compact set `K ⊂ ℝ^d`, then the infimum `inf_{x ∈ K} u(x)` is attained, and
the infimum is `> -∞` (solution line 164). Reading choices as in `x_lowersemiinfimumattained`: "is attained" is
`u(x) = inf_K u` for some `x ∈ K`, the infimum taken in `[-∞, +∞]`. -/
def x_lowersemiinfimumattained_v2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ K : Set (EucSpace d), IsCompact K → K.Nonempty → ∀ u : EucSpace d → EReal,
    (∀ x ∈ K, u x ≠ ⊥) → LowerSemicontinuousOn u K →
      (∃ x ∈ K, u x = ⨅ y ∈ K, u y) ∧ (⨅ y ∈ K, u y) ≠ ⊥

/-- `x.supremumoflsc` (65beea4 line 2171): let `𝓕` be a nonempty set of functions `Ω → ℝ ∪ {+∞}` on an open set
`Ω ⊂ ℝ^d`, and `x₀ ∈ Ω`. If each `f ∈ 𝓕` is lower semicontinuous at `x₀`, then `s(x) = sup_{f ∈ 𝓕} f(x)` is lower
semicontinuous at `x₀`. The supremum is taken in `[-∞, +∞]` (it is `> -∞` on `Ω`, `𝓕` being nonempty). -/
def x_supremumoflsc : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ F : Set (EucSpace d → EReal), F.Nonempty →
    (∀ f ∈ F, ∀ x ∈ Ω, f x ≠ ⊥) → ∀ x₀ ∈ Ω, (∀ f ∈ F, LowerSemicontinuousWithinAt f Ω x₀) →
      LowerSemicontinuousWithinAt (fun x => ⨆ f ∈ F, f x) Ω x₀

/-- `x.supremumofcontinuous` (65beea4 line 2177). (a) If `u : K → ℝ` is lower semicontinuous (in the relative topology)
and `K ⊂ ℝ^d` is compact, there is a family `𝓕` of continuous functions `K → ℝ` with `u(x) = sup_{f ∈ 𝓕} f(x)` for all
`x ∈ K`. (b) Part (a) remains true if `u` takes values in `ℝ ∪ {+∞}`, and the compactness assumption is not needed:
`K` is any subset of `ℝ^d`. Reading choices: a family is a set of functions; the supremum is taken in `[-∞, +∞]` (in
(a) it is then the real number `u(x)`, and the family cannot be empty when `K` is nonempty). -/
def x_supremumofcontinuous : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ K : Set (EucSpace d), IsCompact K → ∀ u : EucSpace d → ℝ,
    LowerSemicontinuousOn (fun x => (u x : EReal)) K →
      ∃ F : Set (EucSpace d → ℝ), (∀ f ∈ F, ContinuousOn f K) ∧
        ∀ x ∈ K, (u x : EReal) = ⨆ f ∈ F, (f x : EReal)) ∧
  ∀ d : ℕ, 1 ≤ d → ∀ K : Set (EucSpace d), ∀ u : EucSpace d → EReal, (∀ x ∈ K, u x ≠ ⊥) →
    LowerSemicontinuousOn u K →
      ∃ F : Set (EucSpace d → ℝ), (∀ f ∈ F, ContinuousOn f K) ∧ ∀ x ∈ K, u x = ⨆ f ∈ F, (f x : EReal)

/-! ### Bridge (not a book label) -/

/-- Book line 125 (the definition of lower semicontinuity): for a function `u` on a set `S ⊂ ℝ^d` and `x ∈ S`,
Mathlib's `LowerSemicontinuousWithinAt u S x`, used by the statements of this chapter, is the book's definition:
`u(x) ≤ liminf u(x_n)` for all sequences `x_n → x` (sequences in `S`, where `u` is defined). The book states the
definition for an open set `Ω`; the identification holds for every set `S` (the relative topology of the exercises
on a compact set `K`), and is stated so. -/
def bridge_lowerSemicontinuousWithinAt_iff_seq : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ S : Set (EucSpace d), ∀ u : EucSpace d → EReal, ∀ x ∈ S,
    (LowerSemicontinuousWithinAt u S x ↔
      ∀ xs : ℕ → EucSpace d, (∀ n, xs n ∈ S) → Tendsto xs atTop (𝓝 x) → u x ≤ liminf (fun n => u (xs n)) atTop)

end LaplacianGrowth.Book.Statement
