import LaplacianGrowth.Book.Statements.Sandpile
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Statements: exercises of `chapter-sandpile.tex` (toppling on `ℤ`; the robust zero-one backgrounds on `ℤ`)

One `Prop` per exercise (book pin `65beea4`): `x.one-d-topple`, `x.sandpile.robust`. Docstring line numbers are lines
of `chapter-sandpile.tex` of `65beea4`. No new definition is needed.

Readings common to both statements:

* `ℤ` is the lattice `ℤ^1 = Fin 1 → ℤ` with the digraph `zd 1`, as in the frozen `E_zero_one_robust`; a site `x` has the
  coordinate `x 0`, and the site with coordinate `k` is `fun _ => k`. Every site is a non-sink vertex, and a sandpile
  on `ℤ` is `(zd 1).Sandpile`, a height at each (non-sink) vertex; `zdSandpile η` is the sandpile of a function
  `η : ℤ^1 → ℤ`.
* The book's Laplacian `Δ = L = A - diag(deg)` (Section `s.sec:basic-properties`) is `graphLaplacian (zd 1)`, and for a
  row vector `g` the product `gΔ` is `(gΔ)(x) = ∑_y g(y) Δ(y, x)`, a `finsum` whose terms vanish unless `y` is `x` or a
  neighbour of `x` (so the sum is finite for every `g`).
* "`τ` is the stabilization of `σ`" is `(zd 1).StabilizesTo σ τ` and "robust" is `(zd 1).IsRobust`, as in the frozen
  statements of the chapter.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.one-d-topple` (65beea4 line 2503, statement lines 2504-2518): in the setting of Section
`s.sec:least-action-principle`, let `p ≤ q` be integers, and let `f : ℤ → ℤ` be supported on `[p, q]` with
`∑_{y=p}^q f(y) = 0` and `∑_{y=p}^q y f(y) = 0`. (a) There is an integer-valued function `g` such that `f = gΔ` and
`g(x) = 0` unless `p < x < q`. (b) Suppose that there are no integers `x₁ < x₂ < x₃` such that `f(x₁) < 0`, `f(x₂) > 0`
and `f(x₃) < 0`. Then `g ≥ 0`.

(reading: `f` and `g` are functions on `ℤ^1`; "supported on `[p, q]`" is `f x ≠ 0 → p ≤ x 0 ≤ q`; the two sums run over
`Finset.Icc p q`; `f = gΔ` is `f x = ∑ᶠ y, g y * graphLaplacian (zd 1) y x` for every `x`. In (b), "`g`" is the function
of (a): the conclusion is stated for every `g` with the two properties of (a).) -/
def x_one_d_topple : Prop :=
  ∀ p q : ℤ, p ≤ q → ∀ f : (Fin 1 → ℤ) → ℤ, (∀ x, f x ≠ 0 → p ≤ x 0 ∧ x 0 ≤ q) →
    ∑ y ∈ Finset.Icc p q, f (fun _ => y) = 0 → ∑ y ∈ Finset.Icc p q, y * f (fun _ => y) = 0 →
      (∃ g : (Fin 1 → ℤ) → ℤ, (∀ x, f x = ∑ᶠ y, g y * graphLaplacian (zd 1) y x) ∧
        ∀ x, g x ≠ 0 → p < x 0 ∧ x 0 < q) ∧
      ((¬ ∃ x₁ x₂ x₃ : Fin 1 → ℤ, x₁ 0 < x₂ 0 ∧ x₂ 0 < x₃ 0 ∧ f x₁ < 0 ∧ 0 < f x₂ ∧ f x₃ < 0) →
        ∀ g : (Fin 1 → ℤ) → ℤ, (∀ x, f x = ∑ᶠ y, g y * graphLaplacian (zd 1) y x) →
          (∀ x, g x ≠ 0 → p < x 0 ∧ x 0 < q) → ∀ x, 0 ≤ g x)

/-- `x.sandpile.robust` (65beea4 line 2522, statement lines 2523-2531): this exercise determines all robust zero-one
backgrounds on `ℤ`. (a) Let `x ≤ y` be integers, let `v ∈ [x, y] ∩ ℤ`, and let `σ = 𝟙_{[x,y]}` be a sandpile on `ℤ`. What
is the stabilization of `σ + δ_v`? (b) Let `σ` be a sandpile on `ℤ` taking only the values zero and one. Then `σ` is
robust if and only if `σ(p_i) = σ(m_i) = 0` for two infinite sequences `p_i → +∞` and `m_i → -∞`.

(reading: (a) the answer of the solution (`chapter-solutions.tex` lines 4210-4218):
`(𝟙_{[x,y]} + δ_v)° = 𝟙_{[x-1,y+1]} - δ_{x+y-v}`, stated as `StabilizesTo` between the two sandpiles `zdSandpile` of the
functions written out with indicators. (b) the sequences are `p m : ℕ → ℤ`, the sites being `fun _ => p i` and
`fun _ => m i`, with `p i → +∞` as `Tendsto p atTop atTop` and `m i → -∞` as `Tendsto m atTop atBot`, and `σ` vanishes
at every `p i` and every `m i`; `σ` at the site with coordinate `k` is `σ ⟨fun _ => k, _⟩`, written through an arbitrary
non-sink vertex `w` with `w.1 0 = k`.) -/
def x_sandpile_robust : Prop :=
  (∀ x y v : ℤ, x ≤ y → x ≤ v → v ≤ y →
    (zd 1).StabilizesTo
      (zdSandpile fun z => (if x ≤ z 0 ∧ z 0 ≤ y then 1 else 0) + if z 0 = v then 1 else 0)
      (zdSandpile fun z => (if x - 1 ≤ z 0 ∧ z 0 ≤ y + 1 then 1 else 0) - if z 0 = x + y - v then 1 else 0)) ∧
  ∀ σ : (zd 1).Sandpile, (∀ w, σ w = 0 ∨ σ w = 1) →
    ((zd 1).IsRobust σ ↔
      ∃ p m : ℕ → ℤ, Filter.Tendsto p Filter.atTop Filter.atTop ∧ Filter.Tendsto m Filter.atTop Filter.atBot ∧
        ∀ (i : ℕ) (w : (zd 1).NonSink), (w.1 0 = p i ∨ w.1 0 = m i) → σ w = 0)

end LaplacianGrowth.Book.Statement
