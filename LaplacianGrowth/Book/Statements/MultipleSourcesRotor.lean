import LaplacianGrowth.Stack.Rotor
import LaplacianGrowth.MultipleSources.Defs

/-!
# Statements: `chapter-multiple-sources.tex`, the rotor lemmas (frozen)

One `Prop` per labelled lemma of Section `s.ms-rotor` (book pin `65beea4`, `chapter-multiple-sources.tex`, "MS"):
`l.ms-rotor-inner`, `l.ms-rotor-density`. Docstring line numbers are lines of MS: the `\label` line, then the lines of
the statement. No new definition is needed: the stack objects are those of `Stack.Basic` and `Stack.Rotor`, the
multiple-sources objects those of `MultipleSources.Defs`. `t.multiple-sources` is not here (it waits for the internal
DLA objects).

Readings common to both statements (with the readings of `Book/Statements/MultipleSources.lean` and the
readings of `Book/Statements/RotorAggregate.lean`):

* `ℤ²` is `Fin 2 → ℤ` with the lattice digraph `zd 2`; `𝔹^∙(x, s) = {y : |y - x| < s}` is `zdBallAt 2 x s`, with real
  radius (`chapter-discrete-potential-theory.tex` 44-46); `#` of a finite set is `Set.ncard`.
* The rotor stacks (MS 73-75: "Every rotor stack is periodic and cycles once through the four neighbors ... in an order
  and with a first arrow that may vary from site to site") are `ρ : Stacks (zd 2)` with `IsRotorStack ρ` (as in
  `t_rotor_shape` of `Book/Statements/RotorAggregate.lean`: `∀ ρ, IsRotorStack ρ`).
* The rotor aggregate of a configuration `σ₀` for the stacks `ρ` is read as follows
  (reading M5, as in `Book/Statements/RotorAggregate.lean`): a complete sequence of legal moves exists, and every complete sequence of legal
  moves leaves occupied a set with the stated property. `IsStackAggregate ρ σ₀ A v` says that some complete sequence of
  legal moves from `σ₀` leaves the set `A` occupied and has odometer `v`; by `c.abelianproperty` all such sequences give
  the same `A` and `v` (`IsStackAggregate.unique`), which is the book's "the final aggregate does not depend on the order
  of legal moves" (MS 75).
* The setting of `t.multiple-sources` (MS 65-66, 79-81), as in `l_ms_comparison`: `p ∈ ℝ² = ℂ`, `b : ℕ → ℤ²` with
  `b_n/√n → p`, written `Tendsto (fun n => pn n (b n)) atTop (𝓝 p)` (`pn n b = b/√n`), and the two sources
  `σ_n = n δ_0 + n δ_{b_n}`, written `Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)` (for `b_n = 0` this is `2n δ_0`,
  as is the book's sum).
-/

open Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack LaplacianGrowth.MultipleSources

/-! ### Section `s.ms-rotor`: rotor aggregation from two sources -/

/-- `l.ms-rotor-inner` (65beea4 line 633, statement lines 634-636), in the setting of `t.multiple-sources` (lines 65-75,
79-81) and of Section `s.ms-rotor` (line 617): let `p ∈ ℝ²` and `b_n ∈ ℤ²` with `b_n/√n → p`, and let `A^R_n` be the rotor
aggregate of `σ_n = n δ_0 + n δ_{b_n}`. Let `K` be a compact subset of `Ω(p)`. Then `√n K ∩ ℤ² ⊂ A^R_n` for all
sufficiently large `n`, uniformly over the rotor stacks.

(reading: "for all sufficiently large `n`, uniformly over the rotor stacks" is `∃ N, ∀ n ≥ N, ∀ ρ, IsRotorStack ρ → …`:
one `N` for all rotor stacks (the proof's bound `m(z)/4 ≥ c_K n - C√n`, lines 669-671, does not depend on `ρ`). `N` is
chosen after `p`, `(b_n)` and `K`, the fixed data of the lemma. A site `x` lies in `√n K` iff `x/√n ∈ K` for `n ≥ 1`;
this is written `scaledSite n x ∈ K` (`scaledSite n x = x/√n`), and `N` may be taken `≥ 1`, so the junk value
`scaledSite 0 x = 0` is never involved. By reading M5, for each such `n` and `ρ` a complete sequence of legal moves
from `σ_n` exists (`chapter-rotor-router-single-source.tex` 15-20: each particle stops after finitely many steps;
`IsRotorStack.exists_isStackAggregate`), and the set `A` it leaves occupied contains `√n K ∩ ℤ²`.) -/
def l_ms_rotor_inner : Prop :=
  ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
    ∀ K : Set ℂ, IsCompact K → K ⊆ limitShape p →
      ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
        (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
          IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v) ∧
        ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
          IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v →
            ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → x ∈ A

/-- `l.ms-rotor-density` ("No Thin Tentacles", 65beea4 line 680, statement lines 681-689): there is an absolute constant
`c > 0` with the following property. Let `σ : ℤ² → ℕ` have finite support, let `A^R` be the rotor aggregate of `σ` for
fixed rotor stacks, and let `x ∈ A^R` and `s ≥ 1` satisfy `σ = 0` on `𝔹^∙(x, 2s)`. Then `#(A^R ∩ 𝔹^∙(x, s)) ≥ c s²`.

(reading: "absolute" puts `∃ c` before every other quantifier. "For fixed rotor stacks" is `∀ ρ, IsRotorStack ρ → …`
after `σ`. `s` is real, as the book's balls have real radii and the proof uses `s/4`, `⌈s/4⌉` and `log(2 + s)`
(lines 710-719). `σ` is `ℕ`-valued as printed and enters the stack process as the integer configuration
`fun y => (σ y : ℤ)`. By reading M5, a complete sequence of legal moves from `σ` exists (`σ ≥ 0` with finite
support; `IsRotorStack.exists_isStackAggregate`), and the set `A` it leaves occupied satisfies the bound for every
`x ∈ A` and every `s`. `A ∩ 𝔹^∙(x, s)` is finite (inside the finite ball, `PolynomialGrowth.finite_zdBallAt`), so
`Set.ncard` is its number of sites and no junk value of `ncard` is involved.) -/
def l_ms_rotor_density : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ σ : (Fin 2 → ℤ) → ℕ, (Function.support σ).Finite →
      ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
        (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v) ∧
        ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v →
          ∀ x ∈ A, ∀ s : ℝ, 1 ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), σ y = 0) →
            c * s ^ 2 ≤ ((A ∩ zdBallAt 2 x s).ncard : ℝ)

end LaplacianGrowth.Book.Statement
