import LaplacianGrowth.Book.Statements.Sandpile

/-!
# Statements: an exercise of `chapter-sandpile.tex` (a background with lines of twos is robust)

One `Prop` per exercise (book pin `65beea4`): `x.line-background-robust`. Docstring line numbers are lines of
`chapter-sandpile.tex` of `65beea4`. No new definition is needed.

Readings:

* `ℤ^2` is `Fin 2 → ℤ` with the digraph `zd 2`, as in the frozen statements of the chapter (`l_robust_low_background`); a
  background `η` is a function `ℤ^2 → ℤ`, and its sandpile is `zdSandpile η`.
* A point `x` has the coordinates `(x 0, x 1)`. The horizontal line `ℤ × {y}` is `{x | x 1 = y}` and the vertical line
  `{x} × ℤ` is `{z | z 0 = x}`.
* "Robust" is `(zd 2).IsRobust`, as in the frozen `l_lemma_robust_test`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.line-background-robust` (65beea4 line 2571, statement lines 2572-2576, hint 2576-2578): consider a background `η ≤ 3` on `ℤ^2` for
which there are horizontal lines `ℤ × {y}`, with `y` unbounded above and below, and vertical lines `{x} × ℤ`, with `x`
unbounded above and below, on which `η ≡ 2`. Then `η` is robust.

(reading: "with `y` unbounded above and below" means that the set of `y` such that `η ≡ 2` on `ℤ × {y}` is unbounded above
and below in `ℤ`: for every `N` there is such a `y ≥ N` and such a `y ≤ N`; the same for the vertical lines.) -/
def x_line_background_robust : Prop :=
  ∀ η : (Fin 2 → ℤ) → ℤ, (∀ x, η x ≤ 3) →
    (∀ N : ℤ, ∃ y, N ≤ y ∧ ∀ x : Fin 2 → ℤ, x 1 = y → η x = 2) →
    (∀ N : ℤ, ∃ y, y ≤ N ∧ ∀ x : Fin 2 → ℤ, x 1 = y → η x = 2) →
    (∀ N : ℤ, ∃ c, N ≤ c ∧ ∀ x : Fin 2 → ℤ, x 0 = c → η x = 2) →
    (∀ N : ℤ, ∃ c, c ≤ N ∧ ∀ x : Fin 2 → ℤ, x 0 = c → η x = 2) →
      (zd 2).IsRobust (zdSandpile η)

end LaplacianGrowth.Book.Statement
