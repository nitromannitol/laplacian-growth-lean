import LaplacianGrowth.Potential.GreenZd

/-!
# The reflection coupling of two lazy random walks on `ℤ^d`

Book definition: `chapter-discrete-potential-theory.tex` lines 1715-1790 (pin `65beea4`), the lazy random walk (`eq:lazy-random-walk`) and the reflection
coupling (`eq:lazy-random-walk-yt`). The coupling is realized on the driver space `ℕ → ℝ` of i.i.d. uniform instructions `u_t ∈ [0, 1)`: the integer
`k = ⌊4 d u_t⌋ ∈ {0, …, 4d - 1}` is uniform, its quotient by `4` is the coordinate `j(t)` and its remainder `c ∈ {0, 1, 2, 3}` is the choice among the four
equally likely outcomes of the book (so the laws of the steps are exactly those of the book).
-/

open MeasureTheory

namespace LaplacianGrowth

/-- The coordinate `j` and the outcome `c ∈ {0, 1, 2, 3}` read from the instruction `u` (the quotient and the remainder of `⌊4 d u⌋` by `4`). -/
noncomputable def lazyDraw (d : ℕ) (u : ℝ) : ℕ × ℕ :=
  (min ⌊(4 * d : ℝ) * u⌋₊ (4 * d - 1) / 4, min ⌊(4 * d : ℝ) * u⌋₊ (4 * d - 1) % 4)

/-- The `j`th unit vector of `ℤ^d` (zero if `j ≥ d`). -/
def unitVec (d j : ℕ) : Fin d → ℤ := fun l => if l.val = j then 1 else 0

/-- One step of the reflection coupling (65beea4 `chapter-discrete-potential-theory.tex` lines 1745-1790) of the lazy walks started at `x` and `x + 𝐞_i`,
from the pair of positions `p = (X_{t-1}, Y_{t-1})` with the instruction `u`. The lazy step of `X` is `+𝐞_j` (`c = 0`), `-𝐞_j` (`c = 1`), `0` (`c = 2, 3`).
If `X = Y`, or `j ≠ i`, both walks take that step; if `j = i` and `Y_i - X_i > 1`, then `Y` takes the opposite step;
if `j = i` and `Y_i - X_i = 1`, the pair of steps is `(𝐞_i, 0), (0, -𝐞_i), (-𝐞_i, 𝐞_i), (0, 0)` for `c = 0, 1, 2, 3`. -/
noncomputable def reflectStep (d : ℕ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (u : ℝ) : (Fin d → ℤ) × (Fin d → ℤ) :=
  let j := (lazyDraw d u).1
  let c := (lazyDraw d u).2
  let e := unitVec d j
  let s : Fin d → ℤ := if c = 0 then e else if c = 1 then -e else 0
  if p.1 = p.2 ∨ j ≠ i.val then (p.1 + s, p.2 + s)
  else if 1 < p.2 i - p.1 i then (p.1 + s, p.2 - s)
  else if c = 0 then (p.1 + e, p.2) else if c = 1 then (p.1, p.2 - e) else if c = 2 then (p.1 - e, p.2 + e) else p

/-- The pair of paths `(X_t, Y_t)_{t ≥ 0}` of the reflection coupling started at `x` and `x + 𝐞_i`, driven by the instructions `ω`. -/
noncomputable def reflectPath (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) : ℕ → (Fin d → ℤ) × (Fin d → ℤ)
  | 0 => (x, x + unitVec d i.val)
  | n + 1 => reflectStep d i (reflectPath d x i ω n) (ω n)

/-- Sanity: the coupling starts at `(x, x + 𝐞_i)`. -/
example (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) : reflectPath d x i ω 0 = (x, x + unitVec d i.val) := rfl

end LaplacianGrowth
