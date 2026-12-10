import LaplacianGrowth.Potential.GreenZd

/-!
# The Doob `h`-transform of simple random walk in `ℤ²` with `h = a` (`x.planar-avoidance`): definitions

`eq:h-transform` (book pin `65beea4`, `chapter-discrete-potential-theory.tex` lines 341-347) with `h = a` the potential
kernel: the transition probabilities, their `n`-step powers, the first-visit probabilities and the return probability.
-/

namespace LaplacianGrowth

/-- The transition probability `p^a(x, y) = a(y)/(2d a(x))`, `d = 2`, of the Doob `h`-transform `eq:h-transform`
(65beea4 lines 341-347) with `h = a` the potential kernel of `ℤ²`; it is used for `x ≠ 0` and `y ∼ x`. -/
noncomputable def potentialTransformProb (x y : Fin 2 → ℤ) : ℝ :=
  potentialKernel 2 y / (2 * 2 * potentialKernel 2 x)

/-- The `n`-step transition probabilities of the walk with transition probabilities `potentialTransformProb` from `x`
to its `4` neighbours `y ∼ x` (the out-edges of `zd 2`): `p_0(x, y) = 1{x = y}` and
`p_{n+1}(x, y) = ∑_{z ∼ x} p^a(x, z) p_n(z, y)`; `p_n(x, y)` is the probability that this walk from `x` is at `y` at time `n`. -/
noncomputable def potentialTransformPow : ℕ → (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
      potentialTransformPow n ((zd 2).head x i) y

/-- `f_n(z)`: the probability that the walk with transition probabilities `potentialTransformProb`, started at `z`, visits
`x` for the first time at time `n` (`f_0(z) = 1{z = x}`; `f_{n+1}(z) = 0` if `z = x`, else `∑_{w ∼ z} p^a(z, w) f_n(w)`). -/
noncomputable def potentialTransformFirstVisit (x : Fin 2 → ℤ) : ℕ → (Fin 2 → ℤ) → ℝ
  | 0, z => if z = x then 1 else 0
  | n + 1, z => if z = x then 0 else ∑ i : Fin ((zd 2).deg z), potentialTransformProb z ((zd 2).head z i) *
      potentialTransformFirstVisit x n ((zd 2).head z i)

/-- The probability that the walk with transition probabilities `potentialTransformProb`, started at `x`, returns to
`x` at some time `n ≥ 1`: `∑_{n ≥ 0} ∑_{y ∼ x} p^a(x, y) f_n(y)` (first step to `y`, then first visit to `x` after `n`
more steps). -/
noncomputable def potentialTransformReturn (x : Fin 2 → ℤ) : ℝ :=
  ∑' n : ℕ, ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
    potentialTransformFirstVisit x n ((zd 2).head x i)

end LaplacianGrowth
