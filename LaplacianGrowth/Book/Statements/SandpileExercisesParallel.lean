import LaplacianGrowth.Book.Statements.Sandpile

/-!
# Statements: exercises of `chapter-sandpile.tex` (parallel toppling on `ℤ^d`)

One `Prop` per exercise (book pin `65beea4`): `x.monotonicity.hyperplane`, `x.explosive-background`. Docstring line
numbers are lines of `chapter-sandpile.tex` of `65beea4`. No new definition is needed.

Readings common to both statements, as in the frozen statements `l_symmetry_lemma`, `l_lemma_monotonicity_lemma`,
`l_parallel_dominates` of the chapter:

* `ℤ^d` is `Fin d → ℤ` with the digraph `zd d`; a sandpile `σ₀ : ℤ^d → ℤ` is a plain function, and `zdSandpile σ₀` is
  the same function as a sandpile on `zd d` (every site is a non-sink vertex).
* The parallel toppling process `(σ_t, u_t)_{t ≥ 0}` (every unstable site topples once in each round, eq.
  `parallel_toppling`) is `(zd d).parallelSandpile σ₀ t`, `(zd d).parallelToppleOdometer σ₀ t`.
* "decreasing in direction `e` on `A`" is `IsDecreasingOn f A e` (`f (x + e) ≤ f x` whenever `x ∈ A`, `x + e ∈ A`).
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.monotonicity.hyperplane` (65beea4 line 2545, statement lines 2544-2554): let `d ≥ 1` and `1 ≤ i ≤ d` be integers,
and let `φ` be the reflection across the hyperplane `x · 𝐞_i = 1/2`. If a sandpile `σ₀` on `ℤ^d` satisfies
`σ₀ ∘ φ = σ₀` and is decreasing in direction `𝐞_i` on the half-space `{x ∈ ℤ^d : x · 𝐞_i ≥ 1/2}`, then the parallel
toppling odometer `u_t` is also decreasing in direction `𝐞_i` on that half-space for all `t ≥ 0`.

(reading: `i : Fin d`; `𝐞_i` is `Pi.single i 1`; the reflection across `x · 𝐞_i = 1/2` is
`φ(x) = x + (1 - 2 x_i) 𝐞_i`, which changes the `i`-th coordinate to `1 - x_i` and fixes the others; the
half-space is `{x | 1/2 ≤ x_i}` with `x_i` read in `ℝ`, as printed. The exercise's "That is" sentence asks only for the
monotonicity of `u_t`; the invariance `u_t ∘ φ = u_t` of the extended lemma is a step of the solution, not part of the
statement.) -/
def x_monotonicity_hyperplane : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ i : Fin d, ∀ σ₀ : (Fin d → ℤ) → ℤ,
    σ₀ ∘ (fun x => x + (1 - 2 * x i) • Pi.single i 1) = σ₀ →
    IsDecreasingOn σ₀ {x : Fin d → ℤ | (1 / 2 : ℝ) ≤ (x i : ℝ)} (Pi.single i 1) →
      ∀ t : ℕ, IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) {x : Fin d → ℤ | (1 / 2 : ℝ) ≤ (x i : ℝ)}
        (Pi.single i 1)

/-- `x.explosive-background` (65beea4 line 2583, statement lines 2582-2590): in the setting of Section
`s.sec:explosive-robust`, start a sandpile on `ℤ^2` with four grains at the origin and three grains at every other site,
and apply parallel toppling, in which every unstable site topples once in each round. Then every site topples infinitely
often, and this sandpile does not stabilize.

(reading: the sandpile is `σ = 3 + δ_0`, the function `(fun _ => 3) + Pi.single 0 1` on `ℤ^2 = Fin 2 → ℤ`. "`x` topples
infinitely often under parallel toppling" is: for every `k` there is a round `t` with `k < u_t(x)`, the form of the
frozen `l_lemma_toppling_inf_often_criteria_v2` (b). "Does not stabilize" is `¬ (zd 2).Stabilizes (zdSandpile σ)`: no
finite legal toppling sequence ends at a stable sandpile, the notion of the frozen statements of the chapter. The
exercise's instruction to use the least action principle is the route of the proof, not part of the statement.) -/
def x_explosive_background : Prop :=
  (∀ x : Fin 2 → ℤ, ∀ k : ℕ, ∃ t : ℕ,
    k < (zd 2).parallelToppleOdometer ((fun _ => (3 : ℤ)) + Pi.single 0 1) t x) ∧
  ¬ (zd 2).Stabilizes (zdSandpile ((fun _ => (3 : ℤ)) + Pi.single 0 1))

end LaplacianGrowth.Book.Statement
