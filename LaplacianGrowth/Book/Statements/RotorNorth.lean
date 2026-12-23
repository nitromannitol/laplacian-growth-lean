import LaplacianGrowth.Rotor.Aligned.Statements

/-!
# Statements: `chapter-rotor-north-temporary.tex`

Proposed addition of December 2026, from the temporary chapter on rotor aggregation in `ℤ^2` with all rotors initially
North. The chapter is not yet checked by the authors.

* "The clockwise mechanism and all rotors initially North" is the stack `AlignedRotor.alignedStack`: the departures from
  every site go east, south, west, north, and again.
* The aggregate `A^R_n` and its odometer `v_n` are read through `IsStackAggregate`, as in
  `chapter-rotor-router-single-source.tex`. The library shows that releasing the particles one at a time, as the chapter
  does, gives the same aggregate (`AlignedRotor.alignedRelease_holds`).
* `𝔹^∙_s` is `zdBall 2 s`, which is empty for `s ≤ 0`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-- `t.rotor-north`: there is an absolute constant `C` such that for every `n ≥ 1`, with `r = (n/π)^{1/2}`,
`𝔹^∙_{r-C} ⊆ {v_n > 0} ⊆ A^R_n ⊆ 𝔹^∙_{r+C}`.

(reading: the existence of the aggregate is stated too.) -/
def t_rotor_north : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C)

/-- `c.rotor-north-settling`: every constant `C` that works in `t.rotor-north` also gives
`||x_j| - (j/π)^{1/2}| ≤ C + 1` for all `j ≥ 1`; here `x_j` is the position of the `j`-th particle at the end.

(reading: `x_j` is the one site of `A^R_j \ A^R_{j-1}`; that there is exactly one, and that the aggregates are nested,
is stated too.) -/
def c_rotor_north_settling : Prop :=
  ∀ C : ℝ,
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
      (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
        zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C)) →
    ∀ j : ℕ, 1 ≤ j → ∀ (A A' : Set (Fin 2 → ℤ)) (v v' : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 ((j - 1 : ℕ) : ℤ)) A v →
      IsStackAggregate alignedStack (Pi.single 0 (j : ℤ)) A' v' →
        A ⊆ A' ∧ (A' \ A).ncard = 1 ∧ ∀ x ∈ A' \ A, |zdNorm x - Real.sqrt (j / Real.pi)| ≤ C + 1

end LaplacianGrowth.Book.Statement
