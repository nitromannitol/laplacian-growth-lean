import LaplacianGrowth.Potential.KilledGreen

/-!
# The discrete Harnack inequality: the balls of the proof and the translation to `z = 0`

`l.discrete-harnack` (`chapter-discrete-potential-theory.tex`, lemma lines 1523-1536, proof lines 1538-1626).
This file collects the two elementary parts of the proof: the geometry of the balls `A = 𝔹^∙(0, 7R/8)`,
`B = 𝔹^∙(0, 15R/16)` (lines 1539-1550 and 1566-1571) and the reduction to `z = 0` (line 1539).

* `shell_norm_bounds`: if `q ∈ A` has a neighbour outside `A`, then `27/32 ≤ |q|/R` (lines 1566-1571, the chain
  `27/32 ≤ 7/8 - 1/R ≤ |q|/R < 7/8`).
* `closure_A_subset_B`: `Ā ⊂ B`; `closure_B_subset_ball`: `B̄ ⊂ 𝔹^∙(0, R)` (lines 1548-1550).
* `half_subset_A`: `𝔹^∙(0, R/2) ⊂ A`. FILL: the book takes `x, y ∈ 𝔹^∙(0, R/2)` (lines 1556-1557 and 1595) and uses
  that they lie in `A` without stating the inclusion.
* `harnack_translate`: FILL of the sentence "by translation we may assume `z = 0`" (line 1539): the statement at the origin
  gives the statement at every `z`, by the shift `h' w := h (w + z)`.

The closure `S̄` of the book is `S ∪ (zd d).outerBoundary S` (lines 39-41: `∂A` at 39-40, `Ā := A ∪ ∂A` at 41). The radii are written `7 / 8 * R`,
`15 / 16 * R`.
-/

namespace LaplacianGrowth.DiscreteHarnack

open BallExit

variable {d : ℕ}

/-! ### Elementary norm facts -/

/-- `nsq y < s²` with `0 ≤ s` gives `|y| < s` (FILL: used for the strict inclusions of the closures). -/
theorem zdNorm_lt_of_nsq_lt {s : ℝ} (hs : 0 ≤ s) {y : Fin d → ℤ} (h : nsq y < s ^ 2) : zdNorm y < s := by
  rw [← zdNorm_sq] at h
  exact lt_of_pow_lt_pow_left₀ 2 hs h

/-! ### Step 2: the bound `27/32 ≤ |q|/R` on the shell (lines 1566-1571) -/

/-- Lines 1566-1571: `q ∈ A = 𝔹^∙(0, 7R/8)` with a neighbour `w ∉ A` satisfies
`27R/32 ≤ 7R/8 - 1 ≤ |q|` (for `R ≥ 32`); together with `|q| < 7R/8` this is `27/32 ≤ |q|/R < 7/8`. -/
theorem shell_norm_bounds {R : ℝ} (hR : 32 ≤ R) {q : Fin d → ℤ} (_hq : q ∈ zdBall d (7 / 8 * R))
    (hnb : ∃ w, (zd d).Adj q w ∧ w ∉ zdBall d (7 / 8 * R)) : 27 / 32 * R ≤ zdNorm q := by
  obtain ⟨w, hqw, hw⟩ := hnb
  have h1 : 7 / 8 * R ≤ zdNorm w := not_lt.1 hw
  have h2 := zdNorm_le_of_adj hqw
  linarith

/-! ### Step 1: the closures `Ā ⊂ B` and `B̄ ⊂ 𝔹^∙(0, R)` (lines 1548-1550) -/

/-- Lines 1548-1550: `Ā ⊂ B`, where `A = 𝔹^∙(0, 7R/8)`, `B = 𝔹^∙(0, 15R/16)`; needs `7R/8 + 1 ≤ 15R/16`,
that is `R ≥ 16`. -/
theorem closure_A_subset_B {R : ℝ} (hR : 32 ≤ R) :
    zdBall d (7 / 8 * R) ∪ (zd d).outerBoundary (zdBall d (7 / 8 * R)) ⊆ zdBall d (15 / 16 * R) := by
  intro y hy
  have h := nsq_lt_of_mem (7 / 8 * R) (by linarith) y hy
  have h2 := zdNorm_lt_of_nsq_lt (by linarith) h
  show zdNorm y < 15 / 16 * R
  linarith

/-- Lines 1548-1550: `B̄ ⊂ 𝔹^∙(0, R)`; needs `15R/16 + 1 ≤ R`, that is `R ≥ 16`. -/
theorem closure_B_subset_ball {R : ℝ} (hR : 32 ≤ R) :
    zdBall d (15 / 16 * R) ∪ (zd d).outerBoundary (zdBall d (15 / 16 * R)) ⊆ zdBall d R := by
  intro y hy
  have h := nsq_lt_of_mem (15 / 16 * R) (by linarith) y hy
  have h2 := zdNorm_lt_of_nsq_lt (by linarith) h
  show zdNorm y < R
  linarith

/-- `𝔹^∙(0, R/2) ⊂ A = 𝔹^∙(0, 7R/8)` (`R/2 ≤ 7R/8`). -/
theorem half_subset_A {R : ℝ} (hR : 0 < R) : zdBall d (R / 2) ⊆ zdBall d (7 / 8 * R) := by
  intro y hy
  have h : zdNorm y < R / 2 := hy
  show zdNorm y < 7 / 8 * R
  linarith

/-! ### Step T: the translation to `z = 0` (line 1539) -/

/-- Translation preserves adjacency in `ℤ^d`. -/
theorem adj_add_right_iff (x y z : Fin d → ℤ) : (zd d).Adj (x + z) (y + z) ↔ (zd d).Adj x y := by
  rw [zd_adj_iff, zd_adj_iff]
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- `y + z ∈ 𝔹^∙(z, R) ↔ y ∈ 𝔹^∙(0, R)`. -/
theorem add_mem_zdBallAt_iff (y z : Fin d → ℤ) (R : ℝ) : y + z ∈ zdBallAt d z R ↔ y ∈ zdBall d R := by
  simp [zdBallAt, zdBall]

/-- FILL of "by translation we may assume `z = 0`" (line 1539): the discrete Harnack inequality with the ball
centred at the origin gives the one centred at an arbitrary `z`; the same `R₀` serves. The proof applies the
statement at the origin to the shifted function `h' w := h (w + z)`, which is discrete harmonic wherever `h` is
(`KilledGreen.laplacian_shift_zd`, `zd_adj_iff`). -/
theorem harnack_translate
    (core : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ, (∀ y ∈ zdBall d R, 0 ≤ h y) →
      (∀ y ∈ zdBall d R, (∀ w, (zd d).Adj y w → w ∈ zdBall d R) → (zd d).laplacian h y = 0) →
        ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2), h x ≤ 4 ^ d * h y) :
    ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ 4 ^ d * h y := by
  obtain ⟨R₀, hcore⟩ := core
  refine ⟨R₀, fun z R hR h hpos hharm x hx y hy => ?_⟩
  have hsub : ∀ u : Fin d → ℤ, u ∈ zdBallAt d z (R / 2) → u - z ∈ zdBall d (R / 2) := fun u hu => hu
  have key := hcore R hR (fun w => h (w + z))
    (fun u hu => hpos (u + z) ((add_mem_zdBallAt_iff u z R).2 hu))
    (fun u hu hnb => by
      have hlap := KilledGreen.laplacian_shift_zd h (-z) u
      have e : (fun w : Fin d → ℤ => h (w - -z)) = fun w => h (w + z) := by
        funext w; rw [sub_neg_eq_add]
      rw [e, sub_neg_eq_add] at hlap
      rw [hlap]
      refine hharm (u + z) ((add_mem_zdBallAt_iff u z R).2 hu) fun w hw => ?_
      have hw' : (zd d).Adj (u + z) (w - z + z) := by rwa [sub_add_cancel]
      have := hnb (w - z) ((adj_add_right_iff u (w - z) z).1 hw')
      simpa [zdBallAt, zdBall] using this)
    (x - z) (hsub x hx) (y - z) (hsub y hy)
  simpa using key

end LaplacianGrowth.DiscreteHarnack
