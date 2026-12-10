import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.PolynomialGrowth

/-!
# The discrete Harnack inequality: uniqueness for the discrete Dirichlet problem and the comparison on the shell

`l.discrete-harnack` (`chapter-discrete-potential-theory.tex`, proof lines 1538-1626, Step 5 at lines 1597-1606 and Step 7 at lines 1616-1620).
This file collects two parts of the proof that use the discrete minimum principle `l.discreteMP` (lines 97-106).

* `dirichlet_unique`: uniqueness of the solution of the discrete Dirichlet problem `eq:discretePDproblem`
  (display lines 120-125, "has a unique solution" at line 126, with the injectivity argument by `l.discreteMP`
  at lines 126-128), cited at lines 1617-1618 ("By Lemma `l.exitharmonic` and uniqueness of the solution of the
  Dirichlet problem"). The Lean proof applies the minimum principle to `f - g` and `g - f` (FILL: the book's
  argument at lines 126-128 is the injectivity of `u ↦ Δu|_A` on functions vanishing on `∂A`, which is the same
  application of `l.discreteMP` to `f - g` and `g - f`).
* `eq_exitExp_of_harmonic`: a function harmonic in the finite nonempty set `A` equals its exit expectation
  `E_x h(X_τ)` on `A ∪ ∂A` (same sentence, lines 1617-1618 and the parallel use at lines 866-868: `l.exitharmonic`
  gives that `x ↦ E_x h(X_τ)` is harmonic in `A` with boundary values `h`, and `dirichlet_unique` identifies it
  with `h`; FILL for the combination).
* `green_comparison_shell`: lines 1597-1606. With `φ = 4^d 𝒢_B(y, ·) - 𝒢_B(x, ·)`, discrete harmonic in
  `B ∖ A` by `eq:discrete-killed-green-laplacian` (display lines 843-848), nonnegative on the part of `∂(B ∖ A)`
  in `A` (`eq:harnack-bulk-green-comparison`, lines 1591-1593, hypothesis `hbulk`) and zero on the rest
  (`𝒢_B(·, p) = 0` for `p ∉ B`, line 837 and line 1602), we get `φ ≥ 0` on `B ∖ A` by the discrete minimum
  principle. The case `B ∖ A = ∅`, silent in the book, needs no branch (FILL: the conclusion is about a given
  `q ∈ B ∖ A`, so `B ∖ A` is nonempty when `zd_discreteMP` is applied, and for `B ∖ A = ∅` there is nothing to prove).

The closure `S̄` of the book is `S ∪ (zd d).outerBoundary S` (line 41).
-/

namespace LaplacianGrowth.DiscreteHarnack

open BallExit KilledGreen

variable {d : ℕ}

/-! ### Uniqueness for the discrete Dirichlet problem -/

/-- Uniqueness of the solution of the discrete Dirichlet problem on a finite nonempty set `A` (book `eq:discretePDproblem`,
lines 120-128, cited at lines 1617-1618): two functions harmonic in `A` that agree on `∂A` agree on `A ∪ ∂A`. Proof: the
minimum principle `l.discreteMP` (`zd_discreteMP`) applied to `f - g` and to `g - f` (FILL: the book states
uniqueness at line 126 and gives the injectivity argument at lines 126-128). -/
theorem dirichlet_unique (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (hne : A.Nonempty)
    (f g : (Fin d → ℤ) → ℝ) (hf : ∀ x ∈ A, (zd d).laplacian f x = 0) (hg : ∀ x ∈ A, (zd d).laplacian g x = 0)
    (hfg : ∀ y ∈ (zd d).outerBoundary A, f y = g y) : ∀ x ∈ A ∪ (zd d).outerBoundary A, f x = g x := by
  have hΔ : ∀ z ∈ A, (zd d).laplacian (fun w => f w - g w) z = 0 := by
    intro z hz
    rw [laplacian_sub_apply, hf z hz, hg z hz, sub_self]
  obtain ⟨-, h1⟩ := zd_discreteMP d hd A hA hne (fun w => f w - g w) (fun z hz => (hΔ z hz).le)
  obtain ⟨-, h2⟩ := zd_discreteMP d hd A hA hne (fun w => (-1 : ℝ) * (f w - g w))
    (fun z hz => by rw [laplacian_const_mul, hΔ z hz]; simp)
  intro x hx
  obtain ⟨p, hp, hpx⟩ := h1 x hx
  obtain ⟨q, hq, hqx⟩ := h2 x hx
  have hp0 := hfg p hp
  have hq0 := hfg q hq
  simp only [hp0, hq0, sub_self] at hpx hqx
  linarith

/-- Lines 1617-1618 (and 866-868): a function `h` harmonic in the finite nonempty set `A` equals its exit expectation
`E_x h(X_τ)` on `A ∪ ∂A`. `l.exitharmonic` (`BallExit.exitharmonic`) shows that `x ↦ E_x h(X_τ)` is harmonic
in `A` with boundary values `h`, and `dirichlet_unique` identifies it with `h` (FILL for the combination). -/
theorem eq_exitExp_of_harmonic (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (hne : A.Nonempty)
    (h : (Fin d → ℤ) → ℝ) (hh : ∀ x ∈ A, (zd d).laplacian h x = 0) :
    ∀ x ∈ A ∪ (zd d).outerBoundary A, h x = zdExitExp d A h x := by
  obtain ⟨hbd, hhar⟩ := BallExit.exitharmonic d hd A hA h (zdExitExp d A h) (fun x => rfl)
  exact dirichlet_unique hd A hA hne h (zdExitExp d A h) hh hhar (fun y hy => (hbd y hy).symm)

/-! ### The comparison of the killed Green functions on the shell `B ∖ A` (lines 1597-1606) -/

/-- Lines 1597-1606. Let `A = 𝔹^∙(0, 7R/8)`, `B = 𝔹^∙(0, 15R/16)`, `x, y ∈ A`, and
`φ = 4^d 𝒢_B(y, ·) - 𝒢_B(x, ·)`. Then `φ` is discrete harmonic in `B ∖ A` (since `Δ_q 𝒢_B(x, q) = -δ_x(q)` for
`q ∈ B`, `killedGreen_poisson`, display lines 843-848, and `x, y ∈ A`); it is nonnegative on the part of `∂(B ∖ A)` lying in `A`, by the
bulk comparison `hbulk` (a hypothesis here, `eq:harnack-bulk-green-comparison`, lines 1591-1593), and zero on the
rest of `∂(B ∖ A)`, which lies outside `B` (where `𝒢_B(·, p) = 0` by line 837; "extended by zero outside `B`", line 1602). By the discrete minimum
principle `φ ≥ 0` on `B ∖ A`. FILL: the case `B ∖ A = ∅`, silent in the book, needs no branch: the
conclusion is about a given `q ∈ B ∖ A`, so `B ∖ A` is nonempty when `zd_discreteMP` (which needs a nonempty set) is
applied, and for `B ∖ A = ∅` there is nothing to prove. -/
theorem green_comparison_shell (hd : 1 ≤ d) {R : ℝ} (hR : 32 ≤ R) {x y : Fin d → ℤ}
    (hx : x ∈ zdBall d (7 / 8 * R)) (hy : y ∈ zdBall d (7 / 8 * R))
    (hbulk : ∀ q ∈ zdBall d (7 / 8 * R), (∃ w, (zd d).Adj q w ∧ w ∉ zdBall d (7 / 8 * R)) →
      (zdKilledGreen d (zdBall d (15 / 16 * R)) x q).toReal ≤
        4 ^ d * (zdKilledGreen d (zdBall d (15 / 16 * R)) y q).toReal) :
    ∀ q ∈ zdBall d (15 / 16 * R) \ zdBall d (7 / 8 * R),
      (zdKilledGreen d (zdBall d (15 / 16 * R)) x q).toReal ≤
        4 ^ d * (zdKilledGreen d (zdBall d (15 / 16 * R)) y q).toReal := by
  have hR0 : (0 : ℝ) < R := by linarith
  set A : Set (Fin d → ℤ) := zdBall d (7 / 8 * R) with hAdef
  set B : Set (Fin d → ℤ) := zdBall d (15 / 16 * R) with hBdef
  have hBfin : B.Finite := PolynomialGrowth.finite_zdBall _
  set S : Set (Fin d → ℤ) := B \ A with hSdef
  have hSfin : S.Finite := hBfin.subset Set.sdiff_subset
  set φ : (Fin d → ℤ) → ℝ := fun z =>
    4 ^ d * (zdKilledGreen d B y z).toReal - (zdKilledGreen d B x z).toReal with hφ
  intro q hq
  have hSne : S.Nonempty := ⟨q, hq⟩
  -- `φ` is harmonic in `S`
  have hΔ : ∀ z ∈ S, (zd d).laplacian φ z ≤ 0 := by
    intro z hz
    have hzB : z ∈ B := hz.1
    have hzA : z ∉ A := hz.2
    have hzx : z ≠ x := fun h => hzA (h ▸ hx)
    have hzy : z ≠ y := fun h => hzA (h ▸ hy)
    have e1 := killedGreen_poisson hd B hBfin y z hzB
    have e2 := killedGreen_poisson hd B hBfin x z hzB
    have e3 : (zd d).laplacian φ z =
        (zd d).laplacian (fun w => 4 ^ d * (zdKilledGreen d B y w).toReal) z -
          (zd d).laplacian (fun w => (zdKilledGreen d B x w).toReal) z :=
      laplacian_sub_apply (fun w => 4 ^ d * (zdKilledGreen d B y w).toReal)
        (fun w => (zdKilledGreen d B x w).toReal) z
    rw [e3, laplacian_const_mul, e1, e2]
    simp [hzx, hzy]
  obtain ⟨-, hmin⟩ := zd_discreteMP d hd S hSfin hSne φ hΔ
  obtain ⟨p, hp, hpq⟩ := hmin q (Or.inl hq)
  have hp0 : 0 ≤ φ p := by
    obtain ⟨hpS, w, hwS, hwp⟩ := hp
    by_cases hpB : p ∈ B
    · -- `p ∈ A` with the neighbour `w ∈ B ∖ A` outside `A`
      have hpA : p ∈ A := by
        by_contra hpA
        exact hpS ⟨hpB, hpA⟩
      have hpw : (zd d).Adj p w := Digraph.adj_comm_of (zd d) (zd_adj_iff d) hwp
      have := hbulk p hpA ⟨w, hpw, hwS.2⟩
      simp only [hφ]
      linarith
    · -- outside `B` both Green functions vanish
      have e1 : zdKilledGreen d B y p = 0 := by
        rw [killedGreen_symm hd B y p]; exact killedGreen_of_not_mem B p y hpB
      have e2 : zdKilledGreen d B x p = 0 := by
        rw [killedGreen_symm hd B x p]; exact killedGreen_of_not_mem B p x hpB
      simp [hφ, e1, e2]
  have : 0 ≤ φ q := le_trans hp0 hpq
  simp only [hφ] at this
  linarith

end LaplacianGrowth.DiscreteHarnack
