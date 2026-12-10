import LaplacianGrowth.Potential.ExercisesPeriodicTorus
import LaplacianGrowth.Potential.BallExit

/-!
# `x.quadraticplusperiodic`: a periodic function is `Δ^∙ (F + c |x|²)` with `F` periodic

`chapter-discrete-potential-theory.tex` (65beea4), line 3211; solution `chapter-solutions.tex`, lines 2566-2574.
-/

namespace LaplacianGrowth.ExercisesPeriodic

open LaplacianGrowth

variable {d : ℕ}

/-- `x.quadraticplusperiodic` (solution lines 2567-2573): let `f̄` be the average value of `f` over one period, and apply `x.periodic`
(`exists_periodic_laplacian_eq`) to the function `f - f̄`, which gives a periodic function `F` with `Δ^∙ F = f - f̄`. Since `Δ^∙ |x|² = 2d`
(`BallExit.sum_head_nsq`), taking `c = f̄/(2d)` gives `f = Δ^∙ (F + c |x|²)`. -/
theorem exists_quadratic_plus_periodic (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ)
    (hper : ∃ m : ℕ, 0 < m ∧ ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x) :
    ∃ (c : ℝ) (F : (Fin d → ℤ) → ℝ), (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      ∀ x : Fin d → ℤ, f x = (zd d).laplacian (fun z => F z + c * zdNorm z ^ 2) x := by
  obtain ⟨m, hm, hf⟩ := hper
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin d → ℤ), B = Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (m : ℤ)) := ⟨_, rfl⟩
  have hcard : (B.card : ℝ) ≠ 0 := by
    have h : B.card = m ^ d := by simp [hB, Fintype.card_piFinset, Int.card_Icc]
    rw [h]
    exact_mod_cast (pow_pos hm d).ne'
  obtain ⟨fbar, hfbar⟩ : ∃ fbar : ℝ, fbar = (∑ x ∈ B, f x) / B.card := ⟨_, rfl⟩
  have hmul : (B.card : ℝ) * fbar = ∑ x ∈ B, f x := by rw [hfbar]; field_simp
  have hsum0 : ∑ x ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (m : ℤ)), (f x - fbar) = 0 := by
    rw [← hB, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmul, sub_self]
  obtain ⟨F, hF, hlap⟩ := exists_periodic_laplacian_eq (fun x => f x - fbar) m hm
    (fun x y => congrArg (fun t => t - fbar) (hf x y)) hsum0
  refine ⟨fbar / (2 * d), F, hF, fun x => ?_⟩
  have hsplit : (zd d).laplacian (fun z => F z + fbar / (2 * d) * zdNorm z ^ 2) x =
      (zd d).laplacian F x +
        fbar / (2 * d) * ∑ k : Fin ((zd d).deg x), (BallExit.nsq ((zd d).head x k) - BallExit.nsq x) := by
    simp only [Digraph.laplacian, BallExit.zdNorm_sq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hl : (zd d).laplacian F x = f x - fbar := (hlap x).symm
  have hd' : (2 * (d : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))
  rw [hsplit, BallExit.sum_head_nsq, hl, div_mul_cancel₀ _ hd']
  ring

end LaplacianGrowth.ExercisesPeriodic
