import LaplacianGrowth.Potential.DiscretePolynomial
import Mathlib.Data.Complex.Basic

/-!
# The polynomials `Re (x + iy)^k` and `Im (x + iy)^k` (`chapter-discrete-potential-theory.tex`, 65beea4 line 3185, `x.powersofz`)

The real and imaginary parts of `(x + iy)^k` as polynomials in `ℝ[x, y] = ℝ[x_1, x_2]`, by the recursion
`(x + iy)^{k+1} = (x + iy)(x + iy)^k`, that is `Re z^{k+1} = x Re z^k - y Im z^k` and `Im z^{k+1} = x Im z^k + y Re z^k`.
-/

namespace LaplacianGrowth

open MvPolynomial

/-- The pair `(Re (x + iy)^k, Im (x + iy)^k)` of polynomials in `ℝ[x, y]` (`x` is the variable `0`, `y` the variable `1`). -/
noncomputable def zPowPair : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | k + 1 => (X 0 * (zPowPair k).1 - X 1 * (zPowPair k).2, X 0 * (zPowPair k).2 + X 1 * (zPowPair k).1)

/-- The polynomial `Re (x + iy)^k ∈ ℝ[x, y]`. -/
noncomputable def zPowRe (k : ℕ) : MvPolynomial (Fin 2) ℝ := (zPowPair k).1

/-- The polynomial `Im (x + iy)^k ∈ ℝ[x, y]`. -/
noncomputable def zPowIm (k : ℕ) : MvPolynomial (Fin 2) ℝ := (zPowPair k).2

theorem zPowRe_zero : zPowRe 0 = 1 := rfl

theorem zPowIm_zero : zPowIm 0 = 0 := rfl

theorem zPowRe_succ (k : ℕ) : zPowRe (k + 1) = X 0 * zPowRe k - X 1 * zPowIm k := rfl

theorem zPowIm_succ (k : ℕ) : zPowIm (k + 1) = X 0 * zPowIm k + X 1 * zPowRe k := rfl

/-- Sanity: the values of `zPowRe k` and `zPowIm k` at a real point `(x, y)` are the real and imaginary parts of the complex number `(x + iy)^k`. -/
theorem eval_zPow (k : ℕ) (v : Fin 2 → ℝ) :
    eval v (zPowRe k) = ((((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) ^ k).re ∧
      eval v (zPowIm k) = ((((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I) ^ k).im := by
  induction k with
  | zero => simp [zPowRe_zero, zPowIm_zero]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hre : (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I).re = v 0 := by simp
    have him : (((v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I).im = v 1 := by simp
    refine ⟨?_, ?_⟩
    · rw [zPowRe_succ, pow_succ', Complex.mul_re, hre, him, ← h1, ← h2]
      simp only [map_sub, map_mul, eval_X]
    · rw [zPowIm_succ, pow_succ', Complex.mul_im, hre, him, ← h1, ← h2]
      simp only [map_add, map_mul, eval_X]

end LaplacianGrowth
