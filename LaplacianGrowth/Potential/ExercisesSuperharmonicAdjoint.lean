import LaplacianGrowth.Lattice.Properties
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The discrete Laplacian is self-adjoint on `L²(ℤ^d)`

The steps of the solution of the exercise `x.selfadjoint` of `chapter-discrete-potential-theory.tex` (book pin
`65beea4`; solution in `chapter-solutions.tex`, lines 1657-1670). `L²(ℤ^d)` is the set of `f : ℤ^d → ℝ` with
`∑ f(x)²` summable, `(f, g) = ∑' x, f x * g x`, and the shift `𝒯_i f(x) = f(x + e_i)` is written out
(`e_i = Pi.single i 1`), with `𝒯_i⁻¹ f(x) = f(x - e_i)`.
-/

namespace LaplacianGrowth.ExercisesSuperharmonic

open LaplacianGrowth Digraph

variable {d : ℕ}

/-- FILL (the inner product of `L²` is a convergent sum): if `f` and `g` are square-summable then `f g` is summable,
by `|f g| ≤ f² + g²`. -/
theorem summable_mul_of_sq {ι : Type*} {f g : ι → ℝ} (hf : Summable fun x => f x ^ 2)
    (hg : Summable fun x => g x ^ 2) : Summable fun x => f x * g x := by
  refine Summable.of_norm_bounded (hf.add hg) fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]

/-- FILL (the shift `𝒯 f(x) = f(x + e)` maps `L²(ℤ^d)` to itself; `chapter-solutions.tex`, line 1658). -/
theorem summable_sq_shift {g : (Fin d → ℤ) → ℝ} (hg : Summable fun x => g x ^ 2) (e : Fin d → ℤ) :
    Summable fun x => g (x + e) ^ 2 := by
  have h : Summable ((fun x => g x ^ 2) ∘ (Equiv.addRight e)) := (Equiv.addRight e).summable_iff.mpr hg
  simpa only [Function.comp_def, Equiv.coe_addRight] using h

/-- FILL (the inverse shift `𝒯⁻¹ f(x) = f(x - e)` maps `L²(ℤ^d)` to itself; `chapter-solutions.tex`, line 1658). -/
theorem summable_sq_shift_neg {g : (Fin d → ℤ) → ℝ} (hg : Summable fun x => g x ^ 2) (e : Fin d → ℤ) :
    Summable fun x => g (x - e) ^ 2 := by
  have h := summable_sq_shift hg (-e)
  simpa only [← sub_eq_add_neg] using h

/-- FILL (`Δ` maps `L²(ℤ^d)` to itself, since `Δ = ∑_i (𝒯_i + 𝒯_i⁻¹ - 2I)`, `chapter-solutions.tex`, line 1661, is a
finite sum of operators that do): `(Δg(x))² ≤ d ∑_i (3 g(x + e_i)² + 3 g(x - e_i)² + 12 g(x)²)`. -/
theorem summable_sq_laplacian {g : (Fin d → ℤ) → ℝ} (hg : Summable fun x => g x ^ 2) :
    Summable fun x => (zd d).laplacian g x ^ 2 := by
  have hs : Summable fun x : Fin d → ℤ => (d : ℝ) *
      ∑ i : Fin d, (3 * g (x + Pi.single i 1) ^ 2 + 3 * g (x - Pi.single i 1) ^ 2 + 12 * g x ^ 2) :=
    (summable_sum fun i _ => (((summable_sq_shift hg (Pi.single i 1)).mul_left 3).add
      ((summable_sq_shift_neg hg (Pi.single i 1)).mul_left 3)).add (hg.mul_left 12)).mul_left _
  refine Summable.of_nonneg_of_le (fun x => sq_nonneg _) (fun x => ?_) hs
  rw [zd_laplacian_apply]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg d)
  nlinarith [sq_nonneg (g (x + Pi.single i 1) - g (x - Pi.single i 1)),
    sq_nonneg (g (x + Pi.single i 1) + 2 * g x), sq_nonneg (g (x - Pi.single i 1) + 2 * g x)]

/-- `(f, 𝒯 g) = (𝒯⁻¹ f, g)` (`chapter-solutions.tex`, lines 1658-1660, `𝒯_i^* = 𝒯_i⁻¹`): the substitution
`x ↦ x + e` in the sum over `ℤ^d`. -/
theorem tsum_mul_shift (f g : (Fin d → ℤ) → ℝ) (e : Fin d → ℤ) :
    ∑' x, f x * g (x + e) = ∑' x, f (x - e) * g x := by
  rw [← (Equiv.subRight e).tsum_eq (fun x => f x * g (x + e))]
  refine tsum_congr fun x => ?_
  show f (x - e) * g (x - e + e) = f (x - e) * g x
  rw [sub_add_cancel]

/-- `(f, 𝒯⁻¹ g) = (𝒯 f, g)` (`chapter-solutions.tex`, lines 1658-1660). -/
theorem tsum_mul_shift_neg (f g : (Fin d → ℤ) → ℝ) (e : Fin d → ℤ) :
    ∑' x, f x * g (x - e) = ∑' x, f (x + e) * g x := by
  rw [← (Equiv.addRight e).tsum_eq (fun x => f x * g (x - e))]
  refine tsum_congr fun x => ?_
  show f (x + e) * g (x + e - e) = f (x + e) * g x
  rw [add_sub_cancel_right]

/-- First line of the display (`chapter-solutions.tex`, lines 1661-1664): since `Δ = ∑_i (𝒯_i + 𝒯_i⁻¹ - 2I)`,
`(f, Δg) = ∑_i ((f, 𝒯_i g) + (f, 𝒯_i⁻¹ g) - 2 (f, g))` for `f, g ∈ L²(ℤ^d)`. -/
theorem inner_laplacian {f g : (Fin d → ℤ) → ℝ} (hf : Summable fun x => f x ^ 2)
    (hg : Summable fun x => g x ^ 2) :
    ∑' x, f x * (zd d).laplacian g x = ∑ i : Fin d,
      (∑' x, f x * g (x + Pi.single i 1) + ∑' x, f x * g (x - Pi.single i 1) - 2 * ∑' x, f x * g x) := by
  have h1 : ∀ i : Fin d, Summable fun x => f x * g (x + Pi.single i 1) := fun i =>
    summable_mul_of_sq hf (summable_sq_shift hg _)
  have h2 : ∀ i : Fin d, Summable fun x => f x * g (x - Pi.single i 1) := fun i =>
    summable_mul_of_sq hf (summable_sq_shift_neg hg _)
  have h3 : Summable fun x => f x * g x := summable_mul_of_sq hf hg
  have e : ∀ x, f x * (zd d).laplacian g x = ∑ i : Fin d,
      (f x * g (x + Pi.single i 1) + f x * g (x - Pi.single i 1) - 2 * (f x * g x)) := by
    intro x
    rw [zd_laplacian_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [tsum_congr e, Summable.tsum_finsetSum fun i _ => ((h1 i).add (h2 i)).sub (h3.mul_left 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑' x, (f x * g (x + Pi.single i 1) + f x * g (x - Pi.single i 1) - 2 * (f x * g x))
      = ∑' x, (f x * g (x + Pi.single i 1) + f x * g (x - Pi.single i 1)) - ∑' x, 2 * (f x * g x) :=
        ((h1 i).add (h2 i)).tsum_sub (h3.mul_left 2)
    _ = ∑' x, f x * g (x + Pi.single i 1) + ∑' x, f x * g (x - Pi.single i 1) - 2 * ∑' x, f x * g x := by
        rw [(h1 i).tsum_add (h2 i), tsum_mul_left]

/-- The same expansion in the first argument: `(Δf, g) = ∑_i ((𝒯_i f, g) + (𝒯_i⁻¹ f, g) - 2 (f, g))`
(`chapter-solutions.tex`, lines 1665-1666, read from the bottom), from `inner_laplacian` and the symmetry of the
inner product. -/
theorem laplacian_inner {f g : (Fin d → ℤ) → ℝ} (hf : Summable fun x => f x ^ 2)
    (hg : Summable fun x => g x ^ 2) :
    ∑' x, (zd d).laplacian f x * g x = ∑ i : Fin d,
      (∑' x, f (x + Pi.single i 1) * g x + ∑' x, f (x - Pi.single i 1) * g x - 2 * ∑' x, f x * g x) := by
  rw [tsum_congr fun x => mul_comm ((zd d).laplacian f x) (g x), inner_laplacian hg hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c : ∀ u v : (Fin d → ℤ) → ℝ, ∑' x, u x * v x = ∑' x, v x * u x := fun u v =>
    tsum_congr fun x => mul_comm (u x) (v x)
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (c g fun x => f (x + Pi.single i 1)) (c g fun x => f (x - Pi.single i 1)))
    (congrArg (2 * ·) (c g f))

/-- `x.selfadjoint` (`chapter-solutions.tex`, lines 1657-1670): `(f, Δg) = ∑_i ((f, 𝒯_i g) + (f, 𝒯_i⁻¹ g) - 2 (f, g))
= ∑_i ((𝒯_i⁻¹ f, g) + (𝒯_i f, g) - 2 (f, g)) = (Δf, g)`.
DIFFERENCE OF FORM (E-040): the book's "so `𝒯_i^* = 𝒯_i⁻¹`" (solution lines
1658-1660) appears only as the two inner-product identities `(f, 𝒯_i g) = (𝒯_i⁻¹ f, g)` and `(f, 𝒯_i⁻¹ g) =
(𝒯_i f, g)` (`tsum_mul_shift`, `tsum_mul_shift_neg`); in the reading of the statement `L²(ℤ^d)` is the set of square-summable
functions and `(f, g)` is `∑'`, with no Hilbert space and no adjoint operator, so `𝒯_i^*` has no literal counterpart. -/
theorem selfadjoint {f g : (Fin d → ℤ) → ℝ} (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    ∑' x, f x * (zd d).laplacian g x = ∑' x, (zd d).laplacian f x * g x := by
  rw [inner_laplacian hf hg, laplacian_inner hf hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_mul_shift f g, tsum_mul_shift_neg f g]
  ring

end LaplacianGrowth.ExercisesSuperharmonic
