import LaplacianGrowth.Sandpile.ParallelLemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The mean height under parallel toppling of the abelian sandpile (`chapter-divisible-sandpile.tex`, `x.abelian-mean-height`)

Book pin `65beea4`. The solution of `x.abelian-mean-height` (`chapter-solutions.tex` lines 4976-4986), for a random
configuration `σ_0` on `ℤ^d`, `d ≥ 1`, whose law `P` is translation invariant with `E|σ_0(0)| < ∞`:

* `u_n(v)`, the number of topplings at `v` during the first `n` rounds, satisfies `0 ≤ u_n(v) ≤ n`
  (`odometer_le`), and is a measurable function of `σ_0` (`measurable_parallel`), so it is integrable
  (`integrable_odometer`);
* `σ_n = σ_0 + Δu_n` (library `zd_parallelSandpile_eq`, `chapter-sandpile.tex` line 1380; here at `0`,
  `cast_parallelSandpile_zero`);
* by translation invariance `E u_n(v)` does not depend on `v` (`integral_odometer_eq`): parallel toppling commutes with
  the translations of `ℤ^d` (`parallel_comp`, from `zd_laplacianZ_comp`), so `u_n(v)` for `σ_0` is `u_n(0)` for the
  translated configuration, which has the same law;
* hence `E Δu_n(0) = 0` and `E σ_n(0) = E σ_0(0)` (`abelian_mean_height`).
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesRandomInitial

variable {d : ℕ}

/-- The translation `x ↦ x + a` is an automorphism of `ℤ^d`. -/
theorem zd_isAutomorphism_addRight (a : Fin d → ℤ) : (zd d).IsAutomorphism (Equiv.addRight a) := by
  intro x y
  simp only [zd_adj_iff, Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Parallel toppling commutes with automorphisms: started from `σ_0 ∘ φ`, the process is `(σ_t ∘ φ, u_t ∘ φ)`, by
induction on `t` (the Laplacian commutes with `φ`, `zd_laplacianZ_comp`). -/
theorem parallel_comp (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) :
    (zd d).parallelSandpile (σ₀ ∘ φ) t = (zd d).parallelSandpile σ₀ t ∘ φ ∧
      (zd d).parallelToppleOdometer (σ₀ ∘ φ) t = (zd d).parallelToppleOdometer σ₀ t ∘ φ := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩
    · show (zd d).parallelSandpile (σ₀ ∘ φ) (t + 1) x = (zd d).parallelSandpile σ₀ (t + 1) (φ x)
      rw [zd_sandpile_succ hd, zd_sandpile_succ hd, h1, zd_laplacianZ_comp φ hφ]
      rfl
    · show (zd d).parallelToppleOdometer (σ₀ ∘ φ) (t + 1) x = (zd d).parallelToppleOdometer σ₀ (t + 1) (φ x)
      rw [zd_odometer_succ hd, zd_odometer_succ hd, h1, h2]
      rfl

/-- `u_t(v) ≤ t`: each vertex topples at most once per round (solution line 4978). -/
theorem odometer_le (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (v : Fin d → ℤ) :
    (zd d).parallelToppleOdometer σ₀ t v ≤ t := by
  induction t with
  | zero => exact le_refl 0
  | succ t ih =>
    rw [zd_odometer_succ hd]
    split_ifs <;> omega

/-- `σ_t(v)` and `u_t(v)` are measurable functions of `σ_0` (each depends on finitely many heights). -/
theorem measurable_parallel (hd : 1 ≤ d) (t : ℕ) :
    (∀ x, Measurable fun σ : (Fin d → ℤ) → ℤ => (zd d).parallelSandpile σ t x) ∧
      ∀ x, Measurable fun σ : (Fin d → ℤ) → ℤ => (zd d).parallelToppleOdometer σ t x := by
  induction t with
  | zero =>
    exact ⟨fun x => show Measurable fun σ : (Fin d → ℤ) → ℤ => σ x from measurable_pi_apply x,
      fun x => show Measurable fun _ : (Fin d → ℤ) → ℤ => (0 : ℕ) from measurable_const⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have hI : ∀ y, Measurable fun σ : (Fin d → ℤ) → ℤ =>
        (if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t y then (1 : ℤ) else 0) := fun y =>
      (measurable_of_countable fun z : ℤ => if (2 * d : ℤ) ≤ z then (1 : ℤ) else 0).comp (h1 y)
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [zd_sandpile_succ hd, Digraph.laplacianZ]
      exact (h1 x).add (Finset.measurable_sum _ fun i _ => (hI _).sub (hI x))
    · simp only [zd_odometer_succ hd]
      exact (h2 x).add ((measurable_of_countable fun z : ℤ => if (2 * d : ℤ) ≤ z then (1 : ℕ) else 0).comp (h1 x))

/-- `u_n(v)` is integrable, since `0 ≤ u_n(v) ≤ n` (solution line 4978). -/
theorem integrable_odometer (hd : 1 ≤ d) (P : Measure ((Fin d → ℤ) → ℤ)) [IsProbabilityMeasure P] (n : ℕ)
    (v : Fin d → ℤ) : Integrable (fun σ => ((zd d).parallelToppleOdometer σ n v : ℝ)) P := by
  refine Integrable.of_bound ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    ((measurable_parallel hd n).2 v)).aestronglyMeasurable n (ae_of_all _ fun σ => ?_)
  rw [Real.norm_natCast]
  exact_mod_cast odometer_le hd σ n v

/-- By translation invariance `E u_n(v) = E u_n(0)` (solution lines 4982-4983): `u_n(v)` for `σ_0` is `u_n(0)` for the
translate `σ_0(· + v)` (`parallel_comp`), which has the law of `σ_0`. -/
theorem integral_odometer_eq (hd : 1 ≤ d) (P : Measure ((Fin d → ℤ) → ℤ))
    (hP : ∀ a : Fin d → ℤ, P.map (fun σ x => σ (x + a)) = P) (n : ℕ) (v : Fin d → ℤ) :
    ∫ σ, ((zd d).parallelToppleOdometer σ n v : ℝ) ∂P = ∫ σ, ((zd d).parallelToppleOdometer σ n 0 : ℝ) ∂P := by
  have hshift : Measurable fun σ : (Fin d → ℤ) → ℤ => fun x => σ (x + v) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply (x + v)
  have hcomp : ∀ σ : (Fin d → ℤ) → ℤ, (zd d).parallelToppleOdometer σ n v =
      (zd d).parallelToppleOdometer (fun x => σ (x + v)) n 0 := fun σ => by
    have h := congrFun (parallel_comp hd (Equiv.addRight v) (zd_isAutomorphism_addRight v) σ n).2 0
    rw [show (σ ∘ Equiv.addRight v) = fun x => σ (x + v) from rfl] at h
    rw [h]
    simp
  simp only [hcomp]
  have h := integral_map (μ := P) hshift.aemeasurable (f := fun τ => ((zd d).parallelToppleOdometer τ n 0 : ℝ))
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp ((measurable_parallel hd n).2 0)).aestronglyMeasurable
  rw [hP v] at h
  exact h.symm

/-- `σ_n(0) = σ_0(0) + Δu_n(0)` (solution line 4979; library `zd_parallelSandpile_eq`), cast to `ℝ`. -/
theorem cast_parallelSandpile_zero (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (n : ℕ) :
    ((zd d).parallelSandpile σ n 0 : ℝ) = (σ 0 : ℝ) + ∑ i : Fin ((zd d).deg 0),
      (((zd d).parallelToppleOdometer σ n ((zd d).head 0 i) : ℝ) - ((zd d).parallelToppleOdometer σ n 0 : ℝ)) := by
  rw [zd_parallelSandpile_eq hd, Digraph.laplacianZ]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_sub, Int.cast_natCast]

/-- `x.abelian-mean-height` (solution lines 4976-4986): `σ_n(0)` is integrable and `E σ_n(0) = E σ_0(0)`. -/
theorem abelian_mean_height (hd : 1 ≤ d) (P : Measure ((Fin d → ℤ) → ℤ)) [IsProbabilityMeasure P]
    (hP : ∀ a : Fin d → ℤ, P.map (fun σ x => σ (x + a)) = P) (hint : Integrable (fun σ => (σ 0 : ℝ)) P)
    (n : ℕ) : Integrable (fun σ => ((zd d).parallelSandpile σ n 0 : ℝ)) P ∧
      ∫ σ, ((zd d).parallelSandpile σ n 0 : ℝ) ∂P = ∫ σ, (σ 0 : ℝ) ∂P := by
  have hi : ∀ i : Fin ((zd d).deg 0), Integrable (fun σ => ((zd d).parallelToppleOdometer σ n ((zd d).head 0 i) : ℝ) -
      ((zd d).parallelToppleOdometer σ n 0 : ℝ)) P := fun i =>
    (integrable_odometer hd P n _).sub (integrable_odometer hd P n 0)
  simp only [cast_parallelSandpile_zero hd]
  refine ⟨hint.add (integrable_finsetSum _ fun i _ => hi i), ?_⟩
  rw [integral_add hint (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]
  have h0 : ∀ i : Fin ((zd d).deg 0), ∫ σ, (((zd d).parallelToppleOdometer σ n ((zd d).head 0 i) : ℝ) -
      ((zd d).parallelToppleOdometer σ n 0 : ℝ)) ∂P = 0 := fun i => by
    rw [integral_sub (integrable_odometer hd P n _) (integrable_odometer hd P n 0),
      integral_odometer_eq hd P hP n, sub_self]
  rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_const_zero, add_zero]

end LaplacianGrowth.ExercisesRandomInitial
