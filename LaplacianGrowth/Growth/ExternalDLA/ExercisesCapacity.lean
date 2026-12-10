import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic

/-!
# Capacity as a maximum (`chapter-external-dla.tex`, exercise `x.capacity-maximum`, book pin `65beea4`)

The solution of `x.capacity-maximum` (`chapter-solutions.tex` lines 3824-3836), for `d ≥ 3` and a finite `K ⊂ ℤ^d`:

* `esc_K` satisfies the constraint `2d ∑_{x ∈ K} 𝒢(y - x) μ(x) ≤ 1` (`y ∈ K`) with equality, by `eq:hd-last-exit`
  (library `ExternalDLA.zdHitFiniteProb_eq_sum`) at `y ∈ K`, where `P_y{τ_K < ∞} = 1`, and the evenness of `𝒢`
  (`potential_zdEsc_eq_one`, solution lines 3825-3826);
* if `μ` satisfies the constraint, then multiplying the constraint by `esc_K` and summing gives
  `∑_{y ∈ K} μ(y) ≤ cap(K)` (`sum_le_zdCap`, solution lines 3826-3834);
* together, `cap(K)` is the maximum and `esc_K` attains it (`capacity_maximum`).
-/

namespace LaplacianGrowth.ExternalDLA.ExercisesCapacity

open LaplacianGrowth

variable {d : ℕ}

/-- `esc_K` satisfies the constraint with equality (solution lines 3825-3826): for `y ∈ K`,
`2d ∑_{x ∈ K} 𝒢(y - x) esc_K(x) = 1`. This is `eq:hd-last-exit` at `y ∈ K`, where `P_y{τ_K < ∞} = 1`, with
`𝒢(x - y) = 𝒢(y - x)`. -/
theorem potential_zdEsc_eq_one (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) {y : Fin d → ℤ} (hy : y ∈ K) :
    2 * d * ∑ x ∈ K, zdGreen d (y - x) * zdEsc d K x = 1 := by
  have h := zdHitFiniteProb_eq_sum hd K y
  rw [zdHitFiniteProb_of_mem (Finset.mem_coe.2 hy)] at h
  refine Eq.trans ?_ h.symm
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [HighDimHarmonic.zdGreen_sub_comm (by omega) y x]

/-- The bound (solution lines 3826-3834): if `μ ≥ 0` on `K` and `2d ∑_{x ∈ K} 𝒢(y - x) μ(x) ≤ 1` for `y ∈ K`, then
`∑_{y ∈ K} μ(y) = ∑_{y ∈ K} μ(y) 2d ∑_{x ∈ K} 𝒢(y - x) esc_K(x) = ∑_{x ∈ K} esc_K(x) 2d ∑_{y ∈ K} 𝒢(x - y) μ(y)
≤ cap(K)`, since `𝒢` is even. -/
theorem sum_le_zdCap (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) {μ : (Fin d → ℤ) → ℝ}
    (hμ : ∀ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (y - x) * μ x ≤ 1) : ∑ x ∈ K, μ x ≤ zdCap d K := by
  calc ∑ y ∈ K, μ y = ∑ y ∈ K, μ y * (2 * d * ∑ x ∈ K, zdGreen d (y - x) * zdEsc d K x) :=
        Finset.sum_congr rfl fun y hy => by rw [potential_zdEsc_eq_one hd K hy, mul_one]
    _ = ∑ y ∈ K, ∑ x ∈ K, zdEsc d K x * (2 * d * (zdGreen d (x - y) * μ y)) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by
            rw [HighDimHarmonic.zdGreen_sub_comm (by omega) y x]
            ring
    _ = ∑ x ∈ K, zdEsc d K x * (2 * d * ∑ y ∈ K, zdGreen d (x - y) * μ y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ∑ x ∈ K, zdEsc d K x * 1 :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hμ x hx) (zdEsc_nonneg _ _)
    _ = zdCap d K := by
        rw [zdCap_coe_finset]
        simp

/-- `x.capacity-maximum` (solution lines 3824-3836): `cap(K)` is the maximum of `∑_{x ∈ K} μ(x)` over the `μ ≥ 0` on
`K` with `2d ∑_{x ∈ K} 𝒢(y - x) μ(x) ≤ 1` for `y ∈ K`, and `esc_K` attains it. -/
theorem capacity_maximum (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) :
    IsGreatest {s : ℝ | ∃ μ : (Fin d → ℤ) → ℝ, ((∀ x ∈ K, 0 ≤ μ x) ∧
        ∀ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (y - x) * μ x ≤ 1) ∧ ∑ x ∈ K, μ x = s} (zdCap d K) ∧
      ((∀ x ∈ K, 0 ≤ zdEsc d K x) ∧ ∀ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (y - x) * zdEsc d K x ≤ 1) ∧
        ∑ x ∈ K, zdEsc d K x = zdCap d K := by
  have hadm : (∀ x ∈ K, 0 ≤ zdEsc d K x) ∧ ∀ y ∈ K, 2 * d * ∑ x ∈ K, zdGreen d (y - x) * zdEsc d K x ≤ 1 :=
    ⟨fun x _ => zdEsc_nonneg _ x, fun y hy => (potential_zdEsc_eq_one hd K hy).le⟩
  have hsum : ∑ x ∈ K, zdEsc d K x = zdCap d K := (zdCap_coe_finset K).symm
  refine ⟨⟨⟨zdEsc d K, hadm, hsum⟩, ?_⟩, hadm, hsum⟩
  rintro s ⟨μ, ⟨-, hμ⟩, rfl⟩
  exact sum_le_zdCap hd K hμ

end LaplacianGrowth.ExternalDLA.ExercisesCapacity
