import LaplacianGrowth.Potential.ExternalHarmonicMeasure

/-!
# `x.planar-capacity-increment`: the increment of the value of the potential of the harmonic measure from infinity

`chapter-discrete-potential-theory.tex` (65beea4), line 3318; solution `chapter-solutions.tex`, lines 2726-2739 (the solution writes `A ⊂ B` for the sets
`K ⊂ L` of the exercise). The measures are probability measures with constant potential on their sets (`ExternalHarmonicMeasure.IsProbConstPotential`), as
`ℋ_K` and `ℋ_L` are by `l.external-harmonic-measure-exists` (a).

Solution-line map: lines 2727-2730 (the potentials, their values `λ_A`, `λ_B`, `U_A = a * ℋ_A - λ_A`): the hypotheses of `sum_mul_U_eq`; lines 2730-2737
(`∑_{y ∈ B} ℋ_B(y) U_A(y) = ∑_{v ∈ A} ℋ_A(v) (a * ℋ_B)(v) - λ_A = λ_B - λ_A`, since `a` is even and `a * ℋ_B = λ_B` on `A`): `sum_mul_U_eq`; line 2738
(`U_A ≥ 0`, and `U_A = 0` on `A`): `capacity_increment`.
-/

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth LaplacianGrowth.ExternalHarmonicMeasure

/-- Solution lines 2730-2737: for probability measures `ν` on `K` and `μ` on `L ⊇ K` with constant potentials, and `U = a * ν - (a * ν)(z₀)`,
`∑_{y ∈ L} μ(y) U(y) = ∑_{v ∈ K} ν(v) (a * μ)(v) - (a * ν)(z₀) = (a * μ)(z₁) - (a * ν)(z₀)`: the first equality since `a` is even
(`ExternalHarmonicMeasure.pk_sub_comm`) and `μ` has total mass one, the second since `a * μ` is constant on `L ⊇ K` and `ν` has total mass one. -/
theorem sum_mul_U_eq (K L : Finset Z2) (hKL : K ⊆ L) {ν μ : Z2 → ℝ} (hν : IsProbConstPotential K ν) (hμ : IsProbConstPotential L μ)
    {z₀ z₁ : Z2} (hz₁ : z₁ ∈ L) {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) :
    ∑ y ∈ L, μ y * U y = pot L μ z₁ - pot K ν z₀ := by
  obtain ⟨-, hν1, -⟩ := hν
  obtain ⟨-, hμ1, c, hc⟩ := hμ
  have h1 : ∑ y ∈ L, μ y * U y = ∑ y ∈ L, μ y * pot K ν y - pot K ν z₀ := by
    simp only [hU, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
  have h2 : ∑ y ∈ L, μ y * pot K ν y = ∑ v ∈ K, ν v * pot L μ v := by
    unfold pot
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    rw [pk_sub_comm y v]
    ring
  have h3 : ∑ v ∈ K, ν v * pot L μ v = pot L μ z₁ := by
    have h : ∀ v ∈ K, ν v * pot L μ v = ν v * pot L μ z₁ := fun v hv => by rw [hc v (hKL hv), hc z₁ hz₁]
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hν1, one_mul]
  rw [h1, h2, h3]

/-- `x.planar-capacity-increment` (solution lines 2726-2739): the value of the potential of `μ` on `L` minus the value of the potential of `ν` on `K` is
`∑_{y ∈ L} μ(y) U(y)` (`sum_mul_U_eq`); the sum is nonnegative since `U ≥ 0`, and it is `μ(z) U(z)` if `L = K ∪ {z}` since `U = 0` on `K` (line 2738,
`ExternalHarmonicMeasure.part_b`). -/
theorem capacity_increment (K L : Finset Z2) (hKL : K ⊆ L) {ν μ : Z2 → ℝ} (hν : IsProbConstPotential K ν) (hμ : IsProbConstPotential L μ)
    {z₀ z₁ : Z2} (hz₀ : z₀ ∈ K) (hz₁ : z₁ ∈ L) {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) :
    (pot L μ z₁ - pot K ν z₀ = ∑ y ∈ L, μ y * U y) ∧ 0 ≤ ∑ y ∈ L, μ y * U y ∧
      ∀ z : Z2, L = insert z K → ∑ y ∈ L, μ y * U y = μ z * U z := by
  obtain ⟨hU0, hUK, -⟩ := part_b K hν hz₀ hU
  refine ⟨(sum_mul_U_eq K L hKL hν hμ hz₁ hU).symm, Finset.sum_nonneg fun y hy => mul_nonneg (hμ.1 y hy) (hU0 y), ?_⟩
  intro z hz
  subst hz
  refine Finset.sum_eq_single_of_mem z (Finset.mem_insert_self z K) fun y hy hne => ?_
  rw [hUK y ((Finset.mem_insert.1 hy).resolve_left hne), mul_zero]

end LaplacianGrowth.ExercisesGrowth
