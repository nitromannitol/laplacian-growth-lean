import LaplacianGrowth.Continuum.ExercisesAveragesPoissonMean

/-!
# The mean value inequality without Green's identity: every ball
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Exercise `x.mvt-without-green` (line 2479), the last sentence of its solution (line 803 of `chapter-solutions.tex`):
"By translation and scaling, the same holds on every ball compactly contained in `Ω`". For `𝔹̄(x₀, r) ⊂ Ω` the function
`v(z) = u(x₀ + r z)` is `C²` near `B̄` with `Δv(z) = r² Δu(x₀ + r z) ≤ 0`, and `avg₁ v(0) = avg_r u(x₀)`, `v(0) = u(x₀)`;
part (b) on `B` (`mvt_part_b`) for `v`, with `w` the Poisson integral of `v|_{∂B}` extended by `v` (the library's
`PoissonBall.poissonExtension`), gives `avg_r u(x₀) ≤ u(x₀)`.

* `euclLaplacian_comp_add_smul` (FILL for "scaling": the chain rule for the second derivative under `z ↦ x₀ + r z`,
  as in the library's `PoissonBall.isHarmonicR_comp_affine`).
* `sphereAvg_le_of_closedBall_subset` (line 803).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages.PoissonMean

open LaplacianGrowth LaplacianGrowth.Continuum

variable {d : ℕ}

/-- FILL (line 803, "scaling"): `Δ(u(x₀ + r ·))(y) = r² (Δu)(x₀ + r y)` for `u ∈ C²` on an open set `U` containing
`x₀ + r y`: the translation invariance of the iterated derivative and the chain rule for its composition with the linear
map `z ↦ r z`. -/
theorem euclLaplacian_comp_add_smul (x₀ : EucSpace d) (r : ℝ) {U : Set (EucSpace d)} (hU : IsOpen U)
    {u : EucSpace d → ℝ} (hu : ContDiffOn ℝ 2 u U) {y : EucSpace d} (hy : x₀ + r • y ∈ U) :
    euclLaplacian d (fun z => u (x₀ + r • z)) y = r ^ 2 * euclLaplacian d u (x₀ + r • y) := by
  set g : EucSpace d →L[ℝ] EucSpace d := r • ContinuousLinearMap.id ℝ (EucSpace d) with hg
  have hgapp : ∀ z, g z = r • z := fun z => rfl
  have hVo : IsOpen ((fun z : EucSpace d => z - -x₀) ⁻¹' U) := hU.preimage (continuous_id.sub continuous_const)
  have hT : ContDiff ℝ 2 (fun z : EucSpace d => z - -x₀) := contDiff_id.sub contDiff_const
  have hH : ContDiffOn ℝ 2 (fun z : EucSpace d => u (z - -x₀)) ((fun z : EucSpace d => z - -x₀) ⁻¹' U) :=
    hu.comp hT.contDiffOn fun z hz => hz
  have hgy : g y ∈ (fun z : EucSpace d => z - -x₀) ⁻¹' U := by
    show r • y - -x₀ ∈ U
    rwa [sub_neg_eq_add, add_comm]
  have hyV : y ∈ g ⁻¹' ((fun z : EucSpace d => z - -x₀) ⁻¹' U) := hgy
  have hopen : IsOpen (g ⁻¹' ((fun z : EucSpace d => z - -x₀) ⁻¹' U)) := hVo.preimage g.continuous
  have hfun : (fun z => u (x₀ + r • z)) = (fun z : EucSpace d => u (z - -x₀)) ∘ g := by
    funext z
    show u (x₀ + r • z) = u (r • z - -x₀)
    rw [sub_neg_eq_add, add_comm]
  have key : ∀ m : Fin 2 → EucSpace d,
      iteratedFDeriv ℝ 2 (fun z => u (x₀ + r • z)) y m = r ^ 2 * iteratedFDeriv ℝ 2 u (x₀ + r • y) m := by
    intro m
    rw [hfun, ← iteratedFDerivWithin_of_isOpen 2 hopen hyV,
      g.iteratedFDerivWithin_comp_right hH hVo.uniqueDiffOn hopen.uniqueDiffOn hgy le_rfl,
      iteratedFDerivWithin_of_isOpen 2 hVo hgy, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have := (iteratedFDeriv ℝ 2 (fun z : EucSpace d => u (z - -x₀)) (g y)).map_smul_univ (fun _ => r) m
    simp only [hgapp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this ⊢
    rw [this, iteratedFDeriv_comp_sub (f := u) 2 (-x₀) (r • y), sub_neg_eq_add, add_comm (r • y) x₀]
  unfold euclLaplacian
  simp only [key, ← Finset.mul_sum]

/-- Exercise `x.mvt-without-green`, line 803: "By translation and scaling, the same holds on every ball compactly
contained in `Ω`": for `u ∈ C²(Ω)` with `Δu ≤ 0` and `𝔹̄(x₀, r) ⊂ Ω`, `r > 0`, `avg_r u(x₀) ≤ u(x₀)`. The function
`v(z) = u(x₀ + r z)` has `Δv ≤ 0` near `B̄` (`euclLaplacian_comp_add_smul`), and part (b) on `B` (`mvt_part_b`) applies
to `v` with `w` the Poisson integral of `v|_{∂B}` in `B`, equal to `v` on `∂B`. -/
theorem sphereAvg_le_of_closedBall_subset (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ x ∈ Ω, euclLaplacian d u x ≤ 0) {x₀ : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ r ⊆ Ω) : sphereAvg u x₀ r ≤ u x₀ := by
  have hA : ContDiff ℝ 2 (fun z : EucSpace d => x₀ + r • z) := contDiff_const.add (contDiff_id.const_smul r)
  have hv2 : ContDiffOn ℝ 2 (fun z => u (x₀ + r • z)) ((fun z : EucSpace d => x₀ + r • z) ⁻¹' Ω) :=
    hu.comp hA.contDiffOn fun z hz => hz
  have hmaps : closedBall (0 : EucSpace d) 1 ⊆ (fun z : EucSpace d => x₀ + r • z) ⁻¹' Ω := fun z hz => by
    show x₀ + r • z ∈ Ω
    refine hsub ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have hball : ball (0 : EucSpace d) 1 ⊆ (fun z : EucSpace d => x₀ + r • z) ⁻¹' Ω :=
    ball_subset_closedBall.trans hmaps
  have hvΔ : ∀ z ∈ ball (0 : EucSpace d) 1, euclLaplacian d (fun z => u (x₀ + r • z)) z ≤ 0 := fun z hz => by
    have hz' : x₀ + r • z ∈ Ω := hball hz
    rw [euclLaplacian_comp_add_smul x₀ r hΩ hu hz']
    nlinarith [sq_nonneg r, hΔ _ hz']
  obtain ⟨h1, h2⟩ := mvt_part_b hd (hv2.mono hball) hvΔ (hv2.continuousOn.mono hmaps)
    (w := PoissonBall.poissonExtension fun z => u (x₀ + r • z))
    (fun z hz => PoissonBall.poissonExtension_of_norm_lt _ (mem_ball_zero_iff.1 hz))
    (fun z hz => PoissonBall.poissonExtension_of_norm_eq _ (mem_sphere_zero_iff_norm.1 hz))
  have e1 : sphereAvg (fun z => u (x₀ + r • z)) 0 1 = sphereAvg u x₀ r := by
    simp only [sphereAvg, zero_add, one_smul]
  calc sphereAvg u x₀ r = sphereAvg (fun z => u (x₀ + r • z)) 0 1 := e1.symm
    _ = PoissonBall.poissonExtension (fun z => u (x₀ + r • z)) 0 := h1
    _ ≤ u (x₀ + r • (0 : EucSpace d)) := h2
    _ = u x₀ := by rw [smul_zero, add_zero]

end LaplacianGrowth.Continuum.ExercisesAverages.PoissonMean
