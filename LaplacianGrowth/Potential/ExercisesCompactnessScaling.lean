import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.Taylor
import Mathlib.Topology.MetricSpace.Thickening

/-!
# `x.harmonic-compactness`, first step: the first differences of `h_n` (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, lines 2527-2542 of `chapter-solutions.tex`; this file does lines 2527-2533:

* lines 2527-2529 ("Let `K ⊂ Ω` be compact, let the `3ρ`-neighborhood of `K` lie in `Ω`, and let `M` bound the `h_n`
  there"): `exists_rho` (the closed `3ρ`-neighbourhood `cthickening (3ρ) K` is compact, so the hypothesis of the
  exercise bounds the `h_n` on it);
* lines 2529-2533 ("For large `n`, the function `h_n` is discrete harmonic on the lattice ball of radius `ρ` about each
  `x ∈ δ_nℤ^d` within distance `ρ` of `K`, so by `eq:couplingbound` and Lemma `l.reflectioncoupling` (after scaling),
  `|h_n(x + δ_n e_i) - h_n(x)| ≤ 8dMδ_n/ρ`"): the scaling `w ↦ δw` of `ℤ^d` onto `δℤ^d` (`DirichletConvergence.phi`, `laplacian_scaled`:
  `Δ^∙(h ∘ δ) = δ² Δ_δ h`), the lattice ball of radius `ρ` about `x = δz` is `δ 𝔹^∙(z, ρ/δ)`
  (`mem_interiorLatticePoints_of_mem_ball`, `mem_cthickening_of_outerBoundary`), and `eq:couplingbound` is the library's
  `PolynomialGrowth.first_differences_aux` (`l.first-differences`, proved from `l.reflectioncoupling`) with `R = ρ/δ`,
  the boundary oscillation being at most `2M` (`osc_le`): `lattice_diff_le`, `lattice_diff_le'`.

FILL: `δ ≤ ρ` (true for large `n`) is what makes the lattice ball and its boundary stay in the `3ρ`-neighbourhood.
-/

open Metric

namespace LaplacianGrowth.CompactnessScaling

open LaplacianGrowth

variable {d : ℕ}

theorem lat_apply (δ : ℝ) (z : Fin d → ℤ) (i : Fin d) : DirichletConvergence.phi d δ z i = δ * z i := by
  simp [DirichletConvergence.phi, zdToEuc]

/-- Every point of `δℤ^d` is `δz` for some `z ∈ ℤ^d`. -/
theorem exists_lat {δ : ℝ} {x : EucSpace d} (hx : x ∈ latticeDelta d δ) : ∃ z, x = DirichletConvergence.phi d δ z := by
  choose z hz using hx
  refine ⟨z, ?_⟩
  ext i
  rw [hz i, lat_apply]

/-- `|δy - δz| = δ |y - z|`. -/
theorem norm_lat_sub {δ : ℝ} (hδ : 0 ≤ δ) (y z : Fin d → ℤ) : ‖DirichletConvergence.phi d δ y - DirichletConvergence.phi d δ z‖ = δ * zdNorm (y - z) := by
  have h : DirichletConvergence.phi d δ y - DirichletConvergence.phi d δ z = δ • zdToEuc d (y - z) := by
    ext i
    simp [DirichletConvergence.phi, zdToEuc]
    ring
  rw [h, norm_smul, Real.norm_of_nonneg hδ, DivisibleScaling.AbelianBall.zdNorm_eq_norm_zdToEuc]

/-- Scaling (line 2532, "after scaling"): for `H(w) = h(δw)`, `Δ^∙H(y) = δ² Δ_δ h(δy)`. -/
theorem laplacian_scaled {δ : ℝ} (hδ : δ ≠ 0) (h : EucSpace d → ℝ) (y : Fin d → ℤ) :
    (zd d).laplacian (fun w => h (DirichletConvergence.phi d δ w)) y = δ ^ 2 * discreteLapDelta d δ h (DirichletConvergence.phi d δ y) := by
  rw [zd_laplacian_apply, discreteLapDelta, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hδ), one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lat_add_single, lat_sub_single]
  ring

/-- Lines 2527-2529: for `K ⊂ Ω` compact and `Ω` open there is `ρ > 0` whose closed `3ρ`-neighbourhood of `K` lies in
`Ω`; this neighbourhood is compact. -/
theorem exists_rho {Ω K : Set (EucSpace d)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ cthickening (3 * ρ) K ⊆ Ω ∧ IsCompact (cthickening (3 * ρ) K) := by
  obtain ⟨ε, hε, hεΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨ε / 3, by positivity, ?_, hK.cthickening⟩
  rwa [mul_div_cancel₀ ε (by norm_num : (3 : ℝ) ≠ 0)]

/-- Lines 2529-2531: for `δ ≤ ρ` and `x = δz` within distance `ρ` of `K`, every point `δy` of the lattice ball of
radius `ρ` about `x` (`y ∈ 𝔹^∙(z, ρ/δ)`) lies in `Ω_δ^+`: its segments `δy + t e_i`, `|t| ≤ δ`, lie within `3ρ` of `K`. -/
theorem mem_interiorLatticePoints_of_mem_ball {Ω K : Set (EucSpace d)} {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hKΩ : cthickening (3 * ρ) K ⊆ Ω) {z : Fin d → ℤ} {k : EucSpace d} (hk : k ∈ K) (hz : dist (DirichletConvergence.phi d δ z) k ≤ ρ)
    {y : Fin d → ℤ} (hy : y ∈ zdBallAt d z (ρ / δ)) : DirichletConvergence.phi d δ y ∈ interiorLatticePoints d δ Ω := by
  have hyz : dist (DirichletConvergence.phi d δ y) (DirichletConvergence.phi d δ z) < ρ := by
    rw [dist_eq_norm, norm_lat_sub hδ.le]
    have hy' : zdNorm (y - z) < ρ / δ := hy
    calc δ * zdNorm (y - z) < δ * (ρ / δ) := mul_lt_mul_of_pos_left hy' hδ
      _ = ρ := by field_simp
  have hseg : ∀ i : Fin d, ∀ t ∈ Set.Icc (-δ) δ, DirichletConvergence.phi d δ y + t • eucBasis d i ∈ Ω := by
    intro i t ht
    refine hKΩ (mem_cthickening_of_dist_le _ k _ K hk ?_)
    have ht' : |t| ≤ δ := abs_le.2 ht
    calc dist (DirichletConvergence.phi d δ y + t • eucBasis d i) k
        ≤ dist (DirichletConvergence.phi d δ y + t • eucBasis d i) (DirichletConvergence.phi d δ y) + dist (DirichletConvergence.phi d δ y) (DirichletConvergence.phi d δ z) + dist (DirichletConvergence.phi d δ z) k :=
          dist_triangle4 _ _ _ _
      _ ≤ δ + ρ + ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul_eucBasis]
          linarith
      _ ≤ 3 * ρ := by linarith
  refine ⟨?_, DirichletConvergence.phi_mem_latticeDelta δ y, hseg⟩
  refine hKΩ (mem_cthickening_of_dist_le _ k _ K hk ?_)
  linarith [hyz.le, dist_triangle (DirichletConvergence.phi d δ y) (DirichletConvergence.phi d δ z) k]

/-- Line 2531: the outer boundary of the lattice ball `𝔹^∙(z, ρ/δ)` lies, after scaling, within `ρ + δ` of `δz`, hence
in the closed `3ρ`-neighbourhood of `K` where `M` bounds `h_n`. -/
theorem mem_cthickening_of_outerBoundary {K : Set (EucSpace d)} {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    {z : Fin d → ℤ} {k : EucSpace d} (hk : k ∈ K) (hz : dist (DirichletConvergence.phi d δ z) k ≤ ρ) {w : Fin d → ℤ}
    (hw : w ∈ (zd d).outerBoundary (zdBallAt d z (ρ / δ))) : DirichletConvergence.phi d δ w ∈ cthickening (3 * ρ) K := by
  obtain ⟨-, y, hy, hadj⟩ := hw
  have hadj' : (zd d).Adj (y - z) (w - z) := by
    rw [zd_adj_iff] at hadj ⊢
    simpa [sub_sub_sub_cancel_right] using hadj
  have hn : zdNorm (w - z) ≤ zdNorm (y - z) + 1 := by
    have h1 := BallExit.adj_nsq_le hadj'
    have h0 : 0 ≤ zdNorm (y - z) + 1 := add_nonneg (Real.sqrt_nonneg _) zero_le_one
    calc zdNorm (w - z) = Real.sqrt (BallExit.nsq (w - z)) := rfl
      _ ≤ Real.sqrt ((zdNorm (y - z) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = zdNorm (y - z) + 1 := Real.sqrt_sq h0
  have hy' : zdNorm (y - z) < ρ / δ := hy
  refine mem_cthickening_of_dist_le _ k _ K hk ?_
  have hwz : dist (DirichletConvergence.phi d δ w) (DirichletConvergence.phi d δ z) ≤ ρ + δ := by
    rw [dist_eq_norm, norm_lat_sub hδ.le]
    calc δ * zdNorm (w - z) ≤ δ * (zdNorm (y - z) + 1) := mul_le_mul_of_nonneg_left hn hδ.le
      _ ≤ δ * (ρ / δ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ρ + δ := by field_simp
  linarith [dist_triangle (DirichletConvergence.phi d δ w) (DirichletConvergence.phi d δ z) k]

/-- The oscillation of a function bounded by `M ≥ 0` in absolute value is at most `2M`. -/
theorem osc_le {ι : Type*} (f : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i, |f i| ≤ M) :
    (⨆ i, f i) - ⨅ i, f i ≤ 2 * M := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Real.iSup_of_isEmpty, Real.iInf_of_isEmpty, sub_zero]
    linarith
  · have h1 : (⨆ i, f i) ≤ M := ciSup_le fun i => (abs_le.1 (hf i)).2
    have h2 : -M ≤ ⨅ i, f i := le_ciInf fun i => (abs_le.1 (hf i)).1
    linarith

/-- Lines 2529-2533: for `δ ≤ ρ`, `cthickening (3ρ) K ⊆ Ω`, `|h| ≤ M` on the lattice points of `cthickening (3ρ) K`,
`Δ_δ h = 0` on `Ω_δ^+`, and `x = δz` within distance `ρ` of `K`: `|h(x ± δe_i) - h(x)| ≤ 8dMδ/ρ`, by
`eq:couplingbound` (`PolynomialGrowth.first_differences_aux`, from `l.reflectioncoupling`) for `w ↦ h(δw)` in
`𝔹^∙(z, ρ/δ)`, whose boundary oscillation is at most `2M`: `(4d/(ρ/δ)) · 2M = 8dMδ/ρ`. -/
theorem lattice_diff_le (hd : 2 ≤ d) {Ω K : Set (EucSpace d)} {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hKΩ : cthickening (3 * ρ) K ⊆ Ω) (hM0 : 0 ≤ M) {h : EucSpace d → ℝ}
    (hM : ∀ x ∈ cthickening (3 * ρ) K ∩ latticeDelta d δ, |h x| ≤ M)
    (hh : ∀ x ∈ interiorLatticePoints d δ Ω, discreteLapDelta d δ h x = 0)
    {z : Fin d → ℤ} {k : EucSpace d} (hk : k ∈ K) (hz : dist (DirichletConvergence.phi d δ z) k ≤ ρ) (i : Fin d) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    |h (DirichletConvergence.phi d δ (z + σ • Pi.single i 1)) - h (DirichletConvergence.phi d δ z)| ≤ 8 * d * M * δ / ρ := by
  have hharm : ∀ y ∈ zdBallAt d z (ρ / δ), (zd d).laplacian (fun w => h (DirichletConvergence.phi d δ w)) y = 0 := by
    intro y hy
    rw [laplacian_scaled hδ.ne', hh _ (mem_interiorLatticePoints_of_mem_ball hδ hδρ hKΩ hk hz hy), mul_zero]
  have key := PolynomialGrowth.first_differences_aux hd (div_pos hρ hδ) z (fun w => h (DirichletConvergence.phi d δ w)) hharm i σ hσ
  have hosc := osc_le (fun w : (zd d).outerBoundary (zdBallAt d z (ρ / δ)) => h (DirichletConvergence.phi d δ w.1)) hM0
    fun w => hM _ ⟨mem_cthickening_of_outerBoundary hδ hδρ hk hz w.2, DirichletConvergence.phi_mem_latticeDelta δ w.1⟩
  have hc : 0 ≤ 4 * (d : ℝ) / (ρ / δ) := by positivity
  calc |h (DirichletConvergence.phi d δ (z + σ • Pi.single i 1)) - h (DirichletConvergence.phi d δ z)|
      ≤ 4 * d / (ρ / δ) * ((⨆ w : (zd d).outerBoundary (zdBallAt d z (ρ / δ)), h (DirichletConvergence.phi d δ w)) -
          ⨅ w : (zd d).outerBoundary (zdBallAt d z (ρ / δ)), h (DirichletConvergence.phi d δ w)) := key
    _ ≤ 4 * d / (ρ / δ) * (2 * M) := mul_le_mul_of_nonneg_left hosc hc
    _ = 8 * d * M * δ / ρ := by field_simp; ring

/-- `lattice_diff_le` at a point `x ∈ δℤ^d` within distance `ρ` of `K`, in the direction `+e_i`:
`|h(x + δe_i) - h(x)| ≤ 8dMδ/ρ` (line 2533). -/
theorem lattice_diff_le' (hd : 2 ≤ d) {Ω K : Set (EucSpace d)} {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hKΩ : cthickening (3 * ρ) K ⊆ Ω) (hM0 : 0 ≤ M) {h : EucSpace d → ℝ}
    (hM : ∀ x ∈ cthickening (3 * ρ) K ∩ latticeDelta d δ, |h x| ≤ M)
    (hh : ∀ x ∈ interiorLatticePoints d δ Ω, discreteLapDelta d δ h x = 0)
    {x k : EucSpace d} (hx : x ∈ latticeDelta d δ) (hk : k ∈ K) (hxk : dist x k ≤ ρ) (i : Fin d) :
    |h (x + δ • eucBasis d i) - h x| ≤ 8 * d * M * δ / ρ := by
  obtain ⟨z, rfl⟩ := exists_lat hx
  have h1 := lattice_diff_le hd hρ hδ hδρ hKΩ hM0 hM hh hk hxk i 1 (Or.inl rfl)
  rwa [one_smul, lat_add_single] at h1

end LaplacianGrowth.CompactnessScaling
