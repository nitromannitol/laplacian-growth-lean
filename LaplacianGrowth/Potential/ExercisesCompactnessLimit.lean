import LaplacianGrowth.Potential.ExercisesCompactnessScaling
import LaplacianGrowth.Potential.ExercisesCompactnessInterp
import LaplacianGrowth.Potential.ExercisesCompactnessRiemann
import LaplacianGrowth.Continuum.DistributionalSuper
import LaplacianGrowth.Continuum.GreenInverse
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Lattice.Properties

/-!
# `x.harmonic-compactness`, fifth step: the limit is harmonic (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, lines 2537-2543: "For `φ ∈ C_c^∞(Ω)` and large `n`, by summation by parts, …
`∑_x h_n(x) Δ_{δ_n}^∙ φ(x) = 0`, the sum over `δ_nℤ^d`. Multiplied by `δ_n^d`, this is a Riemann sum that converges to
`∫ h Δφ dx` by Lemma `l.taylor234`(a). By Theorem `t.distributionalsuper`, applied to `h` and `-h`, it follows that `h`
is harmonic."

* `sum_by_parts`: `∑_z h(δz) Δ_δ φ(δz) = 0` when `Δ_δ h = 0` at the points of `Ω_δ^+` and `φ(δz) ≠ 0` only there
  (`Digraph.finsum_laplacian_mul_eq` on `ℤ^d`, after scaling by `CompactnessScaling.laplacian_scaled`); it is applied,
  as printed (line 2538), to `h_n` and `φ` extended by zero outside `Ω`: `1_Ω h_n` has the discrete Laplacian of `h_n`
  at the points of `Ω_δ^+` (`discreteLapDelta_indicator`), and `1_Ω φ = φ` as the support of `φ` lies in `Ω`;
* `abs_integral_le`: the Riemann sum `δ^d ∑_z h_n(δz) Δ_δ φ(δz) = ∫ h_n(δ⌊x/δ⌋) Δ_δ φ(δ⌊x/δ⌋) dx`
  (`CompactnessRiemann.integral_comp_zfl`) is within `η (M + A + 1) |B|` of `∫ h Δφ` for large `n`: by
  `l.taylor234`(a) (`Taylor.part_a`) `|Δ_δ φ - Δφ| ≤ η` on `δℤ^d`, by the uniform convergence `|h_n - h| ≤ η` at
  the lattice points of `B` (the interpolation is `h_n` there), and by the uniform continuity of `h Δφ`;
* `isHarmonicR_of_tendsto`: `∫ h Δφ = 0` for every test function, so `h` and `-h` are superharmonic
  (`t.distributionalsuper`) and `h` is harmonic (`IsSuperharmonicAt.isMVHarmonicAt`, `isMVHarmonicOn_iff_isHarmonicR`).
-/

open MeasureTheory Set Filter Topology Metric

namespace LaplacianGrowth.CompactnessLimit

open LaplacianGrowth CompactnessScaling CompactnessInterp CompactnessRiemann

variable {d : ℕ}

/-- The points `δz` in a ball are finitely many. -/
theorem finite_lat {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : {z : Fin d → ℤ | ‖DirichletConvergence.phi d δ z‖ ≤ R}.Finite := by
  refine (Set.finite_Icc (fun _ => -⌈R / δ⌉) (fun _ => ⌈R / δ⌉)).subset fun z hz => ?_
  have hi : ∀ i, |(z i : ℝ)| ≤ R / δ := fun i => by
    have h1 : ‖DirichletConvergence.phi d δ z i‖ ≤ ‖DirichletConvergence.phi d δ z‖ := PiLp.norm_apply_le (DirichletConvergence.phi d δ z) i
    rw [Real.norm_eq_abs, lat_apply, abs_mul, abs_of_pos hδ] at h1
    rw [le_div_iff₀ hδ, mul_comm]
    exact h1.trans hz
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h2 : (-(⌈R / δ⌉ : ℝ)) ≤ (z i : ℝ) := by linarith [(abs_le.1 (hi i)).1, Int.le_ceil (R / δ)]
    exact_mod_cast h2
  · have h2 : (z i : ℝ) ≤ (⌈R / δ⌉ : ℝ) := by linarith [(abs_le.1 (hi i)).2, Int.le_ceil (R / δ)]
    exact_mod_cast h2

/-- The points `δz` in a bounded set are finitely many. -/
theorem finite_lat_mem {δ : ℝ} (hδ : 0 < δ) {B : Set (EucSpace d)} (hB : Bornology.IsBounded B) :
    {z : Fin d → ℤ | DirichletConvergence.phi d δ z ∈ B}.Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine (finite_lat hδ R).subset fun z hz => ?_
  simpa using hR hz

/-- Line 2539, summation by parts: `∑_z h(δz) Δ_δ φ(δz) = 0` over a finite set `T` of `z` containing those with
`h(δz) Δ_δ φ(δz) ≠ 0`, when `Δ_δ h = 0` on `Ω_δ^+` and `φ(δz) ≠ 0` only for `δz ∈ Ω_δ^+`. -/
theorem sum_by_parts {δ : ℝ} (hδ : 0 < δ) {Ω : Set (EucSpace d)} {φ h : EucSpace d → ℝ}
    (T : Finset (Fin d → ℤ)) (hT : ∀ z, h (DirichletConvergence.phi d δ z) * discreteLapDelta d δ φ (DirichletConvergence.phi d δ z) ≠ 0 → z ∈ T)
    (hφfin : {z : Fin d → ℤ | φ (DirichletConvergence.phi d δ z) ≠ 0}.Finite)
    (hh : ∀ x ∈ interiorLatticePoints d δ Ω, discreteLapDelta d δ h x = 0)
    (hφΩ : ∀ z, φ (DirichletConvergence.phi d δ z) ≠ 0 → DirichletConvergence.phi d δ z ∈ interiorLatticePoints d δ Ω) :
    ∑ z ∈ T, h (DirichletConvergence.phi d δ z) * discreteLapDelta d δ φ (DirichletConvergence.phi d δ z) = 0 := by
  have key := Digraph.finsum_laplacian_mul_eq (zd d) (zd_isSimple d) (zd_isSymmetric d) (fun z => φ (DirichletConvergence.phi d δ z))
    (fun z => h (DirichletConvergence.phi d δ z)) hφfin
  simp only [laplacian_scaled hδ.ne'] at key
  have hR : ∑ᶠ z, φ (DirichletConvergence.phi d δ z) * (δ ^ 2 * discreteLapDelta d δ h (DirichletConvergence.phi d δ z)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun z => ?_
    by_cases hz : φ (DirichletConvergence.phi d δ z) = 0
    · rw [hz, zero_mul]
    · rw [hh _ (hφΩ z hz), mul_zero, mul_zero]
  have hL : ∑ᶠ z, δ ^ 2 * discreteLapDelta d δ φ (DirichletConvergence.phi d δ z) * h (DirichletConvergence.phi d δ z) =
      δ ^ 2 * ∑ z ∈ T, h (DirichletConvergence.phi d δ z) * discreteLapDelta d δ φ (DirichletConvergence.phi d δ z) := by
    rw [finsum_eq_sum_of_support_subset _ (s := T) fun z hz => hT z fun h0 => hz (by linear_combination δ ^ 2 * h0), Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hL, hR] at key
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hδ.ne')

/-- Line 2538, "with `h_n` extended by zero outside `Ω`": at a point `x` of `Ω_δ^+`, the discrete Laplacian of
`1_Ω h` is that of `h`, since `x` and its `2d` neighbours `x ± δ𝐞_i` lie in `Ω`. -/
theorem discreteLapDelta_indicator {δ : ℝ} (hδ : 0 ≤ δ) {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ}
    {x : EucSpace d} (hx : x ∈ interiorLatticePoints d δ Ω) :
    discreteLapDelta d δ (Ω.indicator h) x = discreteLapDelta d δ h x := by
  obtain ⟨hxΩ, -, hseg⟩ := hx
  have hp : ∀ i, x + δ • eucBasis d i ∈ Ω := fun i => hseg i δ ⟨by linarith, le_rfl⟩
  have hm : ∀ i, x - δ • eucBasis d i ∈ Ω := fun i => by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hseg i (-δ) ⟨le_rfl, by linarith⟩
  unfold discreteLapDelta
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem (hp i), Set.indicator_of_mem (hm i)]

/-- `Δ_δ φ(p) ≠ 0` only within `δ` of the support of `φ`. -/
theorem mem_cthickening_of_discreteLap_ne {δ : ℝ} (hδ : 0 < δ) {φ : EucSpace d → ℝ} {p : EucSpace d}
    (hp : discreteLapDelta d δ φ p ≠ 0) : p ∈ cthickening δ (tsupport φ) := by
  by_contra hc
  apply hp
  have h0 : ∀ q, dist p q ≤ δ → φ q = 0 := fun q hq => by
    by_contra hq'
    exact hc (mem_cthickening_of_dist_le p q δ _ (subset_tsupport φ hq') hq)
  have h1 : ∀ i, φ (p + δ • eucBasis d i) = 0 := fun i => h0 _ (by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul_eucBasis, abs_of_pos hδ])
  have h2 : ∀ i, φ (p - δ • eucBasis d i) = 0 := fun i => h0 _ (by
    rw [dist_comm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul_eucBasis, abs_of_pos hδ])
  have h3 : φ p = 0 := h0 p (by rw [dist_self]; exact hδ.le)
  rw [discreteLapDelta, Finset.sum_eq_zero fun i _ => by rw [h1 i, h2 i, h3]; ring, mul_zero]

/-- `Δφ(p) ≠ 0` only on the support of `φ`. -/
theorem mem_tsupport_of_laplacian_ne {φ : EucSpace d → ℝ} {p : EucSpace d} (hp : euclLaplacian d φ p ≠ 0) :
    p ∈ tsupport φ := by
  by_contra h
  exact hp (Continuum.DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport h)

theorem lat_zfl (δ : ℝ) (x : EucSpace d) : DirichletConvergence.phi d δ (zfl δ x) = WithLp.toLp 2 fun i => δ * (zfl δ x i : ℝ) := by
  ext i
  simp [lat_apply]

theorem dist_lat_zfl_le {δ : ℝ} (hδ : 0 < δ) (x : EucSpace d) : dist (DirichletConvergence.phi d δ (zfl δ x)) x ≤ d * δ := by
  rw [lat_zfl]
  exact dist_corner_le hδ x

/-- `h Δφ` is continuous when `h` is continuous on `Ω ⊇ tsupport φ`. -/
theorem continuous_mul_laplacian {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u φ : EucSpace d → ℝ}
    (hu : ContinuousOn u Ω) (hφΩ : tsupport φ ⊆ Ω) (hL : Continuous (euclLaplacian d φ)) :
    Continuous fun x => u x * euclLaplacian d φ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact (hu.continuousAt (hΩ.mem_nhds (hφΩ hx))).mul hL.continuousAt
  · have h : (fun y => u y * euclLaplacian d φ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      rw [Continuum.DistributionalSuper.euclLaplacian_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr h.symm

/-- Lines 2539-2541, the estimate of the integrand at `x`, with `p = δ⌊x/δ⌋` the lattice corner of `x` and `H = h_n`
on `B`, the closed `ρ`-neighbourhood of the support of `φ`: `|H(p) Δ_δ φ(p) - h(x) Δφ(x)| ≤ η (M + A + 1)`, by
`l.taylor234`(a) (`|Δ_δ φ - Δφ| ≤ η` on `δℤ^d`), the uniform convergence `|h_n - h| ≤ η` at the lattice points of `B`
(the interpolation is `h_n` there), and the uniform continuity of `h Δφ` (`|p - x| ≤ dδ < r`). -/
theorem abs_riemann_integrand_sub_le {δ ρ η M A r : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hη : 0 < η) (hA0 : 0 ≤ A)
    {φ u H hk : EucSpace d → ℝ} (hHB : ∀ p ∈ cthickening ρ (tsupport φ), H p = hk p)
    (hM : ∀ x ∈ cthickening ρ (tsupport φ) ∩ latticeDelta d δ, |hk x| ≤ M)
    (hA : ∀ x, |euclLaplacian d φ x| ≤ A)
    (hTay : ∀ p ∈ latticeDelta d δ, |discreteLapDelta d δ φ p - euclLaplacian d φ p| ≤ η)
    (hk1 : ∀ x ∈ cthickening ρ (tsupport φ), dist (u x) (mInterp d δ hk x) < η)
    (g : EucSpace d → ℝ) (hg : ∀ x, g x = u x * euclLaplacian d φ x)
    (hgr : ∀ ⦃a b : EucSpace d⦄, dist a b < r → dist (g a) (g b) < η) (hdr : d * δ < r) (x : EucSpace d) :
    |H (DirichletConvergence.phi d δ (zfl δ x)) * discreteLapDelta d δ φ (DirichletConvergence.phi d δ (zfl δ x)) - g x| ≤ η * (max M 0 + A + 1) := by
  set S := tsupport φ with hS
  set p := DirichletConvergence.phi d δ (zfl δ x)
  have e : H p * discreteLapDelta d δ φ p - g x = H p * (discreteLapDelta d δ φ p - euclLaplacian d φ p) +
      (H p - u p) * euclLaplacian d φ p + (g p - g x) := by
    rw [hg p]
    ring
  have t1 : |H p * (discreteLapDelta d δ φ p - euclLaplacian d φ p)| ≤ max M 0 * η := by
    by_cases hp : p ∈ cthickening δ S
    · rw [hHB p (cthickening_mono hδρ S hp), abs_mul]
      exact mul_le_mul (le_max_of_le_left (hM p ⟨cthickening_mono hδρ S hp, DirichletConvergence.phi_mem_latticeDelta _ _⟩))
        (hTay p (DirichletConvergence.phi_mem_latticeDelta _ _)) (abs_nonneg _) (le_max_right _ _)
    · have h1 : discreteLapDelta d δ φ p = 0 := by
        by_contra h1
        exact hp (mem_cthickening_of_discreteLap_ne hδ h1)
      have h2 : euclLaplacian d φ p = 0 := by
        by_contra h2
        exact hp (self_subset_cthickening S (mem_tsupport_of_laplacian_ne h2))
      rw [h1, h2, sub_zero, mul_zero, abs_zero]
      exact mul_nonneg (le_max_right _ _) hη.le
  have t2 : |(H p - u p) * euclLaplacian d φ p| ≤ η * A := by
    by_cases h2 : euclLaplacian d φ p = 0
    · rw [h2, mul_zero, abs_zero]
      exact mul_nonneg hη.le hA0
    · rw [hHB p (self_subset_cthickening S (mem_tsupport_of_laplacian_ne h2))]
      have hc := hk1 p (self_subset_cthickening S (mem_tsupport_of_laplacian_ne h2))
      rw [mInterp_lattice hδ _ (DirichletConvergence.phi_mem_latticeDelta _ _), Real.dist_eq, abs_sub_comm] at hc
      rw [abs_mul]
      exact mul_le_mul hc.le (hA p) (abs_nonneg _) hη.le
  have t3 : |g p - g x| ≤ η := by
    have := hgr ((dist_lat_zfl_le hδ x).trans_lt hdr)
    rw [Real.dist_eq] at this
    exact this.le
  rw [e]
  calc |H p * (discreteLapDelta d δ φ p - euclLaplacian d φ p) + (H p - u p) * euclLaplacian d φ p +
        (g p - g x)|
      ≤ |H p * (discreteLapDelta d δ φ p - euclLaplacian d φ p)| +
        |(H p - u p) * euclLaplacian d φ p| + |g p - g x| := abs_add_three _ _ _
    _ ≤ max M 0 * η + η * A + η := by linarith
    _ = η * (max M 0 + A + 1) := by ring

/-- Lines 2537-2541: for large `n`, `|∫ h Δφ| ≤ η (M + A + 1) |B|`, `B` the closed `ρ`-neighbourhood of the support of
`φ`. With `h_n` and `φ` extended by zero outside `Ω` (line 2538: `1_Ω h_n`, and `1_Ω φ = φ`), the Riemann sum
`δ^d ∑_z 1_Ω h_n(δz) Δ_δ φ(δz)` is `0` (`sum_by_parts`, `discreteLapDelta_indicator`) and is the integral of
`1_Ω h_n(δ⌊x/δ⌋) Δ_δ φ(δ⌊x/δ⌋)`, which is within `η (M + A + 1)` of `h Δφ` on `B` (`l.taylor234`(a), the uniform
convergence, the uniform continuity of `h Δφ`; `abs_riemann_integrand_sub_le`) and vanishes with it off `B`. -/
theorem abs_integral_le (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {φ : EucSpace d → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) {u : EucSpace d → ℝ}
    (hu : ContinuousOn u Ω) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k) (hδ0 : Tendsto δ atTop (𝓝 0))
    {h : ℕ → EucSpace d → ℝ} (hh : ∀ k, ∀ x ∈ interiorLatticePoints d (δ k) Ω, discreteLapDelta d (δ k) (h k) x = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hBΩ : cthickening ρ (tsupport φ) ⊆ Ω) {M A : ℝ}
    (hM : ∀ k, ∀ x ∈ cthickening ρ (tsupport φ) ∩ latticeDelta d (δ k), |h k x| ≤ M)
    (hA : ∀ x, |euclLaplacian d φ x| ≤ A)
    (hconv : TendstoUniformlyOn (fun k => mInterp d (δ k) (h k)) u atTop (cthickening ρ (tsupport φ)))
    {η : ℝ} (hη : 0 < η) :
    |∫ x, u x * euclLaplacian d φ x| ≤ η * (max M 0 + A + 1) * volume.real (cthickening ρ (tsupport φ)) := by
  set S := tsupport φ with hS
  set B := cthickening ρ S with hB
  have hBc : IsCompact B := hφc.isCompact.cthickening
  obtain ⟨hL, hLc⟩ := Continuum.GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hφ hφc
  set g : EucSpace d → ℝ := fun x => u x * euclLaplacian d φ x with hgdef
  have hg : Continuous g := continuous_mul_laplacian hΩ hu hφΩ hL
  have hgc : HasCompactSupport g := hLc.mul_left
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) η hη
  have huc : UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 φ x) univ :=
    ((hφc.iteratedFDeriv 2).uniformContinuous_of_continuous (hφ.continuous_iteratedFDeriv le_rfl)).uniformContinuousOn
  obtain ⟨δ₀, hδ₀, hTay⟩ := Taylor.part_a hd isOpen_univ hφ.contDiffOn huc hη
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hm : 0 < min δ₀ (min r ρ) / (d + 1) := by positivity
  obtain ⟨k, hk1, hk2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hconv η hη).and
    (hδ0.eventually (gt_mem_nhds hm))).exists
  have hδk := hδ k
  have hdδ : (d + 1) * δ k < min δ₀ (min r ρ) := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hk2
  have hd0 : (0 : ℝ) ≤ d * δ k := by positivity
  have hδ₀' : δ k < δ₀ := by linarith [min_le_left δ₀ (min r ρ)]
  have hdr : d * δ k < r := by linarith [min_le_right δ₀ (min r ρ), min_le_left r ρ]
  have hdρ : d * δ k + δ k ≤ ρ := by linarith [min_le_right δ₀ (min r ρ), min_le_right r ρ]
  have hδρ : δ k ≤ ρ := by linarith
  -- line 2538: `h_n` extended by zero outside `Ω`; it is `h_n` on `B ⊆ Ω`
  set H : EucSpace d → ℝ := Ω.indicator (h k)
  have hHB : ∀ p ∈ B, H p = h k p := fun p hp => Set.indicator_of_mem (hBΩ hp) _
  set Φ : (Fin d → ℤ) → ℝ := fun z => H (DirichletConvergence.phi d (δ k) z) * discreteLapDelta d (δ k) φ (DirichletConvergence.phi d (δ k) z) with hΦ
  have hZ := finite_lat_mem hδk hBc.isBounded
  have hΦB : ∀ z, Φ z ≠ 0 → DirichletConvergence.phi d (δ k) z ∈ cthickening (δ k) S := fun z hz =>
    mem_cthickening_of_discreteLap_ne hδk (right_ne_zero_of_mul hz)
  have hΦT : ∀ z, Φ z ≠ 0 → z ∈ hZ.toFinset := fun z hz => by
    rw [Set.Finite.mem_toFinset]
    exact cthickening_mono hδρ S (hΦB z hz)
  -- line 2538: `φ` extended by zero outside `Ω` is `φ`, its support lying in `Ω`
  have hφext : Ω.indicator φ = φ := Set.indicator_eq_self.2 ((subset_tsupport φ).trans hφΩ)
  -- lines 2537-2540: summation by parts, `∑_x 1_Ω h_n(x) Δ_δ (1_Ω φ)(x) = 0` over `δℤ^d`
  have hsum : ∑ z ∈ hZ.toFinset, H (DirichletConvergence.phi d (δ k) z) * discreteLapDelta d (δ k) (Ω.indicator φ) (DirichletConvergence.phi d (δ k) z) = 0 := by
    rw [hφext]
    exact sum_by_parts hδk hZ.toFinset hΦT
      (hZ.subset fun z hz => self_subset_cthickening S (subset_tsupport φ hz))
      (fun x hx => (discreteLapDelta_indicator hδk.le hx).trans (hh k x hx)) fun z hz =>
        ⟨hBΩ (self_subset_cthickening S (subset_tsupport φ hz)), DirichletConvergence.phi_mem_latticeDelta _ _, fun i t ht =>
          hBΩ (mem_cthickening_of_dist_le _ (DirichletConvergence.phi d (δ k) z) ρ S (subset_tsupport φ hz) (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul_eucBasis]
            exact (abs_le.2 ⟨ht.1, ht.2⟩).trans hδρ))⟩
  rw [hφext] at hsum
  have hGint : ∫ x, Φ (zfl (δ k) x) = 0 := by rw [integral_comp_zfl hδk Φ hZ.toFinset hΦT, hsum, mul_zero]
  -- lines 2539-2541: the integrand is within `η (M + A + 1)` of `h Δφ` (`abs_riemann_integrand_sub_le`)
  have hest : ∀ x ∈ B, |Φ (zfl (δ k) x) - g x| ≤ η * (max M 0 + A + 1) := fun x _ =>
    abs_riemann_integrand_sub_le hδk hδρ hη hA0 hHB (hM k) hA
      (fun p hp => hTay (δ k) hδk hδ₀' p ⟨mem_univ _, hp, fun _ _ _ => mem_univ _⟩) hk1 g (fun _ => rfl) hgr hdr x
  have hGB : ∀ x ∉ B, Φ (zfl (δ k) x) = 0 := fun x hx => by
    by_contra hne
    apply hx
    have hp := hΦB _ hne
    refine cthickening_mono hdρ S (cthickening_cthickening_subset hd0 hδk.le S ?_)
    exact mem_cthickening_of_dist_le x _ (d * δ k) _ hp (by rw [dist_comm]; exact dist_lat_zfl_le hδk x)
  have hgB : ∀ x ∉ B, g x = 0 := fun x hx => by
    by_contra hne
    exact hx (self_subset_cthickening S (mem_tsupport_of_laplacian_ne (right_ne_zero_of_mul hne)))
  have := abs_integral_sub_le (integrable_comp_zfl hδk Φ hZ.toFinset hΦT) (hg.integrable_of_hasCompactSupport hgc)
    hBc hGB hgB hest
  rwa [hGint, zero_sub, abs_neg] at this

/-- Lines 2542-2543: the limit is harmonic. `∫ h Δφ = 0` for every test function `φ` (`abs_integral_le` for every
`η > 0`), so `h` and `-h` are superharmonic (`t.distributionalsuper`) and `h` is harmonic.
DIFFERENCE OF FORM (E-072): the statement's IsHarmonicR is reached from the mean
value property by the book's remark at chapter-continuous-potential-theory 375 (isMVHarmonicOn_iff_isHarmonicR). -/
theorem isHarmonicR_of_tendsto (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {h : ℕ → EucSpace d → ℝ}
    (hh : ∀ k, ∀ x ∈ interiorLatticePoints d (δ k) Ω, discreteLapDelta d (δ k) (h k) x = 0)
    (hbd : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ k, ∀ x ∈ K ∩ latticeDelta d (δ k), |h k x| ≤ M)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω)
    (hconv : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k => mInterp d (δ k) (h k)) u atTop K) :
    IsHarmonicR d Ω u := by
  have hint : ∀ φ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ x, u x * euclLaplacian d φ x = 0 := by
    intro φ hφ hφc hφΩ
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (Continuum.DistributionalSuper.natCast_le_top 2)
    obtain ⟨ρ, hρ, hρΩ, -⟩ := exists_rho hΩ hφc.isCompact hφΩ
    have hBΩ : cthickening ρ (tsupport φ) ⊆ Ω := (cthickening_mono (by linarith) _).trans hρΩ
    have hBc : IsCompact (cthickening ρ (tsupport φ)) := hφc.isCompact.cthickening
    obtain ⟨M, hM⟩ := hbd _ hBΩ hBc
    obtain ⟨hL, hLc⟩ := Continuum.GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hφ2 hφc
    obtain ⟨A, hA⟩ := hL.bounded_above_of_compact_support hLc
    have hA' : ∀ x, |euclLaplacian d φ x| ≤ A := fun x => by simpa [Real.norm_eq_abs] using hA x
    set C := (max M 0 + (A + 1)) * volume.real (cthickening ρ (tsupport φ)) with hC
    have hC0 : 0 ≤ C := mul_nonneg (by linarith [le_max_right M 0, (abs_nonneg _).trans (hA' 0)])
      measureReal_nonneg
    have key : ∀ η > 0, |∫ x, u x * euclLaplacian d φ x| ≤ η * C := fun η hη => by
      have := abs_integral_le hd hΩ hφ2 hφc hφΩ hu hδ hδ0 hh hρ hBΩ hM hA' (hconv _ hBΩ hBc) hη
      calc |∫ x, u x * euclLaplacian d φ x| ≤ η * (max M 0 + A + 1) * volume.real (cthickening ρ (tsupport φ)) :=
            this
        _ = η * C := by rw [hC]; ring
    by_contra hne
    have ha : 0 < |∫ x, u x * euclLaplacian d φ x| := abs_pos.2 hne
    have h1 := key (|∫ x, u x * euclLaplacian d φ x| / (C + 1)) (by positivity)
    have h2 : |∫ x, u x * euclLaplacian d φ x| / (C + 1) * C < |∫ x, u x * euclLaplacian d φ x| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsup1 := (Continuum.DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos hd hΩ hu).2
    fun ψ hψ hψc hψΩ _ => (hint ψ hψ hψc hψΩ).le
  have hsup2 := (Continuum.DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos hd hΩ hu.neg).2
    fun ψ hψ hψc hψΩ _ => by
      calc ∫ x, -u x * euclLaplacian d ψ x = -∫ x, u x * euclLaplacian d ψ x := by
            rw [← integral_neg]
            simp only [neg_mul]
        _ ≤ 0 := by rw [hint ψ hψ hψc hψΩ, neg_zero]
  have hharm : Continuum.IsMVHarmonicOn Ω u := fun x hx =>
    Continuum.IsSuperharmonicAt.isMVHarmonicAt (hsup1.2 x hx) (hsup2.2 x hx)
  -- DIFFERENCE OF FORM (E-072): `IsHarmonicR` from the mean value property (book remark, line 375)
  exact (Continuum.isMVHarmonicOn_iff_isHarmonicR hd hΩ).1 hharm

end LaplacianGrowth.CompactnessLimit
