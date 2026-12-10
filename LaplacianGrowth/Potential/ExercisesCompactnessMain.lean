import LaplacianGrowth.Potential.ExercisesCompactnessLip
import LaplacianGrowth.Potential.ExercisesCompactnessAscoli
import LaplacianGrowth.Potential.ExercisesCompactnessLimit

/-!
# `x.harmonic-compactness`: the printed solution assembled (`chapter-solutions.tex`, pin `65beea4`, lines 2527-2543)

* `lip_on_compact` (lines 2528-2534): on a compact `E ⊆ Ω`, with `3ρ`-neighbourhood in `Ω` and `|h_n| ≤ M` there, for
  large `n` the first differences are at most `8dMδ_n/ρ` near `E` (`CompactnessScaling.lattice_diff_le'`), "hence the
  interpolations are Lipschitz on `E`, uniformly in `n`" (`CompactnessInterp.abs_mInterp_sub_le`), and bounded by `M`
  (`CompactnessInterp.abs_mInterp_le`);
* `harmonic_compactness` (lines 2534-2543): Arzelà–Ascoli with a diagonal argument along a compact exhaustion of `Ω`
  (`CompactnessAscoli.diag_subseq`), the limit is continuous (a uniform limit of the Lipschitz interpolations on each
  closed ball in `Ω`), and harmonic (`CompactnessLimit.isHarmonicR_of_tendsto`).

The hypothesis that `δ_n` decreases is not used.
-/

open Set Filter Topology Metric

namespace LaplacianGrowth.CompactnessMain

open LaplacianGrowth CompactnessScaling CompactnessInterp CompactnessAscoli CompactnessLimit

variable {d : ℕ}

/-- Points within `δ` in each coordinate are within `dδ`. -/
theorem dist_le_of_coord_le {δ : ℝ} (hδ : 0 ≤ δ) {c p : EucSpace d} (h : ∀ j, |c j - p j| ≤ δ) :
    dist c p ≤ d * δ := by
  rw [EuclideanSpace.dist_eq]
  have hd : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
    exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) d⟩
  calc √(∑ i, dist (c i) (p i) ^ 2) ≤ √(∑ _i : Fin d, δ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => by
          rw [Real.dist_eq]
          exact sq_le_sq.2 (by rw [abs_abs, abs_of_nonneg hδ]; exact h i))
    _ = √d * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq hδ]
    _ ≤ d * δ := mul_le_mul_of_nonneg_right hd hδ

/-- Lines 2528-2534 on a compact `E ⊆ Ω`: for large `n` the interpolations `𝓜_{δ_n} h_n` have a common Lipschitz
constant and a common bound on `E`. -/
theorem lip_on_compact (hd : 2 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {h : ℕ → EucSpace d → ℝ}
    (hh : ∀ n, ∀ x ∈ interiorLatticePoints d (δ n) Ω, discreteLapDelta d (δ n) (h n) x = 0)
    (hbd : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ n, ∀ x ∈ K ∩ latticeDelta d (δ n), |h n x| ≤ M)
    {E : Set (EucSpace d)} (hE : IsCompact E) (hEΩ : E ⊆ Ω) :
    ∃ N : ℕ, ∃ C M : ℝ, 0 ≤ C ∧ ∀ n, N ≤ n →
      (∀ x ∈ E, ∀ y ∈ E, |mInterp d (δ n) (h n) x - mInterp d (δ n) (h n) y| ≤ C * dist x y) ∧
      ∀ x ∈ E, |mInterp d (δ n) (h n) x| ≤ M := by
  obtain ⟨ρ, hρ, hρΩ, hρc⟩ := exists_rho hΩ hE hEΩ
  obtain ⟨M₀, hM₀⟩ := hbd _ hρΩ hρc
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ n, ∀ x ∈ cthickening (3 * ρ) E ∩ latticeDelta d (δ n), |h n x| ≤ M := fun n x hx =>
    (hM₀ n x hx).trans (le_max_left _ _)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set L := 8 * d * M / ρ with hLdef
  have hL : 0 ≤ L := by positivity
  have hm : 0 < ρ / (2 * d) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ0.eventually (gt_mem_nhds hm))
  refine ⟨N, max (d * L) (2 * M / (ρ / 2)), M, le_max_of_le_left (by positivity), fun n hn => ?_⟩
  have hδn := hδ n
  have hdδ : d * δ n < ρ / 2 := by
    have := hN n hn
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hδd : δ n ≤ d * δ n := le_mul_of_one_le_left hδn.le hd1
  have hδρ : δ n ≤ ρ := by linarith
  have hb : ∀ c ∈ latticeDelta d (δ n), (∃ p ∈ E, ∀ j, |c j - p j| ≤ δ n) → |h n c| ≤ M := by
    rintro c hc ⟨p, hp, hcp⟩
    exact hM n c ⟨mem_cthickening_of_dist_le c p _ E hp ((dist_le_of_coord_le hδn.le hcp).trans (by linarith)), hc⟩
  have hf : ∀ c ∈ latticeDelta d (δ n), ∀ i, (∃ p ∈ cthickening (ρ / 2) E, ∀ j, |c j - p j| ≤ δ n) →
      |h n (c + δ n • eucBasis d i) - h n c| ≤ L * δ n := by
    rintro c hc i ⟨p, hp, hcp⟩
    rw [hE.cthickening_eq_biUnion_closedBall (by positivity)] at hp
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp
    have hck : dist c k ≤ ρ := by
      have h1 := dist_le_of_coord_le hδn.le hcp
      have h2 := dist_triangle c p k
      rw [mem_closedBall] at hpk
      linarith
    calc |h n (c + δ n • eucBasis d i) - h n c| ≤ 8 * d * M * δ n / ρ :=
          lattice_diff_le' hd hρ hδn hδρ hρΩ hM0 (hM n) (hh n) hc hk hck i
      _ = L * δ n := by rw [hLdef]; ring
  refine ⟨fun x hx y hy => abs_mInterp_sub_le hδn hL hM0 (by positivity) (h n) hf hb hx hy, fun x hx => ?_⟩
  exact abs_mInterp_le hδn fun β => hb _ (fun j => ⟨⌊x j / δ n⌋ + (β j : ℕ), by simp [corner]; ring⟩)
    ⟨x, hx, abs_corner_sub_le hδn x β⟩

/-- `x.harmonic-compactness` (lines 2527-2543), with the library copy `mInterp` of the interpolation. -/
theorem harmonic_compactness (hd : 2 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {h : ℕ → EucSpace d → ℝ}
    (hh : ∀ n, ∀ x ∈ interiorLatticePoints d (δ n) Ω, discreteLapDelta d (δ n) (h n) x = 0)
    (hbd : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ n, ∀ x ∈ K ∩ latticeDelta d (δ n), |h n x| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : EucSpace d → ℝ, IsHarmonicR d Ω u ∧
      ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k => mInterp d (δ (φ k)) (h (φ k))) u atTop K := by
  obtain ⟨E, hE, hEK⟩ := exists_exhaustion hΩ
  obtain ⟨D, hD, u, hu⟩ := diag_subseq E (fun m => (hE m).1) (fun n => mInterp d (δ n) (h n))
    fun m => lip_on_compact hd hΩ hδ hδ0 hh hbd (hE m).1 (hE m).2
  have hconv : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k => mInterp d (δ (D k)) (h (D k))) u atTop K := by
    intro K hKΩ hK
    obtain ⟨m, hm⟩ := hEK K hKΩ hK
    exact (hu m).mono hm
  have hcont : ContinuousOn u Ω := by
    intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    have hcb : closedBall x (r / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hrΩ
    obtain ⟨N, C, M, hC, hlip⟩ := lip_on_compact hd hΩ hδ hδ0 hh hbd (isCompact_closedBall x (r / 2)) hcb
    have hev : ∀ᶠ k in atTop, ContinuousOn (mInterp d (δ (D k)) (h (D k))) (closedBall x (r / 2)) :=
      eventually_atTop.2 ⟨N, fun k hk => (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun a ha b hb => by
        rw [Real.coe_toNNReal _ hC, Real.dist_eq]
        exact (hlip (D k) (hk.trans (hD.id_le k))).1 a ha b hb).continuousOn⟩
    have hco : ContinuousOn u (closedBall x (r / 2)) :=
      (hconv _ hcb (isCompact_closedBall x _)).continuousOn hev.frequently
    exact (hco.continuousAt (closedBall_mem_nhds x (by linarith))).continuousWithinAt
  refine ⟨D, hD, u, ?_, hconv⟩
  exact isHarmonicR_of_tendsto (by omega) hΩ (fun k => hδ (D k)) (hδ0.comp hD.tendsto_atTop) (fun k => hh (D k))
    (fun K hKΩ hK => by
      obtain ⟨M, hM⟩ := hbd K hKΩ hK
      exact ⟨M, fun k => hM (D k)⟩) hcont hconv

end LaplacianGrowth.CompactnessMain
