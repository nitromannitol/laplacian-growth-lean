import LaplacianGrowth.Growth.ExternalDLA.ExercisesTailTri
import LaplacianGrowth.Growth.ExternalDLA.DiameterBound

/-!
# `x.triangular-dla`: the proof of `p.dla-diameter-from-boundary-bound` on `𝕋` (book pin `65beea4`)

Solution of `x.triangular-dla` (`chapter-solutions.tex`, lines 3809-3822), line 3813-3814: "Since each site of `𝕋` has
six neighbors at distance one, the proof applies with `2d` replaced by `6`" (the hint of the exercise, chapter line
1361: "Repeat the proof of the proposition with six neighbors per site"). The proof of the proposition
(`chapter-external-dla.tex`, lines 178-247) is written in the library for `ℤ^d`
(`Growth/ExternalDLA/DiameterBound.lean`);
this file repeats it on `𝕋`, lemma by lemma and step by step, with `2d` replaced by `6`, `zdNorm` by `triNorm`, the
neighbours in `ℤ^d` by the neighbours in `𝕋`, `zdRad` by `triRad`, `zdBall d` by `triBall` and the growth processes of
`ℤ^d` by those of `𝕋`. The lattice enters only through three facts on `𝕋`: a site has at most six neighbours
(`card_triNbrs_le`), neighbours are at distance one (`triNorm_le_of_adj`), and `|0| = 0` (`triNorm_zero`).
`half_le_floor` (line 229) is the library lemma. Line numbers below are lines of the proof of the proposition
(chapter lines 178-247, at `65beea4`).

* Lines 179-180: `N_k(t)` is `triRadialCount (X t ω) k`; `C_1 = max{1, 6J}`.
* Lines 189-192: `triBoundaryBeyond`, `mem_triBoundaryBeyond`, `card_triBoundaryBeyond_le` (at most `6 N_{k-1}(t)`
  sites, from `card_triNbrs_le` and `triNorm_le_of_adj`).
* Lines 192-194: `triNorm_le_one_add_triRad`, `tri_attachment_bound_le`.
* Line 195: `triRadialCount_insert`.
* Lines 195-200: `condExp_triRadialCount_succ_sub_le` (FILL as in the library: the sum over the boundary of the random
  set `X_t` taken on each event `{X_t = A}`).
* Lines 205-206: `integral_triRadialCount_succ_le` (FILL: `integrable_triRadialCount`).
* `eq:dla-radial-count` (lines 182-214): `integral_triRadialCount_le`, with `triRadialCount_X_zero` (lines 202-203) and
  `triRadialCount_one_le` (lines 203-204).
* `eq:dla-radial-tail` (lines 228-241): `tri_measure_not_subset_le_radialTail`.
* Lines 243-246: `measure_not_subset_triBall_le`; the proposition on `𝕋`: `tri_dla_diameter_bound`.
-/

open MeasureTheory
open scoped ProbabilityTheory

universe u

namespace LaplacianGrowth.ExternalDLA

/-! ### Sites beyond a radius (lines 179-195) -/

/-- `N_k`: the number of sites `x ∈ A` with `|x| ≥ k` (lines 179-180); the book's `N_k(t)` is
`triRadialCount (X t ω) k`. -/
noncomputable def triRadialCount (A : Finset (Fin 2 → ℤ)) (k : ℕ) : ℕ :=
  (A.filter fun x => (k : ℝ) ≤ triNorm x).card

/-- The boundary sites `z ∈ ∂A` with `|z| ≥ k` (lines 189-190), as a finset: they are neighbours of sites of `A`. -/
noncomputable def triBoundaryBeyond (A : Finset (Fin 2 → ℤ)) (k : ℕ) : Finset (Fin 2 → ℤ) :=
  (A.biUnion triNbrs).filter fun z => z ∉ A ∧ (k : ℝ) ≤ triNorm z

theorem mem_triBoundaryBeyond {A : Finset (Fin 2 → ℤ)} {k : ℕ} {z : Fin 2 → ℤ} :
    z ∈ triBoundaryBeyond A k ↔ z ∈ tri.outerBoundary (A : Set (Fin 2 → ℤ)) ∧ (k : ℝ) ≤ triNorm z := by
  simp only [triBoundaryBeyond, Finset.mem_filter, Finset.mem_biUnion, mem_triNbrs]
  constructor
  · rintro ⟨⟨x, hx, hxz⟩, hz, hk⟩
    exact ⟨⟨hz, x, hx, hxz⟩, hk⟩
  · rintro ⟨⟨hz, x, hx, hxz⟩, hk⟩
    exact ⟨⟨x, hx, hxz⟩, hz, hk⟩

/-- Lines 189-192: each boundary site `z` with `|z| ≥ k + 1` has a neighbour in `A` of norm at least `k`, so there are
at most `6 N_k` such sites (the book's `2d N_{k-1}`, `2d` replaced by `6`; the book's `k ≥ 2` is `k + 1` here).
-/
theorem card_triBoundaryBeyond_le (A : Finset (Fin 2 → ℤ)) (k : ℕ) :
    (triBoundaryBeyond A (k + 1)).card ≤ 6 * triRadialCount A k := by
  have hsub : triBoundaryBeyond A (k + 1) ⊆ (A.filter fun x => (k : ℝ) ≤ triNorm x).biUnion triNbrs := by
    intro z hz
    obtain ⟨⟨-, x, hx, hxz⟩, hk⟩ := mem_triBoundaryBeyond.1 hz
    refine Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, mem_triNbrs.2 hxz⟩
    have := triNorm_le_of_adj hxz
    push_cast at hk
    linarith
  calc (triBoundaryBeyond A (k + 1)).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ A.filter fun x => (k : ℝ) ≤ triNorm x, (triNbrs x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A.filter fun x => (k : ℝ) ≤ triNorm x, 6 := Finset.sum_le_sum fun x _ => card_triNbrs_le x
    _ = 6 * triRadialCount A k := by
      rw [Finset.sum_const, smul_eq_mul, triRadialCount, mul_comm]

/-- Line 193: a boundary site `z` of `A` satisfies `1 + rad(A) ≥ |z|` (FILL of the reason: `z` has a neighbour `x ∈ A`,
and `|z| ≤ |x| + 1 ≤ rad(A) + 1`). -/
theorem triNorm_le_one_add_triRad {A : Finset (Fin 2 → ℤ)} {z : Fin 2 → ℤ}
    (hz : z ∈ tri.outerBoundary (A : Set (Fin 2 → ℤ))) : triNorm z ≤ 1 + triRad A := by
  obtain ⟨-, x, hx, hxz⟩ := hz
  have h1 := triNorm_le_of_adj hxz
  have h2 := triNorm_le_triRad (Finset.mem_coe.1 hx)
  linarith

/-- Lines 192-194: a boundary site `z` with `|z| ≥ k ≥ 1` satisfies `1 + rad(A) ≥ |z| ≥ k`, so the bound
`J (1 + rad(A))^{-β}` of the hypothesis is at most `J k^{-β}`. -/
theorem tri_attachment_bound_le {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) {A : Finset (Fin 2 → ℤ)} {k : ℕ} (hk : 0 < k)
    {z : Fin 2 → ℤ} (hz : z ∈ triBoundaryBeyond A k) : J * (1 + triRad A) ^ (-β) ≤ J * (k : ℝ) ^ (-β) := by
  obtain ⟨hzA, hzk⟩ := mem_triBoundaryBeyond.1 hz
  have h1 : (k : ℝ) ≤ 1 + triRad A := hzk.trans (triNorm_le_one_add_triRad hzA)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 hk) h1 (by linarith)) hJ

/-- Line 195: `N_k(t+1) - N_k(t) = 1{|Z_{t+1}| ≥ k}`, for `X_{t+1} = X_t ∪ {Z_{t+1}}` with `Z_{t+1} ∉ X_t`. -/
theorem triRadialCount_insert {A : Finset (Fin 2 → ℤ)} {z : Fin 2 → ℤ} (hz : z ∉ A) (k : ℕ) :
    (triRadialCount (insert z A) k : ℝ) - triRadialCount A k = if (k : ℝ) ≤ triNorm z then 1 else 0 := by
  unfold triRadialCount
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hz (Finset.mem_filter.1 h').1)]
    push_cast
    ring
  · simp

/-! ### The growth process (lines 189-214) -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin 2 → ℤ)}
  {Z : ℕ → Ω → Fin 2 → ℤ} {β J : ℝ}

/-- Lines 202-203: `N_k(0) = 0` for `k ≥ 1`, since `X_0 = {0}`. -/
theorem triRadialCount_X_zero (h : IsTriGrowthProcess μ X Z) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    triRadialCount (X 0 ω) k = 0 := by
  have hk' : ¬ (k : ℝ) ≤ triNorm (0 : Fin 2 → ℤ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [triNorm_zero]
    linarith
  rw [triRadialCount, h.X_zero, Finset.filter_singleton, if_neg hk', Finset.card_empty]

/-- Lines 203-204: `N_1(t) ≤ t`, since `X_t` has `t + 1` sites, one of them the origin, of norm `0 < 1`. -/
theorem triRadialCount_one_le (h : IsTriGrowthProcess μ X Z) (t : ℕ) (ω : Ω) : triRadialCount (X t ω) 1 ≤ t := by
  have hsub : (X t ω).filter (fun x => ((1 : ℕ) : ℝ) ≤ triNorm x) ⊆ (X t ω).erase 0 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.2 ⟨?_, hx.1⟩
    rintro rfl
    have h0 := hx.2
    rw [triNorm_zero, Nat.cast_one] at h0
    linarith
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (h.zero_mem t ω), h.card] at this
  simpa [triRadialCount] using this

/-- FILL (the book takes expectations of `N_k(t)` without comment): `N_k(t)` is a random variable bounded by `t + 1`,
hence integrable. -/
theorem integrable_triRadialCount (h : IsTriGrowthProcess μ X Z) (t k : ℕ) :
    Integrable (fun ω => (triRadialCount (X t ω) k : ℝ)) μ := by
  haveI := h.isProbabilityMeasure
  refine Integrable.of_bound
    ((Measurable.of_discrete (f := fun A : Finset (Fin 2 → ℤ) => (triRadialCount A k : ℝ))).comp
      (h.measurable_X t)).aestronglyMeasurable (t + 1) (Filter.Eventually.of_forall fun ω => ?_)
  have : triRadialCount (X t ω) k ≤ t + 1 := (Finset.card_filter_le _ _).trans (h.card t ω).le
  rw [Real.norm_natCast]
  exact_mod_cast this

/-- Lines 189-200: for `k ≥ 1` (the book's `k + 1 ≥ 2`), almost surely
`E[N_{k+1}(t+1) - N_{k+1}(t) | 𝓕_t] ≤ C_1 (k+1)^{-β} N_k(t)`, with `C_1 = max{1, 6J}` (line 180, `2d` replaced by `6`).
By line 195 the increment is `1{|Z_{t+1}| ≥ k+1}`, the sum of `1{Z_{t+1} = z}` over the at most `6 N_k(t)` boundary
sites `z` with `|z| ≥ k + 1` (lines 189-192), each added with conditional probability at most `J (k+1)^{-β}`
(lines 192-194). FILL: the sum over the boundary sites of the random set `X_t` is taken on each `𝓕_t`-measurable event
`{X_t = A}`, with the pull-out property `condExp_indicator` and `condExp_finsetSum`. -/
theorem condExp_triRadialCount_succ_sub_le (h : IsTriGrowthProcess μ X Z) (hb : HasTriAttachmentBound μ X Z β J)
    (hβ : 0 ≤ β) (hJ : 0 ≤ J) (t k : ℕ) :
    μ[fun ω => (triRadialCount (X (t + 1) ω) (k + 1) : ℝ) - triRadialCount (X t ω) (k + 1) | growthSigma X t]
      ≤ᵐ[μ] fun ω => max 1 (6 * J) / ((k + 1 : ℕ) : ℝ) ^ β * triRadialCount (X t ω) k := by
  haveI := h.isProbabilityMeasure
  have hm : growthSigma X t ≤ ‹MeasurableSpace Ω› := growthSigma_le h.measurable_X t
  set Y : Ω → ℝ := fun ω => (triRadialCount (X (t + 1) ω) (k + 1) : ℝ) - triRadialCount (X t ω) (k + 1) with hYdef
  have hY : Integrable Y μ := (integrable_triRadialCount h _ _).sub (integrable_triRadialCount h _ _)
  have hP : ∀ z : Fin 2 → ℤ, Integrable ((Z (t + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) μ := fun z =>
    (integrable_const 1).indicator (h.measurable_Z t (measurableSet_singleton z))
  have hE : ∀ A : Finset (Fin 2 → ℤ), MeasurableSet[growthSigma X t] (X t ⁻¹' {A}) := fun A =>
    measurable_growthSigma X le_rfl (measurableSet_singleton A)
  -- on `{X_t = A}`, the increment is the sum of `1{Z_{t+1} = z}` over `z ∈ ∂A` with `|z| ≥ k + 1`
  have hkey : ∀ A : Finset (Fin 2 → ℤ), (X t ⁻¹' {A}).indicator Y =
      ∑ z ∈ triBoundaryBeyond A (k + 1), (X t ⁻¹' {A}).indicator ((Z (t + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) := by
    intro A
    funext ω
    rw [Finset.sum_apply]
    by_cases hω : ω ∈ X t ⁻¹' {A}
    · have hXA : X t ω = A := hω
      simp only [Set.indicator_of_mem hω]
      have hZ := h.Z_mem_outerBoundary t ω
      simp only [hYdef, h.X_succ t ω]
      rw [triRadialCount_insert hZ.1]
      rw [hXA] at hZ
      by_cases hZk : (((k + 1 : ℕ) : ℝ)) ≤ triNorm (Z (t + 1) ω)
      · rw [if_pos hZk]
        have hmem : Z (t + 1) ω ∈ triBoundaryBeyond A (k + 1) := mem_triBoundaryBeyond.2 ⟨hZ, hZk⟩
        rw [Finset.sum_eq_single_of_mem _ hmem fun z _ hz => Set.indicator_of_notMem
          (fun hz' => hz (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hz')).symm) _]
        exact (Set.indicator_of_mem (show ω ∈ Z (t + 1) ⁻¹' {Z (t + 1) ω} from rfl) fun _ => (1 : ℝ)).symm
      · rw [if_neg hZk]
        refine (Finset.sum_eq_zero fun z hz => Set.indicator_of_notMem (fun hz' => ?_) _).symm
        have hzZ : Z (t + 1) ω = z := Set.mem_singleton_iff.1 (Set.mem_preimage.1 hz')
        exact hZk (hzZ ▸ (mem_triBoundaryBeyond.1 hz).2)
    · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero]
  -- hence, on `{X_t = A}`, the conditional expectation of the increment is the sum of the conditional probabilities
  have hA : ∀ A : Finset (Fin 2 → ℤ), ∀ᵐ ω ∂μ, (X t ⁻¹' {A}).indicator (μ[Y | growthSigma X t]) ω =
      (X t ⁻¹' {A}).indicator (fun ω => ∑ z ∈ triBoundaryBeyond A (k + 1),
        (μ⟦Z (t + 1) ⁻¹' {z} | growthSigma X t⟧) ω) ω := by
    intro A
    have h1 : μ[(X t ⁻¹' {A}).indicator Y | growthSigma X t] =ᵐ[μ]
        (X t ⁻¹' {A}).indicator (μ[Y | growthSigma X t]) := condExp_indicator hY (hE A)
    have h2 : μ[(X t ⁻¹' {A}).indicator Y | growthSigma X t] =ᵐ[μ]
        ∑ z ∈ triBoundaryBeyond A (k + 1), μ[(X t ⁻¹' {A}).indicator
          ((Z (t + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) | growthSigma X t] := by
      rw [hkey A]
      exact condExp_finsetSum (fun z _ => (hP z).indicator (hm _ (hE A))) _
    have h3 : ∀ᵐ ω ∂μ, ∀ z ∈ triBoundaryBeyond A (k + 1), (μ[(X t ⁻¹' {A}).indicator
        ((Z (t + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) | growthSigma X t]) ω =
        (X t ⁻¹' {A}).indicator (μ⟦Z (t + 1) ⁻¹' {z} | growthSigma X t⟧) ω :=
      (Finset.eventually_all _).2 fun z _ => condExp_indicator (hP z) (hE A)
    filter_upwards [h1, h2, h3] with ω h1ω h2ω h3ω
    rw [← h1ω, h2ω, Finset.sum_apply, Finset.sum_congr rfl h3ω]
    by_cases hω : ω ∈ X t ⁻¹' {A}
    · simp only [Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero]
  -- summing the bounds of the hypothesis
  filter_upwards [ae_all_iff.2 hA, hb t] with ω hωA hωb
  have hmem : ω ∈ X t ⁻¹' {X t ω} := rfl
  have hω := hωA (X t ω)
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hω
  rw [hω]
  have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 k.succ_pos
  have hkβ : 0 < ((k + 1 : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos hk0 β
  calc ∑ z ∈ triBoundaryBeyond (X t ω) (k + 1), (μ⟦Z (t + 1) ⁻¹' {z} | growthSigma X t⟧) ω
      ≤ ∑ z ∈ triBoundaryBeyond (X t ω) (k + 1), J * ((k + 1 : ℕ) : ℝ) ^ (-β) :=
        Finset.sum_le_sum fun z hz =>
          (hωb z (mem_triBoundaryBeyond.1 hz).1).trans (tri_attachment_bound_le hβ hJ k.succ_pos hz)
    _ = ((triBoundaryBeyond (X t ω) (k + 1)).card : ℝ) * (J * ((k + 1 : ℕ) : ℝ) ^ (-β)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((6 * triRadialCount (X t ω) k : ℕ) : ℝ) * (J * ((k + 1 : ℕ) : ℝ) ^ (-β)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hJ (Real.rpow_nonneg hk0.le _))
      exact_mod_cast card_triBoundaryBeyond_le _ _
    _ = 6 * J / ((k + 1 : ℕ) : ℝ) ^ β * triRadialCount (X t ω) k := by
      rw [Real.rpow_neg hk0.le]
      push_cast
      field_simp
    _ ≤ max 1 (6 * J) / ((k + 1 : ℕ) : ℝ) ^ β * triRadialCount (X t ω) k := by
      gcongr
      exact le_max_right _ _

/-- Lines 205-206, "Taking expectations in the previous display" (the tower property `integral_condExp`):
`E N_{k+1}(t+1) ≤ E N_{k+1}(t) + C_1 (k+1)^{-β} E N_k(t)`. -/
theorem integral_triRadialCount_succ_le (h : IsTriGrowthProcess μ X Z) (hb : HasTriAttachmentBound μ X Z β J)
    (hβ : 0 ≤ β) (hJ : 0 ≤ J) (t k : ℕ) :
    ∫ ω, (triRadialCount (X (t + 1) ω) (k + 1) : ℝ) ∂μ ≤ ∫ ω, (triRadialCount (X t ω) (k + 1) : ℝ) ∂μ +
      max 1 (6 * J) / ((k + 1 : ℕ) : ℝ) ^ β * ∫ ω, (triRadialCount (X t ω) k : ℝ) ∂μ := by
  haveI := h.isProbabilityMeasure
  have hm : growthSigma X t ≤ ‹MeasurableSpace Ω› := growthSigma_le h.measurable_X t
  have h1 := integral_condExp (μ := μ)
    (f := fun ω => (triRadialCount (X (t + 1) ω) (k + 1) : ℝ) - triRadialCount (X t ω) (k + 1)) hm
  have h2 := integral_mono_ae integrable_condExp
    ((integrable_triRadialCount h t k).const_mul (max 1 (6 * J) / ((k + 1 : ℕ) : ℝ) ^ β))
    (condExp_triRadialCount_succ_sub_le h hb hβ hJ t k)
  rw [h1, integral_sub (integrable_triRadialCount h _ _) (integrable_triRadialCount h _ _), integral_const_mul] at h2
  linarith

/-- `eq:dla-radial-count` (lines 182-187), proved by induction on `t` (lines 202-214): for every `t ≥ 0` and `k ≥ 1`,
`E N_k(t) ≤ C_1^k (k!)^{-β} binom(t, k)`, with `C_1 = max{1, 6J}` (line 180) and `binom(t, k) = 0` for `k > t`. -/
theorem integral_triRadialCount_le (h : IsTriGrowthProcess μ X Z) (hb : HasTriAttachmentBound μ X Z β J) (hβ : 0 ≤ β)
    (hJ : 0 ≤ J) (t : ℕ) : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (triRadialCount (X t ω) k : ℝ) ∂μ ≤
        max 1 (6 * J) ^ k / ((k.factorial : ℕ) : ℝ) ^ β * (t.choose k : ℝ) := by
  haveI := h.isProbabilityMeasure
  have hC₁ : (1 : ℝ) ≤ max 1 (6 * J) := le_max_left _ _
  induction t with
  | zero =>
    -- lines 202-203: for `t = 0` both sides vanish
    intro k hk
    simp only [triRadialCount_X_zero h hk, Nat.cast_zero, integral_zero, Nat.choose_eq_zero_of_lt hk, mul_zero,
      le_refl]
  | succ t ih =>
    intro k hk
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · -- lines 203-204: for `k = 1`, `N_1(t) ≤ t ≤ C_1 t`
      obtain rfl : k = 1 := by omega
      have hb1 : ∫ ω, (triRadialCount (X (t + 1) ω) 1 : ℝ) ∂μ ≤ ∫ _ω, ((t + 1 : ℕ) : ℝ) ∂μ :=
        integral_mono (integrable_triRadialCount h _ _) (integrable_const _) fun ω => by
          exact Nat.cast_le.2 (triRadialCount_one_le h (t + 1) ω)
      simp only [integral_const, probReal_univ, one_smul] at hb1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, Real.one_rpow, div_one, Nat.choose_one_right]
      exact hb1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hC₁)
    · -- lines 204-214: the step, with Pascal's identity
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
      have h1 := integral_triRadialCount_succ_le h hb hβ hJ t (j + 1)
      have h2 := ih (j + 1 + 1) (by omega)
      have h3 := ih (j + 1) (by omega)
      have hF : (((j + 1 + 1).factorial : ℕ) : ℝ) ^ β =
          ((j + 1 + 1 : ℕ) : ℝ) ^ β * (((j + 1).factorial : ℕ) : ℝ) ^ β := by
        rw [Nat.factorial_succ (j + 1), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hpascal : ((t + 1).choose (j + 1 + 1) : ℝ) = (t.choose (j + 1 + 1) : ℝ) + (t.choose (j + 1) : ℝ) := by
        rw [Nat.choose_succ_succ' t (j + 1), Nat.cast_add]
        ring
      have hk0 : 0 < ((j + 1 + 1 : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
      have hf0 : 0 < (((j + 1).factorial : ℕ) : ℝ) ^ β :=
        Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) _
      have hC : 0 ≤ max 1 (6 * J) / ((j + 1 + 1 : ℕ) : ℝ) ^ β := div_nonneg (by linarith) hk0.le
      calc ∫ ω, (triRadialCount (X (t + 1) ω) (j + 1 + 1) : ℝ) ∂μ
          ≤ ∫ ω, (triRadialCount (X t ω) (j + 1 + 1) : ℝ) ∂μ +
              max 1 (6 * J) / ((j + 1 + 1 : ℕ) : ℝ) ^ β * ∫ ω, (triRadialCount (X t ω) (j + 1) : ℝ) ∂μ := h1
        _ ≤ max 1 (6 * J) ^ (j + 1 + 1) / (((j + 1 + 1).factorial : ℕ) : ℝ) ^ β * (t.choose (j + 1 + 1) : ℝ) +
              max 1 (6 * J) / ((j + 1 + 1 : ℕ) : ℝ) ^ β *
                (max 1 (6 * J) ^ (j + 1) / (((j + 1).factorial : ℕ) : ℝ) ^ β * (t.choose (j + 1) : ℝ)) :=
          add_le_add h2 (mul_le_mul_of_nonneg_left h3 hC)
        _ = max 1 (6 * J) ^ (j + 1 + 1) / (((j + 1 + 1).factorial : ℕ) : ℝ) ^ β *
              ((t + 1).choose (j + 1 + 1) : ℝ) := by
          rw [hpascal, hF]
          field_simp
          ring

end Process

/-! ### The tail (lines 228-246) -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin 2 → ℤ)}
  {Z : ℕ → Ω → Fin 2 → ℤ} {β J : ℝ}

/-- `eq:dla-radial-tail` (lines 228-241): for real `R ≥ 2` and `m = ⌊R⌋`, if `X_n ⊄ 𝕋 ∩ B(0, R)` then `N_m(n) ≥ 1`, so
by
Markov's inequality, `eq:dla-radial-count`, `binom(n, m) ≤ n^m/m!` and `m! ≥ (m/e)^m` (from `e^m ≥ m^m/m!`),
`P{X_n ⊄ 𝕋 ∩ B(0, R)} ≤ E N_m(n) ≤ C_1^m n^m / (m!)^{1+β} ≤ ((2e)^{1+β} C_1 n / R^{1+β})^m`, using `m ≥ R/2` in the last
step. -/
theorem tri_measure_not_subset_le_radialTail (h : IsTriGrowthProcess μ X Z) (hb : HasTriAttachmentBound μ X Z β J)
    (hβ : 0 ≤ β) (hJ : 0 ≤ J) (n : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤
      ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n / R ^ (1 + β)) ^ ⌊R⌋₊ := by
  haveI := h.isProbabilityMeasure
  have hmR : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRm : R / 2 ≤ (⌊R⌋₊ : ℝ) := half_le_floor hR
  have hm1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hC₁ : (0 : ℝ) < max 1 (6 * J) := zero_lt_one.trans_le (le_max_left _ _)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hR0 : 0 < R := by linarith
  -- lines 229-230: if `X_n ⊄ 𝕋 ∩ B(0, R)` then `N_m(n) ≥ 1`
  have hsub : {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)} ⊆
      {ω | (1 : ℝ) ≤ triRadialCount (X n ω) ⌊R⌋₊} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.not_subset] at hω
    obtain ⟨x, hx, hxR⟩ := hω
    simp only [triBall, Set.mem_setOf_eq, not_lt] at hxR
    have : 0 < triRadialCount (X n ω) ⌊R⌋₊ :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hx, hmR.trans hxR⟩⟩
    simp only [Set.mem_setOf_eq]
    exact_mod_cast this
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Nat.cast_nonneg _ : (0 : ℝ) ≤ triRadialCount (X n ω) ⌊R⌋₊))
    (integrable_triRadialCount h n ⌊R⌋₊) 1
  rw [one_mul, measureReal_def] at hmarkov
  have hP : (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤
      ∫ ω, (triRadialCount (X n ω) ⌊R⌋₊ : ℝ) ∂μ :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans hmarkov
  -- `eq:dla-radial-count` and `binom(n, m) ≤ n^m/m!`
  have hcount := integral_triRadialCount_le h hb hβ hJ n ⌊R⌋₊ hm1
  have hchoose : (n.choose ⌊R⌋₊ : ℝ) ≤ (n : ℝ) ^ ⌊R⌋₊ / ((⌊R⌋₊.factorial : ℕ) : ℝ) := Nat.choose_le_pow_div _ _
  -- `m! ≥ (m/e)^m ≥ (R/2e)^m`, from `e^m ≥ m^m/m!` and `m ≥ R/2`
  have hF0 : (0 : ℝ) < ((⌊R⌋₊.factorial : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfact : (R / (2 * Real.exp 1)) ^ ⌊R⌋₊ ≤ ((⌊R⌋₊.factorial : ℕ) : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (⌊R⌋₊ : ℝ) (Nat.cast_nonneg _) ⌊R⌋₊
    rw [← Real.exp_one_pow, div_le_iff₀ hF0] at h1
    calc (R / (2 * Real.exp 1)) ^ ⌊R⌋₊ ≤ ((⌊R⌋₊ : ℝ) / Real.exp 1) ^ ⌊R⌋₊ := by
          refine pow_le_pow_left₀ (div_nonneg hR0.le (by positivity)) ?_ _
          rw [div_le_div_iff₀ (by positivity) he]
          nlinarith
      _ ≤ ((⌊R⌋₊.factorial : ℕ) : ℝ) := by
          rw [div_pow, div_le_iff₀ (pow_pos he _)]
          linarith
  have hq : 0 ≤ 1 + β := by linarith
  have hbase : 0 < R / (2 * Real.exp 1) := div_pos hR0 (by positivity)
  have hfactq : ((R / (2 * Real.exp 1)) ^ (1 + β)) ^ ⌊R⌋₊ ≤ ((⌊R⌋₊.factorial : ℕ) : ℝ) ^ (1 + β) := by
    rw [← Real.rpow_mul_natCast hbase.le, mul_comm (1 + β), Real.rpow_natCast_mul hbase.le]
    exact Real.rpow_le_rpow (pow_nonneg hbase.le _) hfact hq
  have hden : 0 < (R / (2 * Real.exp 1)) ^ (1 + β) := Real.rpow_pos_of_pos hbase _
  calc (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal
      ≤ ∫ ω, (triRadialCount (X n ω) ⌊R⌋₊ : ℝ) ∂μ := hP
    _ ≤ max 1 (6 * J) ^ ⌊R⌋₊ / ((⌊R⌋₊.factorial : ℕ) : ℝ) ^ β * (n.choose ⌊R⌋₊ : ℝ) := hcount
    _ ≤ max 1 (6 * J) ^ ⌊R⌋₊ / ((⌊R⌋₊.factorial : ℕ) : ℝ) ^ β *
          ((n : ℝ) ^ ⌊R⌋₊ / ((⌊R⌋₊.factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hchoose (div_nonneg (pow_nonneg hC₁.le _) (Real.rpow_nonneg hF0.le _))
    _ = max 1 (6 * J) ^ ⌊R⌋₊ * (n : ℝ) ^ ⌊R⌋₊ / ((⌊R⌋₊.factorial : ℕ) : ℝ) ^ (1 + β) := by
        rw [Real.rpow_add hF0, Real.rpow_one]
        field_simp
    _ ≤ max 1 (6 * J) ^ ⌊R⌋₊ * (n : ℝ) ^ ⌊R⌋₊ / ((R / (2 * Real.exp 1)) ^ (1 + β)) ^ ⌊R⌋₊ :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hC₁.le _) (pow_nonneg (Nat.cast_nonneg _) _))
          (pow_pos hden _) hfactq
    _ = ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n / R ^ (1 + β)) ^ ⌊R⌋₊ := by
        rw [Real.div_rpow hR0.le (by positivity), ← mul_pow, ← div_pow]
        congr 1
        have : 0 < R ^ (1 + β) := Real.rpow_pos_of_pos hR0 _
        have : 0 < (2 * Real.exp 1) ^ (1 + β) := Real.rpow_pos_of_pos (by positivity) _
        field_simp

/-- Lines 243-246: if `C_0 ≥ 2` and `C_0^{1+β} ≥ e (2e)^{1+β} C_1`, then for `n ≥ 1` and `R ≥ C_0 n^{1/(1+β)}` the
base in `eq:dla-radial-tail` is at most `e^{-1}`, so `P{X_n ⊄ 𝕋 ∩ B(0, R)} ≤ e^{-m} ≤ e^{-R/2}`: the proposition with
`C = 1` and `c = 1/2`. FILL: `n^{1/(1+β)} ≥ 1`, so `R ≥ C_0 ≥ 2` and `eq:dla-radial-tail` applies. -/
theorem measure_not_subset_triBall_le (h : IsTriGrowthProcess μ X Z) (hb : HasTriAttachmentBound μ X Z β J)
    (hβ : 0 < β) (hJ : 0 ≤ J) {C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    (hC₀' : Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) ≤ C₀ ^ (1 + β)) {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : C₀ * (n : ℝ) ^ (1 / (1 + β)) ≤ R) :
    (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤ 1 * Real.exp (-(1 / 2 * R)) := by
  have hq : 0 < 1 + β := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ (n : ℝ) ^ (1 / (1 + β)) := Real.one_le_rpow hn1 (by positivity)
  have hR2 : 2 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  have hC₁ : (0 : ℝ) < max 1 (6 * J) := zero_lt_one.trans_le (le_max_left _ _)
  -- `R^{1+β} ≥ C_0^{1+β} n`
  have hRq : C₀ ^ (1 + β) * n ≤ R ^ (1 + β) := by
    have := Real.rpow_le_rpow (by positivity) hR hq.le
    rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hq.ne', Real.rpow_one] at this
  -- the base is at most `e^{-1}`
  have hRq0 : 0 < R ^ (1 + β) := Real.rpow_pos_of_pos hR0 _
  have hb0 : 0 ≤ (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n / R ^ (1 + β) := by positivity
  have hb1 : (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n / R ^ (1 + β) ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hRq0]
    have h1 : Real.exp 1 * ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n) ≤ R ^ (1 + β) :=
      calc Real.exp 1 * ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n)
          = (Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J)) * n := by ring
        _ ≤ C₀ ^ (1 + β) * n := mul_le_mul_of_nonneg_right hC₀' (Nat.cast_nonneg n)
        _ ≤ R ^ (1 + β) := hRq
    calc (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n
        = Real.exp (-1) * (Real.exp 1 * ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n)) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp (-1) * R ^ (1 + β) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hRm : R / 2 ≤ (⌊R⌋₊ : ℝ) := half_le_floor hR2
  calc (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal
      ≤ ((2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) * n / R ^ (1 + β)) ^ ⌊R⌋₊ :=
        tri_measure_not_subset_le_radialTail h hb hβ.le hJ n hR2
    _ ≤ Real.exp (-1) ^ ⌊R⌋₊ := pow_le_pow_left₀ hb0 hb1 _
    _ = Real.exp (-(⌊R⌋₊ : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ 1 * Real.exp (-(1 / 2 * R)) := by
        rw [one_mul]
        exact Real.exp_le_exp.2 (by linarith)

end Process

/-- `p.dla-diameter-from-boundary-bound` (lines 151-172) on `𝕋`, its proof repeated with `2d` replaced by `6`: for
`β > 0` and `0 < J < ∞` there are `C_0, C, c > 0`, depending only on `β, J`, such that every nearest-neighbour growth
process on `𝕋` with `P{Z_{n+1} = z | 𝓕_n} ≤ J (1 + rad(X_n))^{-β}` for all `n ≥ 0` and `z ∈ ∂X_n` satisfies
`P{X_n ⊄ 𝕋 ∩ B(0, R)} ≤ C exp(-cR)` for every `n ≥ 1` and every `R ≥ C_0 n^{1/(1+β)}`. Proof lines 243-246 with
`C = 1`, `c = 1/2` and `C_0 = max{2, (e (2e)^{1+β} C_1)^{1/(1+β)}}`, `C_1 = max{1, 6J}` (FILL: a choice of the
`C_0 ≥ 2` with `C_0^{1+β} ≥ e (2e)^{1+β} C_1`). -/
theorem tri_dla_diameter_bound {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ)) (Z : ℕ → Ω → Fin 2 → ℤ),
        IsTriGrowthProcess μ X Z → HasTriAttachmentBound μ X Z β J →
          ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (1 / (1 + β)) ≤ R →
            (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤ C * Real.exp (-(c * R)) := by
  have hq : 0 < 1 + β := by linarith
  have hK : 0 ≤ Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J) :=
    mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  refine ⟨max 2 ((Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J)) ^ (1 / (1 + β))), 1, 1 / 2,
    lt_of_lt_of_le two_pos (le_max_left _ _), one_pos, by norm_num, ?_⟩
  intro Ω _ μ X Z h hb n hn R hR
  refine measure_not_subset_triBall_le h hb hβ hJ.le (le_max_left _ _) ?_ hn hR
  calc Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J)
      = ((Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J)) ^ (1 / (1 + β))) ^ (1 + β) := by
        rw [← Real.rpow_mul hK, one_div_mul_cancel hq.ne', Real.rpow_one]
    _ ≤ (max 2 ((Real.exp 1 * (2 * Real.exp 1) ^ (1 + β) * max 1 (6 * J)) ^ (1 / (1 + β)))) ^ (1 + β) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hK _) (le_max_right _ _) hq.le

/-- `x.triangular-dla` (chapter lines 1335-1362, solution lines 3809-3822), in both readings of its assumptions:
(i) every growth process on `𝕋` with `P{Z_{n+1} = z | 𝓕_n} ≤ J (1 + rad(X_n))^{-1/2}`, and (ii) external DLA on `𝕋`
driven by any `H` with `H(∂A)(z) ≤ J (1 + rad(A))^{-1/2}` for every finite connected `A ∋ 0` and `z ∈ ∂A`, satisfy
`P{X_n ⊄ 𝕋 ∩ B(0, R)} ≤ C exp(-cR)` for `n ≥ 1` and `R ≥ C_0 n^{2/3}`. Solution lines 3810-3812: (ii) reduces to (i)
since each cluster is connected and contains `0` (`IsTriExternalDLA.hasTriAttachmentBound`), the hypothesis of the
proposition with `β = 1/2`; lines 3813-3814: the proof of the proposition with `2d` replaced by `6`
(`tri_dla_diameter_bound`); lines 3814-3821: `C_0 ≥ 2` with `C_0^{3/2} ≥ e (2e)^{3/2} max{1, 6J}`, `C = 1`, `c = 1/2`,
since `1/(1 + 1/2) = 2/3`. -/
theorem triangular_dla {J : ℝ} (hJ : 0 < J) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
          (Z : ℕ → Ω → Fin 2 → ℤ),
          IsTriGrowthProcess μ X Z → HasTriAttachmentBound μ X Z (1 / 2) J →
            ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ R →
              (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤ C * Real.exp (-(c * R))) ∧
      ∀ H : Set (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ,
        (∀ A : Finset (Fin 2 → ℤ), IsTriConnected (A : Set (Fin 2 → ℤ)) → (0 : Fin 2 → ℤ) ∈ A →
          ∀ z ∈ tri.outerBoundary (A : Set (Fin 2 → ℤ)),
            H (tri.outerBoundary (A : Set (Fin 2 → ℤ))) z ≤ J * (1 + triRad A) ^ (-(1 / 2 : ℝ))) →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
          (Z : ℕ → Ω → Fin 2 → ℤ), IsTriExternalDLA H μ X Z →
            ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ R →
              (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ triBall R)}).toReal ≤ C * Real.exp (-(c * R)) := by
  obtain ⟨C₀, C, c, hC₀, hC, hc, hb⟩ := tri_dla_diameter_bound.{u} (β := 1 / 2) (by norm_num) hJ
  have hexp : (1 / (1 + 1 / 2) : ℝ) = 2 / 3 := by norm_num
  refine ⟨C₀, C, c, hC₀, hC, hc, fun Ω _ μ X Z h hbd n hn R hR => hb Ω μ X Z h hbd n hn R (by rwa [hexp]), ?_⟩
  intro H hH Ω _ μ X Z h n hn R hR
  exact hb Ω μ X Z h.toIsTriGrowthProcess (h.hasTriAttachmentBound hH) n hn R (by rwa [hexp])

end LaplacianGrowth.ExternalDLA
