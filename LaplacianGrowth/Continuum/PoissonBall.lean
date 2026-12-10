import LaplacianGrowth.Continuum.Poisson
import LaplacianGrowth.Continuum.DirichletUniqueness

/-!
# `c.poisson-ball`: the Dirichlet problem on every ball, and `d.ballaverage`
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Corollary `c.poisson-ball` (lines 549-554): for `B = 𝔹(x₀, r)` and `F ∈ C(∂B)` there is a unique continuous `h : B̄ → ℝ`
that is harmonic in `B` and equals `F` on `∂B`; it satisfies `h(x₀) = ⨍_{∂B} F dS`, and if `B = 𝔹(0, 1)`, `h` is the Poisson
integral of `F` in `B`. Definition `d.ballaverage` (line 17): the average over the open ball is
`(ω_d r^d)⁻¹ ∫_{𝔹(x, r)} u`.

The proof is the book's (line 553), in the book's order. Map of the Lean names to the book (FILL = a step the book leaves to
the reader):

* Line 17, `d.ballaverage`: `setAverage_ball_eq`, the identification of Mathlib's average `⨍` over the open ball with the book's
  formula (`MinimumPrinciple.volume_real_ball`, `MeasureTheory.setAverage_eq`).
* Line 553, "Uniqueness follows from the minimum principle, as noted at the beginning of this section" (line 440): the library's
  `eq_of_isMVHarmonicOn_of_eq_on_sphere` (`Continuum/DirichletUniqueness.lean`), used directly on the ball `𝔹(x₀, r)`.
* Line 553, "If `B = 𝔹(0, 1)`, let `h` be the Poisson integral of `F`, extended to `∂B` by `h = F`":
  `poissonExtension`.
  - "By Theorem `t.poisson`, `h` is harmonic in `B`": `isMVHarmonicOn_poissonExtension`. FILL: harmonicity depends only on
    the values in `B` (`isMVHarmonicOn_congr`, the mean value property on an open set).
  - "and `h(x) → F(y₀)` as `x → y₀` for every `y₀ ∈ ∂B`, so `h` is continuous on `B̄`": `continuousOn_poissonExtension`.
    FILL: `C²` in `B` (`t.poisson`'s `IsHarmonicR`) gives continuity at the points of `B`; at `y₀ ∈ ∂B` the two limits
    (`tendsto_poissonIntegral` within `B`, continuity of `F` on `∂B` within `∂B`) combine on `B̄ = B ∪ ∂B`.
    FILL: a function continuous on the compact sphere is integrable for the finite measure `S` (`integrable_restrict`).
  - "`h(0) = ⨍_{∂B} F dS` since `P(0, y) = 1`": `poissonExtension_zero`.
* Line 553, "For a general ball, apply this to `y ↦ F(x₀ + r y)` and change variables back": `exists_dirichlet_ball`.
  - FILL: harmonicity under `x ↦ (x - x₀)/r`, `isHarmonicR_comp_affine` (the chain rule for the iterated derivative and
    `Δ(H((· - x₀)/r)) = r⁻² (ΔH)((· - x₀)/r)`), and the equivalence `isMVHarmonicOn_iff_isHarmonicR` of line 375.
  - FILL: `x ↦ (x - x₀)/r` maps `𝔹̄(x₀, r)`, `𝔹(x₀, r)` and `∂𝔹(x₀, r)` onto the corresponding sets for `(0, 1)`
    (`norm_inv_smul_sub`), and `y ↦ x₀ + r y` maps `∂𝔹(0, 1)` to `∂𝔹(x₀, r)`, so `y ↦ F(x₀ + r y)` is continuous on `∂𝔹(0, 1)`.
  - The identity `sphereAvg F x₀ r = ⨍ F(x₀ + r y) dS(y)` is the definition of `sphereAvg`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.PoissonBall

open LaplacianGrowth.Continuum.Poisson

variable {d : ℕ}

/-! ### `d.ballaverage` (line 17) -/

/-- `d.ballaverage` (65beea4 line 17): the average `⨍_{𝔹(x, r)} u` over the open ball is `(ω_d r^d)⁻¹ ∫_{𝔹(x, r)} u`, for
`r > 0` (identification of the definition: the volume of the ball is `ω_d r^d`, `volume_real_ball`). -/
theorem setAverage_ball_eq (hd : 1 ≤ d) (u : EucSpace d → ℝ) (x : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, u y = (unitBallVolume d * r ^ d)⁻¹ * ∫ y in ball x r, u y := by
  rw [setAverage_eq, volume_real_ball hd x hr.le, smul_eq_mul]

/-! ### Harmonicity depends only on the values in the open set -/

/-- FILL (line 553, "by Theorem `t.poisson`, `h` is harmonic in `B`"): if `u` is harmonic (mean value property) on an open set
`Ω` and `v = u` on `Ω`, then `v` is harmonic on `Ω`; only the values in `Ω` enter the mean value property. -/
theorem isMVHarmonicOn_congr {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u v : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn Ω u) (huv : EqOn u v Ω) : IsMVHarmonicOn Ω v := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hu x hx
  have hWo : IsOpen (interior U ∩ Ω) := isOpen_interior.inter hΩ
  refine ⟨interior U ∩ Ω, inter_mem (interior_mem_nhds.2 hU) (hΩ.mem_nhds hx), ?_, ?_⟩
  · exact (hint.mono_set (inter_subset_left.trans interior_subset)).congr_fun (fun z hz => huv hz.2)
      hWo.measurableSet
  · intro y r hr hsub
    have hyW := hsub (mem_ball_self hr)
    have hsubU : ball y r ⊆ U := hsub.trans (inter_subset_left.trans interior_subset)
    have hsubΩ : ball y r ⊆ Ω := hsub.trans inter_subset_right
    rw [← huv hyW.2, hmv y r hr hsubU]
    exact setAverage_congr_fun measurableSet_ball (Filter.Eventually.of_forall fun z hz => huv (hsubΩ hz))

/-! ### The change of variables `x ↦ (x - x₀)/r` -/

/-- FILL (line 553, "change variables back"): `‖(x - x₀)/r‖ = ‖x - x₀‖/r` for `r > 0`. -/
theorem norm_inv_smul_sub (x₀ x : EucSpace d) {r : ℝ} (hr : 0 < r) : ‖r⁻¹ • (x - x₀)‖ = r⁻¹ * ‖x - x₀‖ := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]

/-- FILL (line 553): `x ↦ (x - x₀)/r` maps `𝔹(x₀, r)` into `𝔹(0, 1)`. -/
theorem inv_smul_sub_mem_ball {x₀ x : EucSpace d} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball x₀ r) :
    r⁻¹ • (x - x₀) ∈ ball (0 : EucSpace d) 1 := by
  rw [mem_ball_zero_iff, norm_inv_smul_sub x₀ x hr, inv_mul_lt_iff₀ hr, mul_one]
  exact mem_ball_iff_norm.1 hx

/-- FILL (line 553): `x ↦ (x - x₀)/r` maps `𝔹̄(x₀, r)` into `𝔹̄(0, 1)`. -/
theorem inv_smul_sub_mem_closedBall {x₀ x : EucSpace d} {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall x₀ r) :
    r⁻¹ • (x - x₀) ∈ closedBall (0 : EucSpace d) 1 := by
  rw [mem_closedBall_zero_iff, norm_inv_smul_sub x₀ x hr, inv_mul_le_iff₀ hr, mul_one]
  exact mem_closedBall_iff_norm.1 hx

/-- FILL (line 553): `x ↦ (x - x₀)/r` maps `∂𝔹(x₀, r)` into `∂𝔹(0, 1)`. -/
theorem inv_smul_sub_mem_sphere {x₀ x : EucSpace d} {r : ℝ} (hr : 0 < r) (hx : x ∈ sphere x₀ r) :
    r⁻¹ • (x - x₀) ∈ sphere (0 : EucSpace d) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_inv_smul_sub x₀ x hr, mem_sphere_iff_norm.1 hx, inv_mul_cancel₀ hr.ne']

/-- FILL (line 553): `y ↦ x₀ + r y` maps `∂𝔹(0, 1)` into `∂𝔹(x₀, r)`. -/
theorem mapsTo_add_smul_sphere (x₀ : EucSpace d) {r : ℝ} (hr : 0 < r) :
    MapsTo (fun z : EucSpace d => x₀ + r • z) (sphere 0 1) (sphere x₀ r) := by
  intro z hz
  rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.1 hz, mul_one]

/-- FILL (line 553, "change variables back"): harmonicity under `x ↦ (x - x₀)/r`. If `H` is `C²` with `ΔH = 0` in `𝔹(0, 1)`, then
`x ↦ H((x - x₀)/r)` is `C²` with vanishing Laplacian in `𝔹(x₀, r)`: `Δ(H((· - x₀)/r))(x) = r⁻² (ΔH)((x - x₀)/r)`, by the
chain rule for the iterated derivative (the composition with the linear map `z ↦ r⁻¹ z` on the open set
`{z : r⁻¹ z ∈ 𝔹(0, 1)}`, and the translation invariance of the iterated derivative). -/
theorem isHarmonicR_comp_affine (x₀ : EucSpace d) {r : ℝ} (hr : 0 < r) {H : EucSpace d → ℝ}
    (hH : IsHarmonicR d (ball (0 : EucSpace d) 1) H) :
    IsHarmonicR d (ball x₀ r) (fun x => H (r⁻¹ • (x - x₀))) := by
  set g : EucSpace d →L[ℝ] EucSpace d := r⁻¹ • ContinuousLinearMap.id ℝ (EucSpace d) with hg
  have hgapp : ∀ z, g z = r⁻¹ • z := fun z => rfl
  have hmaps : ∀ x ∈ ball x₀ r, g (x - x₀) ∈ ball (0 : EucSpace d) 1 := fun x hx => by
    rw [hgapp]
    exact inv_smul_sub_mem_ball hr hx
  have hopen : IsOpen (g ⁻¹' ball (0 : EucSpace d) 1) := isOpen_ball.preimage g.continuous
  have hcomp : ContDiff ℝ 2 (fun x : EucSpace d => r⁻¹ • (x - x₀)) :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  refine ⟨hH.1.comp hcomp.contDiffOn (fun x hx => inv_smul_sub_mem_ball hr hx), fun x hx => ?_⟩
  have key : ∀ m : Fin 2 → EucSpace d,
      iteratedFDeriv ℝ 2 (fun z => H (r⁻¹ • (z - x₀))) x m =
        (r⁻¹) ^ 2 * iteratedFDeriv ℝ 2 H (r⁻¹ • (x - x₀)) m := by
    intro m
    have h1 : (fun z => H (r⁻¹ • (z - x₀))) = fun z => (H ∘ g) (z - x₀) := rfl
    rw [h1, iteratedFDeriv_comp_sub (f := H ∘ g) 2 x₀ x]
    have hw : x - x₀ ∈ g ⁻¹' ball (0 : EucSpace d) 1 := hmaps x hx
    rw [← iteratedFDerivWithin_of_isOpen 2 hopen hw,
      g.iteratedFDerivWithin_comp_right hH.1 isOpen_ball.uniqueDiffOn hopen.uniqueDiffOn (hmaps x hx) le_rfl,
      iteratedFDerivWithin_of_isOpen 2 isOpen_ball (hmaps x hx)]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have := (iteratedFDeriv ℝ 2 H (g (x - x₀))).map_smul_univ (fun _ => r⁻¹) m
    simp only [hgapp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this ⊢
    rw [this]
  unfold euclLaplacian
  simp only [key, ← Finset.mul_sum]
  have h0 := hH.2 (r⁻¹ • (x - x₀)) (inv_smul_sub_mem_ball hr hx)
  unfold euclLaplacian at h0
  rw [h0, mul_zero]

/-! ### The unit ball: the Poisson integral extended by `F` -/

/-- A function continuous on the sphere `∂𝔹(0, 1)` is integrable on it for the surface measure (the sphere is compact and `S`
is finite). FILL (line 553). -/
theorem integrable_restrict {G : EucSpace d → ℝ} (hG : ContinuousOn G (sphere (0 : EucSpace d) 1)) :
    Integrable (fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) (unitSphereMeasure d) :=
  hG.restrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Poisson integral of `G|_{∂B}` in `B = 𝔹(0, 1)`, extended to `∂B` by `G` (line 553, "let `h` be the Poisson integral of
`F`, extended to `∂B` by `h = F`"); outside `B̄` it is `G`, which does not matter. -/
noncomputable def poissonExtension (G : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  if ‖x‖ < 1 then poissonIntegral (fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) x else G x

theorem poissonExtension_of_norm_lt (G : EucSpace d → ℝ) {x : EucSpace d} (hx : ‖x‖ < 1) :
    poissonExtension G x = poissonIntegral (fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) x :=
  if_pos hx

theorem poissonExtension_of_norm_eq (G : EucSpace d → ℝ) {x : EucSpace d} (hx : ‖x‖ = 1) :
    poissonExtension G x = G x :=
  if_neg hx.not_lt

/-- Line 553, "By Theorem `t.poisson`, `h` is harmonic in `B`". -/
theorem isMVHarmonicOn_poissonExtension (hd : 1 ≤ d) {G : EucSpace d → ℝ}
    (hG : ContinuousOn G (sphere (0 : EucSpace d) 1)) : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (poissonExtension G) :=
  isMVHarmonicOn_congr isOpen_ball (isMVHarmonicOn_poissonIntegral hd (integrable_restrict hG))
    fun _ hz => (poissonExtension_of_norm_lt G (mem_ball_zero_iff.1 hz)).symm

/-- Line 553, "and `h(x) → F(y₀)` as `x → y₀` for every `y₀ ∈ ∂B`, so `h` is continuous on `B̄`". -/
theorem continuousOn_poissonExtension (hd : 1 ≤ d) {G : EucSpace d → ℝ}
    (hG : ContinuousOn G (sphere (0 : EucSpace d) 1)) : ContinuousOn (poissonExtension G) (closedBall (0 : EucSpace d) 1) := by
  intro x hx
  have hF₁ := integrable_restrict hG
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
  · have hxb : x ∈ ball (0 : EucSpace d) 1 := mem_ball_zero_iff.2 hlt
    have hcont : ContinuousAt (poissonIntegral fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) x :=
      (isHarmonicR_poissonIntegral hF₁).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hxb)
    have hev : poissonIntegral (fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) =ᶠ[𝓝 x] poissonExtension G := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with z hz
      exact (poissonExtension_of_norm_lt G (mem_ball_zero_iff.1 hz)).symm
    exact (hcont.congr hev).continuousWithinAt
  · have hxs : x ∈ sphere (0 : EucSpace d) 1 := mem_sphere_zero_iff_norm.2 heq
    have hy₀ : ContinuousAt (fun y : sphere (0 : EucSpace d) 1 => G (y : EucSpace d)) ⟨x, hxs⟩ :=
      hG.restrict.continuousAt
    unfold ContinuousWithinAt
    rw [← ball_union_sphere, nhdsWithin_union, tendsto_sup, poissonExtension_of_norm_eq G heq]
    refine ⟨?_, ?_⟩
    · have h := tendsto_poissonIntegral hd hF₁ hy₀
      refine Tendsto.congr' ?_ h
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (poissonExtension_of_norm_lt G (mem_ball_zero_iff.1 hz)).symm
    · have h := (hG x hxs).tendsto
      refine Tendsto.congr' ?_ h
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (poissonExtension_of_norm_eq G (mem_sphere_zero_iff_norm.1 hz)).symm

/-- Line 553, "`h(0) = ⨍_{∂B} F dS` since `P(0, y) = 1`". -/
theorem poissonExtension_zero {G : EucSpace d → ℝ} :
    poissonExtension G 0 = ⨍ y, G (y : EucSpace d) ∂unitSphereMeasure d := by
  rw [poissonExtension_of_norm_lt G (by simp)]
  refine average_congr (Filter.Eventually.of_forall fun y => ?_)
  show poissonKernel 0 (y : EucSpace d) * G (y : EucSpace d) = G (y : EucSpace d)
  rw [poissonKernel_zero_left (mem_sphere_zero_iff_norm.1 y.2), one_mul]

/-! ### A general ball -/

/-- `c.poisson-ball`, existence (65beea4 lines 549-554, line 553): for `F` continuous on `∂𝔹(x₀, r)` there is `h`, continuous on
`𝔹̄(x₀, r)`, harmonic in `𝔹(x₀, r)`, equal to `F` on `∂𝔹(x₀, r)`, with `h(x₀) = ⨍ F(x₀ + r y) dS(y) = sphereAvg F x₀ r`, and
`h` is the Poisson integral of `F` when `B = 𝔹(0, 1)`. It is `h(x) = H((x - x₀)/r)`, where `H` is the Poisson integral of
`y ↦ F(x₀ + r y)` extended by that function. -/
theorem exists_dirichlet_ball (hd : 1 ≤ d) (x₀ : EucSpace d) {r : ℝ} (hr : 0 < r) {F : EucSpace d → ℝ}
    (hF : ContinuousOn F (sphere x₀ r)) :
    ∃ h : EucSpace d → ℝ, ContinuousOn h (closedBall x₀ r) ∧ IsMVHarmonicOn (ball x₀ r) h ∧
      (∀ y ∈ sphere x₀ r, h y = F y) ∧ h x₀ = sphereAvg F x₀ r ∧
      (x₀ = 0 → r = 1 → ∀ x ∈ ball (0 : EucSpace d) 1,
        h x = ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d) := by
  set G : EucSpace d → ℝ := fun z => F (x₀ + r • z) with hGdef
  have hfc : Continuous (fun z : EucSpace d => x₀ + r • z) :=
    continuous_const.add (continuous_id.const_smul r)
  have hG : ContinuousOn G (sphere (0 : EucSpace d) 1) :=
    hF.comp hfc.continuousOn (mapsTo_add_smul_sphere x₀ hr)
  have hcont : Continuous (fun x : EucSpace d => r⁻¹ • (x - x₀)) :=
    (continuous_id.sub continuous_const).const_smul r⁻¹
  refine ⟨fun x => poissonExtension G (r⁻¹ • (x - x₀)), ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_poissonExtension hd hG).comp hcont.continuousOn fun x hx => inv_smul_sub_mem_closedBall hr hx
  · have hH := (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).1 (isMVHarmonicOn_poissonExtension hd hG)
    exact (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2 (isHarmonicR_comp_affine x₀ hr hH)
  · intro y hy
    have hy1 := mem_sphere_zero_iff_norm.1 (inv_smul_sub_mem_sphere hr hy)
    show poissonExtension G (r⁻¹ • (y - x₀)) = F y
    rw [poissonExtension_of_norm_eq G hy1]
    simp only [hGdef, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  · show poissonExtension G (r⁻¹ • (x₀ - x₀)) = ⨍ y, F (x₀ + r • (y : EucSpace d)) ∂unitSphereMeasure d
    rw [sub_self, smul_zero, poissonExtension_zero]
  · intro hx₀ hr1 x hx
    subst hx₀ hr1
    simp only [inv_one, one_smul, sub_zero]
    rw [poissonExtension_of_norm_lt G (mem_ball_zero_iff.1 hx)]
    simp [poissonIntegral, hGdef]

/-- `c.poisson-ball`, uniqueness (65beea4 line 553, "Uniqueness follows from the minimum principle, as noted at the beginning of
this section", line 440): the library's uniqueness for the Dirichlet problem on a ball, in the mean value form. -/
theorem eq_of_dirichlet_ball (hd : 1 ≤ d) {x₀ : EucSpace d} {r : ℝ} {h h' : EucSpace d → ℝ}
    (hc : ContinuousOn h (closedBall x₀ r)) (hh : IsMVHarmonicOn (ball x₀ r) h)
    (hc' : ContinuousOn h' (closedBall x₀ r)) (hh' : IsMVHarmonicOn (ball x₀ r) h')
    (hb : ∀ y ∈ sphere x₀ r, h' y = h y) : ∀ y ∈ closedBall x₀ r, h' y = h y :=
  eq_of_isMVHarmonicOn_of_eq_on_sphere hd hh' hh hc' hc hb

end LaplacianGrowth.Continuum.PoissonBall
