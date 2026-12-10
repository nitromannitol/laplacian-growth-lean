import LaplacianGrowth.Continuum.ExercisesAveragesSmooth
import LaplacianGrowth.Continuum.ExercisesPolynomialConformal
import LaplacianGrowth.Continuum.ExercisesSuperharmonic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The smooth approximations `u_n` in `ℂ` and their pullbacks `u_n ∘ ψ` (`x.conformalsuper`, solution lines 621-650)

For Exercise `x.conformalsuper` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2402;
solution in `chapter-solutions.tex`, lines 620-681). `ℝ²` is `ℂ`; the library's mollification
(`ExercisesAverages.mollify`, from Exercise `x.supersmoothapprox`) lives on `EucSpace 2`, and is carried to `ℂ` along
the linear isometry `Planar.planarEquiv`, which preserves balls and Lebesgue measure. For `ε > 0`,
`approx Ω₂ u ε` is the solution's `u_n` for `ε = 1/n` (lines 621-626: the convolution of `u` with the mollifier at scale
`ε`, a weighted average of `u` over `𝔹(w, ε)`). In the order of the solution:

* `isSuperharmonicOn_approx_comp`, `setAverage_approx_comp_le` (lines 626-629): "`u_n ∘ ψ` is superharmonic on
  `ψ⁻¹((Ω₂)_{1/n})` by Lemma `l.equivalentdefs` and Exercise `x.conformal-laplacian`", through
  `contDiffAt_approx` and `laplacian_approx_nonpos` (`u_n` is smooth and superharmonic, so `Δu_n ≤ 0`);
* `approx_le`, `ae_tendsto_approx` (lines 630-631): "on each compact subset of `Ω₂` the functions `u_n` are eventually
  defined, satisfy `u_n ≤ u`, and converge to `u` almost everywhere";
* `ae_ne_top` (line 634): "the null set where `u` is infinite";
* `exists_lower_bound` (line 647): Exercise `x.superharmonicboundedbelow`, `u ≥ L` on a compact `K ⊂ Ω₂`;
* `le_mollify_of_ae_le`, `le_approx` (lines 624-625, 648-650): `u_n(w)` is a weighted average of `u` over
  `𝔹(w, 1/n)`, so `u_n(w) ≥ L` when `𝔹(w, 1/n) ⊂ K`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ConformalSuper

open LaplacianGrowth LaplacianGrowth.Continuum Planar ExercisesAverages

/-! ### Transfer along a linear isometry -/

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- FILL: a linear isometry preserves the ball averages, `⨍_{𝔹(y, r)} f ∘ e = ⨍_{𝔹(e y, r)} f`. -/
theorem setAverage_ball_comp (e : F ≃ₗᵢ[ℝ] E) (f : E → ℝ) (y : F) (r : ℝ) :
    ⨍ z in ball y r, f (e z) = ⨍ w in ball (e y) r, f w := by
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hball : ball y r = e ⁻¹' ball (e y) r := by rw [e.preimage_ball, e.symm_apply_apply]
  rw [hball, setAverage_eq, setAverage_eq, hmp.setIntegral_preimage_emb hemb,
    hmp.measureReal_preimage measurableSet_ball.nullMeasurableSet]

/-- FILL: a linear isometry carries a function superharmonic at `x` (`d.superharmonic`) to a function superharmonic
at the preimage point (as `Planar.isMVHarmonicAt_comp_linearIsometryEquiv` for harmonic functions). -/
theorem isSuperharmonicAt_comp_linearIsometryEquiv {u : E → EReal} {x : E} (e : F ≃ₗᵢ[ℝ] E)
    (h : IsSuperharmonicAt u x) : IsSuperharmonicAt (u ∘ e) (e.symm x) := by
  obtain ⟨W, hW, ⟨hfin, hint⟩, hmv⟩ := h
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨e ⁻¹' W, ?_, ⟨?_, ?_⟩, fun y r hr hsub => ?_⟩
  · exact e.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
  · exact (hmp.restrict_preimage_emb hemb W).quasiMeasurePreserving.ae hfin
  · exact (hmp.integrableOn_comp_preimage hemb).2 hint
  · have hsub' : ball (e y) r ⊆ W := by
      intro w hw
      have : e.symm w ∈ ball y r := by
        rw [mem_ball, ← e.dist_map, e.apply_symm_apply]
        exact mem_ball.1 hw
      simpa using hsub this
    have havg : eBallAvg (u ∘ e) y r = eBallAvg u (e y) r :=
      setAverage_ball_comp e (fun w => (u w).toReal) y r
    rw [havg]
    exact hmv (e y) r hr hsub'

end Transfer

/-! ### `Ω₂` and `u` in `ℝ²` -/

variable {Ω₁ Ω₂ : Set ℂ} {u : ℂ → EReal} {ψ : ℂ → ℂ} {ε : ℝ}

/-- FILL: `planarEquiv` carries `𝔹̄(w, r) ⊂ S` to `𝔹̄(planarEquiv w, r) ⊂ planarEquiv(S)`. -/
theorem closedBall_lift {S : Set ℂ} {w : ℂ} {r : ℝ} (h : closedBall w r ⊆ S) :
    closedBall (planarEquiv w) r ⊆ planarEquiv.symm ⁻¹' S := by
  intro x hx
  apply h
  rw [mem_closedBall] at hx ⊢
  calc dist (planarEquiv.symm x) w = dist (planarEquiv.symm x) (planarEquiv.symm (planarEquiv w)) := by
        rw [LinearIsometryEquiv.symm_apply_apply]
    _ = dist x (planarEquiv w) := planarEquiv.symm.dist_map _ _
    _ ≤ r := hx

/-- FILL: `u` superharmonic on `Ω₂ ⊂ ℂ` is superharmonic in `ℝ²` (on `planarEquiv(Ω₂)`, as `u ∘ planarEquiv⁻¹`). -/
theorem isSuperharmonicOn_lift (hu : IsSuperharmonicOn Ω₂ u) :
    IsSuperharmonicOn (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm) := by
  refine ⟨fun x hx => hu.1 _ hx, fun x hx => ?_⟩
  have h := isSuperharmonicAt_comp_linearIsometryEquiv planarEquiv.symm (hu.2 _ hx)
  rwa [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply] at h

/-- Solution lines 624-625 and 648-650: `u_ε(x) = ∫ F(y) φ_ε(x - y) dy` is a weighted average of `F` over `𝔹(x, ε)`
(`φ_ε ≥ 0`, `φ_ε(x - ·)` vanishes off `𝔹(x, ε)`, `∫ φ_ε = 1`), so `u_ε(x) ≥ L` when `F ≥ L` almost everywhere on
`𝔹(x, ε)`. -/
theorem le_mollify_of_ae_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) {F : EucSpace d → ℝ} {x : EucSpace d}
    (hF : IntegrableOn F (ball x ε)) {L : ℝ} (h : ∀ᵐ y ∂(volume.restrict (ball x ε)), L ≤ F y) :
    L ≤ mollify d ε F x := by
  have hi1 : Integrable (fun y => L * mollifierScaled d ε (x - y)) :=
    ((Continuum.DistributionalSuper.integrable_mollifierScaled hε).comp_sub_left x).const_mul L
  have hi2 : Integrable (fun y => F y * mollifierScaled d ε (x - y)) := integrable_mul_mollifierScaled hε hF
  have e1 : ∫ y, L * mollifierScaled d ε (x - y) = L := by
    rw [integral_const_mul, integral_sub_left_eq_self (fun y => mollifierScaled d ε y) volume x,
      integral_mollifierScaled hε, mul_one]
  have hle : ∀ᵐ y, L * mollifierScaled d ε (x - y) ≤ F y * mollifierScaled d ε (x - y) := by
    rw [ae_restrict_iff' measurableSet_ball] at h
    filter_upwards [h] with y hy
    by_cases hyb : y ∈ ball x ε
    · exact mul_le_mul_of_nonneg_right (hy hyb) (mollifierScaled_nonneg hε _)
    · have h0 : mollifierScaled d ε (x - y) = 0 := by
        refine mollifierScaled_eq_zero hε ?_
        rw [← dist_eq_norm, dist_comm]
        exact not_lt.1 fun h' => hyb (mem_ball.2 h')
      rw [h0, mul_zero, mul_zero]
  unfold mollify
  calc L = ∫ y, L * mollifierScaled d ε (x - y) := e1.symm
    _ ≤ ∫ y, F y * mollifierScaled d ε (x - y) := integral_mono_ae hi1 hi2 hle

/-! ### The approximations `u_n` -/

/-- The solution's `u_n` (lines 621-626) at scale `ε` (`ε = 1/n`): the mollification of `u` at scale `ε`, computed in
`ℝ²` (`ExercisesAverages.mollify` of the real part of `u` extended by zero off `Ω₂`, as in the library's proof of
`x.supersmoothapprox`) and read in `ℂ`. -/
noncomputable def approx (Ω₂ : Set ℂ) (u : ℂ → EReal) (ε : ℝ) (w : ℂ) : ℝ :=
  mollify 2 ε (zeroExt (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm)) (planarEquiv w)

/-- `(Ω₂)_ε` (solution lines 626-628): "the set of points of `Ω₂` at distance greater than `ε` from `∂Ω₂`", the
distance being `Metric.infEDist` (with the value `+∞` when `∂Ω₂` is empty, as for `Ω₂ = ℂ`). -/
def innerOpen (Ω : Set ℂ) (ε : ℝ) : Set ℂ := {w | w ∈ Ω ∧ ENNReal.ofReal ε < Metric.infEDist w (frontier Ω)}

/-- FILL: `(Ω₂)_ε` is open (the distance to `∂Ω₂` is continuous). -/
theorem isOpen_innerOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) (ε : ℝ) : IsOpen (innerOpen Ω ε) :=
  hΩ.inter (isOpen_lt continuous_const Metric.continuous_infEDist)

/-- FILL: for `w ∈ (Ω₂)_ε`, `𝔹̄(w, ε) ⊂ Ω₂`: the closed ball is connected, contains `w ∈ Ω₂`, and contains no point
of `∂Ω₂`. -/
theorem closedBall_subset_of_mem_innerOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {w : ℂ} (h : w ∈ innerOpen Ω ε) :
    closedBall w ε ⊆ Ω := by
  rcases lt_or_ge ε 0 with hε | hε
  · rw [closedBall_eq_empty.2 hε]
    exact empty_subset _
  refine (convex_closedBall w ε).isPreconnected.subset_of_closure_inter_subset hΩ
    ⟨w, mem_closedBall_self hε, h.1⟩ fun x hx => ?_
  by_contra hxΩ
  have hfr : x ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hx.1, hxΩ⟩
  have h1 := Metric.infEDist_le_edist_of_mem (x := w) hfr
  rw [edist_dist] at h1
  have h2 : ENNReal.ofReal (dist w x) ≤ ENNReal.ofReal ε :=
    ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact mem_closedBall.1 hx.2)
  exact absurd (h.2.trans_le (h1.trans h2)) (lt_irrefl _)

/-- Solution line 630, "`u_n ≤ u`" (Exercise `x.supersmoothapprox`, library `ExercisesAverages.mollify_le_self`). -/
theorem approx_le (hΩ₂ : IsOpen Ω₂) (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) {w : ℂ}
    (hw : closedBall w ε ⊆ Ω₂) : (approx Ω₂ u ε w : EReal) ≤ u w := by
  have h := mollify_le_self (d := 2) (by norm_num) (hΩ₂.preimage planarEquiv.symm.continuous)
    (isSuperharmonicOn_lift hu) hε (closedBall_lift hw)
  have e : (u ∘ planarEquiv.symm) (planarEquiv w) = u w := by simp
  rw [e] at h
  exact h

/-- Solution lines 630-631, "`u_n` converge to `u` almost everywhere" (Exercise `x.supersmoothapprox`, library
`ExercisesAverages.ae_tendsto_mollify`, with `n ≥ 0` and `ε = 1/(n+1)`), carried to `ℂ`. -/
theorem ae_tendsto_approx (hΩ₂ : IsOpen Ω₂) (hu : IsSuperharmonicOn Ω₂ u) :
    ∀ᵐ w ∂(volume.restrict Ω₂),
      Tendsto (fun n : ℕ => (approx Ω₂ u (1 / ((n : ℝ) + 1)) w : EReal)) atTop (𝓝 (u w)) := by
  have h := ae_tendsto_mollify (d := 2) (by norm_num) (hΩ₂.preimage planarEquiv.symm.continuous)
    (isSuperharmonicOn_lift hu)
  have hmp : MeasurePreserving planarEquiv volume volume := planarEquiv.measurePreserving
  have hemb : MeasurableEmbedding planarEquiv := planarEquiv.toHomeomorph.measurableEmbedding
  have h' := (hmp.restrict_preimage_emb hemb (planarEquiv.symm ⁻¹' Ω₂)).quasiMeasurePreserving.ae h
  have hset : planarEquiv ⁻¹' (planarEquiv.symm ⁻¹' Ω₂) = Ω₂ := by
    ext w
    simp
  rw [hset] at h'
  refine h'.mono fun w hw => ?_
  have e : (u ∘ planarEquiv.symm) (planarEquiv w) = u w := by simp
  rw [e] at hw
  exact hw

/-- Solution line 634, "the null set where `u` is infinite". FILL: `u ∈ L¹` near each point of `Ω₂`, so `u < ∞`
almost everywhere near each point, and countably many such neighbourhoods cover `Ω₂`. -/
theorem ae_ne_top (hΩ₂ : IsOpen Ω₂) (hu : IsSuperharmonicOn Ω₂ u) : ∀ᵐ w ∂(volume.restrict Ω₂), u w ≠ ⊤ := by
  rw [ae_restrict_iff' hΩ₂.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun w hw => ?_
  obtain ⟨W, hW, ⟨hfin, -⟩, -⟩ := hu.2 w (Classical.not_imp.1 hw).1
  refine ⟨_, inter_mem_nhdsWithin _ hW, nonpos_iff_eq_zero.1 ?_⟩
  calc volume ({x | ¬(x ∈ Ω₂ → u x ≠ ⊤)} ∩ W) ≤ volume ({x | ¬(u x ≠ ⊤ ∧ u x ≠ ⊥)} ∩ W) :=
        measure_mono (inter_subset_inter_left _ fun x hx h => hx fun _ => h.1)
    _ ≤ volume.restrict W {x | ¬(u x ≠ ⊤ ∧ u x ≠ ⊥)} := Measure.le_restrict_apply W _
    _ = 0 := ae_iff.1 hfin

/-- Solution line 647: Exercise `x.superharmonicboundedbelow` (library
`ExercisesSuperharmonic.exists_lower_bound_of_isCompact`), `u ≥ L` on the compact `K ⊂ Ω₂`, carried to `ℂ`. -/
theorem exists_lower_bound (hu : IsSuperharmonicOn Ω₂ u) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω₂) :
    ∃ L : ℝ, ∀ y ∈ K, (L : EReal) ≤ u y := by
  have hu' := isSuperharmonicOn_lift hu
  have hS : ∀ x ∈ planarEquiv '' K, IsSuperharmonicAt (u ∘ planarEquiv.symm) x := by
    rintro _ ⟨k, hk, rfl⟩
    refine hu'.2 _ ?_
    show planarEquiv.symm (planarEquiv k) ∈ Ω₂
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hKΩ hk
  obtain ⟨c, hc⟩ := ExercisesSuperharmonic.exists_lower_bound_of_isCompact (d := 2) (by norm_num)
    (hK.image planarEquiv.continuous) hS
  refine ⟨c, fun y hy => ?_⟩
  have h := hc (planarEquiv y) (mem_image_of_mem _ hy)
  rwa [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] at h

/-- Solution lines 624-625 and 648-650: `u_n(w)` is a weighted average of `u` over `𝔹(w, ε)`
(`le_mollify_of_ae_le`), so `u_n(w) ≥ L` when `u ≥ L` on `𝔹̄(w, ε) ⊂ Ω₂`. FILL: `u < ∞` almost everywhere there, so
the real part of `u` is at least `L` almost everywhere on the ball. -/
theorem le_approx (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) {w : ℂ} (hw : closedBall w ε ⊆ Ω₂)
    {L : ℝ} (hL : ∀ y ∈ closedBall w ε, (L : EReal) ≤ u y) : L ≤ approx Ω₂ u ε w := by
  have hu' := isSuperharmonicOn_lift hu
  have hK := closedBall_lift hw
  have hfin := (SmallBalls.integrableOn_ae_ne_top hu' (isCompact_closedBall _ _) hK).2
  have hF : IntegrableOn (zeroExt (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm)) (ball (planarEquiv w) ε) :=
    (integrableOn_zeroExt hu' (isCompact_closedBall _ _) hK).mono_set ball_subset_closedBall
  refine le_mollify_of_ae_le hε hF ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hfin,
    ae_restrict_mem measurableSet_ball] with y hy hyb
  have hyK : y ∈ closedBall (planarEquiv w) ε := ball_subset_closedBall hyb
  rw [zeroExt_of_mem (hK hyK)]
  have hLy : (L : EReal) ≤ (u ∘ planarEquiv.symm) y := hL _ (closedBall_lift subset_rfl hyK)
  have h := EReal.toReal_le_toReal hLy (EReal.coe_ne_bot L) hy
  rwa [EReal.toReal_coe] at h

/-- Solution line 621, "smooth approximations": `u_n` is smooth on `(Ω₂)_{1/n}` (solution of `x.supersmoothapprox`,
line 928; library `ExercisesAverages.contDiffAt_mollify_zeroExt`). -/
theorem contDiffAt_approx (hΩ₂ : IsOpen Ω₂) (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) {w : ℂ}
    (hw : closedBall w ε ⊆ Ω₂) : ContDiffAt ℝ 2 (approx Ω₂ u ε) w := by
  have h := contDiffAt_mollify_zeroExt (hΩ₂.preimage planarEquiv.symm.continuous) (isSuperharmonicOn_lift hu) hε
    (closedBall_lift hw)
  exact (h.of_le (WithTop.coe_le_coe.2 le_top)).comp w planarEquiv.toContinuousLinearEquiv.contDiff.contDiffAt

/-- Solution lines 628-629, first half of "by Lemma `l.equivalentdefs`": `u_n` is superharmonic on `(Ω₂)_{1/n}`
(library `ExercisesAverages.isSuperharmonicAt_mollify`) and `C²`, so `Δu_n ≤ 0` there (library
`isSuperharmonicOn_iff_laplacian_nonpos`, in `ℝ²`; FILL: the Laplacian of `ℝ²` read in `ℂ`,
`Planar.euclLaplacian_comp_planarEquiv_symm`). -/
theorem laplacian_approx_nonpos (hΩ₂ : IsOpen Ω₂) (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) {w : ℂ}
    (hw : w ∈ innerOpen Ω₂ ε) :
    fderiv ℝ (fderiv ℝ (approx Ω₂ u ε)) w 1 1 + fderiv ℝ (fderiv ℝ (approx Ω₂ u ε)) w Complex.I Complex.I ≤ 0 := by
  have hΩ' : IsOpen (planarEquiv.symm ⁻¹' Ω₂) := hΩ₂.preimage planarEquiv.symm.continuous
  have hu' := isSuperharmonicOn_lift hu
  have hO' : IsOpen (planarEquiv.symm ⁻¹' innerOpen Ω₂ ε) :=
    (isOpen_innerOpen hΩ₂ ε).preimage planarEquiv.symm.continuous
  have hball : ∀ x ∈ planarEquiv.symm ⁻¹' innerOpen Ω₂ ε, closedBall x ε ⊆ planarEquiv.symm ⁻¹' Ω₂ :=
    fun x hx => by
      have := closedBall_lift (closedBall_subset_of_mem_innerOpen hΩ₂ hx)
      rwa [LinearIsometryEquiv.apply_symm_apply] at this
  have hC : ContDiffOn ℝ 2 (mollify 2 ε (zeroExt (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm)))
      (planarEquiv.symm ⁻¹' innerOpen Ω₂ ε) := fun x hx =>
    ((contDiffAt_mollify_zeroExt hΩ' hu' hε (hball x hx)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  have hS : IsSuperharmonicOn (planarEquiv.symm ⁻¹' innerOpen Ω₂ ε)
      (fun x => ((mollify 2 ε (zeroExt (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm)) x : ℝ) : EReal)) :=
    ⟨fun _ _ => EReal.coe_ne_bot _, fun x hx => isSuperharmonicAt_mollify (by norm_num) hΩ' hu' hε (hball x hx)⟩
  have hw' : planarEquiv w ∈ planarEquiv.symm ⁻¹' innerOpen Ω₂ ε := by
    rw [mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    exact hw
  have hΔ := (isSuperharmonicOn_iff_laplacian_nonpos (by norm_num) hO' hC).1 hS _ hw'
  have e : approx Ω₂ u ε ∘ planarEquiv.symm =
      mollify 2 ε (zeroExt (planarEquiv.symm ⁻¹' Ω₂) (u ∘ planarEquiv.symm)) := by
    funext x
    show mollify 2 ε _ (planarEquiv (planarEquiv.symm x)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← euclLaplacian_comp_planarEquiv_symm, e]
  exact hΔ

/-- Solution lines 626-629: "`u_n ∘ ψ` is superharmonic on `ψ⁻¹((Ω₂)_{1/n})` by Lemma `l.equivalentdefs` and Exercise
`x.conformal-laplacian`": `Δ(u_n ∘ ψ) = |ψ'|² (Δu_n) ∘ ψ ≤ 0` (library `Conformal.laplacian_comp_holomorphic`), and
`u_n ∘ ψ` is `C²`, so it is superharmonic (library `isSuperharmonicOn_iff_laplacian_nonpos`, in `ℝ²`, on
`planarEquiv(Ω₁ ∩ ψ⁻¹((Ω₂)_ε))`). -/
theorem isSuperharmonicOn_approx_comp (hΩ₁ : IsOpen Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) :
    IsSuperharmonicOn (planarEquiv.symm ⁻¹' (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε))
      (fun x => ((((approx Ω₂ u ε ∘ ψ) ∘ planarEquiv.symm) x : ℝ) : EReal)) := by
  have hO := isOpen_innerOpen hΩ₂ ε
  have hV : IsOpen (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) := hψ.continuousOn.isOpen_inter_preimage hΩ₁ hO
  have hmaps : MapsTo ψ (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) (innerOpen Ω₂ ε) := fun z hz => hz.2
  have hψV : DifferentiableOn ℂ ψ (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) := hψ.mono inter_subset_left
  have hC : ContDiffOn ℝ 2 (approx Ω₂ u ε) (innerOpen Ω₂ ε) := fun w hw =>
    (contDiffAt_approx hΩ₂ hu hε (closedBall_subset_of_mem_innerOpen hΩ₂ hw)).contDiffWithinAt
  have hCV : ContDiffOn ℝ 2 (approx Ω₂ u ε ∘ ψ) (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) :=
    hC.comp ((hψV.contDiffOn hV).restrict_scalars ℝ) hmaps
  have hV' : IsOpen (planarEquiv.symm ⁻¹' (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε)) := hV.preimage planarEquiv.symm.continuous
  have hC' : ContDiffOn ℝ 2 ((approx Ω₂ u ε ∘ ψ) ∘ planarEquiv.symm)
      (planarEquiv.symm ⁻¹' (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε)) := by
    rw [← planarEquiv.image_eq_preimage_symm]
    exact contDiffOn_planarEquiv_image_iff.2 hCV
  refine (isSuperharmonicOn_iff_laplacian_nonpos (by norm_num) hV' hC').2 fun x hx => ?_
  have hx' : planarEquiv.symm x ∈ Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε := hx
  have e := euclLaplacian_comp_planarEquiv_symm (approx Ω₂ u ε ∘ ψ) (planarEquiv.symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at e
  rw [e, Conformal.laplacian_comp_holomorphic hV hO hψV hmaps hC hx']
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (laplacian_approx_nonpos hΩ₂ hu hε hx'.2)

/-- Solution lines 673-675, the step "`Avg_r(u_n ∘ ψ)(z) ≤ (u_n ∘ ψ)(z)`" (and the second inequality of the display
of lines 654-665, at lines 661-662): the mean value inequality of the superharmonic `u_n ∘ ψ` on a ball whose
closure lies in `Ω₁ ∩ ψ⁻¹((Ω₂)_ε)`. FILL: every such ball, not only the small balls of `d.superharmonic` (the body
corollary `c.allballs-superharmonic`, library `LscRepresentativeThm.allballs_superharmonic`), carried to `ℂ`. -/
theorem setAverage_approx_comp_le (hΩ₁ : IsOpen Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hu : IsSuperharmonicOn Ω₂ u) (hε : 0 < ε) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hzr : closedBall z r ⊆ Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) :
    ⨍ y in ball z r, approx Ω₂ u ε (ψ y) ≤ approx Ω₂ u ε (ψ z) := by
  have hV : IsOpen (Ω₁ ∩ ψ ⁻¹' innerOpen Ω₂ ε) :=
    hψ.continuousOn.isOpen_inter_preimage hΩ₁ (isOpen_innerOpen hΩ₂ ε)
  have h := LscRepresentativeThm.allballs_superharmonic (by norm_num) (hV.preimage planarEquiv.symm.continuous)
    (isSuperharmonicOn_approx_comp hΩ₁ hψ hΩ₂ hu hε) hr (closedBall_lift hzr)
  have h1 : eBallAvg (fun x => ((((approx Ω₂ u ε ∘ ψ) ∘ planarEquiv.symm) x : ℝ) : EReal)) (planarEquiv z) r =
      ⨍ x in ball (planarEquiv z) r, approx Ω₂ u ε (ψ (planarEquiv.symm x)) := by
    simp only [eBallAvg, EReal.toReal_coe]
    rfl
  have h2 : ⨍ x in ball (planarEquiv z) r, approx Ω₂ u ε (ψ (planarEquiv.symm x)) =
      ⨍ w in ball (planarEquiv.symm (planarEquiv z)) r, approx Ω₂ u ε (ψ w) :=
    setAverage_ball_comp planarEquiv.symm (fun y => approx Ω₂ u ε (ψ y)) (planarEquiv z) r
  have h3 : (((approx Ω₂ u ε ∘ ψ) ∘ planarEquiv.symm) (planarEquiv z)) = approx Ω₂ u ε (ψ z) := by
    simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [LinearIsometryEquiv.symm_apply_apply] at h2
  rw [h1, h2, h3] at h
  exact EReal.coe_le_coe_iff.1 h

end LaplacianGrowth.Continuum.ConformalSuper
