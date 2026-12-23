/-
The support of the limit at the scale of the radial error.

Where the limit is positive, every site nearby has fired, so the density is one. Below depth `-1` the four lattice sites
around a point lie outside the aggregate, so the rescaled functions vanish there.
-/
import LaplacianGrowth.Rotor.Aligned.LimitParts
import LaplacianGrowth.Rotor.Aligned.Harmonic

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric Topology

namespace Support

/-- A point is within distance one of the site of its square. -/
theorem norm_sub_siteOf (w : ℂ) : ‖w - toC (siteOf w)‖ ≤ 1 := by
  have a0 : |(w - toC (siteOf w)).re| ≤ 1 / 2 := by
    have e : (w - toC (siteOf w)).re = w.re - (⌊w.re + 1 / 2⌋ : ℝ) := rfl
    rw [e, abs_le]
    constructor <;> linarith [Int.floor_le (w.re + 1 / 2), Int.lt_floor_add_one (w.re + 1 / 2)]
  have a1 : |(w - toC (siteOf w)).im| ≤ 1 / 2 := by
    have e : (w - toC (siteOf w)).im = w.im - (⌊w.im + 1 / 2⌋ : ℝ) := rfl
    rw [e, abs_le]
    constructor <;> linarith [Int.floor_le (w.im + 1 / 2), Int.lt_floor_add_one (w.im + 1 / 2)]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- The interpolant vanishes if the function vanishes at all sites within distance two. -/
theorem interp_eq_zero (f : Z2 → ℝ) (Z : ℂ) (h : ∀ c : Z2, ‖toC c - Z‖ ≤ 2 → f c = 0) : interp f Z = 0 := by
  have key : ∀ m n : ℤ, |(m : ℝ) - Z.re| ≤ 1 → |(n : ℝ) - Z.im| ≤ 1 → f ![m, n] = 0 := by
    intro m n hm hn
    refine h _ ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    have e0 : (toC ![m, n] - Z).re = (m : ℝ) - Z.re := rfl
    have e1 : (toC ![m, n] - Z).im = (n : ℝ) - Z.im := rfl
    rw [e0, e1]
    linarith
  have low : ∀ t : ℝ, |(⌊t⌋ : ℝ) - t| ≤ 1 := fun t => by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  have up : ∀ t : ℝ, |((⌊t⌋ + 1 : ℤ) : ℝ) - t| ≤ 1 := fun t => by
    rw [abs_le]
    push_cast
    constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
  unfold interp
  rw [key _ _ (low _) (low _), key _ _ (up _) (low _), key _ _ (low _) (up _), key _ _ (up _) (up _)]
  ring

/-- A site that has not the value zero of `U` is occupied. -/
theorem mem_of_U_ne_zero (G : Agg) (x : Z2) (h : G.U x ≠ 0) : x ∈ G.A := by
  refine (deviationBasic_holds G).2.2.1 x (Nat.pos_of_ne_zero fun h0 => h ?_)
  simp [Agg.U, h0]

/-- Below depth `-1` the rescaled function vanishes. -/
theorem rescaled_eq_zero (G : Agg) (ν : ℂ) (hν : ‖ν‖ = 1) (z : ℂ) (hz : z.im < -1) : rescaled G ν z = 0 := by
  have hD := Limit.hundred_le_D G
  have hZ : G.r + G.D < ‖frame G.r G.D ν z‖ := by
    have e : ((G.r : ℂ) + Complex.I * G.D * z).re = G.r - G.D * z.im := by
      simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
    have h1 := Complex.re_le_norm ((G.r : ℂ) + Complex.I * G.D * z)
    rw [e] at h1
    have h2 : G.D * z.im < G.D * (-1) := mul_lt_mul_of_pos_left hz (by linarith)
    rw [frame, norm_mul, hν, one_mul]
    linarith
  have h0 : interp G.U (frame G.r G.D ν z) = 0 := by
    refine interp_eq_zero _ _ fun c hc => ?_
    by_contra hne
    have h1 := (deviationBasic_holds G).1 c (mem_of_U_ne_zero G c hne)
    rw [Harmonic.zdNorm_eq_norm] at h1
    have h2 := norm_sub_norm_le (frame G.r G.D ν z) (toC c)
    rw [norm_sub_rev] at h2
    linarith
  rw [rescaled, h0, zero_div]

/-- If the rescaled function is positive at all points near `w`, the square of `w` is occupied. -/
theorem occ_eq_one (G : Agg) (ν : ℂ) (hν : ‖ν‖ = 1) (w : ℂ)
    (h : ∀ u : ℂ, ‖u - w‖ ≤ 1 / G.D → 0 < rescaled G ν u) : occ G ν w = 1 := by
  have hD := Limit.hundred_le_D G
  have hD0 : 0 < G.D := by linarith
  set y := siteOf (frame G.r G.D ν w) with hy
  set a : ℂ := ν * Complex.I * G.D with ha
  have hna : ‖a‖ = G.D := by
    rw [ha, norm_mul, norm_mul, hν, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hD0.le, one_mul,
      one_mul]
  have ha0 : a ≠ 0 := by
    rw [← norm_pos_iff, hna]
    exact hD0
  set u : ℂ := w + (toC y - frame G.r G.D ν w) / a with hu
  have hfu : frame G.r G.D ν u = toC y := by
    have e : frame G.r G.D ν u = frame G.r G.D ν w + a * ((toC y - frame G.r G.D ν w) / a) := by
      rw [hu, ha]
      unfold frame
      ring
    rw [e, mul_div_cancel₀ _ ha0]
    ring
  have hclose : ‖u - w‖ ≤ 1 / G.D := by
    rw [hu, add_sub_cancel_left, norm_div, hna, norm_sub_rev]
    exact div_le_div_of_nonneg_right (norm_sub_siteOf _) hD0.le
  have hpos := h u hclose
  rw [rescaled, hfu, Limit.interp_site] at hpos
  have hmem : y ∈ G.A := by
    refine mem_of_U_ne_zero G y fun h0 => ?_
    rw [h0, zero_div] at hpos
    exact lt_irrefl _ hpos
  show G.A.indicator (fun _ => (1 : ℝ)) (siteOf (frame G.r G.D ν w)) = 1
  rw [← hy, indicator_of_mem hmem]

end Support

open Support in
/-- **Where the limit is positive the density is one**, and the limit vanishes below depth `-1`. -/
theorem LimitSupport_holds : LimitSupport := by
  intro G ν hB f ρ hf hρm hρ hu hw
  refine ⟨?_, fun z hz => ?_⟩
  swap
  · have h1 : Tendsto (fun k => rescaled (G k) (ν k) z) atTop (nhds (f z)) :=
      hu.tendsto_comp hf.continuousAt tendsto_const_nhds
    have h2 : (fun k => rescaled (G k) (ν k) z) = fun _ => 0 :=
      funext fun k => rescaled_eq_zero _ _ (hB.unit k) z hz
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hnull : volume {z : ℂ | 0 < f z ∧ ρ z ≠ 1} = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hfx : 0 < f x := hx.1
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := x)) (f x / 2) (by linarith)
    set B : Set ℂ := ball x (δ / 4) with hBdef
    refine ⟨B ∩ {z : ℂ | 0 < f z ∧ ρ z ≠ 1},
      by rw [inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds x (by linarith)), ?_⟩
    have hvol : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hvol
    have hunif : TendstoUniformlyOn (fun k => rescaled (G k) (ν k)) f atTop (closedBall x (δ / 2)) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hu) _ (isCompact_closedBall _ _)
    have hocc : ∀ᶠ k in atTop, ∀ w ∈ B, occ (G k) (ν k) w = 1 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (f x / 2) (by linarith),
        hB.large.eventually_gt_atTop (4 / δ)] with k hk hD w hwB
      have hD0 : 0 < (G k).D := lt_trans (by positivity) hD
      have hsmall : 1 / (G k).D < δ / 4 := by
        rw [div_lt_iff₀ hD0]
        rw [div_lt_iff₀ hδ] at hD
        linarith
      refine occ_eq_one _ _ (hB.unit k) w fun u huw => ?_
      have hux : dist u x < δ / 2 := by
        have h1 : dist u w ≤ 1 / (G k).D := by rwa [dist_eq_norm]
        have h2 : dist w x < δ / 4 := hwB
        linarith [dist_triangle u w x]
      have h3 := hk u (mem_closedBall.2 hux.le)
      have h4 := hcont (show dist u x < δ by linarith)
      rw [Real.dist_eq, abs_lt] at h3 h4
      linarith [h3.2, h4.1]
    have hind : Integrable (B.indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hvol)
    have e : ∀ g : ℂ → ℝ, ∫ z, g z * B.indicator (fun _ => (1 : ℝ)) z = ∫ z in B, g z := by
      intro g
      rw [← integral_indicator (measurableSet_ball : MeasurableSet B)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ ball x (δ / 4)
      · rw [hBdef]
        simp only [indicator_of_mem hz, mul_one]
      · rw [hBdef]
        simp only [indicator_of_notMem hz, mul_zero]
    have hlim := hw _ hind
    simp only [e] at hlim
    have hconst : Tendsto (fun k => ∫ z in B, occ (G k) (ν k) z) atTop (nhds (∫ _ in B, (1 : ℝ))) := by
      refine tendsto_const_nhds.congr' (hocc.mono fun k hk => ?_)
      exact (setIntegral_congr_fun measurableSet_ball fun w hwB => hk w hwB).symm
    have heq : ∫ z in B, ρ z = ∫ _ in B, (1 : ℝ) := tendsto_nhds_unique hlim hconst
    have hρi : IntegrableOn ρ B := by
      refine Integrable.of_bound hρm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (hρ z).1]
      exact (hρ z).2
    have hzero : ∫ z in B, (1 - ρ z) = 0 := by
      rw [integral_sub (integrable_const _) hρi, heq, sub_self]
    have hae : ∀ᵐ z ∂volume.restrict B, 1 - ρ z = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.2 (hρ z).2) ((integrable_const _).sub hρi)).1 hzero
    rw [ae_restrict_iff' (measurableSet_ball : MeasurableSet B), ae_iff] at hae
    refine measure_mono_null (fun z hz => ?_) hae
    show ¬(z ∈ B → 1 - ρ z = 0)
    exact fun h => hz.2.2 (by linarith [h hz.1])
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) hnull
  have hz' : ¬(0 < f z → ρ z = 1) := hz
  exact Classical.not_imp.1 hz'

end AlignedRotor
