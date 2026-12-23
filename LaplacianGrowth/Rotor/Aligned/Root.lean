import LaplacianGrowth.Rotor.Aligned.RootDefs

/-!
# The theorem from the main steps
-/

namespace AlignedRotor

open LaplacianGrowth Filter Set

theorem Agg.hundred_le (G : Agg) : 100 ≤ G.D := by
  unfold Agg.D; linarith [le_max_left (0 : ℝ) (max (sSup ((fun x => zdNorm x - G.r) '' G.A)) (G.r - sInf (zdNorm '' {x | G.v x = 0})))]

/-- The radial error is bounded. -/
theorem deviation_bounded (hsmall : SmallNumber) (hpoly : DeviationPoly) (hmid : MidDepth) (hlim : BoundaryLimit) :
    ∃ C : ℝ, ∀ G : Agg, G.D ≤ C := by
  by_contra hcon
  push Not at hcon
  choose G hG using fun k : ℕ => hcon k
  have hD : Tendsto (fun k => (G k).D) atTop atTop :=
    tendsto_atTop_mono (fun k => (hG k).le) tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun k => (G k).n) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨C, hC⟩ := hsmall N
    filter_upwards [hD.eventually_gt_atTop C] with k hk
    by_contra h
    exact absurd (hC (G k) (by omega)) (not_le.2 hk)
  have hr : Tendsto (fun k => (G k).r) atTop atTop := by
    unfold Agg.r
    exact Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.comp hn).atTop_div_const Real.pi_pos)
  have hsix : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (G k).D ^ 6 ≤ ε * (G k).r := fun ε hε => by
    obtain ⟨r₀, h₀⟩ := hpoly ε hε
    filter_upwards [hr.eventually_ge_atTop r₀] with k hk using h₀ _ hk
  have h1 : ∀ k, 1 ≤ (G k).D := fun k => by linarith [(G k).hundred_le]
  have hle : ∀ k, (G k).D ≤ (G k).D ^ 6 := fun k => le_self_pow₀ (h1 k) (by norm_num)
  have hq : Tendsto (fun k => (G k).D / (G k).r) atTop (nhds 0) := by
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hsix (ε / 2) (by positivity)).and (hr.eventually_gt_atTop 0))
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨ha, hb⟩ := hN k hk.le
    have : 0 ≤ (G k).D / (G k).r := div_nonneg (by linarith [h1 k]) hb.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg this, div_lt_iff₀ hb]
    nlinarith [hle k]
  obtain ⟨C, c, D₀, hC, hc, hw⟩ := hmid
  refine hlim (2 * C) G hD hq fun R => ?_
  have hlog : ∀ᶠ k in atTop, R * (1 + Real.log (G k).D) ≤ (G k).D := by
    have h2 : (fun x : ℝ => R * (1 + Real.log x)) =o[atTop] (fun x : ℝ => x) :=
      ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add Real.isLittleO_log_id_atTop).const_mul_left R
    have h3 := h2.bound (c := 1) one_pos
    filter_upwards [hD.eventually h3, hD.eventually_ge_atTop 0] with k hk h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hk
  filter_upwards [hsix c hc, hD.eventually_ge_atTop D₀, hlog, hD.eventually_ge_atTop R] with k k1 k2 k3 k4 y hy h hh1 hh2
  have hd := (G k).hundred_le
  have hl : 0 ≤ Real.log (G k).D := Real.log_nonneg (h1 k)
  have h6 : h ≤ (G k).D ^ 6 := by
    have : (G k).D ^ 2 ≤ (G k).D ^ 6 := pow_le_pow_right₀ (h1 k) (by norm_num)
    nlinarith
  have := hw (G k) k2 k1 y hy h (by linarith) h6
  have h7 : h * (1 + Real.log (G k).D) ≤ (G k).D ^ 2 := by
    calc h * (1 + Real.log (G k).D) ≤ R * (G k).D * (1 + Real.log (G k).D) := by gcongr
      _ = R * (1 + Real.log (G k).D) * (G k).D := by ring
      _ ≤ (G k).D * (G k).D := by gcongr
      _ = _ := by ring
  nlinarith

/-- **The theorem from its main steps.** -/
theorem alignedCircularity_of (hbasic : DeviationBasic) (hex : AggregateExists) (hsmall : SmallNumber)
    (hpoly : DeviationPoly) (hlog : SlopeLog) (haff : AffineApprox) (hlong : LongInterval) (hsum : Summation)
    (hlim : BoundaryLimit) : alignedCircularity := by
  have hmid : MidDepth := by
    refine hsum hlog haff ?_
    obtain ⟨C, c, D₀, hC, hc, h⟩ := haff
    exact hlong C c D₀ hC hc h
  obtain ⟨C, hC⟩ := deviation_bounded hsmall hpoly hmid hlim
  refine ⟨C, fun n hn r hr => ⟨hex n hn, fun A v hA => ?_⟩⟩
  let G : Agg := ⟨n, hn, A, v, hA⟩
  have hGr : G.r = r := hr.symm
  obtain ⟨h1, h2, h3, -⟩ := hbasic G
  have hD := hC G
  refine ⟨fun x hx => ?_, h3, fun x hx => ?_⟩
  · by_contra h
    have := h2 x (by simpa using h)
    have hx' : zdNorm x < r - C := by simpa [zdBall] using hx
    rw [hGr] at this
    linarith
  · have := h1 x hx
    rw [hGr] at this
    show x ∈ zdBall 2 (r + C)
    simp only [zdBall, mem_setOf_eq]
    linarith

end AlignedRotor
