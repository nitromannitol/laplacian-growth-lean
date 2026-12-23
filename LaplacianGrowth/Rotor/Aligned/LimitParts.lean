/-
The limit at the scale of the radial error, cut into parts.

Coordinates: `z = t + i d`, with `t` along the circle and `d` the depth inside the circle of radius `r`, in units of `D`.
The lattice point of `z` in the frame of the unit normal `ν` is `ν (r + i D z)`.
-/
import LaplacianGrowth.Rotor.Aligned.LimitDefs
import LaplacianGrowth.Rotor.Aligned.Deviation

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric Topology

/-! ### The rescaled functions -/

/-- The point of the lattice plane with coordinates `z` in the frame of the unit normal `ν`. -/
def frame (r D : ℝ) (ν z : ℂ) : ℂ := ν * ((r : ℂ) + Complex.I * D * z)

/-- `f_D(z) = D⁻² IU(Z z)`. -/
noncomputable def rescaled (G : Agg) (ν z : ℂ) : ℝ := interp G.U (frame G.r G.D ν z) / G.D ^ 2

/-- The lattice site whose half-open unit square contains `w`. -/
noncomputable def siteOf (w : ℂ) : Z2 := ![⌊w.re + 1 / 2⌋, ⌊w.im + 1 / 2⌋]

/-- The indicator of the aggregate, extended on unit squares centred at sites, in the coordinates `z`. -/
noncomputable def occ (G : Agg) (ν z : ℂ) : ℝ := G.A.indicator (fun _ => (1 : ℝ)) (siteOf (frame G.r G.D ν z))

/-- A sequence of aggregates and unit normals along which the radial error is large and small against `r`. -/
structure Blowup (G : ℕ → Agg) (ν : ℕ → ℂ) : Prop where
  large : Tendsto (fun k => (G k).D) atTop atTop
  small : Tendsto (fun k => (G k).D / (G k).r) atTop (nhds 0)
  unit : ∀ k, ‖ν k‖ = 1

/-! ### The parts -/

/-- **Bounds and equicontinuity.** On every disk the rescaled functions are eventually bounded and Lipschitz. -/
def LimitBounds : Prop :=
  ∀ (G : ℕ → Agg) (ν : ℕ → ℂ), Blowup G ν → ∀ R : ℝ, ∃ L M : ℝ, ∀ᶠ k in atTop,
    (∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ rescaled (G k) (ν k) z ∧ rescaled (G k) (ν k) z ≤ M) ∧
      ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → |rescaled (G k) (ν k) z - rescaled (G k) (ν k) z'| ≤ L * ‖z - z'‖

/-- **Subsequences.** Locally bounded and equi-Lipschitz functions and densities between 0 and 1 have a common
subsequence along which the first converge locally uniformly and the second weakly against integrable functions. -/
def LimitCompact : Prop :=
  ∀ f ρ : ℕ → ℂ → ℝ, (∀ k, Measurable (ρ k)) → (∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ 1) →
    (∀ R : ℝ, ∃ L M : ℝ, ∀ᶠ k in atTop, (∀ z : ℂ, ‖z‖ ≤ R → |f k z| ≤ M) ∧
      ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → |f k z - f k z'| ≤ L * ‖z - z'‖) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g μ : ℂ → ℝ, Continuous g ∧ Measurable μ ∧ (∀ z, 0 ≤ μ z ∧ μ z ≤ 1) ∧
      TendstoLocallyUniformly (fun k => f (σ k)) g atTop ∧
      ∀ φ : ℂ → ℝ, Integrable φ → Tendsto (fun k => ∫ z, ρ (σ k) z * φ z) atTop (nhds (∫ z, μ z * φ z))

/-- **The equation** `Δ f = ρ` in the limit. -/
def LimitEquation : Prop :=
  ∀ (G : ℕ → Agg) (ν : ℕ → ℂ), Blowup G ν → ∀ f ρ : ℂ → ℝ, Continuous f → Measurable ρ → (∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1) →
    TendstoLocallyUniformly (fun k => rescaled (G k) (ν k)) f atTop →
    (∀ φ : ℂ → ℝ, Integrable φ → Tendsto (fun k => ∫ z, occ (G k) (ν k) z * φ z) atTop (nhds (∫ z, ρ z * φ z))) →
      ∀ φ : ℂ → ℝ, IsTest univ φ → ∫ z, f z * lapC φ z = ∫ z, ρ z * φ z

/-- **Where the limit is positive the density is one**, and the limit vanishes below depth `-1`. -/
def LimitSupport : Prop :=
  ∀ (G : ℕ → Agg) (ν : ℕ → ℂ), Blowup G ν → ∀ f ρ : ℂ → ℝ, Continuous f → Measurable ρ → (∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1) →
    TendstoLocallyUniformly (fun k => rescaled (G k) (ν k)) f atTop →
    (∀ φ : ℂ → ℝ, Integrable φ → Tendsto (fun k => ∫ z, occ (G k) (ν k) z * φ z) atTop (nhds (∫ z, ρ z * φ z))) →
      (∀ᵐ z, 0 < f z → ρ z = 1) ∧ ∀ z : ℂ, z.im < -1 → f z = 0

/-- **The bound** `|f - (d₊)²/2| ≤ M`, with one `M` for all points; at each point for all large indices. -/
def LimitClose : Prop :=
  ∀ (C : ℝ) (G : ℕ → Agg) (ν : ℕ → ℂ), Blowup G ν →
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ y : ℂ, ‖y‖ = (G k).a → ∀ h : ℝ, (G k).D / 2 ≤ h → h ≤ R * (G k).D →
      |(G k).w y 0 h| ≤ C * (G k).D ^ 2) →
      ∃ M : ℝ, ∀ z : ℂ, ∀ᶠ k in atTop, |rescaled (G k) (ν k) z - max z.im 0 ^ 2 / 2| ≤ M

/-- **The trace of an outermost occupied site**: occupied sites of positive density about depth `-1`, when `ν` points to an
occupied site at which the radial error is attained. -/
def LimitTrace : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (G : ℕ → Agg) (ν : ℕ → ℂ), Blowup G ν →
    (∀ k, ∃ x ∈ (G k).A, zdNorm x + 100 = (G k).r + (G k).D ∧ toC x = (‖toC x‖ : ℂ) * ν k) →
      ∀ᶠ k in atTop, c ≤ ∫ z in ball (-Complex.I) (1 / 2), occ (G k) (ν k) z

/-! ### Existence of the limit from the parts -/

namespace Limit

theorem hundred_le_D (G : Agg) : 100 ≤ G.D := by
  unfold Agg.D
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem r_pos (G : Agg) : 0 < G.r := by
  have h : (0 : ℝ) < G.n := by exact_mod_cast G.one_le
  exact Real.sqrt_pos.2 (div_pos h Real.pi_pos)

theorem measurable_siteOf : Measurable siteOf := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact (Complex.measurable_re.add_const _).floor
  · exact (Complex.measurable_im.add_const _).floor

theorem measurable_occ (G : Agg) (ν : ℂ) : Measurable (occ G ν) := by
  have h1 : Measurable fun z => frame G.r G.D ν z := by
    unfold frame
    fun_prop
  exact (measurable_of_countable (G.A.indicator fun _ => (1 : ℝ))).comp (measurable_siteOf.comp h1)

theorem occ_mem (G : Agg) (ν z : ℂ) : 0 ≤ occ G ν z ∧ occ G ν z ≤ 1 := by
  unfold occ
  by_cases h : siteOf (frame G.r G.D ν z) ∈ G.A
  · rw [indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩

theorem interp_site (f : Z2 → ℝ) (x : Z2) : interp f (toC x) = f x := by
  have h0 : (toC x).re = (x 0 : ℝ) := rfl
  have h1 : (toC x).im = (x 1 : ℝ) := rfl
  have e : (![x 0, x 1] : Z2) = x := by
    funext i; fin_cases i <;> rfl
  unfold interp
  rw [h0, h1, Int.floor_intCast, Int.floor_intCast, Int.fract_intCast, Int.fract_intCast, e]
  ring

/-- A site without a departure at which the radial error is attained is a zero of the rescaled function. -/
theorem rescaled_zero_site (G : Agg) (x : Z2) (hv : G.v x = 0) (hx : G.r + 100 = zdNorm x + G.D) (ν : ℂ)
    (hν : toC x = (‖toC x‖ : ℂ) * ν) : rescaled G ν (((1 - 100 / G.D : ℝ) : ℂ) * Complex.I) = 0 := by
  have hD : G.D ≠ 0 := by
    have := hundred_le_D G
    linarith
  have hn : ‖toC x‖ = G.r + 100 - G.D := by
    have : zdNorm x = ‖toC x‖ := by
      rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
      simp [toC, sq]
    linarith
  have hf : frame G.r G.D ν (((1 - 100 / G.D : ℝ) : ℂ) * Complex.I) = toC x := by
    rw [hν, hn, frame, mul_comm]
    congr 1
    have hD' : (G.D : ℂ) ≠ 0 := by exact_mod_cast hD
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [rescaled, hf, interp_site, Agg.U, hv]
  simp

theorem exists_normal (x : Z2) (hx : 0 < zdNorm x) : ∃ ν : ℂ, ‖ν‖ = 1 ∧ toC x = (‖toC x‖ : ℂ) * ν := by
  have e : zdNorm x = ‖toC x‖ := by
    rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
    simp [toC, sq]
  rw [e] at hx
  have h0 : (‖toC x‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨toC x / (‖toC x‖ : ℂ), ?_, (mul_div_cancel₀ _ h0).symm⟩
  rw [norm_div, Complex.norm_real, norm_norm, div_self hx.ne']

end Limit

open Limit in
/-- A limit exists, from the six parts. -/
theorem LimitExists_of (h1 : LimitBounds) (h2 : LimitCompact) (h3 : LimitEquation) (h4 : LimitSupport)
    (h5 : LimitClose) (h6 : LimitTrace) : LimitExists := by
  intro C G hD hr hb
  obtain ⟨c, hc, htr⟩ := h6
  -- the two types of extremal sites
  set Z : ℕ → Prop := fun k => ∃ x, (G k).v x = 0 ∧ (G k).r + 100 = zdNorm x + (G k).D ∧ 0 < zdNorm x with hZ
  set O : ℕ → Prop := fun k => ∃ x ∈ (G k).A, zdNorm x + 100 = (G k).r + (G k).D ∧ 0 < zdNorm x with hO
  have hZO : ∀ᶠ k in atTop, Z k ∨ O k := by
    filter_upwards [hD.eventually_gt_atTop 100, hr.eventually_lt_const one_pos] with k hk hk1
    have hrk := r_pos (G k)
    rw [div_lt_one hrk] at hk1
    rcases (deviationBasic_holds (G k)).2.2.2 with h | ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · exact absurd h hk.ne'
    · exact Or.inr ⟨x, hx, e, by linarith⟩
    · exact Or.inl ⟨x, hx, e, by linarith⟩
  have htype : ∃ τ : ℕ → ℕ, StrictMono τ ∧ ((∀ k, Z (τ k)) ∨ ∀ k, O (τ k)) := by
    rcases frequently_or_distrib.1 hZO.frequently with h | h
    · obtain ⟨τ, hτ, h⟩ := extraction_of_frequently_atTop h
      exact ⟨τ, hτ, Or.inl h⟩
    · obtain ⟨τ, hτ, h⟩ := extraction_of_frequently_atTop h
      exact ⟨τ, hτ, Or.inr h⟩
  obtain ⟨τ, hτ, htype⟩ := htype
  -- the normals
  have hnormal : ∃ ν : ℕ → ℂ, (∀ k, ‖ν k‖ = 1) ∧
      ((∀ k, ∃ x, (G (τ k)).v x = 0 ∧ (G (τ k)).r + 100 = zdNorm x + (G (τ k)).D ∧ toC x = (‖toC x‖ : ℂ) * ν k) ∨
        ∀ k, ∃ x ∈ (G (τ k)).A, zdNorm x + 100 = (G (τ k)).r + (G (τ k)).D ∧ toC x = (‖toC x‖ : ℂ) * ν k) := by
    rcases htype with h | h
    · choose x hv he hp using h
      choose ν hν hx using fun k => exists_normal (x k) (hp k)
      exact ⟨ν, hν, Or.inl fun k => ⟨x k, hv k, he k, hx k⟩⟩
    · choose x hA he hp using h
      choose ν hν hx using fun k => exists_normal (x k) (hp k)
      exact ⟨ν, hν, Or.inr fun k => ⟨x k, hA k, he k, hx k⟩⟩
  obtain ⟨ν, hν, hsite⟩ := hnormal
  have hB : Blowup (fun k => G (τ k)) ν :=
    ⟨hD.comp hτ.tendsto_atTop, hr.comp hτ.tendsto_atTop, hν⟩
  -- the limit
  obtain ⟨σ, hσ, f, ρ, hfc, hρm, hρ, hu, hw⟩ := h2 (fun k => rescaled (G (τ k)) (ν k))
    (fun k => occ (G (τ k)) (ν k)) (fun k => measurable_occ _ _) (fun k z => occ_mem _ _ z) (fun R => by
      obtain ⟨L, M, h⟩ := h1 _ _ hB R
      refine ⟨L, M, h.mono fun k hk => ⟨fun z hz => ?_, hk.2⟩⟩
      rw [abs_of_nonneg (hk.1 z hz).1]
      exact (hk.1 z hz).2)
  have hB' : Blowup (fun k => G (τ (σ k))) (fun k => ν (σ k)) :=
    ⟨hB.large.comp hσ.tendsto_atTop, hB.small.comp hσ.tendsto_atTop, fun k => hν _⟩
  have hpt : ∀ z, Tendsto (fun k => rescaled (G (τ (σ k))) (ν (σ k)) z) atTop (nhds (f z)) := fun z =>
    hu.tendsto_comp hfc.continuousAt tendsto_const_nhds
  have hsupp := h4 _ _ hB' f ρ hfc hρm hρ hu hw
  obtain ⟨M, hM⟩ := h5 C _ _ hB' (fun R => (hτ.comp hσ).tendsto_atTop.eventually (hb R))
  have hlim : IsLimit f ρ := by
    refine ⟨hfc, fun z => ?_, hρm, hρ, hsupp.1, hsupp.2, ⟨M, fun z => ?_⟩, h3 _ _ hB' f ρ hfc hρm hρ hu hw⟩
    · refine ge_of_tendsto (hpt z) ?_
      obtain ⟨L, N, h⟩ := h1 _ _ hB' ‖z‖
      exact h.mono fun k hk => (hk.1 z le_rfl).1
    · exact le_of_tendsto ((hpt z).sub_const _).abs (hM z)
  refine ⟨f, ρ, hlim, ?_⟩
  -- the trace of the extremal site
  rcases hsite with h | h
  · left
    have hz : Tendsto (fun k => ((1 - 100 / (G (τ (σ k))).D : ℝ) : ℂ) * Complex.I) atTop (nhds Complex.I) := by
      have h0 : Tendsto (fun k => (1 - 100 / (G (τ (σ k))).D : ℝ)) atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (100 : ℝ))).div_atTop hB'.large
        simpa using this.const_sub 1
      have := ((Complex.continuous_ofReal.tendsto _).comp h0).mul_const Complex.I
      simpa [Function.comp_def] using this
    have h2 := hu.tendsto_comp hfc.continuousAt hz
    have h3 : (fun k => rescaled (G (τ (σ k))) (ν (σ k)) (((1 - 100 / (G (τ (σ k))).D : ℝ) : ℂ) * Complex.I)) =
        fun _ => 0 := by
      funext k
      obtain ⟨x, hv, he, hx⟩ := h (σ k)
      exact rescaled_zero_site _ x hv he _ hx
    rw [h3] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · right
    have hind : Integrable ((ball (-Complex.I) (1 / 2)).indicator fun _ => (1 : ℝ)) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    have e : ∀ g : ℂ → ℝ, ∫ z, g z * (ball (-Complex.I) (1 / 2)).indicator (fun _ => (1 : ℝ)) z =
        ∫ z in ball (-Complex.I) (1 / 2), g z := by
      intro g
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ ball (-Complex.I) (1 / 2)
      · simp only [indicator_of_mem hz, mul_one]
      · simp only [indicator_of_notMem hz, mul_zero]
    have h2 := hw _ hind
    simp only [e] at h2
    exact hc.trans_le (ge_of_tendsto h2 (htr _ _ hB' fun k => h (σ k)))

end AlignedRotor
