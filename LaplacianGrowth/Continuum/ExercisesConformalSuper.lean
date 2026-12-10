import LaplacianGrowth.Continuum.ExercisesConformalSuperNull
import LaplacianGrowth.Continuum.ExercisesConformalSuperApprox

/-!
# A superharmonic function composed with a nonconstant holomorphic map (`x.conformalsuper`)

Exercise `x.conformalsuper` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2402;
solution in `chapter-solutions.tex`, lines 620-681): if `Ω₂ ⊂ ℂ` is open, `Ω₁ ⊂ ℂ` is a domain, `u` is superharmonic on
`Ω₂` and `ψ : Ω₁ → Ω₂` is holomorphic and nonconstant, then `u ∘ ψ` is superharmonic on `Ω₁`. The approximations
`u_n` and the pullbacks `u_n ∘ ψ` are in `ExercisesConformalSuperApprox.lean`, the null preimages in
`ExercisesConformalSuperNull.lean`. In the order of the solution:

* lines 643-646 (`exists_radius`, `mem_innerOpen_of_dist`): `ρ > 0` and the compact `K = 𝔹̄(ψ(z₀), 2δ) ⊂ Ω₂` with
  `𝔹̄(z₀, 3ρ) ⊂ Ω₁` and `ψ(𝔹̄(z₀, 3ρ)) ⊂ 𝔹(ψ(z₀), δ)`, inside the interior of `K`; for `1/n < δ`,
  `𝔹(w, 1/n) ⊂ K` for `w ∈ ψ(𝔹̄(z₀, 3ρ))`;
* lines 652-664 (`lintegral_le_of_fatou`): Fatou's lemma for the nonnegative functions `u_n ∘ ψ - L` (Mathlib's
  `lintegral_liminf_le'`), with `Avg(u_n ∘ ψ) ≤ u_n ∘ ψ` at the centre and `u_n ≤ u`;
* lines 665-668 (`integrableOn_of_fatou`): hence `u ∘ ψ` is integrable on `𝔹(z₁, 2ρ) ⊃ 𝔹(z₀, ρ)`;
* lines 669-679 (`setAverage_le_of_fatou`): the same Fatou argument on every ball in `𝔹(z₀, ρ)` gives
  `Avg_r(u ∘ ψ)(z) ≤ (u ∘ ψ)(z)`;
* line 680 (`isSuperharmonicAt_comp`, `isSuperharmonicOn_comp`): `z₀` was arbitrary.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ConformalSuper

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### Fatou's lemma for the averages (lines 652-679) -/

section Fatou

variable {f : ℕ → ℂ → ℝ} {g : ℂ → EReal} {L : ℝ} {y : ℂ} {r : ℝ}

/-- FILL: `a ≤ b` in `ℝ` when `a ≤ b` in `[-∞, +∞]` and `b < ∞`. -/
theorem le_toReal_of_coe_le {a : ℝ} {b : EReal} (h : (a : EReal) ≤ b) (hb : b ≠ ⊤) : a ≤ b.toReal := by
  have h' := EReal.toReal_le_toReal h (EReal.coe_ne_bot a) hb
  rwa [EReal.toReal_coe] at h'

/-- FILL: at almost every point of the ball, `g` is finite, `f_n → g` in `ℝ`, and `g ≥ L` (the limit of functions
at least `L`). -/
theorem ae_tendsto_toReal (hlow : ∀ n, ∀ z ∈ closedBall y r, L ≤ f n z)
    (hlim : ∀ᵐ z ∂(volume.restrict (ball y r)), Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (g z)) ∧ g z ≠ ⊤) :
    ∀ᵐ z ∂(volume.restrict (ball y r)), Tendsto (fun n => f n z) atTop (𝓝 (g z).toReal) ∧ L ≤ (g z).toReal := by
  filter_upwards [hlim, ae_restrict_mem measurableSet_ball] with z hz hzb
  have hL : (L : EReal) ≤ g z :=
    ge_of_tendsto' hz.1 fun n => EReal.coe_le_coe_iff.2 (hlow n z (ball_subset_closedBall hzb))
  have hbot : g z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot L) hL
  have ht := (EReal.tendsto_toReal hz.2 hbot).comp hz.1
  exact ⟨by simpa [Function.comp_def] using ht, le_toReal_of_coe_le hL hz.2⟩

/-- Solution lines 652-664, the display multiplied by `|𝔹(y, r)|`: by Fatou's lemma, applied to the nonnegative
functions `f_n - L` (here `f_n = u_n ∘ ψ`, `g = u ∘ ψ`),
`∫_{𝔹(y, r)} (g - L) ≤ liminf ∫_{𝔹(y, r)} (f_n - L) ≤ |𝔹(y, r)| (g(y) - L)`, the second inequality from
`Avg_r f_n(y) ≤ f_n(y) ≤ g(y)`. FILL: the integrals of `f_n - L` are finite (`f_n` is continuous on the closed ball). -/
theorem lintegral_le_of_fatou (hcont : ∀ n, ContinuousOn (f n) (closedBall y r))
    (hlow : ∀ n, ∀ z ∈ closedBall y r, L ≤ f n z) (hmv : ∀ n, ⨍ z in ball y r, f n z ≤ f n y)
    (hle : ∀ n, (f n y : EReal) ≤ g y)
    (hlim : ∀ᵐ z ∂(volume.restrict (ball y r)), Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (g z)) ∧ g z ≠ ⊤)
    (hy : g y ≠ ⊤) :
    ∫⁻ z in ball y r, ENNReal.ofReal ((g z).toReal - L) ≤
      ENNReal.ofReal (volume.real (ball y r) * ((g y).toReal - L)) := by
  have hreal := ae_tendsto_toReal hlow hlim
  have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (f n z - L)) (volume.restrict (ball y r)) := fun n =>
    ((((hcont n).mono ball_subset_closedBall).aemeasurable measurableSet_ball).sub_const L).ennreal_ofReal
  have hliminf : (fun z => ENNReal.ofReal ((g z).toReal - L)) =ᵐ[volume.restrict (ball y r)]
      fun z => liminf (fun n => ENNReal.ofReal (f n z - L)) atTop := by
    filter_upwards [hreal] with z hz
    exact ((ENNReal.tendsto_ofReal (hz.1.sub_const L)).liminf_eq).symm
  have hbound : ∀ n, ∫⁻ z in ball y r, ENNReal.ofReal (f n z - L) ≤
      ENNReal.ofReal (volume.real (ball y r) * ((g y).toReal - L)) := fun n => by
    have hfi : IntegrableOn (f n) (ball y r) :=
      ((hcont n).integrableOn_compact (isCompact_closedBall y r)).mono_set ball_subset_closedBall
    have hint : IntegrableOn (fun z => f n z - L) (ball y r) :=
      hfi.sub (integrableOn_const measure_ball_lt_top.ne)
    have hnn : 0 ≤ᵐ[volume.restrict (ball y r)] fun z => f n z - L := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact sub_nonneg.2 (hlow n z (ball_subset_closedBall hz))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ z in ball y r, f n z = volume.real (ball y r) * ⨍ z in ball y r, f n z := by
      rw [← smul_eq_mul]
      exact (measure_smul_setAverage _ measure_ball_lt_top.ne).symm
    rw [integral_sub hfi (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul, e]
    have hv : 0 ≤ volume.real (ball y r) := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left (hmv n) hv, mul_le_mul_of_nonneg_left (le_toReal_of_coe_le (hle n) hy) hv]
  calc ∫⁻ z in ball y r, ENNReal.ofReal ((g z).toReal - L)
      = ∫⁻ z in ball y r, liminf (fun n => ENNReal.ofReal (f n z - L)) atTop := lintegral_congr_ae hliminf
    _ ≤ liminf (fun n => ∫⁻ z in ball y r, ENNReal.ofReal (f n z - L)) atTop := lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- Solution lines 665-668: "it follows that `u ∘ ψ` is integrable" on the ball (the lower bound `L` is common, and
`∫ (u ∘ ψ - L) < ∞` by `lintegral_le_of_fatou`). FILL: `u ∘ ψ` is measurable on the ball as an almost everywhere limit
of the continuous `u_n ∘ ψ`. -/
theorem integrableOn_of_fatou (hcont : ∀ n, ContinuousOn (f n) (closedBall y r))
    (hlow : ∀ n, ∀ z ∈ closedBall y r, L ≤ f n z) (hmv : ∀ n, ⨍ z in ball y r, f n z ≤ f n y)
    (hle : ∀ n, (f n y : EReal) ≤ g y)
    (hlim : ∀ᵐ z ∂(volume.restrict (ball y r)), Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (g z)) ∧ g z ≠ ⊤)
    (hy : g y ≠ ⊤) : IntegrableOn (fun z => (g z).toReal) (ball y r) := by
  have hreal := ae_tendsto_toReal hlow hlim
  have hmeas : AEStronglyMeasurable (fun z => (g z).toReal) (volume.restrict (ball y r)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hcont n).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (hreal.mono fun z hz => hz.1)
  have hnn : 0 ≤ᵐ[volume.restrict (ball y r)] fun z => (g z).toReal - L :=
    hreal.mono fun z hz => sub_nonneg.2 hz.2
  have hI : Integrable (fun z => (g z).toReal - L) (volume.restrict (ball y r)) :=
    ⟨hmeas.sub aestronglyMeasurable_const, (hasFiniteIntegral_iff_ofReal hnn).2
      ((lintegral_le_of_fatou hcont hlow hmv hle hlim hy).trans_lt ENNReal.ofReal_lt_top)⟩
  have hc : Integrable (fun _ : ℂ => L) (volume.restrict (ball y r)) := integrableOn_const measure_ball_lt_top.ne
  exact (hI.add hc).congr (ae_of_all _ fun z => by simp)

/-- Solution lines 669-679: "the same Fatou argument applied to every ball contained in `𝔹(z₀, ρ)` gives
`Avg_r(u ∘ ψ)(z) ≤ liminf Avg_r(u_n ∘ ψ)(z) ≤ liminf (u_n ∘ ψ)(z) ≤ (u ∘ ψ)(z)`" (from `lintegral_le_of_fatou`
divided by `|𝔹(y, r)|`, `u ∘ ψ` being integrable there). -/
theorem setAverage_le_of_fatou (hr : 0 < r) (hcont : ∀ n, ContinuousOn (f n) (closedBall y r))
    (hlow : ∀ n, ∀ z ∈ closedBall y r, L ≤ f n z) (hmv : ∀ n, ⨍ z in ball y r, f n z ≤ f n y)
    (hle : ∀ n, (f n y : EReal) ≤ g y)
    (hlim : ∀ᵐ z ∂(volume.restrict (ball y r)), Tendsto (fun n => (f n z : EReal)) atTop (𝓝 (g z)) ∧ g z ≠ ⊤)
    (hy : g y ≠ ⊤) (hint : IntegrableOn (fun z => (g z).toReal) (ball y r)) :
    ⨍ z in ball y r, (g z).toReal ≤ (g y).toReal := by
  have hreal := ae_tendsto_toReal hlow hlim
  have hnn : 0 ≤ᵐ[volume.restrict (ball y r)] fun z => (g z).toReal - L :=
    hreal.mono fun z hz => sub_nonneg.2 hz.2
  have hI : Integrable (fun z => (g z).toReal - L) (volume.restrict (ball y r)) :=
    hint.sub (integrableOn_const measure_ball_lt_top.ne)
  have hLy : L ≤ (g y).toReal :=
    (hlow 0 y (mem_closedBall_self hr.le)).trans (le_toReal_of_coe_le (hle 0) hy)
  have h1 : ∫ z in ball y r, ((g z).toReal - L) ≤ volume.real (ball y r) * ((g y).toReal - L) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hI.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg measureReal_nonneg (sub_nonneg.2 hLy))
      (lintegral_le_of_fatou hcont hlow hmv hle hlim hy)
  have hpos : 0 < volume.real (ball y r) :=
    ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have e : ∫ z in ball y r, (g z).toReal = volume.real (ball y r) * ⨍ z in ball y r, (g z).toReal := by
    rw [← smul_eq_mul]
    exact (measure_smul_setAverage _ measure_ball_lt_top.ne).symm
  rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul, e] at h1
  exact le_of_mul_le_mul_left (by nlinarith) hpos

end Fatou

/-! ### The proof (lines 643-680) -/

variable {Ω₁ Ω₂ : Set ℂ} {u : ℂ → EReal} {ψ : ℂ → ℂ}

/-- Solution lines 643-646: "choose `ρ > 0` and a compact set `K ⊂ Ω₂` such that `𝔹̄(z₀, 3ρ) ⊂ Ω₁` and
`ψ(𝔹̄(z₀, 3ρ))` lies in the interior of `K`". FILL: `K = 𝔹̄(ψ(z₀), 2δ)` and `ψ(𝔹̄(z₀, 3ρ)) ⊂ 𝔹(ψ(z₀), δ)`, by the
continuity of `ψ`. -/
theorem exists_radius (hΩ₁ : IsOpen Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁) (hΩ₂ : IsOpen Ω₂) (hmaps : MapsTo ψ Ω₁ Ω₂)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω₁) :
    ∃ ρ > 0, ∃ δ > 0, closedBall z₀ (3 * ρ) ⊆ Ω₁ ∧ closedBall (ψ z₀) (2 * δ) ⊆ Ω₂ ∧
      ∀ z ∈ closedBall z₀ (3 * ρ), dist (ψ z) (ψ z₀) < δ := by
  obtain ⟨η, hη, hηΩ⟩ := Metric.isOpen_iff.1 hΩ₂ _ (hmaps hz₀)
  obtain ⟨η₁, hη₁, hη₁Ω⟩ := Metric.isOpen_iff.1 hΩ₁ _ hz₀
  have hc : ContinuousAt ψ z₀ := hψ.continuousOn.continuousAt (hΩ₁.mem_nhds hz₀)
  obtain ⟨ρ', hρ', hψρ⟩ := Metric.continuousAt_iff.1 hc (η / 3) (by positivity)
  have hm : 0 < min ρ' η₁ := lt_min hρ' hη₁
  refine ⟨min ρ' η₁ / 4, by positivity, η / 3, by positivity, ?_, ?_, fun z hz => hψρ ?_⟩
  · exact (closedBall_subset_ball (by linarith)).trans ((ball_subset_ball (min_le_right ρ' η₁)).trans hη₁Ω)
  · exact (closedBall_subset_ball (by linarith)).trans hηΩ
  · have := mem_closedBall.1 hz
    linarith [min_le_left ρ' η₁]

/-- Solution lines 646-650: for `1/n < δ` and `w ∈ 𝔹(ψ(z₀), δ)`, `w ∈ (Ω₂)_{1/n}` and `𝔹̄(w, 1/n) ⊂ K`. -/
theorem mem_innerOpen_of_dist (hΩ₂ : IsOpen Ω₂) {ε δ : ℝ} (hε : ε < δ) {w w₀ : ℂ} (hw : dist w w₀ < δ)
    (hK : closedBall w₀ (2 * δ) ⊆ Ω₂) :
    w ∈ innerOpen Ω₂ ε ∧ closedBall w ε ⊆ closedBall w₀ (2 * δ) := by
  have hδ : 0 < δ := (dist_nonneg).trans_lt hw
  have hB : ball w δ ⊆ Ω₂ := (ball_subset_ball' (by linarith)).trans (ball_subset_closedBall.trans hK)
  refine ⟨⟨hB (mem_ball_self hδ), ?_⟩, closedBall_subset_closedBall' (by linarith)⟩
  -- the distance from `w` to `∂Ω₂` is at least `δ > ε`: no point of `∂Ω₂` lies in `𝔹(w, δ) ⊂ Ω₂`
  refine ((ENNReal.ofReal_lt_ofReal_iff hδ).2 hε).trans_le (Metric.le_infEDist.2 fun p hp => ?_)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hpw => ?_)
  have hpΩ : p ∈ Ω₂ := hB (mem_ball.2 (by rw [dist_comm]; exact hpw))
  rw [hΩ₂.frontier_eq] at hp
  exact hp.2 hpΩ

/-- Solution lines 643-680 at the point `z₀`: `u ∘ ψ` is superharmonic at `z₀`, with the neighbourhood
`W = 𝔹(z₀, ρ)` of `d.superharmonic`. The sequence is `f_n = u_{n + n₀} ∘ ψ` with `1/(n₀ + 1) < δ` ("for all
sufficiently large `n`"); `L` is the lower bound of `u` on `K` (line 647); `u_n ∘ ψ → u ∘ ψ` and `u ∘ ψ < ∞` almost
everywhere in `Ω₁` (lines 632-641); `z₁ ∈ 𝔹(z₀, ρ/4)` with `u(ψ(z₁)) < ∞` (line 652). -/
theorem isSuperharmonicAt_comp (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hu : IsSuperharmonicOn Ω₂ u) (hψ : DifferentiableOn ℂ ψ Ω₁) (hmaps : MapsTo ψ Ω₁ Ω₂)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω₁) : IsSuperharmonicAt (u ∘ ψ) z₀ := by
  obtain ⟨ρ, hρ, δ, hδ, hB, hK, hψB⟩ := exists_radius hΩ₁ hψ hΩ₂ hmaps hz₀
  obtain ⟨L, hL⟩ := exists_lower_bound hu (isCompact_closedBall (ψ z₀) (2 * δ)) hK
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  set f : ℕ → ℂ → ℝ := fun n z => approx Ω₂ u (1 / (((n + n₀ : ℕ) : ℝ) + 1)) (ψ z) with hf
  have hεpos : ∀ n : ℕ, 0 < 1 / (((n + n₀ : ℕ) : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hεδ : ∀ n : ℕ, 1 / (((n + n₀ : ℕ) : ℝ) + 1) < δ := fun n => by
    have h1 : (n₀ : ℝ) + 1 ≤ ((n + n₀ : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le (by positivity) h1).trans_lt hn₀
  have hgood : ∀ n, ∀ z ∈ closedBall z₀ (3 * ρ), ψ z ∈ innerOpen Ω₂ (1 / (((n + n₀ : ℕ) : ℝ) + 1)) ∧
      closedBall (ψ z) (1 / (((n + n₀ : ℕ) : ℝ) + 1)) ⊆ closedBall (ψ z₀) (2 * δ) :=
    fun n z hz => mem_innerOpen_of_dist hΩ₂ (hεδ n) (hψB z hz) hK
  have hae : ∀ᵐ z ∂(volume.restrict Ω₁),
      Tendsto (fun n : ℕ => (approx Ω₂ u (1 / ((n : ℝ) + 1)) (ψ z) : EReal)) atTop (𝓝 (u (ψ z))) ∧ u (ψ z) ≠ ⊤ :=
    ae_comp_of_ae hΩ₁ hconn hψ hnc hΩ₂ hmaps ((ae_tendsto_approx hΩ₂ hu).and (ae_ne_top hΩ₂ hu))
  -- the hypotheses of the Fatou argument, on every ball `𝔹(y, r)` with `𝔹̄(y, r) ⊂ 𝔹̄(z₀, 3ρ)`
  have hH : ∀ (y : ℂ) (r : ℝ), 0 < r → closedBall y r ⊆ closedBall z₀ (3 * ρ) →
      (∀ n, ContinuousOn (f n) (closedBall y r)) ∧ (∀ n, ∀ z ∈ closedBall y r, L ≤ f n z) ∧
      (∀ n, ⨍ z in ball y r, f n z ≤ f n y) ∧ (∀ n, (f n y : EReal) ≤ (u ∘ ψ) y) ∧
      ∀ᵐ z ∂(volume.restrict (ball y r)),
        Tendsto (fun n => (f n z : EReal)) atTop (𝓝 ((u ∘ ψ) z)) ∧ (u ∘ ψ) z ≠ ⊤ := by
    intro y r hr hyr
    refine ⟨fun n z hz => ?_, fun n z hz => ?_, fun n => ?_, fun n => ?_, ?_⟩
    · have hc := (contDiffAt_approx hΩ₂ hu (hεpos n) ((hgood n z (hyr hz)).2.trans hK)).continuousAt
      exact (hc.comp (hψ.continuousOn.continuousAt (hΩ₁.mem_nhds (hB (hyr hz))))).continuousWithinAt
    · exact le_approx hu (hεpos n) ((hgood n z (hyr hz)).2.trans hK)
        fun y' hy' => hL y' ((hgood n z (hyr hz)).2 hy')
    · exact setAverage_approx_comp_le hΩ₁ hψ hΩ₂ hu (hεpos n) hr
        (hyr.trans fun z hz => ⟨hB hz, (hgood n z hz).1⟩)
    · exact approx_le hΩ₂ hu (hεpos n) ((hgood n y (hyr (mem_closedBall_self hr.le))).2.trans hK)
    · exact (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans (hyr.trans hB)) hae).mono
        fun z hz => ⟨hz.1.comp (tendsto_add_atTop_nat n₀), hz.2⟩
  have hρ3 : closedBall z₀ ρ ⊆ closedBall z₀ (3 * ρ) := closedBall_subset_closedBall (by linarith)
  -- `z₁ ∈ 𝔹(z₀, ρ/4)` with `u(ψ(z₁)) < ∞` (line 652)
  obtain ⟨z₁, hz₁b, hz₁⟩ : ∃ z, z ∈ ball z₀ (ρ / 4) ∧ u (ψ z) ≠ ⊤ := by
    have hsub : ball z₀ (ρ / 4) ⊆ Ω₁ :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hB)
    have hne : volume.restrict (ball z₀ (ρ / 4)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (measure_ball_pos volume z₀ (by positivity)).ne'
    haveI := ae_neBot.2 hne
    exact ((ae_restrict_mem measurableSet_ball).and
      (ae_restrict_of_ae_restrict_of_subset hsub (hae.mono fun z hz => hz.2))).exists
  have hd₁ := mem_ball.1 hz₁b
  have h₁ : closedBall z₁ (2 * ρ) ⊆ closedBall z₀ (3 * ρ) := closedBall_subset_closedBall' (by linarith)
  have hsub₀ : ball z₀ ρ ⊆ ball z₁ (2 * ρ) := ball_subset_ball' (by rw [dist_comm]; linarith)
  -- lines 652-668: `u ∘ ψ` is integrable on `𝔹(z₁, 2ρ) ⊃ 𝔹(z₀, ρ)`
  obtain ⟨c1, c2, c3, c4, c5⟩ := hH z₁ (2 * ρ) (by positivity) h₁
  have hint₁ := integrableOn_of_fatou c1 c2 c3 c4 c5 hz₁
  refine ⟨ball z₀ ρ, ball_mem_nhds z₀ hρ, ⟨?_, hint₁.mono_set hsub₀⟩, fun y r hr hyr => ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans (hρ3.trans hB)) hae,
      ae_restrict_mem measurableSet_ball] with z hz hzb
    exact ⟨hz.2, hu.1 _ (hmaps (hB (hρ3 (ball_subset_closedBall hzb))))⟩
  -- lines 669-679: the mean value inequality on every ball `𝔹(y, r) ⊂ 𝔹(z₀, ρ)`
  have hcl : closedBall y r ⊆ closedBall z₀ ρ := by
    rw [← closure_ball y hr.ne']
    exact (closure_mono hyr).trans closure_ball_subset_closedBall
  by_cases htop : u (ψ y) = ⊤
  · show _ ≤ u (ψ y)
    rw [htop]
    exact le_top
  obtain ⟨d1, d2, d3, d4, d5⟩ := hH y r hr (hcl.trans hρ3)
  have hmv := setAverage_le_of_fatou hr d1 d2 d3 d4 d5 htop (hint₁.mono_set (hyr.trans hsub₀))
  have hbot := hu.1 _ (hmaps (hB (hρ3 (hcl (mem_closedBall_self hr.le)))))
  calc ((⨍ z in ball y r, ((u ∘ ψ) z).toReal : ℝ) : EReal) ≤ (((u ∘ ψ) y).toReal : EReal) :=
        EReal.coe_le_coe_iff.2 hmv
    _ = (u ∘ ψ) y := EReal.coe_toReal htop hbot

/-- Exercise `x.conformalsuper` (solution lines 620-681): `u ∘ ψ` is superharmonic on `Ω₁` (`u ∘ ψ ≠ -∞` on `Ω₁`
because `u ≠ -∞` on `Ω₂ ⊃ ψ(Ω₁)`; superharmonic at every point by `isSuperharmonicAt_comp`, line 680, "since `z₀`
was arbitrary"). -/
theorem isSuperharmonicOn_comp (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hu : IsSuperharmonicOn Ω₂ u) (hψ : DifferentiableOn ℂ ψ Ω₁) (hmaps : MapsTo ψ Ω₁ Ω₂)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) : IsSuperharmonicOn Ω₁ (u ∘ ψ) :=
  ⟨fun _ hz => hu.1 _ (hmaps hz), fun _ hz₀ => isSuperharmonicAt_comp hΩ₁ hconn hΩ₂ hu hψ hmaps hnc hz₀⟩

end LaplacianGrowth.Continuum.ConformalSuper
