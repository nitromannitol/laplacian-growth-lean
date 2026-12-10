import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.SphereAverage
import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# `l.allsmallballs` and `l.averagesaresuperharmonic` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

## `l.allsmallballs`: the mean value inequality for all small balls

Lemma `l.allsmallballs` (statement lines 583-586): if `Ω` is a bounded domain and `u` is superharmonic in a neighbourhood
of `Ω̄`, there is `δ > 0` with `Avg_r u ≤ u` on `Ω̄` for all `0 < r ≤ δ`. The book leaves the proof to Exercise
`x.allsmallballs` (line 2496, "Use a compactness argument"); its printed solution is Solution `allsmallballs` of
`chapter-solutions.tex` (lines 807-817), which is followed here, in its order. Map of the Lean names to the book:

* Solution lines 808-809, "For each `x ∈ Ω̄` there is a ball `B_x = 𝔹(x, r_x)` such that the mean value inequality holds on
  all balls contained in `B_x`": `IsSuperharmonicAt` at `x` gives a neighbourhood `W` of `x` with the mean value inequality
  for all balls in `W`, and `B_x` is a ball in `W`.
* Solution lines 810-812, "Since `Ω̄` is compact, the open cover of `Ω̄` by the balls `𝔹(x, r_x/2)` has a finite subcover
  `𝔹(x_i, r_{x_i}/2)`, `1 ≤ i ≤ n`" (`IsCompact.elim_nhds_subcover`): `exists_delta_of_isCompact`, for a compact set `K` in
  place of `Ω̄`. FILL: if `K` is empty there is no `x_i`; then every `δ` works.
* Solution lines 812-816, "Let `δ = min(r_{x_1}, …, r_{x_n})/2`. Then for every `x ∈ Ω̄` and every `r ≤ δ` we have
  `𝔹(x, r) ⊂ B_{x_i}` for some `i`, hence `Avg_r u(x) ≤ u(x)`": the same lemma; `𝔹(x, r) ⊂ 𝔹(x_i, r_{x_i})` since
  `dist(z, x_i) < r + r_{x_i}/2 ≤ r_{x_i}`.
* Statement lines 585 (`Ω` bounded, so `Ω̄` is compact): `allSmallBalls`. The hypotheses "domain" (connected) and "open" are
  not used.

## `l.averagesaresuperharmonic`: the averages of a superharmonic function

Lemma `l.averagesaresuperharmonic` (statement lines 590-596, proof lines 598-611): let `x ∈ ℝ^d`, `r > 0`, `Ω ⊃ 𝔹̄(x, r)`
open and `u` superharmonic in `Ω`; (a) `Avg_r u` is superharmonic at `x`; (b) if `u` is continuous, `avg_r u` is
superharmonic at `x`. The proof is the book's, in the book's order (FILL = a step the book leaves to the reader):

* Line 599, "By compactness there exists `r₁ > r` such that `𝔹̄(x, r₁) ⊂ Ω`", and line 600, "By Lemma `l.allsmallballs` there
  exists `δ > 0` such that `Avg_ρ u ≤ u` on `𝔹(x, r₁)` for all `ρ ≤ δ`": `exists_radii` (`AllBalls.exists_lt_closedBall_subset`
  and `allSmallBalls` for the bounded `𝔹(x, r₁)`, whose closure `𝔹̄(x, r₁)` lies in `Ω`). Line 600, "`U` the open ball of radius
  `min(δ, r₁ - r)` centered at `x`": `U = ball x s` in `isSuperharmonicAt_eBallAvg` and `isSuperharmonicAt_sphereAvg`.
* Lines 602-605, (a), "By Fubini's theorem, for all balls `𝔹(y, ρ) ⊂ U`, `Avg_ρ Avg_r u(y) = Avg_r Avg_ρ u(y) ≤ Avg_r u(y)`":
  `average_ball_average_le` (Fubini's theorem `integral_integral_swap` for the translated averages `⨍_{a ∈ 𝔹(0, ρ)}` and
  `⨍_{b ∈ 𝔹(0, r)}`, then the mean value inequality for `ρ ≤ δ`), with the measure `τ` the Lebesgue measure on `𝔹(0, r)`
  and `φ = id`; `isSuperharmonicAt_eBallAvg`. FILLs, all for the definition `IsSuperharmonicAt` (`Continuum/Basic.lean`,
  `u` takes values in `[-∞, +∞]`, `Avg_r u` uses the real part `(u y).toReal`, and `u ∈ L¹` means the real part is
  integrable and `u` is finite almost everywhere): `integrableOn_ae_ne_top` (`u ∈ L¹(𝔹̄(x, r₁))` and `u < +∞` almost
  everywhere there, by `IsCompact.induction_on` from the neighbourhoods `W` of the definition); a strongly measurable
  representative `g` of the real part of `u` on `𝔹̄(x, r₁)`, so that the function `(a, b) ↦ g(y + a + b)` of Fubini's theorem
  is measurable; `integrable_double` (its integrability on `𝔹(0, ρ) × 𝔹(0, r)`, `integrable_prod_iff`); `le_of_ball_subset_ball`
  (`𝔹(y, ρ) ⊂ U` gives `ρ ≤ s ≤ δ`); the mean value inequality of `l.allsmallballs` holds at the points where `u < +∞`
  (almost every `y + b`, by translation invariance of the null set), where `u` equals its real part; and the function
  `Avg_r u` is in `L¹(U)` (`Integrable.integral_prod_left` for the same function), which `IsSuperharmonicAt` asks.
* Lines 607-610, (b), "If `u` is continuous, then its spherical averages are defined pointwise and vary continuously with
  the center": `continuousOn_sphereAvg`. "Fubini's theorem and the mean value inequality give
  `Avg_ρ avg_r u(y) = avg_r Avg_ρ u(y) ≤ avg_r u(y)`": `average_ball_average_le` with `τ` the surface measure of the unit
  sphere and `φ ζ = r ζ`, the integrability of `(a, ζ) ↦ u(y + a + r ζ)` on `𝔹(0, ρ) × ∂𝔹(0, 1)` from continuity on the
  compact `𝔹̄(x, r₁)` (`integrable_double_sphere`); `isSuperharmonicAt_sphereAvg`. FILL: `avg_r u ∈ L¹(U)` since it is
  continuous on `𝔹̄(x, s)`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.SmallBalls

variable {d : ℕ}

/-- Solution lines 808-816 of `x.allsmallballs`: if `u` is superharmonic at every point of a compact set `K`, there is
`δ > 0` with `Avg_r u(x) ≤ u(x)` for all `x ∈ K` and `0 < r ≤ δ`. -/
theorem exists_delta_of_isCompact {K : Set (EucSpace d)} (hK : IsCompact K) {u : EucSpace d → EReal}
    (hsup : ∀ x ∈ K, IsSuperharmonicAt u x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ δ → (eBallAvg u x r : EReal) ≤ u x := by
  -- lines 808-809: a ball `B_x = 𝔹(x, r_x)` on whose balls the mean value inequality holds
  have hr : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ y : EucSpace d, ∀ ρ : ℝ, 0 < ρ → ball y ρ ⊆ ball x r →
      (eBallAvg u y ρ : EReal) ≤ u y := by
    intro x hx
    obtain ⟨W, hW, -, hmv⟩ := hsup x hx
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
    exact ⟨r, hr, fun y ρ hρ hsub => hmv y ρ hρ (hsub.trans hrW)⟩
  choose! r hrpos hrmv using hr
  -- lines 810-812: the balls `𝔹(x, r_x / 2)` cover `K`, and a finite subfamily covers
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => ball x (r x / 2))
    (fun x hx => ball_mem_nhds x (half_pos (hrpos x hx)))
  rcases t.eq_empty_or_nonempty with rfl | ht
  · -- FILL: `K` is empty
    refine ⟨1, one_pos, fun x hx => ?_⟩
    have := hcover hx
    simp at this
  · -- line 813, `δ = min(r_{x_1}, …, r_{x_n}) / 2`
    refine ⟨(t.inf' ht r) / 2, half_pos ((Finset.lt_inf'_iff ht).2 fun x hx => hrpos x (htK x hx)), ?_⟩
    intro x hx ρ hρ hρδ
    -- lines 814-816, `𝔹(x, ρ) ⊂ B_{x_i}` for some `i`
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcover hx)
    refine hrmv i (htK i hi) x ρ hρ fun z hz => ?_
    have h1 : t.inf' ht r ≤ r i := Finset.inf'_le r hi
    rw [mem_ball] at hz hxi ⊢
    calc dist z i ≤ dist z x + dist x i := dist_triangle _ _ _
      _ < ρ + r i / 2 := add_lt_add hz hxi
      _ ≤ r i := by linarith

/-- `l.allsmallballs` (statement lines 583-586): for a bounded `Ω` and `u` superharmonic on an open `U ⊃ Ω̄` there is `δ > 0`
with `Avg_r u ≤ u` on `Ω̄` for all `0 < r ≤ δ`. The solution uses only that `Ω̄` is compact and `u` is superharmonic at each
of its points. -/
theorem allSmallBalls {Ω U : Set (EucSpace d)} (hΩ : Bornology.IsBounded Ω) {u : EucSpace d → EReal}
    (hU : closure Ω ⊆ U) (hu : IsSuperharmonicOn U u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ δ → (eBallAvg u x r : EReal) ≤ u x :=
  exists_delta_of_isCompact hΩ.isCompact_closure fun x hx => hu.2 x (hU hx)

/-! ### Translation and the radii of the proof -/

/-- FILL (translation, 65beea4 line 291): `⨍_{𝔹(x, r)} g = ⨍_{𝔹(0, r)} g(x + ·)`. -/
theorem setAverage_ball_eq_zero_center (g : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    ⨍ w in ball x r, g w = ⨍ b in ball (0 : EucSpace d) r, g (x + b) := by
  rw [setAverage_eq, setAverage_eq, setIntegral_ball_eq_zero_center, measureReal_def, measureReal_def,
    Measure.addHaar_ball_center volume x r]

/-- FILL (translation): `g ∈ L¹(𝔹(x, r))` iff `g(x + ·) ∈ L¹(𝔹(0, r))`. -/
theorem integrableOn_ball_iff_zero_center {f : EucSpace d → ℝ} (x : EucSpace d) (r : ℝ) :
    IntegrableOn f (ball x r) ↔ IntegrableOn (fun b => f (x + b)) (ball (0 : EucSpace d) r) := by
  have hpre : (fun w : EucSpace d => x + w) ⁻¹' ball x r = ball 0 r := by
    ext w
    simp [dist_eq_norm]
  have hemb : MeasurableEmbedding (fun w : EucSpace d => x + w) :=
    (MeasurableEquiv.addLeft x).measurableEmbedding
  have h := (measurePreserving_add_left volume x).integrableOn_comp_preimage hemb (f := f) (s := ball x r)
  rw [hpre] at h
  exact h.symm

/-- FILL: `𝔹(c, r) ⊂ K` if `c + b ∈ K` for all `b ∈ 𝔹(0, r)`. -/
theorem ball_subset_of_add_mem {K : Set (EucSpace d)} {c : EucSpace d} {r : ℝ}
    (h : ∀ b ∈ ball (0 : EucSpace d) r, c + b ∈ K) : ball c r ⊆ K := by
  intro w hw
  have hb : w - c ∈ ball (0 : EucSpace d) r := by
    rw [mem_ball_zero_iff]
    rwa [mem_ball, dist_eq_norm] at hw
  simpa using h (w - c) hb

/-- FILL: the ball average of the real part of a constant lift is the average of the function. -/
theorem eBallAvg_coe (f : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) :
    eBallAvg (fun y => (f y : EReal)) x r = ⨍ z in ball x r, f z := by
  simp only [eBallAvg, EReal.toReal_coe]

/-- FILL: if `𝔹(y, ρ) ⊂ 𝔹(x, s)` with `s > 0` then `ρ ≤ s` (compare volumes, `d ≥ 1`). -/
theorem le_of_ball_subset_ball (hd : 1 ≤ d) {y x : EucSpace d} {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (h : ball y ρ ⊆ ball x s) : ρ ≤ s := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h1 : volume.real (ball y ρ) ≤ volume.real (ball x s) := measureReal_mono h measure_ball_lt_top.ne
  rw [volume_real_ball hd y hρ.le, volume_real_ball hd x hs.le] at h1
  have h2 : s ^ d < ρ ^ d := pow_lt_pow_left₀ hlt hs.le (by omega)
  have h3 := GreenContinuum.unitBallVolume_pos d
  have h4 := mul_lt_mul_of_pos_left h2 h3
  linarith

/-- Lines 599-600 of the proof of `l.averagesaresuperharmonic`: "By compactness there exists `r₁ > r` such that
`𝔹̄(x, r₁) ⊂ Ω`. By Lemma `l.allsmallballs` there exists `δ > 0` such that `Avg_ρ u ≤ u` on `𝔹(x, r₁)` for all
`ρ ≤ δ`." (`l.allsmallballs` for the bounded domain `𝔹(x, r₁)`, whose closure is `𝔹̄(x, r₁) ⊂ Ω`.) -/
theorem exists_radii {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hxr : closedBall x r ⊆ Ω) {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u) :
    ∃ r₁ δ : ℝ, r < r₁ ∧ 0 < δ ∧ closedBall x r₁ ⊆ Ω ∧
      ∀ w ∈ closedBall x r₁, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → (eBallAvg u w ρ : EReal) ≤ u w := by
  obtain ⟨r₁, hrr₁, hxr₁⟩ := AllBalls.exists_lt_closedBall_subset hΩ hr.le hxr
  have hr₁ : r₁ ≠ 0 := (hr.trans hrr₁).ne'
  obtain ⟨δ, hδ, hmv⟩ := allSmallBalls (Ω := ball x r₁) (U := Ω) (isBounded_ball)
    (by rw [closure_ball x hr₁]; exact hxr₁) hu
  refine ⟨r₁, δ, hrr₁, hδ, hxr₁, ?_⟩
  rw [closure_ball x hr₁] at hmv
  exact hmv

/-! ### Fubini (lines 602-603, 607-609) -/

/-- Lines 603 and 608, "`Avg_ρ Avg_r u(y) = Avg_r Avg_ρ u(y) ≤ Avg_r u(y)`" (Fubini's theorem and the mean value
inequality), for an average `⨍_τ g(· + φ b)` over a finite measure `τ` (the ball average `Avg_r`, `τ` Lebesgue measure on
`𝔹(0, r)` and `φ = id`, and the spherical average `avg_r`, `τ` the surface measure and `φ b = r b`): if
`(a, b) ↦ g(y + a + φ b)` is integrable on `𝔹(0, ρ) × T`, `g(y + φ ·) ∈ L¹(τ)` and `Avg_ρ g(y + φ b) ≤ g(y + φ b)` for
almost every `b`, then `Avg_ρ(⨍_τ g(· + φ b))(y) ≤ ⨍_τ g(y + φ b)`. -/
theorem average_ball_average_le {T : Type*} [MeasurableSpace T] {τ : Measure T} [IsFiniteMeasure τ]
    (φ : T → EucSpace d) (g : EucSpace d → ℝ) (y : EucSpace d) {ρ : ℝ}
    (hF : Integrable (fun p : EucSpace d × T => g (y + p.1 + φ p.2))
      ((volume.restrict (ball (0 : EucSpace d) ρ)).prod τ))
    (hg : Integrable (fun b => g (y + φ b)) τ)
    (hle : ∀ᵐ b ∂τ, ⨍ w in ball (y + φ b) ρ, g w ≤ g (y + φ b)) :
    ⨍ z in ball y ρ, (⨍ b, g (z + φ b) ∂τ) ≤ ⨍ b, g (y + φ b) ∂τ := by
  have hH : ∀ b, ⨍ w in ball (y + φ b) ρ, g w =
      (volume.real (ball (0 : EucSpace d) ρ))⁻¹ * ∫ a in ball (0 : EucSpace d) ρ, g (y + a + φ b) := by
    intro b
    rw [setAverage_ball_eq_zero_center, setAverage_eq, smul_eq_mul]
    simp only [add_right_comm y (φ b)]
  have hint : Integrable (fun b => ∫ a in ball (0 : EucSpace d) ρ, g (y + a + φ b)) τ := hF.integral_prod_right
  have hswap := integral_integral_swap (μ := volume.restrict (ball (0 : EucSpace d) ρ)) (ν := τ)
    (f := fun a b => g (y + a + φ b)) hF
  have hHint : Integrable (fun b => ⨍ w in ball (y + φ b) ρ, g w) τ := by
    simp only [hH]
    exact hint.const_mul _
  calc ⨍ z in ball y ρ, (⨍ b, g (z + φ b) ∂τ)
      = (volume.real (ball (0 : EucSpace d) ρ))⁻¹ * ∫ a in ball (0 : EucSpace d) ρ, (⨍ b, g (y + a + φ b) ∂τ) := by
        rw [setAverage_ball_eq_zero_center, setAverage_eq, smul_eq_mul]
    _ = (τ.real univ)⁻¹ * ∫ b, (⨍ w in ball (y + φ b) ρ, g w) ∂τ := by
        have e1 : ∫ a in ball (0 : EucSpace d) ρ, ((τ.real univ)⁻¹ * ∫ b, g (y + a + φ b) ∂τ) =
            (τ.real univ)⁻¹ * ∫ b, (∫ a in ball (0 : EucSpace d) ρ, g (y + a + φ b)) ∂τ := by
          rw [integral_const_mul, hswap]
        have e2 : ∫ b, ((volume.real (ball (0 : EucSpace d) ρ))⁻¹ * ∫ a in ball (0 : EucSpace d) ρ, g (y + a + φ b)) ∂τ =
            (volume.real (ball (0 : EucSpace d) ρ))⁻¹ * ∫ b, (∫ a in ball (0 : EucSpace d) ρ, g (y + a + φ b)) ∂τ :=
          integral_const_mul _ _
        simp only [hH]
        simp only [average_eq, smul_eq_mul]
        rw [e1, e2]
        ring
    _ ≤ (τ.real univ)⁻¹ * ∫ b, g (y + φ b) ∂τ :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hHint hg hle) (inv_nonneg.2 measureReal_nonneg)
    _ = ⨍ b, g (y + φ b) ∂τ := by rw [average_eq, smul_eq_mul]

/-! ### Part (a): the ball average -/

/-- FILL (line 602, the integrability behind Fubini's theorem): if `g` is strongly measurable and integrable on `K`, and
`y + a + b ∈ K` for `a ∈ 𝔹(0, ρ)`, `b ∈ 𝔹(0, r)`, then `(a, b) ↦ g(y + a + b)` is integrable on `𝔹(0, ρ) × 𝔹(0, r)`. -/
theorem integrable_double {g : EucSpace d → ℝ} (hgm : StronglyMeasurable g) {K : Set (EucSpace d)}
    (hgI : IntegrableOn g K) {y : EucSpace d} {ρ r : ℝ}
    (hK : ∀ a ∈ ball (0 : EucSpace d) ρ, ∀ b ∈ ball (0 : EucSpace d) r, y + a + b ∈ K) :
    Integrable (fun p : EucSpace d × EucSpace d => g (y + p.1 + p.2))
      ((volume.restrict (ball (0 : EucSpace d) ρ)).prod (volume.restrict (ball (0 : EucSpace d) r))) := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : EucSpace d) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas : StronglyMeasurable (fun p : EucSpace d × EucSpace d => g (y + p.1 + p.2)) :=
    hgm.comp_measurable (by fun_prop)
  have hsub : ∀ a ∈ ball (0 : EucSpace d) ρ, ball (y + a) r ⊆ K := fun a ha =>
    ball_subset_of_add_mem fun b hb => hK a ha b hb
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun a ha => ?_), ?_⟩
  · exact (integrableOn_ball_iff_zero_center (y + a) r).1 (hgI.mono_set (hsub a ha))
  · refine Integrable.mono' (integrable_const (∫ w in K, ‖g w‖)) ?_ ?_
    · exact (StronglyMeasurable.integral_prod_right (f := fun a b => ‖g (y + a + b)‖)
        hmeas.norm).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun a ha => ?_)
      show ‖∫ b in ball (0 : EucSpace d) r, ‖g (y + a + b)‖‖ ≤ ∫ w in K, ‖g w‖
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        ← setIntegral_ball_eq_zero_center (fun w => ‖g w‖) (y + a) r]
      exact setIntegral_mono_set hgI.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (LE.le.eventuallyLE (hsub a ha))

/-- FILL (the local integrability behind `IsSuperharmonicAt`): `u` superharmonic on `Ω` and `K ⊂ Ω` compact give
`u ∈ L¹(K)` (the real part is integrable) and `u < +∞` almost everywhere on `K`. -/
theorem integrableOn_ae_ne_top {Ω : Set (EucSpace d)} {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u)
    {K : Set (EucSpace d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn (fun y => (u y).toReal) K ∧ ∀ᵐ y ∂(volume.restrict K), u y ≠ ⊤ := by
  refine IsCompact.induction_on (p := fun S => IntegrableOn (fun y => (u y).toReal) S ∧
    ∀ᵐ y ∂(volume.restrict S), u y ≠ ⊤) hK ⟨integrableOn_empty, by simp⟩ ?_ ?_ ?_
  · exact fun S T hST ⟨h1, h2⟩ => ⟨h1.mono_set hST, ae_restrict_of_ae_restrict_of_subset hST h2⟩
  · exact fun S T ⟨h1, h2⟩ ⟨h3, h4⟩ =>
      ⟨integrableOn_union.2 ⟨h1, h3⟩, (ae_restrict_union_iff _ _ _).2 ⟨h2, h4⟩⟩
  · intro x hx
    obtain ⟨W, hW, hL1, -⟩ := hu.2 x (hKΩ hx)
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, hL1.2, hL1.1.mono fun y hy => hy.1⟩

/-- `l.averagesaresuperharmonic` (a), lines 598-605: the function `Avg_r u` is superharmonic at `x`. -/
theorem isSuperharmonicAt_eBallAvg (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} {r : ℝ}
    (hr : 0 < r) (hxr : closedBall x r ⊆ Ω) {u : EucSpace d → EReal} (hu : IsSuperharmonicOn Ω u) :
    IsSuperharmonicAt (fun y => (eBallAvg u y r : EReal)) x := by
  -- lines 599-600
  obtain ⟨r₁, δ, hrr₁, hδ, hxr₁, hmv⟩ := exists_radii hΩ hr hxr hu
  -- line 600, `U = 𝔹(x, s)`, `s = min(δ, r₁ - r)`
  have hs : 0 < min δ (r₁ - r) := lt_min hδ (sub_pos.2 hrr₁)
  have hsδ : min δ (r₁ - r) ≤ δ := min_le_left _ _
  have hsr : min δ (r₁ - r) + r ≤ r₁ := by have := min_le_right δ (r₁ - r); linarith
  generalize min δ (r₁ - r) = s at hs hsδ hsr
  have hKc : IsCompact (closedBall x r₁) := isCompact_closedBall x r₁
  obtain ⟨hI, hfin⟩ := integrableOn_ae_ne_top hu hKc hxr₁
  -- FILL: a strongly measurable representative `g` of the real part of `u` on `𝔹̄(x, r₁)`
  obtain ⟨g, hgm, hge⟩ : ∃ g : EucSpace d → ℝ, StronglyMeasurable g ∧
      (fun y => (u y).toReal) =ᵐ[volume.restrict (closedBall x r₁)] g :=
    ⟨_, hI.aestronglyMeasurable.stronglyMeasurable_mk, hI.aestronglyMeasurable.ae_eq_mk⟩
  have hgI : IntegrableOn g (closedBall x r₁) := hI.congr hge
  have hgood : ∀ᵐ w ∂(volume.restrict (closedBall x r₁)), g w = (u w).toReal ∧ u w ≠ ⊤ := by
    filter_upwards [hge, hfin] with w h1 h2 using ⟨h1.symm, h2⟩
  -- the measure of the ball average
  obtain ⟨τ, hτ⟩ : ∃ τ : Measure (EucSpace d), τ = volume.restrict (ball (0 : EucSpace d) r) := ⟨_, rfl⟩
  haveI : IsFiniteMeasure τ := ⟨by rw [hτ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  -- points `y + a + b` stay in `𝔹̄(x, r₁)`
  have hKmem : ∀ y : EucSpace d, ∀ ρ : ℝ, ball y ρ ⊆ ball x s → ∀ a ∈ ball (0 : EucSpace d) ρ,
      ∀ b ∈ ball (0 : EucSpace d) r, y + a + b ∈ closedBall x r₁ := by
    intro y ρ hyρ a ha b hb
    have h1 : y + a ∈ ball x s := hyρ (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff])
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_ball_zero_iff] at hb
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + a + b - x‖ = ‖(y + a - x) + b‖ := by congr 1; abel
      _ ≤ ‖y + a - x‖ + ‖b‖ := norm_add_le _ _
      _ ≤ r₁ := by linarith
  have hzK : ∀ z ∈ ball x s, ball z r ⊆ closedBall x r₁ := by
    intro z hz
    refine ball_subset_of_add_mem fun b hb => ?_
    have := hKmem x s subset_rfl (z - x) (by rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]) b hb
    simpa using this
  -- the ball average as an average over `τ`
  have hgrel : ∀ z ∈ ball x s, eBallAvg u z r = ⨍ b, g (z + b) ∂τ := by
    intro z hz
    unfold eBallAvg
    rw [average_congr (ae_restrict_of_ae_restrict_of_subset (hzK z hz) hge), setAverage_ball_eq_zero_center, hτ]
  refine ⟨ball x s, ball_mem_nhds x hs, ⟨Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simp only [EReal.toReal_coe]
    have hJ := integrable_double hgm hgI (y := x) (ρ := s) (r := r) (hKmem x s subset_rfl)
    rw [← hτ] at hJ
    have h1 : IntegrableOn (fun z => ⨍ b, g (z + b) ∂τ) (ball x s) := by
      rw [integrableOn_ball_iff_zero_center]
      refine (hJ.integral_prod_left.const_mul ((τ.real univ)⁻¹)).congr (Eventually.of_forall fun a => ?_)
      show (τ.real univ)⁻¹ * ∫ b, g (x + a + b) ∂τ = ⨍ b, g (x + a + b) ∂τ
      rw [average_eq, smul_eq_mul]
    exact h1.congr_fun (fun z hz => (hgrel z hz).symm) measurableSet_ball
  · intro y ρ hρ hyρ
    have hρδ : ρ ≤ δ := (le_of_ball_subset_ball hd hρ hs hyρ).trans hsδ
    have hyx : y ∈ ball x s := hyρ (mem_ball_self hρ)
    have hF := integrable_double hgm hgI (y := y) (ρ := ρ) (r := r) (hKmem y ρ hyρ)
    rw [← hτ] at hF
    have hg : Integrable (fun b => g (y + b)) τ := by
      rw [hτ]
      exact (integrableOn_ball_iff_zero_center y r).1 (hgI.mono_set (hzK y hyx))
    have hle : ∀ᵐ b ∂τ, ⨍ w in ball (y + b) ρ, g w ≤ g (y + b) := by
      rw [hτ]
      have h0 : ∀ᵐ w ∂(volume : Measure (EucSpace d)), w ∈ closedBall x r₁ → g w = (u w).toReal ∧ u w ≠ ⊤ :=
        (ae_restrict_iff' hKc.measurableSet).1 hgood
      have h1 : ∀ᵐ b ∂(volume.restrict (ball (0 : EucSpace d) r)),
          y + b ∈ closedBall x r₁ → g (y + b) = (u (y + b)).toReal ∧ u (y + b) ≠ ⊤ :=
        ae_restrict_of_ae ((measurePreserving_add_left volume y).quasiMeasurePreserving.ae h0)
      filter_upwards [h1, ae_restrict_mem (μ := volume) (measurableSet_ball : MeasurableSet (ball (0 : EucSpace d) r))]
        with b hb hbmem
      have hyb : y + b ∈ closedBall x r₁ := by
        simpa using hKmem y ρ hyρ 0 (mem_ball_self hρ) b hbmem
      obtain ⟨hgb, hfinb⟩ := hb hyb
      have hball : ball (y + b) ρ ⊆ closedBall x r₁ := ball_subset_of_add_mem fun a ha => by
        have := hKmem y ρ hyρ a ha b hbmem
        rwa [add_right_comm] at this
      have hmvb := hmv (y + b) hyb ρ hρ hρδ
      rw [← EReal.coe_toReal hfinb (hu.1 _ (hxr₁ hyb))] at hmvb
      calc ⨍ w in ball (y + b) ρ, g w = ⨍ w in ball (y + b) ρ, (u w).toReal :=
            (average_congr (ae_restrict_of_ae_restrict_of_subset hball hge)).symm
        _ = eBallAvg u (y + b) ρ := rfl
        _ ≤ (u (y + b)).toReal := EReal.coe_le_coe_iff.1 hmvb
        _ = g (y + b) := hgb.symm
    have hM := average_ball_average_le (τ := τ) (fun b : EucSpace d => b) g y hF hg hle
    rw [eBallAvg_coe]
    refine EReal.coe_le_coe_iff.2 ?_
    calc ⨍ z in ball y ρ, eBallAvg u z r = ⨍ z in ball y ρ, ⨍ b, g (z + b) ∂τ :=
          setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz => hgrel z (hyρ hz))
      _ ≤ ⨍ b, g (y + b) ∂τ := hM
      _ = eBallAvg u y r := (hgrel y hyx).symm

/-! ### Part (b): the spherical average -/

/-- FILL (line 607, "spherical averages ... vary continuously with the center"): if `u` is continuous on `𝔹̄(x, R)` and
`s + |r| ≤ R`, then `y ↦ avg_r u(y)` is continuous on `𝔹̄(x, s)`. -/
theorem continuousOn_sphereAvg {u : EucSpace d → ℝ} {x : EucSpace d} {R s r : ℝ}
    (hu : ContinuousOn u (closedBall x R)) (hsr : s + |r| ≤ R) :
    ContinuousOn (fun y => sphereAvg u y r) (closedBall x s) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hu
  have hmem : ∀ y ∈ closedBall x s, ∀ ζ : Metric.sphere (0 : EucSpace d) 1, y + r • (ζ : EucSpace d) ∈ closedBall x R := by
    intro y hy ζ
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y + r • (ζ : EucSpace d) - x‖ = ‖(y - x) + r • (ζ : EucSpace d)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖r • (ζ : EucSpace d)‖ := norm_add_le _ _
      _ ≤ R := by
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs]
        linarith
  have h : ContinuousOn (fun y => ∫ ζ, u (y + r • (ζ : EucSpace d)) ∂(unitSphereMeasure d)) (closedBall x s) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun y hy => ?_)
      (fun y hy => Eventually.of_forall fun ζ => ?_) (integrable_const C) (Eventually.of_forall fun ζ => ?_)
    · exact (hu.comp_continuous (f := fun ζ : Metric.sphere (0 : EucSpace d) 1 => y + r • (ζ : EucSpace d))
        (by fun_prop) (hmem y hy)).aestronglyMeasurable
    · exact hC _ (hmem y hy ζ)
    · exact hu.comp (f := fun y => y + r • (ζ : EucSpace d)) (by fun_prop) (fun y hy => hmem y hy ζ)
  unfold sphereAvg
  simp only [average_eq]
  exact h.const_smul ((unitSphereMeasure d).real univ)⁻¹

/-- FILL (line 608, the integrability behind Fubini's theorem): for `u` continuous on `𝔹̄(x, R)` and
`y + a + r ζ ∈ 𝔹̄(x, R)` for `a ∈ 𝔹(0, ρ)`, `ζ` on the unit sphere, `(a, ζ) ↦ u(y + a + r ζ)` is integrable on
`𝔹(0, ρ) × ∂𝔹(0, 1)`. -/
theorem integrable_double_sphere {u : EucSpace d → ℝ} {x : EucSpace d} {R : ℝ}
    (hu : ContinuousOn u (closedBall x R)) {y : EucSpace d} {ρ r : ℝ}
    (hK : ∀ a ∈ ball (0 : EucSpace d) ρ, ∀ ζ : Metric.sphere (0 : EucSpace d) 1,
      y + a + r • (ζ : EucSpace d) ∈ closedBall x R) :
    Integrable (fun p : EucSpace d × Metric.sphere (0 : EucSpace d) 1 => u (y + p.1 + r • (p.2 : EucSpace d)))
      ((volume.restrict (ball (0 : EucSpace d) ρ)).prod (unitSphereMeasure d)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hu
  set S : Set (EucSpace d × Metric.sphere (0 : EucSpace d) 1) := ball (0 : EucSpace d) ρ ×ˢ Set.univ with hS
  have hSm : MeasurableSet S := measurableSet_ball.prod MeasurableSet.univ
  have hμ : (volume.restrict (ball (0 : EucSpace d) ρ)).prod (unitSphereMeasure d) =
      ((volume : Measure (EucSpace d)).prod (unitSphereMeasure d)).restrict S := by
    have h := Measure.prod_restrict (μ := (volume : Measure (EucSpace d))) (ν := unitSphereMeasure d)
      (ball (0 : EucSpace d) ρ) Set.univ
    rwa [Measure.restrict_univ] at h
  have hfin : ((volume : Measure (EucSpace d)).prod (unitSphereMeasure d)) S ≠ ⊤ := by
    rw [hS, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne (measure_ne_top _ _)
  have hmap : ∀ p ∈ S, y + p.1 + r • (p.2 : EucSpace d) ∈ closedBall x R := fun p hp => hK p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : EucSpace d × Metric.sphere (0 : EucSpace d) 1 =>
      u (y + p.1 + r • (p.2 : EucSpace d))) S :=
    hu.comp (f := fun p : EucSpace d × Metric.sphere (0 : EucSpace d) 1 => y + p.1 + r • (p.2 : EucSpace d))
      (by fun_prop) hmap
  rw [hμ]
  exact Integrable.mono' (integrableOn_const hfin) (hcont.aestronglyMeasurable hSm)
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun p hp => hC _ (hmap p hp)))

/-- `l.averagesaresuperharmonic` (b), lines 607-610: if `u` is continuous, then `avg_r u` is superharmonic at `x`. -/
theorem isSuperharmonicAt_sphereAvg (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} {r : ℝ}
    (hr : 0 < r) (hxr : closedBall x r ⊆ Ω) {u : EucSpace d → ℝ} (hu : IsSuperharmonicOn Ω (fun y => (u y : EReal)))
    (hcont : ContinuousOn u Ω) : IsSuperharmonicAt (fun y => (sphereAvg u y r : EReal)) x := by
  obtain ⟨r₁, δ, hrr₁, hδ, hxr₁, hmv⟩ := exists_radii hΩ hr hxr hu
  have hs : 0 < min δ (r₁ - r) := lt_min hδ (sub_pos.2 hrr₁)
  have hsδ : min δ (r₁ - r) ≤ δ := min_le_left _ _
  have hsr : min δ (r₁ - r) + r ≤ r₁ := by have := min_le_right δ (r₁ - r); linarith
  generalize min δ (r₁ - r) = s at hs hsδ hsr
  have hucont : ContinuousOn u (closedBall x r₁) := hcont.mono hxr₁
  refine ⟨ball x s, ball_mem_nhds x hs, ⟨Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simp only [EReal.toReal_coe]
    have hc := continuousOn_sphereAvg hucont (s := s) (r := r) (by rw [abs_of_pos hr]; exact hsr)
    exact (hc.integrableOn_compact (isCompact_closedBall x s)).mono_set ball_subset_closedBall
  · intro y ρ hρ hyρ
    have hρδ : ρ ≤ δ := (le_of_ball_subset_ball hd hρ hs hyρ).trans hsδ
    have hyx : y ∈ ball x s := hyρ (mem_ball_self hρ)
    rw [mem_ball, dist_eq_norm] at hyx
    -- the points `y + a + r ζ` stay in `𝔹̄(x, r₁)`
    have hKmem : ∀ a ∈ ball (0 : EucSpace d) ρ, ∀ ζ : Metric.sphere (0 : EucSpace d) 1,
        y + a + r • (ζ : EucSpace d) ∈ closedBall x r₁ := by
      intro a ha ζ
      have h1 : y + a ∈ ball x s := hyρ (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff])
      rw [mem_ball, dist_eq_norm] at h1
      rw [mem_closedBall, dist_eq_norm]
      calc ‖y + a + r • (ζ : EucSpace d) - x‖ = ‖(y + a - x) + r • (ζ : EucSpace d)‖ := by congr 1; abel
        _ ≤ ‖y + a - x‖ + ‖r • (ζ : EucSpace d)‖ := norm_add_le _ _
        _ ≤ r₁ := by
          rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs, abs_of_pos hr]
          linarith
    have hF := integrable_double_sphere hucont hKmem
    have hyr : y + 0 + 0 = y := by simp
    have hg : Integrable (fun ζ : Metric.sphere (0 : EucSpace d) 1 => u (y + r • (ζ : EucSpace d)))
        (unitSphereMeasure d) := by
      refine integrable_comp_sphere (R := |r|) (hucont.mono ?_) le_rfl
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      calc ‖w - x‖ = ‖(w - y) + (y - x)‖ := by congr 1; abel
        _ ≤ ‖w - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ r₁ := by rw [abs_of_pos hr] at hw; linarith
    have hle : ∀ᵐ ζ ∂(unitSphereMeasure d),
        ⨍ w in ball (y + r • ((ζ : Metric.sphere (0 : EucSpace d) 1) : EucSpace d)) ρ, u w ≤
          u (y + r • (ζ : EucSpace d)) := by
      refine Eventually.of_forall fun ζ => ?_
      have hw : y + r • (ζ : EucSpace d) ∈ closedBall x r₁ := by
        simpa using hKmem 0 (mem_ball_self hρ) ζ
      have h := hmv _ hw ρ hρ hρδ
      rw [eBallAvg_coe] at h
      exact EReal.coe_le_coe_iff.1 h
    have hM := average_ball_average_le (τ := unitSphereMeasure d)
      (fun ζ : Metric.sphere (0 : EucSpace d) 1 => r • (ζ : EucSpace d)) u y hF hg hle
    rw [eBallAvg_coe]
    exact EReal.coe_le_coe_iff.2 hM

end LaplacianGrowth.Continuum.SmallBalls
