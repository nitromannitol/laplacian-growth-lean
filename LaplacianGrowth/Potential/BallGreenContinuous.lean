import LaplacianGrowth.Potential.ImageGreen
import LaplacianGrowth.Continuum.DirichletUniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Green function of a ball is positive and continuous off the diagonal

Book: `chapter-discrete-potential-theory.tex` ("DP"), `l.continuous-killed-green` (a), lines 1482-1508 (the proof of (a) is DP 1501-1508).

Let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)`. For `y ∈ B` let `h_y` be harmonic in `B`, continuous on `B̄`, with boundary values `𝒢(· - y)`,
and `𝒢_B(x, y) = 𝒢(x - y) - h_y(x)` for `x ≠ y`. Then `𝒢_B` is positive and continuous on `{(x, y) ∈ B × B : x ≠ y}`.
This is the first conjunct of the frozen statement `Statement.l_continuous_killed_green`
(`continuous_killed_green_left`; the second conjunct, the Harnack inequality, needs `t.harnack`).

The proof follows the book.
* Identification of `h_y` with the image Green function (`eq_imageGreen`; DP 1392, "so it is the function `h_η` of the statement"):
  Dirichlet uniqueness on a ball (`eq_of_isHarmonicR_of_eq_on_sphere`, from the minimum principle) and the method of images of
  `Potential/ImageGreen.lean` (`imageGreen_isHarmonicR_ball`, `imageGreen_continuousOn_closedBall`, `imageGreen_sphere`).
  The Green function of the ball is then `ballGreen d r x y = 𝒢(x - y) - h_y(x)` with `h_y = imageGreen d r y`.
* Positivity (DP 1501-1504): "Fix `p ∈ B`. The function `𝒢_B(·, p)` is harmonic in `B ∖ {p}`" (`ballGreen_isHarmonicR`, by
  `isHarmonicR_comp_sq_off` with `contGreen_eq_profile` and `greenProfile_ode` for `𝒢(· - p)`, and `isHarmonicR_sub`), "vanishes on
  `∂B`" (`ballGreen_sphere`), "and tends to `+∞` at `p`" (`tendsto_contGreen_nhdsNE_zero`, `tendsto_ballGreen`: `𝒢 → +∞` at
  `0` for `d ≥ 2` and `h_p` is continuous at `p`; `eventually_pos_ballGreen`, so `𝒢_B(·, p) > 0` near `p`). "Positivity follows from the minimum and strong minimum principles"
  (`l.minimumprinciple`, `l.strongmin` of `Continuum/MinimumPrinciple.lean`): the minimum principle, in the form
  `minimumPrinciple_majorize` for `h = 0`, on `B ∖ 𝔹̄(p, δ)` for small `δ` gives `𝒢_B(·, p) ≥ 0` (`ballGreen_nonneg`), and the strong
  minimum principle on `B ∖ {p}` gives `𝒢_B(·, p) > 0` (`ballGreen_pos`).
* Continuity (DP 1504-1508): by `eq:image-formula`, `h_η(z) = 𝒢(ρ 𝐞₁)` with `ρ²` a polynomial that is positive for `z, η ∈ B`;
  `(z, η) ↦ h_η(z)` is continuous (`imageGreen_continuousOn_prod`) and `𝒢(x - y)` is continuous off the diagonal
  (`continuousOn_contGreen`), so `ballGreen` is continuous off the diagonal (`continuousOn_ballGreen`).

FILLs (the book states these without proof; marked in the docstrings):
* `tendsto_contGreen_nhdsNE_zero`: `𝒢 → +∞` at `0` for `d ≥ 2`, from `log s → -∞` and `s^{2-d} → +∞` as `s → 0⁺`.
* `tendsto_ballGreen`: `𝒢_B(·, p) = 𝒢(· - p) - h_p → +∞` at `p` ("tends to `+∞` at `p`"), from `𝒢 → +∞` at `0` and `h_p(x) → h_p(p)`.
* `ballGreen_isHarmonicR`, `continuousOn_ballGreen_left`: harmonicity and continuity of `𝒢_B(·, p)` on `B ∖ {p}`, `B̄ ∖ {p}`.
* `ballGreen_nonneg`: the minimum principle on `B ∖ 𝔹̄(p, δ)` (the small ball around `p` that the book leaves implicit): the
  boundary of this set lies in `∂B ∪ ∂𝔹(p, δ)`, where `𝒢_B(·, p) = 0` resp. `> 0`; every `x ∈ B ∖ {p}` lies in the set for small `δ`.
* `isPreconnected_ball_diff_singleton`: `B ∖ {p}` is connected for `d ≥ 2` (the hypothesis of `l.strongmin`), from the connectedness
  of the complement of a point in `ℝ^d`, `d ≥ 2`, through the homeomorphism `ℝ^d ≅ B` of Mathlib.
* `ballGreen_pos`: the passage from `𝒢_B(x₀, p) = 0` for one point to `≡ 0` on `B ∖ {p}` by the strong minimum principle, against
  `𝒢_B(·, p) > 0` near `p`.
-/

open Filter Topology Set Metric
open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.ImageGreen LaplacianGrowth.Continuum

namespace LaplacianGrowth.BallGreenContinuous

/-- The Green function of the ball `B = 𝔹(0, r)`, `𝒢_B(x, y) = 𝒢(x - y) - h_y(x)` (DP 1484-1486), where `h_y = imageGreen d r y` is
the harmonic function in `B` with boundary values `𝒢(· - y)` (identified in `eq_imageGreen`). -/
noncomputable def ballGreen (d : ℕ) (r : ℝ) (x y : EucSpace d) : ℝ := contGreen d (x - y) - imageGreen d r y x

section Local

variable {d : ℕ} {r : ℝ}

/-! ### `𝒢 → +∞` at the origin and continuity of `𝒢` off the origin -/

/-- `𝒢 → +∞` at `0` for `d ≥ 2` (DP 1502-1503, "tends to `+∞` at `p`"; FILL). For `d = 2`, `𝒢(x) = -(1/2π) log |x|` and `log s → -∞` as
`s → 0⁺`; for `d ≥ 3`, `𝒢(x) = a_d |x|^{2-d}` with `a_d > 0` and `s^{2-d} → +∞` as `s → 0⁺`. -/
theorem tendsto_contGreen_nhdsNE_zero (hd : 2 ≤ d) : Tendsto (contGreen d) (𝓝[≠] (0 : EucSpace d)) atTop := by
  by_cases h : d = 2
  · have hfun : contGreen d = fun w => -(1 / (2 * Real.pi)) * Real.log ‖w‖ := by
      funext w
      simp [contGreen, h]
    rw [hfun]
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    exact Tendsto.const_mul_atBot_of_neg (by linarith) (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  · have hfun : contGreen d = fun w => greenConstAd d * ‖w‖ ^ (2 - (d : ℝ)) := by
      funext w
      simp [contGreen, h]
    rw [hfun]
    have hd3 : (2 : ℝ) < d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      exact lt_of_le_of_ne this (fun e => h (by exact_mod_cast e.symm))
    have ha : 0 < greenConstAd d := by
      unfold greenConstAd
      have hv := GreenContinuum.unitBallVolume_pos d
      have h1 : (0 : ℝ) < d := by linarith
      have h2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
      positivity
    exact Tendsto.const_mul_atTop ha ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp tendsto_norm_nhdsNE_zero)

/-- `𝒢` is continuous off the origin: `𝒢(x) = greenProfile d (|x|²)` with `|x|² > 0` (CP 971, DP 1389-1400). -/
theorem continuousOn_contGreen : ContinuousOn (contGreen d) {0}ᶜ := by
  have hfun : contGreen d = fun w => greenProfile d (‖w‖ ^ 2) := funext (contGreen_eq_profile d)
  rw [hfun]
  exact (greenProfile_contDiffOn d).continuousOn.comp (continuous_norm.pow 2).continuousOn fun w hw =>
    pow_pos (norm_pos_iff.2 (by simpa using hw)) 2

/-! ### `𝒢_B(·, p)` on `B ∖ {p}`: harmonic, continuous, zero on `∂B`, `> 0` near `p` -/

/-- `𝒢_B(·, p)` is harmonic in `B ∖ {p}` (DP 1501-1502; FILL: `𝒢(· - p)` is harmonic off `p`, by `isHarmonicR_comp_sq_off` with
`contGreen_eq_profile` and `greenProfile_ode` (DP 1390), `h_p` is harmonic in `B` (`imageGreen_isHarmonicR_ball`), and the
difference of two harmonic functions is harmonic, `isHarmonicR_sub`). -/
theorem ballGreen_isHarmonicR (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) :
    IsHarmonicR d (ball 0 r \ {p}) (fun x => ballGreen d r x p) := by
  have hO : IsOpen (ball (0 : EucSpace d) r \ {p}) := isOpen_ball.sdiff isClosed_singleton
  have h1 : IsHarmonicR d (ball 0 r \ {p}) (fun x => contGreen d (x - p)) := by
    have hfun : (fun x : EucSpace d => contGreen d (x - p)) = fun x => greenProfile d (‖x - p‖ ^ 2) :=
      funext fun x => contGreen_eq_profile d _
    rw [hfun]
    exact LaplacianRadial.isHarmonicR_comp_sq_off ((greenProfile_contDiffOn d).of_le (WithTop.coe_le_coe.2 le_top))
      (fun s hs => greenProfile_ode d hs) p fun hmem => hmem.2 rfl
  have h2 : IsHarmonicR d (ball 0 r \ {p}) (imageGreen d r p) := by
    obtain ⟨h2a, h2b⟩ := imageGreen_isHarmonicR_ball hr hp
    exact ⟨h2a.mono sdiff_subset, fun x hx => h2b x hx.1⟩
  exact isHarmonicR_sub hO h1 h2

/-- `𝒢_B(·, p)` is continuous on `B̄ ∖ {p}` (FILL: `𝒢` is continuous off the origin and `h_p` is continuous on `B̄`). -/
theorem continuousOn_ballGreen_left (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) :
    ContinuousOn (fun x => ballGreen d r x p) (closedBall 0 r \ {p}) := by
  refine ContinuousOn.sub ?_ ((imageGreen_continuousOn_closedBall hr hp).mono sdiff_subset)
  exact continuousOn_contGreen.comp (continuous_id.sub continuous_const).continuousOn fun x hx => by
    simpa [sub_eq_zero] using hx.2

/-- `𝒢_B(·, p)` vanishes on `∂B` (DP 1502; `imageGreen_sphere`, that is `h_p = 𝒢(· - p)` on the sphere). -/
theorem ballGreen_sphere (hr : 0 < r) (p : EucSpace d) {x : EucSpace d} (hx : ‖x‖ = r) : ballGreen d r x p = 0 := by
  unfold ballGreen
  rw [imageGreen_sphere hr p hx, sub_self]

/-- `𝒢_B(·, p)` tends to `+∞` at `p` (DP 1502-1503 at `65beea4`; FILL): `𝒢(x - p) → +∞` as `x → p`
(`tendsto_contGreen_nhdsNE_zero`) and `h_p(x) → h_p(p)` (`h_p` is continuous at `p ∈ B`), so
`𝒢_B(x, p) = 𝒢(x - p) - h_p(x) → +∞`. -/
theorem tendsto_ballGreen (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) :
    Tendsto (fun x => ballGreen d r x p) (𝓝[≠] p) atTop := by
  have hsub : Tendsto (fun x : EucSpace d => x - p) (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : EucSpace d => x - p) (𝓝 p) (𝓝 (p - p)) :=
        (continuous_id.sub continuous_const).tendsto p
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_ne_zero.2 hx
  have hcont : ContinuousAt (imageGreen d r p) p :=
    (imageGreen_continuousOn_closedBall hr hp).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)) ball_subset_closedBall)
  have hneg : Tendsto (fun x => -imageGreen d r p x) (𝓝[≠] p) (𝓝 (-imageGreen d r p p)) :=
    hcont.tendsto.neg.mono_left nhdsWithin_le_nhds
  refine (((tendsto_contGreen_nhdsNE_zero hd).comp hsub).atTop_add hneg).congr fun x => ?_
  show contGreen d (x - p) + -imageGreen d r p x = ballGreen d r x p
  rw [ballGreen]
  ring

/-- `𝒢_B(x, p) > 0` on a punctured neighbourhood of `p`, read off the limit `𝒢_B(·, p) → +∞` at `p`
(`tendsto_ballGreen`). -/
theorem eventually_pos_ballGreen (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) :
    ∀ᶠ x in 𝓝[≠] p, 0 < ballGreen d r x p :=
  (tendsto_ballGreen hd hr hp).eventually_gt_atTop 0

/-! ### Positivity: the minimum principle on `B ∖ 𝔹̄(p, δ)` and the strong minimum principle on `B ∖ {p}` (DP 1503-1504) -/

/-- Positivity near the pole, in the form with a radius: there is `δ₀ > 0` with `𝒢_B(x, p) > 0` for `0 < |x - p| < δ₀`. -/
theorem exists_radius_pos_ballGreen (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x : EucSpace d, x ≠ p → ‖x - p‖ < δ₀ → 0 < ballGreen d r x p := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_pos_ballGreen hd hr hp)
  exact ⟨δ₀, hδ₀, fun x hx hxδ => hsub ⟨by simpa [dist_eq_norm] using hxδ, hx⟩⟩

/-- `𝒢_B(x, p) ≥ 0` for `x ∈ B ∖ {p}` (DP 1503-1504, "positivity follows from the minimum principle"; FILL: the small ball around
`p`). The minimum principle `minimumPrinciple_majorize` for `h = 0` on `Ω = B ∖ 𝔹̄(p, δ)`, with `δ` smaller than the radius
`δ₀` of `exists_radius_pos_ballGreen` and than `|x - p|`: `𝒢_B(·, p)` is harmonic in `Ω` (`ballGreen_isHarmonicR` and the bridge
`isMVHarmonicOn_iff_isHarmonicR`), continuous on `Ω̄ ⊂ B̄ ∖ {p}`, and `≥ 0` on `∂Ω ⊂ ∂B ∪ ∂𝔹(p, δ)`: it vanishes on `∂B`
(`ballGreen_sphere`) and is `> 0` on `∂𝔹(p, δ)`. -/
theorem ballGreen_nonneg (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) {x : EucSpace d}
    (hx : x ∈ ball (0 : EucSpace d) r) (hxp : x ≠ p) : 0 ≤ ballGreen d r x p := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ₀, hδ₀, hpos⟩ := exists_radius_pos_ballGreen hd hr hp
  have hxp' : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hxp)
  set δ : ℝ := min (δ₀ / 2) (‖x - p‖ / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ < ‖x - p‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set Ω : Set (EucSpace d) := ball 0 r \ closedBall p δ with hΩ
  have hΩopen : IsOpen Ω := isOpen_ball.sdiff isClosed_closedBall
  have hΩsub : Ω ⊆ ball 0 r \ {p} := fun y hy =>
    ⟨hy.1, fun hyp => hy.2 (by rw [mem_singleton_iff.1 hyp]; exact mem_closedBall_self hδpos.le)⟩
  have hcl : closure Ω ⊆ closedBall 0 r ∩ (ball p δ)ᶜ :=
    closure_minimal (fun y hy => ⟨ball_subset_closedBall hy.1, fun hyb => hy.2 (ball_subset_closedBall hyb)⟩)
      (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
  have hclsub : closure Ω ⊆ closedBall 0 r \ {p} := fun y hy =>
    ⟨(hcl hy).1, fun hyp => (hcl hy).2 (by rw [mem_singleton_iff.1 hyp]; exact mem_ball_self hδpos)⟩
  have hMV : IsMVHarmonicOn (ball 0 r \ {p}) (fun y => ballGreen d r y p) :=
    (isMVHarmonicOn_iff_isHarmonicR hd1 (isOpen_ball.sdiff isClosed_singleton)).2 (ballGreen_isHarmonicR hr hp)
  have hcont : ContinuousOn (fun y => ballGreen d r y p) (closure Ω) :=
    (continuousOn_ballGreen_left hr hp).mono hclsub
  have hres := minimumPrinciple_majorize hd1 (Metric.isBounded_ball.subset sdiff_subset) hΩopen
    (u := fun y => (ballGreen d r y p : EReal)) (fun _ _ => EReal.coe_ne_bot _)
    (continuous_coe_real_ereal.comp_continuousOn hcont).lowerSemicontinuousOn (hMV.isSuperharmonicOn.mono hΩsub)
    (h := fun _ => 0) (fun y _ => isMVHarmonicOn_const d 0 y (mem_univ y)) continuousOn_const ?_ x
    (subset_closure ⟨hx, fun hxc => absurd (mem_closedBall_iff_norm.1 hxc) (by rw [not_le]; exact hδ2)⟩)
  · exact EReal.coe_le_coe_iff.1 hres
  · intro y hy
    refine EReal.coe_le_coe_iff.2 ?_
    have hyc : y ∈ closure Ω := frontier_subset_closure hy
    have hyΩ : y ∉ Ω := by
      rw [frontier, hΩopen.interior_eq] at hy
      exact hy.2
    by_cases hyB : y ∈ ball (0 : EucSpace d) r
    · have hyδ : y ∈ closedBall p δ := by
        by_contra h
        exact hyΩ ⟨hyB, h⟩
      have hyδ' : ‖y - p‖ = δ := le_antisymm (mem_closedBall_iff_norm.1 hyδ)
        (not_lt.1 fun h => (hcl hyc).2 (mem_ball_iff_norm.2 h))
      exact (hpos y (fun e => by rw [e, sub_self, norm_zero] at hyδ'; linarith) (by rw [hyδ']; exact hδ1)).le
    · have hn : ‖y‖ = r := le_antisymm (mem_closedBall_zero_iff.1 (hcl hyc).1)
        (not_lt.1 fun h => hyB (mem_ball_zero_iff.2 h))
      exact (ballGreen_sphere hr p hn).ge

/-- `B ∖ {p}` is connected for `p ∈ B` and `d ≥ 2` (the hypothesis of `l.strongmin`; FILL). The complement of a point in `ℝ^d`,
`d ≥ 2`, is connected (Mathlib's `isConnected_compl_singleton_of_one_lt_rank`), and the homeomorphism `OpenPartialHomeomorph.univBall`
of `ℝ^d` onto `B` carries the complement of the preimage of `p` onto `B ∖ {p}`. -/
theorem isPreconnected_ball_diff_singleton (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : p ∈ ball (0 : EucSpace d) r) :
    IsPreconnected (ball (0 : EucSpace d) r \ {p}) := by
  set f := OpenPartialHomeomorph.univBall (0 : EucSpace d) r with hf
  have hsrc : f.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have htgt : f.target = ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  set q : EucSpace d := f.symm p with hq
  have hrank : 1 < Module.rank ℝ (EucSpace d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have hc : IsPreconnected ({q}ᶜ : Set (EucSpace d)) := (isConnected_compl_singleton_of_one_lt_rank hrank q).isPreconnected
  have himg : ball (0 : EucSpace d) r \ {p} = f '' {q}ᶜ := by
    ext x
    constructor
    · rintro ⟨hxB, hxp⟩
      have hxt : x ∈ f.target := htgt ▸ hxB
      refine ⟨f.symm x, fun hxq => hxp ?_, f.right_inv hxt⟩
      have : f.symm x = f.symm p := hxq
      have hpt : p ∈ f.target := htgt ▸ hp
      rw [← f.right_inv hxt, this, f.right_inv hpt]
      rfl
    · rintro ⟨z, hz, rfl⟩
      have hzs : z ∈ f.source := hsrc ▸ mem_univ z
      refine ⟨htgt ▸ f.map_source hzs, fun hfz => hz ?_⟩
      have : f z = p := hfz
      rw [← f.left_inv hzs, this]
      exact mem_singleton_iff.2 rfl
  rw [himg]
  exact hc.image f (OpenPartialHomeomorph.continuous_univBall 0 r).continuousOn

/-- `𝒢_B(x, p) > 0` for `x ∈ B ∖ {p}` (DP 1503-1504, "positivity follows from the minimum and strong minimum principles"). If
`𝒢_B(x₀, p) = 0` for one `x₀ ∈ B ∖ {p}`, then, `𝒢_B(·, p) ≥ 0` being superharmonic and continuous on the connected open set
`B ∖ {p}` (`ballGreen_nonneg`, `isPreconnected_ball_diff_singleton`), the strong minimum principle (`strongMin`) gives
`𝒢_B(·, p) = 0` on `B ∖ {p}`, against `𝒢_B(·, p) > 0` near `p` (`eventually_pos_ballGreen`; `p` is not an isolated point of `B`). -/
theorem ballGreen_pos (hd : 2 ≤ d) (hr : 0 < r) {p : EucSpace d} (hp : ‖p‖ < r) {x : EucSpace d}
    (hx : x ∈ ball (0 : EucSpace d) r) (hxp : x ≠ p) : 0 < ballGreen d r x p := by
  have hd1 : 1 ≤ d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  by_contra hle
  have h0 : ballGreen d r x p = 0 := le_antisymm (not_lt.1 hle) (ballGreen_nonneg hd hr hp hx hxp)
  have hpB : p ∈ ball (0 : EucSpace d) r := mem_ball_zero_iff.2 hp
  have hMV : IsMVHarmonicOn (ball 0 r \ {p}) (fun y => ballGreen d r y p) :=
    (isMVHarmonicOn_iff_isHarmonicR hd1 (isOpen_ball.sdiff isClosed_singleton)).2 (ballGreen_isHarmonicR hr hp)
  have hlsc : LowerSemicontinuousOn (fun y => (ballGreen d r y p : EReal)) (ball 0 r \ {p}) :=
    (continuous_coe_real_ereal.comp_continuousOn
      ((continuousOn_ballGreen_left hr hp).mono (sdiff_subset_sdiff_left ball_subset_closedBall))).lowerSemicontinuousOn
  have hall := strongMin (isOpen_ball.sdiff isClosed_singleton) (isPreconnected_ball_diff_singleton hd hr hpB) hMV.isSuperharmonicOn
    hlsc (x₀ := x) ⟨hx, hxp⟩ fun y hy =>
      EReal.coe_le_coe_iff.2 (h0 ▸ ballGreen_nonneg hd hr hp hy.1 hy.2)
  have hev : ∀ᶠ y in 𝓝[≠] p, (y ∈ ball (0 : EucSpace d) r ∧ 0 < ballGreen d r y p) ∧ y ∈ ({p}ᶜ : Set (EucSpace d)) := by
    filter_upwards [eventually_pos_ballGreen hd hr hp, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hpB),
      self_mem_nhdsWithin] with y h1 h2 h3 using ⟨⟨h2, h1⟩, h3⟩
  obtain ⟨y, ⟨hyB, hypos⟩, hyp⟩ := hev.exists
  have := hall y ⟨hyB, hyp⟩
  rw [EReal.coe_eq_coe_iff, h0] at this
  exact absurd this hypos.ne'

/-! ### Continuity off the diagonal (DP 1504-1508) -/

/-- `𝒢_B` is continuous on `{(x, y) ∈ B × B : x ≠ y}` (DP 1504-1508): `(z, η) ↦ h_η(z)` is continuous on `B̄ × B`
(`imageGreen_continuousOn_prod`, from `eq:image-formula`) and `𝒢(x - y)` is continuous off the diagonal. -/
theorem continuousOn_ballGreen (hr : 0 < r) :
    ContinuousOn (fun q : EucSpace d × EucSpace d => ballGreen d r q.1 q.2)
      {q : EucSpace d × EucSpace d | q.1 ∈ ball 0 r ∧ q.2 ∈ ball 0 r ∧ q.1 ≠ q.2} := by
  refine ContinuousOn.sub ?_ ((imageGreen_continuousOn_prod hr).mono fun q hq => ⟨ball_subset_closedBall hq.1, hq.2.1⟩)
  exact continuousOn_contGreen.comp (continuous_fst.sub continuous_snd).continuousOn fun q hq => by
    simpa [sub_eq_zero] using hq.2.2

end Local

/-! ### The statement -/

/-- Identification of the family `h` of the statement with the image Green function (DP 1392, "so it is the function `h_η` of the
statement"): if `h y` is continuous on `B̄`, harmonic in `B`, and equals `𝒢(· - y)` on `∂B`, then `h y = h_y` on `B̄`
(Dirichlet uniqueness `eq_of_isHarmonicR_of_eq_on_sphere`, from the minimum principle, against `imageGreen_isHarmonicR_ball`,
`imageGreen_continuousOn_closedBall`, `imageGreen_sphere`). -/
theorem eq_imageGreen (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) (h : EucSpace d → EucSpace d → ℝ)
    (hh : ∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧
      IsHarmonicR d (Metric.ball 0 r) (h y) ∧ ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y))
    {y : EucSpace d} (hy : y ∈ Metric.ball (0 : EucSpace d) r) :
    ∀ x ∈ Metric.closedBall (0 : EucSpace d) r, h y x = imageGreen d r y x :=
  eq_of_isHarmonicR_of_eq_on_sphere (by omega) (hh y hy).2.1 (imageGreen_isHarmonicR_ball hr (mem_ball_zero_iff.1 hy))
    (hh y hy).1 (imageGreen_continuousOn_closedBall hr (mem_ball_zero_iff.1 hy)) fun x hx => by
      rw [(hh y hy).2.2 x hx, imageGreen_sphere hr y (mem_sphere_zero_iff_norm.1 hx)]

/-- `l.continuous-killed-green` (a) (65beea4 DP 1482-1508, frozen statement `Statement.l_continuous_killed_green`, first conjunct):
let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)`, and for `y ∈ B` let `h y` be continuous on `B̄`, harmonic in `B`, with boundary values
`𝒢(· - y)`. Then `(x, y) ↦ 𝒢(x - y) - h y x` is positive and continuous on `{(x, y) ∈ B × B : x ≠ y}`.

The proof: `h y = imageGreen d r y` on `B̄` (`eq_imageGreen`), so `𝒢(x - y) - h y x = ballGreen d r x y`
on `B × B`, which is positive (`ballGreen_pos`, DP 1503-1504) and continuous off the diagonal (`continuousOn_ballGreen`,
DP 1504-1508). -/
theorem continuous_killed_green_left (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) (h : EucSpace d → EucSpace d → ℝ)
    (hh : ∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧
      IsHarmonicR d (Metric.ball 0 r) (h y) ∧ ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y)) :
    (∀ p ∈ {p : EucSpace d × EucSpace d | p.1 ∈ Metric.ball 0 r ∧ p.2 ∈ Metric.ball 0 r ∧ p.1 ≠ p.2},
        0 < contGreen d (p.1 - p.2) - h p.2 p.1) ∧
      ContinuousOn (fun p : EucSpace d × EucSpace d => contGreen d (p.1 - p.2) - h p.2 p.1)
        {p : EucSpace d × EucSpace d | p.1 ∈ Metric.ball 0 r ∧ p.2 ∈ Metric.ball 0 r ∧ p.1 ≠ p.2} := by
  have hid : ∀ p ∈ {p : EucSpace d × EucSpace d | p.1 ∈ Metric.ball 0 r ∧ p.2 ∈ Metric.ball 0 r ∧ p.1 ≠ p.2},
      contGreen d (p.1 - p.2) - h p.2 p.1 = ballGreen d r p.1 p.2 := fun p hp => by
    rw [eq_imageGreen d hd r hr h hh hp.2.1 p.1 (ball_subset_closedBall hp.1)]
    rfl
  refine ⟨fun p hp => ?_, (continuousOn_ballGreen hr).congr hid⟩
  rw [hid p hp]
  exact ballGreen_pos hd hr (mem_ball_zero_iff.1 hp.2.1) hp.1 hp.2.2

end LaplacianGrowth.BallGreenContinuous
