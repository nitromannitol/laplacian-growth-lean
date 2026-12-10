import LaplacianGrowth.Continuum.Brownian.SlitFunction

/-!
# The map `φ(w) = (w + w⁻¹)/2` and its inverse

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.segment-harmonic-measure`, lines 1441-1447: "The map
`φ(w) = ½(w + w⁻¹)` sends `{|w| > 1}` holomorphically and bijectively onto `ℂ ∖ [-1, 1]`, and `|φ(w)| → ∞` as
`|w| → ∞`; let `ψ` be its inverse, which is holomorphic." This file holds this analysis and no probability.

* `segment`: `[-1, 1]` as a subset of `ℂ`; `mem_segment_iff`;
* `joukowski` (`φ`) and `joukowskiInv` (`ψ(z) = z (1 + √(1 - z⁻²))`, FILL: the inverse written with the principal square
  root of the library, `Brownian.slitSqrt`; `1 - z⁻²` is off `(-∞, 0]` for `z ∉ [-1, 1]`,
  `one_sub_inv_sq_mem_slitPlane`);
* `joukowski_joukowskiInv`, `one_lt_norm_joukowskiInv`, `joukowskiInv_joukowski`, `joukowski_not_mem_segment`: `φ` and
  `ψ` are inverse bijections between `{|w| > 1}` and `ℂ ∖ [-1, 1]`; `differentiableOn_joukowskiInv`: `ψ` is
  holomorphic; `norm_le_norm_joukowskiInv`: `|z| ≤ |ψ(z)|` (so `|ψ(z)| → ∞` as `|z| → ∞`);
* `joukowski_of_norm_eq_one`: on the unit circle `φ(y) = Re y` (line 1475, `φ(e^{iθ}) = cos θ`);
* `tendsto_comp_joukowskiInv` (lines 1468-1470): "as `z` tends to a point `x ∈ [-1, 1]`, every limit point `y` of `ψ(z)`
  lies on `𝔠_1` and satisfies `φ(y) = x`", so `G(ψ(z)) → L` when `G(w) → L` as `w → y` for each such `y` (with the
  library's compactness FILL `Brownian.tendsto_comp_of_mapClusterPt`).
-/

open Filter Topology Set Metric
open LaplacianGrowth.Continuum.Brownian (slitSqrt slitSqrt_sq slitSqrt_re_pos differentiableAt_slitSqrt
  tendsto_comp_of_mapClusterPt)

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

/-- The segment `[-1, 1]` of the real axis, as a subset of `ℂ`. -/
def segment : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc (-1) 1

theorem isCompact_segment : IsCompact segment := isCompact_Icc.image Complex.continuous_ofReal

theorem isClosed_segment : IsClosed segment := isCompact_segment.isClosed

theorem mem_segment_iff {z : ℂ} : z ∈ segment ↔ z.im = 0 ∧ |z.re| ≤ 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Complex.ofReal_im t, by rw [Complex.ofReal_re]; exact abs_le.2 ht⟩
  · rintro ⟨him, hre⟩
    exact ⟨z.re, abs_le.1 hre, Complex.ext (by simp) (by simp [him])⟩

theorem zero_mem_segment : (0 : ℂ) ∈ segment := mem_segment_iff.2 ⟨rfl, by simp⟩

theorem ne_zero_of_not_mem_segment {z : ℂ} (hz : z ∉ segment) : z ≠ 0 := fun h => hz (h ▸ zero_mem_segment)

/-- The map `φ(w) = ½(w + w⁻¹)` (line 1443). -/
def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- The inverse `ψ` of `φ` (line 1447): `ψ(z) = z (1 + √(1 - z⁻²))` with the principal square root. -/
def joukowskiInv (z : ℂ) : ℂ := z * (1 + slitSqrt (1 - (z ^ 2)⁻¹))

/-- FILL: for `z ∉ [-1, 1]`, `1 - z⁻²` is off the half-line `(-∞, 0]`, where the principal square root is
holomorphic. -/
theorem one_sub_inv_sq_mem_slitPlane {z : ℂ} (hz : z ∉ segment) : 1 - (z ^ 2)⁻¹ ∈ Complex.slitPlane := by
  have hz0 := ne_zero_of_not_mem_segment hz
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set q := (z ^ 2)⁻¹ with hqdef
  have hqim : q.im = 0 := by
    have := h.2
    simp only [Complex.sub_im, Complex.one_im] at this
    linarith
  have hqre : 1 ≤ q.re := by
    have := h.1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have hqreal : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [hqim])
  have hz2 : z ^ 2 = ((q.re)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, ← hqreal, hqdef, inv_inv]
  have hre := congrArg Complex.re hz2
  have him := congrArg Complex.im hz2
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hpos : 0 < (q.re)⁻¹ := inv_pos.2 (by linarith)
  have hle : (q.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqre
  have hxy : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 hxy with hx | hy
  · rw [hx] at hre
    nlinarith [sq_nonneg z.im]
  · apply hz
    refine mem_segment_iff.2 ⟨hy, ?_⟩
    rw [hy] at hre
    have : z.re ^ 2 ≤ 1 := by nlinarith
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem sq_slitSqrt {z : ℂ} (hz : z ∉ segment) : slitSqrt (1 - (z ^ 2)⁻¹) ^ 2 = 1 - (z ^ 2)⁻¹ :=
  slitSqrt_sq (Complex.slitPlane_ne_zero (one_sub_inv_sq_mem_slitPlane hz))

theorem re_slitSqrt_pos {z : ℂ} (hz : z ∉ segment) : 0 < (slitSqrt (1 - (z ^ 2)⁻¹)).re :=
  slitSqrt_re_pos (one_sub_inv_sq_mem_slitPlane hz)

/-- `ψ(z)⁻¹ = z (1 - √(1 - z⁻²))`: the product of the two is `z² (1 - (1 - z⁻²)) = 1`. -/
theorem joukowskiInv_inv {z : ℂ} (hz : z ∉ segment) :
    (joukowskiInv z)⁻¹ = z * (1 - slitSqrt (1 - (z ^ 2)⁻¹)) := by
  have hz0 := ne_zero_of_not_mem_segment hz
  have hs := sq_slitSqrt hz
  refine inv_eq_of_mul_eq_one_right ?_
  rw [joukowskiInv]
  have e : z * (1 + slitSqrt (1 - (z ^ 2)⁻¹)) * (z * (1 - slitSqrt (1 - (z ^ 2)⁻¹))) =
      z ^ 2 * (1 - slitSqrt (1 - (z ^ 2)⁻¹) ^ 2) := by ring
  rw [e, hs]
  field_simp
  ring

/-- `φ(ψ(z)) = z` for `z ∉ [-1, 1]`. -/
theorem joukowski_joukowskiInv {z : ℂ} (hz : z ∉ segment) : joukowski (joukowskiInv z) = z := by
  rw [joukowski, joukowskiInv_inv hz, joukowskiInv]
  ring

theorem norm_one_sub_lt_norm_one_add {s : ℂ} (hs : 0 < s.re) : ‖1 - s‖ < ‖1 + s‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im]
  nlinarith

/-- `|ψ(z)| > 1` for `z ∉ [-1, 1]`: `|ψ(z)| |ψ(z)⁻¹| = 1` and `|1 - s| < |1 + s|` since `Re s > 0`. -/
theorem one_lt_norm_joukowskiInv {z : ℂ} (hz : z ∉ segment) : 1 < ‖joukowskiInv z‖ := by
  have hz0 := ne_zero_of_not_mem_segment hz
  have hlt := norm_one_sub_lt_norm_one_add (re_slitSqrt_pos hz)
  have hne : joukowskiInv z ≠ 0 := by
    rw [joukowskiInv]
    refine mul_ne_zero hz0 fun h => ?_
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith [re_slitSqrt_pos hz]
  have hprod : ‖joukowskiInv z‖ * ‖(joukowskiInv z)⁻¹‖ = 1 := by
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne)]
  rw [joukowskiInv_inv hz, norm_mul] at hprod
  rw [joukowskiInv, norm_mul] at hprod ⊢
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  by_contra hle
  push Not at hle
  have h2 : ‖z‖ * ‖1 - slitSqrt (1 - (z ^ 2)⁻¹)‖ < ‖z‖ * ‖1 + slitSqrt (1 - (z ^ 2)⁻¹)‖ :=
    mul_lt_mul_of_pos_left hlt hzpos
  nlinarith [norm_nonneg (1 - slitSqrt (1 - (z ^ 2)⁻¹)), mul_nonneg hzpos.le
    (norm_nonneg (1 - slitSqrt (1 - (z ^ 2)⁻¹)))]

/-- `|z| ≤ |ψ(z)|`: `|1 + s| ≥ Re(1 + s) > 1`. -/
theorem norm_le_norm_joukowskiInv {z : ℂ} (hz : z ∉ segment) : ‖z‖ ≤ ‖joukowskiInv z‖ := by
  rw [joukowskiInv, norm_mul]
  have h1 : 1 ≤ ‖1 + slitSqrt (1 - (z ^ 2)⁻¹)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]
    linarith [re_slitSqrt_pos hz]
  nlinarith [norm_nonneg z]

/-- FILL (for the limit points of line 1468): `|ψ(z)| ≤ 2|z| + 1`, since `(z s)² = z² - 1`. -/
theorem norm_joukowskiInv_le {z : ℂ} (hz : z ∉ segment) : ‖joukowskiInv z‖ ≤ 2 * ‖z‖ + 1 := by
  have hz0 := ne_zero_of_not_mem_segment hz
  set s := slitSqrt (1 - (z ^ 2)⁻¹)
  have hzs : (z * s) ^ 2 = z ^ 2 - 1 := by
    rw [mul_pow, sq_slitSqrt hz]
    field_simp
  have h1 : ‖z * s‖ ^ 2 ≤ ‖z‖ ^ 2 + 1 := by
    rw [← norm_pow, hzs]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
  have h2 : ‖z * s‖ ≤ ‖z‖ + 1 := by nlinarith [norm_nonneg (z * s), norm_nonneg z]
  have e : joukowskiInv z = z + z * s := by
    rw [joukowskiInv]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- `φ` maps `{|w| > 1}` into `ℂ ∖ [-1, 1]`: if `φ(w)` is real then `w` is real, and then `|φ(w)| > 1`. -/
theorem joukowski_not_mem_segment {w : ℂ} (hw : 1 < ‖w‖) : joukowski w ∉ segment := by
  intro h
  obtain ⟨him, hre⟩ := mem_segment_iff.1 h
  have hn : 1 < Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
  have hwim : w.im = 0 := by
    simp only [joukowski, Complex.div_ofNat_im, Complex.add_im, Complex.inv_im] at him
    have : w.im * (Complex.normSq w - 1) = 0 := by
      field_simp at him
      linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · linarith
  set x := w.re
  have hwx : w = (x : ℂ) := Complex.ext (by simp [x]) (by simp [hwim])
  have hx : 1 < |x| := by
    rw [hwx, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hw
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx; linarith
  have hφ : (joukowski w).re = (x + x⁻¹) / 2 := by
    rw [hwx, joukowski, ← Complex.ofReal_inv, ← Complex.ofReal_add]
    simp
  rw [hφ] at hre
  have hsq : ((x + x⁻¹) / 2) ^ 2 = 1 + ((x - x⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  have hne : x - x⁻¹ ≠ 0 := by
    intro h0
    have : x ^ 2 = 1 := by
      field_simp at h0
      linarith
    have : |x| = 1 := by
      rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
      simpa using this
    linarith
  have hpos : 0 < ((x - x⁻¹) / 2) ^ 2 := by positivity
  have hle : ((x + x⁻¹) / 2) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact hre
  linarith

/-- `ψ(φ(w)) = w` for `|w| > 1`: `ψ(φ(w))` and `w` are roots of `t² - 2φ(w) t + 1 = 0`, whose other root `w⁻¹` has
modulus `< 1`. -/
theorem joukowskiInv_joukowski {w : ℂ} (hw : 1 < ‖w‖) : joukowskiInv (joukowski w) = w := by
  have hz := joukowski_not_mem_segment hw
  set p := joukowskiInv (joukowski w)
  have hp1 : 1 < ‖p‖ := one_lt_norm_joukowskiInv hz
  have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp1; linarith
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
  have hφ := joukowski_joukowskiInv hz
  have hroot : (p - w) * (p - w⁻¹) = 0 := by
    have e : (p - w) * (p - w⁻¹) = p * ((p + p⁻¹) / 2 - (w + w⁻¹) / 2) * 2 := by
      field_simp
      ring
    rw [e]
    have : (p + p⁻¹) / 2 = (w + w⁻¹) / 2 := hφ
    rw [this, sub_self, mul_zero, zero_mul]
  rcases mul_eq_zero.1 hroot with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have : p = w⁻¹ := sub_eq_zero.1 h
    rw [this, norm_inv] at hp1
    have := inv_lt_one_of_one_lt₀ hw
    linarith

/-- Line 1445: `φ` maps `{1 < |w| < R}` onto `{z ∉ [-1, 1] : |ψ(z)| < R}` (the set `D_R` of line 1450). -/
theorem joukowski_image_annulus (R : ℝ) :
    joukowski '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R} = {z : ℂ | z ∉ segment ∧ ‖joukowskiInv z‖ < R} := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw1, hwR⟩, rfl⟩
    exact ⟨joukowski_not_mem_segment hw1, by rw [joukowskiInv_joukowski hw1]; exact hwR⟩
  · rintro ⟨hz, hzR⟩
    exact ⟨joukowskiInv z, ⟨one_lt_norm_joukowskiInv hz, hzR⟩, joukowski_joukowskiInv hz⟩

/-- Line 1447: `ψ` is holomorphic on `ℂ ∖ [-1, 1]`. -/
theorem differentiableOn_joukowskiInv : DifferentiableOn ℂ joukowskiInv segmentᶜ := by
  intro z hz
  have hz0 := ne_zero_of_not_mem_segment hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (z ^ 2)⁻¹) z :=
    (differentiableAt_const _).sub ((differentiableAt_pow 2).inv (pow_ne_zero 2 hz0))
  have h2 : DifferentiableAt ℂ (slitSqrt ∘ fun z : ℂ => 1 - (z ^ 2)⁻¹) z :=
    DifferentiableAt.comp (g := slitSqrt) z (differentiableAt_slitSqrt (one_sub_inv_sq_mem_slitPlane hz)) h1
  exact (differentiableAt_id.mul ((differentiableAt_const 1).add h2)).differentiableWithinAt

theorem isOpen_segment_compl : IsOpen segmentᶜ := isClosed_segment.isOpen_compl

theorem continuousAt_joukowskiInv {z : ℂ} (hz : z ∉ segment) : ContinuousAt joukowskiInv z :=
  (differentiableOn_joukowskiInv.differentiableAt (isOpen_segment_compl.mem_nhds hz)).continuousAt

/-- Line 1475: on the unit circle `φ(y) = Re y`, since `y⁻¹ = ȳ`. -/
theorem joukowski_of_norm_eq_one {y : ℂ} (hy : ‖y‖ = 1) : joukowski y = (y.re : ℂ) := by
  have hinv : y⁻¹ = (starRingEnd ℂ) y := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hy]
    simp
  rw [joukowski, hinv, Complex.add_conj]
  push_cast
  ring

theorem continuousAt_joukowski {y : ℂ} (hy : y ≠ 0) : ContinuousAt joukowski y := by
  unfold joukowski
  exact (continuousAt_id.add (continuousAt_inv₀ hy)).div_const 2

/-- Line 1468: as `z → x ∈ [-1, 1]` within `ℂ ∖ [-1, 1]`, every limit point `y` of `ψ(z)` lies on `𝔠_1` and satisfies
`φ(y) = x`. -/
theorem mapClusterPt_joukowskiInv {x : ℂ} (hx : x ∈ segment) {y : ℂ}
    (hy : MapClusterPt y (𝓝[segmentᶜ] x) joukowskiInv) :
    ‖y‖ = 1 ∧ joukowski y = x := by
  have hge : 1 ≤ ‖y‖ := by
    refine (isClosed_le continuous_const continuous_norm).mem_of_mapClusterPt hy ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (one_lt_norm_joukowskiInv hz).le
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hge; linarith
  have hφ : joukowski y = x := by
    have hc := hy.continuousAt_comp (continuousAt_joukowski hy0)
    refine eq_of_forall_dist_le fun ε hε => ?_
    refine (isClosed_le (continuous_id.dist continuous_const) continuous_const).mem_of_mapClusterPt hc ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds x hε)] with z hz hzx
    show dist (joukowski (joukowskiInv z)) x ≤ ε
    rw [joukowski_joukowskiInv hz]
    exact hzx
  refine ⟨le_antisymm ?_ hge, hφ⟩
  by_contra hlt
  push Not at hlt
  exact joukowski_not_mem_segment hlt (hφ ▸ hx)

/-- Lines 1468-1470: if `G(w) → L` as `w → y` within `{|w| > 1}` for every `y ∈ 𝔠_1` with `φ(y) = x`, then
`G(ψ(z)) → L` as `z → x ∈ [-1, 1]` within `ℂ ∖ [-1, 1]` (`ψ(z)` stays in a compact set near `x`,
`norm_joukowskiInv_le`, and the library's compactness FILL `Brownian.tendsto_comp_of_mapClusterPt`). -/
theorem tendsto_comp_joukowskiInv {x : ℂ} (hx : x ∈ segment) {G : ℂ → ℝ} {L : ℝ}
    (hG : ∀ y : ℂ, ‖y‖ = 1 → joukowski y = x → Tendsto G (𝓝[(closedBall (0 : ℂ) 1)ᶜ] y) (𝓝 L)) :
    Tendsto (G ∘ joukowskiInv) (𝓝[segmentᶜ] x) (𝓝 L) := by
  have h := tendsto_comp_of_mapClusterPt (f := joukowskiInv) (g := fun w => G w - L) (F := 𝓝[segmentᶜ] x)
    (S := (closedBall (0 : ℂ) 1)ᶜ) (K := closedBall 0 (2 * ‖x‖ + 2)) (isCompact_closedBall _ _) ?_ ?_
    fun y hy => ?_
  · rw [Function.comp_def]
    simpa using h.add_const L
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x one_half_pos)] with z hz hzx
    rw [mem_closedBall_zero_iff]
    have h1 := norm_joukowskiInv_le hz
    have h2 : ‖z‖ ≤ ‖x‖ + 1 / 2 := by
      have := norm_le_norm_add_norm_sub' z x
      rw [mem_ball, dist_eq_norm] at hzx
      linarith
    linarith
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using one_lt_norm_joukowskiInv hz
  · obtain ⟨h1, h2⟩ := mapClusterPt_joukowskiInv hx hy
    have := (hG y h1 h2).sub_const L
    rwa [sub_self] at this

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
