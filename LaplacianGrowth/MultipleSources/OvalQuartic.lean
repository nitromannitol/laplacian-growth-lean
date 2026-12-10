import LaplacianGrowth.MultipleSources.Defs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected

/-!
# `t.ms-oval`, Step 3: the shape of the oval and the quartic boundary (`chapter-multiple-sources.tex`, book pin `65beea4`)

The facts about the oval `𝒪_a = {r e^{iθ} : 0 ≤ r < √(2 r₀² + 2 a² cos 2θ)}` (`0 ≤ a < r₀`, lines 34-42) used in Step 3
of the proof of Theorem `t.ms-oval` (lines 267-303), and the last sentence of Step 3 (lines 301-303): "multiplying the
polar boundary equation by `r²` gives `eq:ms-quartic`; the only added point is the origin, which lies inside the oval".
The cartesian form of the polar equation is `Defs.mem_oval_iff_of_lt` (a point `z ≠ 0` lies in `𝒪_a` iff
`(x² + y²)² < 2 r₀² (x² + y²) + 2 a² (x² - y²)`). Map of the Lean names to the book (FILL = a step the book leaves to the
reader):

* `ball_subset_oval` (FILL): the disk `𝔹(0, r₀ - a)` lies in `𝒪_a` (the polar radius is at least
  `√(2 r₀² - 2 a²) ≥ r₀ - a`); with `isOpen_oval` (FILL): `𝒪_a` is open (it is the region inside the curve
  `r² = 2 r₀² + 2 a² cos 2θ`, whose boundary is the curve of lines 301-302).
* `ofReal_mul_mem_oval` (lines 259-260, "`𝒪_a` is star-shaped about the origin"): `t z ∈ 𝒪_a` for `z ∈ 𝒪_a`,
  `0 ≤ t ≤ 1`.
* `conj_mem_oval_iff` (lines 277-278 and 300-301, "by reflection symmetry", "By reflection"; FILL: the polar equation is
  even in `θ`): `𝒪_a` is symmetric about the real axis.
* `isPreconnected_oval_upper` (lines 275-276, "the connected set `𝒪⁺`"; FILL): `𝒪⁺ = 𝒪_a ∩ {y > 0}` is connected, every
  point being joined by a radial segment to a half-disk about the origin.
* `frontier_oval` (lines 301-303): for `0 ≤ a < r₀` the boundary of `𝒪_a` consists of the points `x + iy ≠ 0` with
  `(x² + y²)² - 2 r₀² (x² + y²) - 2 a² (x² - y²) = 0`. FILL: the boundary of the region `r < ρ(θ)` is the curve
  `r = ρ(θ)` (`ρ > 0` is continuous): a point of the curve is the limit of the points `t z`, `t ↑ 1`, inside, and the
  closure of `𝒪_a` lies in the closed set where the quartic is `≤ 0`.
-/

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace LaplacianGrowth.MultipleSources.OvalPositivity

open LaplacianGrowth LaplacianGrowth.MultipleSources

variable {a : ℝ}

/-- FILL: the disk `𝔹(0, r₀ - a)` lies in `𝒪_a` for `0 ≤ a < r₀`: the polar radius `√(2 r₀² + 2 a² cos 2θ)` is at
least `√(2 r₀² - 2 a²) ≥ r₀ - a`. -/
theorem ball_subset_oval (ha0 : 0 ≤ a) (ha : a < r₀) : ball (0 : ℂ) (r₀ - a) ⊆ oval a := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  rw [oval_of_lt ha]
  refine ⟨‖z‖, Complex.arg z, norm_nonneg _, ?_, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  apply Real.lt_sqrt_of_sq_lt
  have hc := Real.neg_one_le_cos (2 * Complex.arg z)
  have hr := r₀_pos
  have h1 : ‖z‖ ^ 2 < (r₀ - a) ^ 2 := by
    have := norm_nonneg z
    nlinarith
  nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ 1 + Real.cos (2 * Complex.arg z))]

/-- FILL (the region inside the curve `r² = 2 r₀² + 2 a² cos 2θ` is open): `𝒪_a` is open for `0 ≤ a < r₀`.
Away from the origin it is the open set where the quartic is negative (`mem_oval_iff_of_lt`), and it contains the disk
`𝔹(0, r₀ - a)` about the origin (`ball_subset_oval`). -/
theorem isOpen_oval (ha0 : 0 ≤ a) (ha : a < r₀) : IsOpen (oval a) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact mem_of_superset (ball_mem_nhds 0 (sub_pos.2 ha)) (ball_subset_oval ha0 ha)
  · have hU : IsOpen {w : ℂ | w ≠ 0 ∧ (w.re ^ 2 + w.im ^ 2) ^ 2 <
        2 * r₀ ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * a ^ 2 * (w.re ^ 2 - w.im ^ 2)} :=
      isOpen_ne.inter (isOpen_lt (f := fun w : ℂ => (w.re ^ 2 + w.im ^ 2) ^ 2)
        (g := fun w : ℂ => 2 * r₀ ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * a ^ 2 * (w.re ^ 2 - w.im ^ 2))
        (by fun_prop) (by fun_prop))
    refine mem_of_superset (hU.mem_nhds ⟨hz0, (mem_oval_iff_of_lt ha hz0).1 hz⟩) ?_
    rintro w ⟨hw0, hw⟩
    exact (mem_oval_iff_of_lt ha hw0).2 hw

/-- FILL: `𝒪_a` is a measurable set for `0 ≤ a < r₀` (it is open). -/
theorem measurableSet_oval (ha0 : 0 ≤ a) (ha : a < r₀) : MeasurableSet (oval a) :=
  (isOpen_oval ha0 ha).measurableSet

/-- Lines 259-260, "`𝒪_a` is star-shaped about the origin": for `z ∈ 𝒪_a` and `0 ≤ t ≤ 1`, `t z ∈ 𝒪_a` (the point
`r e^{iθ}` goes to `(t r) e^{iθ}`, and `t r ≤ r`). -/
theorem ofReal_mul_mem_oval (ha : a < r₀) {z : ℂ} (hz : z ∈ oval a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : ℂ) * z ∈ oval a := by
  rw [oval_of_lt ha] at hz ⊢
  obtain ⟨r, θ, hr0, hr, rfl⟩ := hz
  refine ⟨t * r, θ, mul_nonneg ht0 hr0, lt_of_le_of_lt ?_ hr, by push_cast; ring⟩
  nlinarith

/-- Lines 277-278 and 300-301, "by reflection symmetry" (FILL: the polar equation is even in `θ`; in the cartesian form
`mem_oval_iff_of_lt` only `y²` enters): `𝒪_a` is symmetric about the real axis. -/
theorem conj_mem_oval_iff (ha : a < r₀) {z : ℂ} : conj z ∈ oval a ↔ z ∈ oval a := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hc0 : conj z ≠ 0 := (map_ne_zero _).2 hz0
    rw [mem_oval_iff_of_lt ha hz0, mem_oval_iff_of_lt ha hc0, Complex.conj_re, Complex.conj_im, neg_sq]

/-- FILL (lines 275-276, "the connected set `𝒪⁺`"): the upper half `𝒪⁺ = 𝒪_a ∩ {y > 0}` of the oval is connected. Every
point `z ∈ 𝒪⁺` is joined to the point `iδ/2` (`δ = r₀ - a`) inside `𝒪⁺` by the radial segment from `z` to `s z`
(`s > 0` small; `𝒪_a` is star-shaped, `ofReal_mul_mem_oval`) followed by a segment in the convex half-disk
`𝔹(0, δ) ∩ {y > 0} ⊂ 𝒪⁺` (`ball_subset_oval`). -/
theorem isPreconnected_oval_upper (ha0 : 0 ≤ a) (ha : a < r₀) :
    IsPreconnected (oval a ∩ {z : ℂ | 0 < z.im}) := by
  set δ := r₀ - a with hδ
  have hδ0 : 0 < δ := sub_pos.2 ha
  set H := ball (0 : ℂ) δ ∩ {z : ℂ | 0 < z.im} with hH
  have hHconv : Convex ℝ H := (convex_ball 0 δ).inter (convex_halfSpace_im_gt 0)
  have hHsub : H ⊆ oval a ∩ {z : ℂ | 0 < z.im} := fun z hz => ⟨ball_subset_oval ha0 ha hz.1, hz.2⟩
  set x₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I with hx₀
  have hx₀H : x₀ ∈ H := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hx₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ0)]
      exact half_lt_self hδ0
    · simp [hx₀, half_pos hδ0]
  refine isPreconnected_of_forall x₀ fun z hz => ?_
  have hzim : 0 < z.im := hz.2
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzim
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set s : ℝ := δ / (2 * (‖z‖ + δ)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith
  have hsz : (s : ℂ) * z ∈ H := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hs,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · simp only [mem_setOf_eq, Complex.im_ofReal_mul]
      positivity
  -- the radial segment `{t z : s ≤ t ≤ 1}`
  set R := (fun t : ℝ => (t : ℂ) * z) '' Icc s 1 with hR
  have hRsub : R ⊆ oval a ∩ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨ofReal_mul_mem_oval ha hz.1 (hs0.le.trans ht0) ht1, ?_⟩
    simp only [mem_setOf_eq, Complex.im_ofReal_mul]
    exact mul_pos (hs0.trans_le ht0) hzim
  have hRconn : IsPreconnected R :=
    isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * z).continuousOn
  have hszR : (s : ℂ) * z ∈ R := ⟨s, ⟨le_rfl, hs1⟩, rfl⟩
  have hzR : z ∈ R := ⟨1, ⟨hs1, le_rfl⟩, by simp⟩
  refine ⟨segment ℝ x₀ ((s : ℂ) * z) ∪ R, union_subset ((hHconv.segment_subset hx₀H hsz).trans hHsub) hRsub,
    Or.inl (left_mem_segment ℝ _ _), Or.inr hzR, ?_⟩
  exact IsPreconnected.union ((s : ℂ) * z) (right_mem_segment ℝ _ _) hszR (convex_segment _ _).isPreconnected hRconn

/-- The computation behind lines 301-303: on the ray through `z`, the quartic is
`Q(t z) = t² Q(z) + t² (t² - 1) (x² + y²)²`, `z = x + iy`. -/
theorem quartic_ofReal_mul (t : ℝ) (z : ℂ) :
    (((t : ℂ) * z).re ^ 2 + ((t : ℂ) * z).im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (((t : ℂ) * z).re ^ 2 + ((t : ℂ) * z).im ^ 2) -
        2 * a ^ 2 * (((t : ℂ) * z).re ^ 2 - ((t : ℂ) * z).im ^ 2) =
      t ^ 2 * ((z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2)) +
        t ^ 2 * (t ^ 2 - 1) * (z.re ^ 2 + z.im ^ 2) ^ 2 := by
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `t.ms-oval`, the quartic boundary (lines 161-166 and 301-303): for `0 ≤ a < r₀`, the boundary of `𝒪_a` consists of
the points `x + iy ≠ 0` with `(x² + y²)² - 2 r₀² (x² + y²) - 2 a² (x² - y²) = 0` (`eq:ms-quartic`). "Multiplying the
polar boundary equation by `r²`" is `mem_oval_iff_of_lt`; "the only added point is the origin, which lies inside the
oval" is `zero_mem_oval`. FILL: the boundary of the open set `𝒪_a` (`isOpen_oval`) is the curve: a point `z ≠ 0` of the
quartic is not in `𝒪_a` and is the limit of the points `t z ∈ 𝒪_a`, `t ↑ 1` (`quartic_ofReal_mul`); conversely the
closure of `𝒪_a` lies in the closed set where the quartic is `≤ 0`, and a boundary point is not in `𝒪_a`, so it is not
the origin and the quartic is `≥ 0` there. -/
theorem frontier_oval (ha0 : 0 ≤ a) (ha : a < r₀) :
    frontier (oval a) = {z : ℂ | z ≠ 0 ∧
      (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) = 0} := by
  have hO := isOpen_oval ha0 ha
  rw [hO.frontier_eq]
  -- the closure lies where the quartic is `≤ 0`
  have hcl : closure (oval a) ⊆ {z : ℂ |
      (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) ≤ 0} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le (by fun_prop) continuous_const)
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have := (mem_oval_iff_of_lt ha hz0).1 hz
      simp only [mem_setOf_eq]
      linarith
  ext z
  simp only [Set.mem_sdiff, mem_setOf_eq]
  constructor
  · rintro ⟨hzc, hzO⟩
    have hz0 : z ≠ 0 := fun h => hzO (h ▸ zero_mem_oval ha)
    refine ⟨hz0, le_antisymm (hcl hzc) ?_⟩
    have := mt (mem_oval_iff_of_lt ha hz0).2 hzO
    linarith
  · rintro ⟨hz0, hq⟩
    refine ⟨?_, fun hzO => by linarith [(mem_oval_iff_of_lt ha hz0).1 hzO]⟩
    have hR : 0 < z.re ^ 2 + z.im ^ 2 := by
      rcases eq_or_ne z.re 0 with h1 | h1
      · have : z.im ≠ 0 := fun h2 => hz0 (Complex.ext h1 h2)
        positivity
      · positivity
    have hlim : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
      have : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝 1) (𝓝 ((1 : ℝ) * z)) :=
        ((Complex.continuous_ofReal.mul continuous_const).tendsto 1)
      simpa using this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : (t : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') hz0
    rw [mem_oval_iff_of_lt ha ht0]
    have hq' := quartic_ofReal_mul (a := a) t z
    rw [hq] at hq'
    have : t ^ 2 * (t ^ 2 - 1) * (z.re ^ 2 + z.im ^ 2) ^ 2 < 0 := by
      have h1 : 0 < t ^ 2 := by nlinarith [ht.1]
      have h2 : t ^ 2 - 1 < 0 := by nlinarith [ht.1, ht.2]
      have h3 : 0 < (z.re ^ 2 + z.im ^ 2) ^ 2 := by positivity
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    linarith

end LaplacianGrowth.MultipleSources.OvalPositivity
