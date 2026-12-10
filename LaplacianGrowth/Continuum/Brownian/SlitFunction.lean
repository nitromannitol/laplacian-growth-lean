import LaplacianGrowth.Continuum.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The harmonic function of the proof of Lemma `l.slit-escape`

Chapter on continuous potential theory, book pin `65beea4`, lines 2027-2084 (the proof of Lemma `l.slit-escape`,
lines 2018-2025). This file holds the analysis of that proof and no probability: for `0 < r < 1`, the domain
`D = {|z| > r} ∖ [r, 1]` (`slitDomain r`), the map `M(z) = r (z - 1)/(z - r²)` (`slitMap r`), the branch of the square
root with positive real part (`slitSqrt`), the function `v` on the right half-disk (`slitV`, `rightHalfDisk`) and
`h = v ∘ √M` (`slitH r`). One statement per sentence of the book, in its order:

* lines 2039-2048: `norm_sub_sq_sub`, `slitMap_im`, `norm_slitMap_lt_one`, `slitMap_im_eq_zero_iff`,
  `slitMap_ofReal_nonpos_iff`, `slitMap_mem_slitPlane`;
* lines 2048-2052: `slitSqrt_sq`, `slitSqrt_polar`, `slitSqrt_eq_polar`, `norm_slitSqrt` (FILL),
  `norm_slitSqrt_sq` (FILL), `slitSqrt_re_pos`, `differentiableAt_slitSqrt` (FILL),
  `differentiableOn_slitSqrt_slitMap`, `slitSqrt_slitMap_mem_rightHalfDisk`;
* lines 2054-2063: `arctan_im_div_re`, `isMVHarmonicOn_arctan_im_div_re`, `isMVHarmonicOn_slitV_first`,
  `isMVHarmonicOn_slitV_second`, `isMVHarmonicOn_slitV`, `slitV_pos_lt_one`;
* lines 2064-2065: `isMVHarmonicOn_slitH`, `exists_abs_slitH_le`;
* lines 2067-2070: `norm_slitMap_eq_one`, `slitMap_ne_neg_one`, `tendsto_slitH_circle`;
* lines 2070-2074: (a) `slitMap_ofReal_mem_Ioc`, (b) `slitSqrt_slitMap_clusterPt`, (c) `tendsto_slitV_imaginary`,
  (d) `tendsto_slitH_segment` (with the compactness FILL `tendsto_comp_of_mapClusterPt`);
* lines 2078-2083: `slitH_neg_one`;
* FILL (the boundary of `D`, used at line 2074): `frontier_slitDomain`.
-/

open MeasureTheory Filter Topology Set Metric
open Complex (I)

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

/-! ### The objects of the proof -/

/-- The segment `[r, 1]` of the real axis, as a subset of `ℂ` (line 2028). -/
def slitSegment (r : ℝ) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc r 1

/-- Line 2028: `D := {|z| > r} ∖ [r, 1]`. -/
def slitDomain (r : ℝ) : Set ℂ := {z : ℂ | r < ‖z‖} \ slitSegment r

/-- Line 2035: `M(z) := r (z - 1)/(z - r²)`. -/
def slitMap (r : ℝ) (z : ℂ) : ℂ := r * (z - 1) / (z - (r : ℂ) ^ 2)

/-- Lines 2048-2050: the branch of the square root with positive real part on `ℂ ∖ (-∞, 0]`,
`√(ρ e^{iθ}) = √ρ e^{iθ/2}` for `ρ > 0` and `-π < θ < π`; written `exp (log w / 2)` with the principal logarithm.
The printed formula, which defines the branch in the book, is `slitSqrt_polar` (and `slitSqrt_eq_polar` with
`ρ = |w|`, `θ = arg w`). -/
def slitSqrt (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

/-- Lines 2054-2055: the right half-disk `{x + iy : x > 0, x² + y² < 1}`. -/
def rightHalfDisk : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < 1}

/-- Lines 2057-2058: `v(x + iy) := (2/π)(arctan (x/(1 - y)) + arctan (x/(1 + y)))`. -/
def slitV (w : ℂ) : ℝ :=
  2 / Real.pi * (Real.arctan (w.re / (1 - w.im)) + Real.arctan (w.re / (1 + w.im)))

/-- Line 2064: `h := v ∘ √M`. -/
def slitH (r : ℝ) (z : ℂ) : ℝ := slitV (slitSqrt (slitMap r z))

/-! ### The map `M` (lines 2039-2047) -/

/-- FILL: `0 < 1 - r²` for `0 < r < 1`. -/
theorem one_sub_sq_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < 1 - r ^ 2 := by
  nlinarith [mul_pos (sub_pos.2 hr1) (by linarith : (0 : ℝ) < 1 + r)]

/-- Line 2039: "The pole `r²` lies outside `D`"; more precisely outside `{|z| ≥ r}`. -/
theorem ne_ofReal_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : r ≤ ‖z‖) : z ≠ (r : ℂ) ^ 2 := by
  intro h
  rw [h, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hz
  nlinarith [mul_pos hr0 (sub_pos.2 hr1)]

/-- Line 2041: `|z - r²|² - r²|z - 1|² = (1 - r²)(|z|² - r²)`. -/
theorem norm_sub_sq_sub (r : ℝ) (z : ℂ) :
    ‖z - (r : ℂ) ^ 2‖ ^ 2 - r ^ 2 * ‖z - 1‖ ^ 2 = (1 - r ^ 2) * (‖z‖ ^ 2 - r ^ 2) := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- Line 2043: `Im M(z) = r(1 - r²) Im z / |z - r²|²`. -/
theorem slitMap_im (r : ℝ) (z : ℂ) :
    (slitMap r z).im = r * (1 - r ^ 2) * z.im / ‖z - (r : ℂ) ^ 2‖ ^ 2 := by
  unfold slitMap
  rw [Complex.div_im, ← sub_div, Complex.sq_norm, ← Complex.ofReal_pow]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- FILL: `|M(z)| = r |z - 1| / |z - r²|`. -/
theorem norm_slitMap {r : ℝ} (hr0 : 0 < r) (z : ℂ) :
    ‖slitMap r z‖ = r * ‖z - 1‖ / ‖z - (r : ℂ) ^ 2‖ := by
  unfold slitMap
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]

/-- Line 2046: "Hence `|M| < 1` on `D`" (on `{|z| > r}`). -/
theorem norm_slitMap_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : r < ‖z‖) :
    ‖slitMap r z‖ < 1 := by
  have hid := norm_sub_sq_sub r z
  have hpos : 0 < (1 - r ^ 2) * (‖z‖ ^ 2 - r ^ 2) :=
    mul_pos (one_sub_sq_pos hr0 hr1) (by nlinarith [mul_pos (sub_pos.2 hz) (by linarith : (0 : ℝ) < ‖z‖ + r)])
  have hlt : (r * ‖z - 1‖) ^ 2 < ‖z - (r : ℂ) ^ 2‖ ^ 2 := by rw [mul_pow]; linarith
  have h := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt
  have hden : 0 < ‖z - (r : ℂ) ^ 2‖ := lt_of_le_of_lt (by positivity) h
  rw [norm_slitMap hr0, div_lt_one hden]
  exact h

/-- Line 2046: "The value `M(z)` is real only for real `z`". -/
theorem slitMap_im_eq_zero_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ≠ (r : ℂ) ^ 2) :
    (slitMap r z).im = 0 ↔ z.im = 0 := by
  have hden : 0 < ‖z - (r : ℂ) ^ 2‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2
  have hc : 0 < r * (1 - r ^ 2) := mul_pos hr0 (one_sub_sq_pos hr0 hr1)
  rw [slitMap_im, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (mul_eq_zero.1 h).resolve_left hc.ne'
    · exact absurd h hden.ne'
  · intro h
    left
    rw [h, mul_zero]

/-- FILL: the value of `M` at a real point. -/
theorem slitMap_ofReal (r x : ℝ) : slitMap r (x : ℂ) = ((r * (x - 1) / (x - r ^ 2) : ℝ) : ℂ) := by
  simp [slitMap]

/-- Lines 2046-2047: "for real `z` it lies in `(-∞, 0]` only when `r² < z ≤ 1`". -/
theorem slitMap_ofReal_nonpos_iff {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {x : ℝ} (hx : x ≠ r ^ 2) :
    r * (x - 1) / (x - r ^ 2) ≤ 0 ↔ r ^ 2 < x ∧ x ≤ 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hpos : 0 < r * (x - 1) / (x - r ^ 2) :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr0 (by linarith [one_sub_sq_pos hr0 hr1])) (sub_neg.2 h)
    exact ⟨fun h' => absurd hpos (not_lt.2 h'), fun h' => absurd h'.1 (not_lt.2 h.le)⟩
  · rw [div_le_iff₀ (sub_pos.2 h), zero_mul]
    refine ⟨fun h' => ⟨h, ?_⟩, fun h' => mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith [h'.2])⟩
    by_contra hc
    exact absurd (mul_pos hr0 (sub_pos.2 (not_le.1 hc))) (not_lt.2 h')

/-- Lines 2047-2048: "so `M` takes no value in `(-∞, 0]` on `D`". -/
theorem slitMap_mem_slitPlane {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ slitDomain r) :
    slitMap r z ∈ Complex.slitPlane := by
  have hpole := ne_ofReal_sq hr0 hr1 hz.1.le
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
    have hx : x ≠ r ^ 2 := fun h => hpole (by rw [h, Complex.ofReal_pow])
    have hn : r < |x| := by
      have h := hz.1
      rwa [mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs] at h
    have hnot : ¬ (r ^ 2 < x ∧ x ≤ 1) := by
      rintro ⟨h1, h2⟩
      have hrx : r < x := by
        rcases abs_cases x with ⟨ha, _⟩ | ⟨_, hneg⟩
        · rwa [ha] at hn
        · linarith [sq_nonneg r]
      exact hz.2 ⟨x, ⟨hrx.le, h2⟩, rfl⟩
    rw [slitMap_ofReal, Complex.ofReal_re]
    exact not_le.1 (mt (slitMap_ofReal_nonpos_iff hr0 hr1 hx).1 hnot)
  · right
    exact mt (slitMap_im_eq_zero_iff hr0 hr1 hpole).1 him

/-! ### The square root (lines 2048-2052) -/

/-- Lines 2048-2049: `√w` is a square root of `w`. -/
theorem slitSqrt_sq {w : ℂ} (hw : w ≠ 0) : slitSqrt w ^ 2 = w := by
  unfold slitSqrt
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]

/-- Lines 2048-2050, the printed definition of the branch: `√(ρ e^{iθ}) = √ρ e^{iθ/2}` for `ρ > 0` and
`-π < θ < π`. -/
theorem slitSqrt_polar {ρ θ : ℝ} (hρ : 0 < ρ) (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) :
    slitSqrt ((ρ : ℂ) * Complex.exp (θ * I)) = (Real.sqrt ρ : ℂ) * Complex.exp ((θ / 2 : ℝ) * I) := by
  have hρ' : (ρ : ℂ) = Complex.exp (Real.log ρ) := by rw [← Complex.ofReal_exp, Real.exp_log hρ]
  have hs : Real.sqrt ρ = Real.exp (Real.log ρ / 2) := by rw [Real.exp_half, Real.exp_log hρ]
  have him : ((Real.log ρ : ℂ) + θ * I).im = θ := by simp
  unfold slitSqrt
  rw [hρ', ← Complex.exp_add, Complex.log_exp (by rw [him]; exact hθ1) (by rw [him]; exact hθ2.le), hs,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Lines 2048-2050: the printed formula at `w = |w| e^{i arg w}`, `-π < arg w < π` on `ℂ ∖ (-∞, 0]`:
`√w = √|w| e^{i arg w / 2}`. -/
theorem slitSqrt_eq_polar {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    slitSqrt w = (Real.sqrt ‖w‖ : ℂ) * Complex.exp ((Complex.arg w / 2 : ℝ) * I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  exact slitSqrt_polar (norm_pos_iff.2 (Complex.slitPlane_ne_zero hw)) (Complex.neg_pi_lt_arg w)
    (lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 hw).1)

/-- FILL, from the printed formula (lines 2048-2050, `slitSqrt_eq_polar`): `|√w| = √|w|`. -/
theorem norm_slitSqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) : ‖slitSqrt w‖ = Real.sqrt ‖w‖ := by
  rw [slitSqrt_eq_polar hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- FILL, from the printed formula (lines 2048-2050, through `norm_slitSqrt`): `|√w|² = |w|`. -/
theorem norm_slitSqrt_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) : ‖slitSqrt w‖ ^ 2 = ‖w‖ := by
  rw [norm_slitSqrt hw, Real.sq_sqrt (norm_nonneg _)]

/-- Lines 2048-2050: by the printed formula, `Re √w = √ρ cos(θ/2) > 0` for `ρ > 0`, `-π < θ < π`: on
`ℂ ∖ (-∞, 0]` the branch has positive real part. -/
theorem slitSqrt_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 < (slitSqrt w).re := by
  rw [slitSqrt_eq_polar hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.1 hw).1
  exact mul_pos (Real.sqrt_pos.2 (norm_pos_iff.2 (Complex.slitPlane_ne_zero hw)))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- FILL (line 2050, "which is holomorphic there"; the book states it without proof): the branch is holomorphic
on `ℂ ∖ (-∞, 0]`. -/
theorem differentiableAt_slitSqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) : DifferentiableAt ℂ slitSqrt w := by
  show DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.log w / 2)) w
  exact ((Complex.differentiableAt_log hw).div_const 2).cexp

/-- FILL (used at line 2082): on the positive reals the branch is the real square root. -/
theorem slitSqrt_ofReal {x : ℝ} (hx : 0 < x) : slitSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have h : Real.sqrt x = Real.exp (Real.log x / 2) := by rw [Real.exp_half, Real.exp_log hx]
  unfold slitSqrt
  rw [← Complex.ofReal_log hx.le, h, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat]

/-- FILL: `M` is holomorphic away from its pole. -/
theorem differentiableAt_slitMap {r : ℝ} {z : ℂ} (hz : z ≠ (r : ℂ) ^ 2) : DifferentiableAt ℂ (slitMap r) z := by
  have hc : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * (z - 1)) z := by fun_prop
  have hd : DifferentiableAt ℂ (fun z : ℂ => z - (r : ℂ) ^ 2) z := by fun_prop
  show DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) * (z - 1) / (z - (r : ℂ) ^ 2)) z
  exact hc.div hd (sub_ne_zero.2 hz)

/-- Line 2051: "Hence `√M` is holomorphic on `D`". -/
theorem differentiableOn_slitSqrt_slitMap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun z => slitSqrt (slitMap r z)) (slitDomain r) := by
  intro z hz
  have hM := differentiableAt_slitMap (ne_ofReal_sq hr0 hr1 hz.1.le)
  exact ((differentiableAt_slitSqrt (slitMap_mem_slitPlane hr0 hr1 hz)).comp z hM).differentiableWithinAt

/-- Lines 2051-2052: on `D`, `Re √M > 0` and `|√M| < 1`. -/
theorem slitSqrt_slitMap_mem_rightHalfDisk {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ slitDomain r) : slitSqrt (slitMap r z) ∈ rightHalfDisk := by
  have hM := slitMap_mem_slitPlane hr0 hr1 hz
  refine ⟨slitSqrt_re_pos hM, ?_⟩
  have h1 := norm_slitSqrt_sq hM
  have h2 := norm_slitMap_lt_one hr0 hr1 hz.1
  by_contra hc
  have h3 := one_le_pow₀ (not_lt.1 hc) (n := 2)
  linarith

/-! ### The function `v` (lines 2054-2063) -/

/-- FILL: the right half-disk is open. -/
theorem isOpen_rightHalfDisk : IsOpen rightHalfDisk :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)

/-- FILL: `|y| < 1` on the right half-disk. -/
theorem abs_im_lt_one_of_mem_rightHalfDisk {w : ℂ} (hw : w ∈ rightHalfDisk) : |w.im| < 1 :=
  (Complex.abs_im_le_norm w).trans_lt hw.2

/-- Line 2061: "For `t > 0`, the function `(s,t) ↦ arctan(s/t)` is harmonic, being the argument of `t + is`, that is,
the imaginary part of a branch of `log(t + is)`": for `t > 0`, `arctan (s/t)` is the imaginary part of the principal
branch of `log (t + is)`. -/
theorem arctan_im_div_re {x : ℂ} (hx : 0 < x.re) : Real.arctan (x.im / x.re) = (Complex.log x).im := by
  rw [Complex.log_im, ← Complex.tan_arg]
  have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  exact Real.arctan_tan h.1 h.2

/-- The right half plane `{t + is : t > 0}` of line 2061. -/
def rightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

/-- FILL: the right half plane is open. -/
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re

/-- Line 2061: "For `t > 0`, the function `(s,t) ↦ arctan(s/t)` is harmonic, being the argument of `t + is`, that is,
the imaginary part of a branch of `log(t + is)`": with `z = t + is`, `z ↦ arctan (Im z / Re z)` is harmonic on
`{Re z > 0}`, where it is the imaginary part of the principal branch of `log` (`arctan_im_div_re`), harmonic by
`Planar.isMVHarmonicOn_im`. -/
theorem isMVHarmonicOn_arctan_im_div_re :
    IsMVHarmonicOn rightHalfPlane (fun z : ℂ => Real.arctan (z.im / z.re)) := by
  have hlog : DifferentiableOn ℂ Complex.log rightHalfPlane := fun z hz =>
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hz))).differentiableWithinAt
  intro z hz
  refine Planar.isMVHarmonicAt_congr ?_ (Planar.isMVHarmonicOn_im isOpen_rightHalfPlane hlog z hz)
  filter_upwards [isOpen_rightHalfPlane.mem_nhds hz] with y hy
  exact (arctan_im_div_re hy).symm

/-- FILL: the real and imaginary parts of `1 + iw`. -/
theorem one_add_I_mul_re (w : ℂ) : (1 + I * w).re = 1 - w.im := by
  rw [Complex.add_re, Complex.one_re, Complex.I_mul_re]; ring

theorem one_add_I_mul_im (w : ℂ) : (1 + I * w).im = w.re := by
  rw [Complex.add_im, Complex.one_im, Complex.I_mul_im, zero_add]

/-- Lines 2057-2062, the first arctangent of `v`: `w ↦ arctan (x/(1 - y))` is harmonic on the right half-disk. It is
`(s,t) ↦ arctan(s/t)` of line 2061 at `t = 1 - y > 0`, `s = x`, that is at `t + is = 1 + iw`, a holomorphic function
of `w` mapping `|y| < 1` into `{t > 0}`: `Planar.isMVHarmonicOn_comp`. -/
theorem isMVHarmonicOn_slitV_first :
    IsMVHarmonicOn rightHalfDisk (fun w : ℂ => Real.arctan (w.re / (1 - w.im))) := by
  have hmaps : MapsTo (fun w : ℂ => 1 + I * w) rightHalfDisk rightHalfPlane := fun w hw => by
    have hb := abs_lt.1 (abs_im_lt_one_of_mem_rightHalfDisk hw)
    show 0 < (1 + I * w).re
    rw [one_add_I_mul_re]
    linarith
  have h := Planar.isMVHarmonicOn_comp isOpen_rightHalfDisk isOpen_rightHalfPlane isMVHarmonicOn_arctan_im_div_re
    (ψ := fun w : ℂ => 1 + I * w) (by fun_prop) hmaps
  have e : ((fun z : ℂ => Real.arctan (z.im / z.re)) ∘ fun w : ℂ => 1 + I * w) =
      fun w : ℂ => Real.arctan (w.re / (1 - w.im)) := by
    funext w
    simp only [Function.comp, one_add_I_mul_re, one_add_I_mul_im]
  rwa [e] at h

/-- Lines 2057-2062, the second arctangent of `v`: `w ↦ arctan (x/(1 + y))` is harmonic on the right half-disk. It is
`(s,t) ↦ arctan(s/t)` of line 2061 at `t = 1 + y`, `s = x`: the first arctangent composed with the reflection
`w ↦ w̄` (which maps the right half-disk to itself), harmonic by `Planar.isMVHarmonicAt_comp_linearIsometryEquiv`. -/
theorem isMVHarmonicOn_slitV_second :
    IsMVHarmonicOn rightHalfDisk (fun w : ℂ => Real.arctan (w.re / (1 + w.im))) := by
  intro w hw
  have hw' : (starRingEnd ℂ) w ∈ rightHalfDisk :=
    ⟨by rw [Complex.conj_re]; exact hw.1, by rw [Complex.norm_conj]; exact hw.2⟩
  have h := Planar.isMVHarmonicAt_comp_linearIsometryEquiv Complex.conjLIE
    (isMVHarmonicOn_slitV_first _ hw')
  have e : ((fun w : ℂ => Real.arctan (w.re / (1 - w.im))) ∘ Complex.conjLIE) =
      fun w : ℂ => Real.arctan (w.re / (1 + w.im)) := by
    funext y
    simp only [Function.comp, Complex.conjLIE_apply, Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  rw [e, Complex.conjLIE_symm, Complex.conjLIE_apply, Complex.conj_conj] at h
  exact h

/-- FILL: a constant multiple of a function harmonic at `x` is harmonic at `x` (the ball averages are linear). -/
theorem isMVHarmonicAt_const_mul' {u : ℂ → ℝ} {x : ℂ} (c : ℝ) (hu : IsMVHarmonicAt u x) :
    IsMVHarmonicAt (fun z => c * u z) x := by
  obtain ⟨U, hU, hint, hmv⟩ := hu
  refine ⟨U, hU, Integrable.const_mul hint c, fun y r hr hsub => ?_⟩
  have h := hmv y r hr hsub
  simp only [setAverage_eq, smul_eq_mul] at h ⊢
  rw [integral_const_mul, h]
  ring

/-- Lines 2061-2062: "hence `v` is harmonic" (on the right half-disk): `v` is `2/π` times the sum of the two
arctangents (`isMVHarmonicOn_slitV_first`, `isMVHarmonicOn_slitV_second`); sum and constant factor are FILLs
(`MultipleSources.OvalExterior.isMVHarmonicAt_add`, `isMVHarmonicAt_const_mul'`). -/
theorem isMVHarmonicOn_slitV : IsMVHarmonicOn rightHalfDisk slitV := fun w hw =>
  isMVHarmonicAt_const_mul' (2 / Real.pi)
    (MultipleSources.OvalExterior.isMVHarmonicAt_add (isMVHarmonicOn_slitV_first w hw) (isMVHarmonicOn_slitV_second w hw))

/-- Lines 2062-2063: "The two arctangents are positive, and the product of their tangents is `x²/(1 - y²) < 1`, so
their sum lies in `(0, π/2)` and `0 < v < 1`." -/
theorem slitV_pos_lt_one {w : ℂ} (hw : w ∈ rightHalfDisk) : 0 < slitV w ∧ slitV w < 1 := by
  have hb := abs_lt.1 (abs_im_lt_one_of_mem_rightHalfDisk hw)
  have h1 : 0 < 1 - w.im := by linarith
  have h2 : 0 < 1 + w.im := by linarith
  have ha : 0 < w.re / (1 - w.im) := div_pos hw.1 h1
  have hb' : 0 < w.re / (1 + w.im) := div_pos hw.1 h2
  have hn : w.re * w.re + w.im * w.im < 1 := by
    have h3 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w, hw.2]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h3
  have hprod : w.re / (1 - w.im) * (w.re / (1 + w.im)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (mul_pos h1 h2)]
    nlinarith
  have hlt : Real.arctan (w.re / (1 - w.im)) + Real.arctan (w.re / (1 + w.im)) < Real.pi / 2 := by
    rw [Real.arctan_add hprod]
    exact Real.arctan_lt_pi_div_two _
  have hpos1 := Real.arctan_pos.2 ha
  have hpos2 := Real.arctan_pos.2 hb'
  unfold slitV
  constructor
  · exact mul_pos (div_pos two_pos Real.pi_pos) (add_pos hpos1 hpos2)
  · rw [div_mul_eq_mul_div, div_lt_one Real.pi_pos]
    linarith

/-! ### The function `h` (lines 2064-2065) -/

/-- FILL: the segment `[r, 1]` is closed. -/
theorem isClosed_slitSegment (r : ℝ) : IsClosed (slitSegment r) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed

/-- FILL: `D` is open. -/
theorem isOpen_slitDomain (r : ℝ) : IsOpen (slitDomain r) :=
  (isOpen_lt continuous_const continuous_norm).sdiff (isClosed_slitSegment r)

/-- Lines 2064-2065: "By Lemma `l.harmonic-holomorphic-composition`, `h := v ∘ √M` is a [...] harmonic function on
`D`". -/
theorem isMVHarmonicOn_slitH {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : IsMVHarmonicOn (slitDomain r) (slitH r) :=
  Planar.isMVHarmonicOn_comp (isOpen_slitDomain r) isOpen_rightHalfDisk isMVHarmonicOn_slitV
    (differentiableOn_slitSqrt_slitMap hr0 hr1) fun _ hz => slitSqrt_slitMap_mem_rightHalfDisk hr0 hr1 hz

/-- Lines 2063-2065: `0 < h < 1` on `D`. -/
theorem slitH_pos_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ slitDomain r) :
    0 < slitH r z ∧ slitH r z < 1 :=
  slitV_pos_lt_one (slitSqrt_slitMap_mem_rightHalfDisk hr0 hr1 hz)

/-- Lines 2064-2065: `h` is bounded on `D`. -/
theorem exists_abs_slitH_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : ∃ C : ℝ, ∀ w ∈ slitDomain r, |slitH r w| ≤ C :=
  ⟨1, fun w hw => by
    have h := slitH_pos_lt_one hr0 hr1 hw
    rw [abs_of_pos h.1]
    exact h.2.le⟩

/-! ### Boundary values on the circle (lines 2067-2070) -/

/-- Line 2067: "On `𝔠_r` we have `|M| = 1`". -/
theorem norm_slitMap_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ = r) : ‖slitMap r z‖ = 1 := by
  have hid := norm_sub_sq_sub r z
  rw [hz, sub_self, mul_zero] at hid
  have heq : ‖z - (r : ℂ) ^ 2‖ = r * ‖z - 1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr0.le (norm_nonneg _)), mul_pow]
    linarith
  have hne : ‖z - (r : ℂ) ^ 2‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_ofReal_sq hr0 hr1 hz.ge))
  rw [norm_slitMap hr0, ← heq, div_self hne]

/-- Line 2068: "`M = -1` only at `z = r`". -/
theorem slitMap_ne_neg_one {r : ℝ} (hr0 : 0 < r) {z : ℂ} (hz : z ≠ (r : ℂ) ^ 2) (hzr : z ≠ r) :
    slitMap r z ≠ -1 := by
  intro h
  unfold slitMap at h
  rw [div_eq_iff (sub_ne_zero.2 hz)] at h
  have h1 : (z - r) * ((r : ℂ) + 1) = 0 := by linear_combination h
  have h2 : (r : ℂ) + 1 ≠ 0 := by
    have h3 : ((r + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt (by linarith))
    rwa [Complex.ofReal_add, Complex.ofReal_one] at h3
  exact hzr (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2))

/-- FILL: a point of the unit circle other than `-1` lies in `ℂ ∖ (-∞, 0]`. -/
theorem mem_slitPlane_of_norm_eq_one {w : ℂ} (hn : ‖w‖ = 1) (hw : w ≠ -1) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  rw [not_or, not_lt, not_not] at hc
  have h2 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  rw [hc.2, mul_zero, add_zero] at h2
  have h3 : (w.re + 1) * (w.re - 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact hw (Complex.ext (by simp; linarith) (by simp [hc.2]))
  · linarith [hc.1]

/-- FILL: the formula of `v` is continuous at every point with `y ≠ ±1`. -/
theorem continuousAt_slitV {w : ℂ} (h1 : w.im ≠ 1) (h2 : w.im ≠ -1) : ContinuousAt slitV w := by
  have hre : ContinuousAt (fun w : ℂ => w.re) w := Complex.continuous_re.continuousAt
  have him : ContinuousAt (fun w : ℂ => w.im) w := Complex.continuous_im.continuousAt
  have d1 : ContinuousAt (fun w : ℂ => w.re / (1 - w.im)) w :=
    hre.div (continuousAt_const.sub him) (sub_ne_zero.2 (Ne.symm h1))
  have d2 : ContinuousAt (fun w : ℂ => w.re / (1 + w.im)) w :=
    hre.div (continuousAt_const.add him) (fun h => h2 (by linarith))
  have a1 : ContinuousAt (fun w : ℂ => Real.arctan (w.re / (1 - w.im))) w :=
    Real.continuous_arctan.continuousAt.comp d1
  have a2 : ContinuousAt (fun w : ℂ => Real.arctan (w.re / (1 + w.im))) w :=
    Real.continuous_arctan.continuousAt.comp d2
  exact continuousAt_const.mul (a1.add a2)

/-- Lines 2069-2070: at a point of the unit circle with positive real part "the product of the two tangents equals
`1`, so the sum of the arctangents is `π/2`". -/
theorem slitV_eq_one {w : ℂ} (ha : 0 < w.re) (hn : ‖w‖ = 1) : slitV w = 1 := by
  have h : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  have hb1 : w.im < 1 := by nlinarith [mul_pos ha ha]
  have hb2 : -1 < w.im := by nlinarith [mul_pos ha ha]
  have e : w.re / (1 + w.im) = (w.re / (1 - w.im))⁻¹ := by
    rw [inv_div, div_eq_div_iff (by linarith) ha.ne']
    linear_combination h
  have hsum : Real.arctan (w.re / (1 - w.im)) + (Real.pi / 2 - Real.arctan (w.re / (1 - w.im))) =
      Real.pi / 2 := by ring
  unfold slitV
  rw [e, Real.arctan_inv_of_pos (div_pos ha (by linarith)), hsum]
  have hpi := Real.pi_ne_zero
  field_simp

/-- Lines 2068-2070: "`√M(z)` tends to a point of the unit circle with positive real part as `z` tends to a point of
`𝔠_r ∖ {r}`. [...] and `h(z) → 1`." -/
theorem tendsto_slitH_circle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) r)
    (hyr : y ≠ r) : Tendsto (slitH r) (𝓝[slitDomain r] y) (𝓝 1) := by
  have hn : ‖y‖ = r := mem_sphere_zero_iff_norm.1 hy
  have hpole := ne_ofReal_sq hr0 hr1 hn.ge
  have hM1 := norm_slitMap_eq_one hr0 hr1 hn
  have hMs : slitMap r y ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_eq_one hM1 (slitMap_ne_neg_one hr0 hpole hyr)
  have hre : 0 < (slitSqrt (slitMap r y)).re := slitSqrt_re_pos hMs
  have hw1 : ‖slitSqrt (slitMap r y)‖ = 1 := by
    have h := norm_slitSqrt_sq hMs
    rw [hM1] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have hsq : (slitSqrt (slitMap r y)).re * (slitSqrt (slitMap r y)).re +
      (slitSqrt (slitMap r y)).im * (slitSqrt (slitMap r y)).im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw1, one_pow]
  have hb1 : (slitSqrt (slitMap r y)).im < 1 := by nlinarith [mul_pos hre hre]
  have hb2 : -1 < (slitSqrt (slitMap r y)).im := by nlinarith [mul_pos hre hre]
  have t1 : Tendsto (slitMap r) (𝓝 y) (𝓝 (slitMap r y)) := (differentiableAt_slitMap hpole).continuousAt
  have t2 : Tendsto slitSqrt (𝓝 (slitMap r y)) (𝓝 (slitSqrt (slitMap r y))) :=
    (differentiableAt_slitSqrt hMs).continuousAt
  have t3 : Tendsto slitV (𝓝 (slitSqrt (slitMap r y))) (𝓝 (slitV (slitSqrt (slitMap r y)))) :=
    continuousAt_slitV (ne_of_lt hb1) (ne_of_gt hb2)
  have t := (t3.comp (t2.comp t1)).mono_left (nhdsWithin_le_nhds (s := slitDomain r))
  rw [slitV_eq_one hre hw1] at t
  exact t

/-! ### Boundary values on the segment (lines 2070-2074) -/

/-- (a) Lines 2070-2071: "On `(r, 1]` the map `M` takes values in `(-1, 0]`". -/
theorem slitMap_ofReal_mem_Ioc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ} (ht : r < t) (ht1 : t ≤ 1) :
    slitMap r (t : ℂ) = ((r * (t - 1) / (t - r ^ 2) : ℝ) : ℂ) ∧ r * (t - 1) / (t - r ^ 2) ∈ Ioc (-1 : ℝ) 0 := by
  have hden : 0 < t - r ^ 2 := by nlinarith [mul_pos hr0 (sub_pos.2 hr1)]
  refine ⟨slitMap_ofReal r t, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (sub_pos.2 ht) (by linarith : (0 : ℝ) < r + 1)]
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)) hden.le

/-- (b) Lines 2071-2073: "so as `z` tends to a point of `(r, 1]`, from either side of the segment, every limit point of
`√M(z)` lies on the imaginary axis strictly between `-i` and `i`". A limit point is a cluster point `w` of `√M` along
`z → t` within `D` (`MapClusterPt`). Since `M` is continuous at `t`, `w² = M(t) ∈ (-1, 0]`, so `Re w = 0` and
`|Im w| < 1`. -/
theorem slitSqrt_slitMap_clusterPt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ} (ht : r < t) (ht1 : t ≤ 1)
    {w : ℂ} (hw : MapClusterPt w (𝓝[slitDomain r] (t : ℂ)) (fun z => slitSqrt (slitMap r z))) :
    w.re = 0 ∧ |w.im| < 1 := by
  obtain ⟨hMt, hc1, hc0⟩ := slitMap_ofReal_mem_Ioc hr0 hr1 ht ht1
  set c : ℝ := r * (t - 1) / (t - r ^ 2) with hc
  have hpole : (t : ℂ) ≠ (r : ℂ) ^ 2 := ne_ofReal_sq hr0 hr1 (by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans ht.le)]
    exact ht.le)
  -- `w² = M(t)`: `(√M)² = M` on `D`, and `M` is continuous at `t`
  have hsq : w ^ 2 = (c : ℂ) := by
    by_contra hne
    have hε : 0 < ‖w ^ 2 - (c : ℂ)‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hne)
      linarith
    have hM : Tendsto (slitMap r) (𝓝[slitDomain r] (t : ℂ)) (𝓝 (c : ℂ)) := by
      rw [← hMt]
      exact (differentiableAt_slitMap hpole).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[slitDomain r] (t : ℂ), ‖slitSqrt (slitMap r z) ^ 2 - c‖ < ‖w ^ 2 - c‖ / 2 := by
      filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.1 hM _ hε] with z hz hdist
      rw [slitSqrt_sq (Complex.slitPlane_ne_zero (slitMap_mem_slitPlane hr0 hr1 hz)), ← dist_eq_norm]
      exact hdist
    have h2 : ∀ᶠ y in 𝓝 w, ‖y ^ 2 - w ^ 2‖ < ‖w ^ 2 - c‖ / 2 := by
      filter_upwards [Metric.tendsto_nhds.1 ((continuous_pow 2).tendsto w) _ hε] with y hy
      rw [← dist_eq_norm]
      exact hy
    obtain ⟨z, hz2, hz1⟩ := ((hw.frequently h2).and_eventually h1).exists
    have htri : ‖w ^ 2 - (c : ℂ)‖ ≤
        ‖slitSqrt (slitMap r z) ^ 2 - w ^ 2‖ + ‖slitSqrt (slitMap r z) ^ 2 - c‖ := by
      have e : w ^ 2 - (c : ℂ) = -(slitSqrt (slitMap r z) ^ 2 - w ^ 2) + (slitSqrt (slitMap r z) ^ 2 - c) := by
        ring
      rw [e]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have hre2 : w.re * w.re - w.im * w.im = c := by
    have h := congrArg Complex.re hsq
    rwa [sq, Complex.mul_re, Complex.ofReal_re] at h
  have him2 : w.re * w.im + w.im * w.re = 0 := by
    have h := congrArg Complex.im hsq
    rwa [sq, Complex.mul_im, Complex.ofReal_im] at h
  -- on the imaginary axis
  have hre0 : w.re = 0 := by
    by_contra hne
    have him0 : w.im = 0 := by
      have h : w.re * (2 * w.im) = 0 := by linarith
      have h' := (mul_eq_zero.1 h).resolve_left hne
      linarith
    rw [him0] at hre2
    have hpos : 0 < w.re * w.re := mul_self_pos.2 hne
    linarith
  -- strictly between `-i` and `i`
  rw [hre0] at hre2
  refine ⟨hre0, abs_lt.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- (c) Line 2073: "where `v` tends to `0`": at a point `iη` of the imaginary axis strictly between `-i` and `i`, `v`
tends to `0` within the right half-disk. The formula of `v` is continuous at `iη` (`continuousAt_slitV`) and vanishes
there. -/
theorem tendsto_slitV_imaginary {η : ℝ} (hη : |η| < 1) :
    Tendsto slitV (𝓝[rightHalfDisk] ((η : ℂ) * I)) (𝓝 0) := by
  have hb := abs_lt.1 hη
  have him : ((η : ℂ) * I).im = η := by simp
  have hre : ((η : ℂ) * I).re = 0 := by simp
  have h0 : slitV ((η : ℂ) * I) = 0 := by
    unfold slitV
    rw [hre, zero_div, zero_div, Real.arctan_zero, add_zero, mul_zero]
  have hc := continuousAt_slitV (w := (η : ℂ) * I) (ne_of_lt (by rw [him]; linarith))
    (ne_of_gt (by rw [him]; linarith))
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- FILL (lines 2071-2074, the passage from "every limit point of `√M(z)` [...] where `v` tends to `0`" to
"`h(z) → 0`"): compactness. If `f` takes values eventually in a compact set `K` and in a set `S`, and `g` tends to `0`
within `S` at every cluster point of `f`, then `g ∘ f` tends to `0`: otherwise the values of `f` along the points where
`|g ∘ f| ≥ ε` would have a cluster point in `K`, near which `|g| < ε` on `S`. -/
theorem tendsto_comp_of_mapClusterPt {α : Type*} {F : Filter α} {f : α → ℂ} {g : ℂ → ℝ} {S K : Set ℂ}
    (hK : IsCompact K) (hfK : ∀ᶠ a in F, f a ∈ K) (hfS : ∀ᶠ a in F, f a ∈ S)
    (hg : ∀ w, MapClusterPt w F f → Tendsto g (𝓝[S] w) (𝓝 0)) : Tendsto (g ∘ f) F (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  by_contra hne
  rw [Filter.not_eventually] at hne
  haveI : NeBot (F ⊓ 𝓟 {a | ¬ dist ((g ∘ f) a) 0 < ε}) := frequently_iff_neBot.1 hne
  have hGF : F ⊓ 𝓟 {a | ¬ dist ((g ∘ f) a) 0 < ε} ≤ F := inf_le_left
  have hGbad : ∀ᶠ a in F ⊓ 𝓟 {a | ¬ dist ((g ∘ f) a) 0 < ε}, ¬ dist ((g ∘ f) a) 0 < ε :=
    mem_inf_of_right (mem_principal_self _)
  obtain ⟨w, -, hw⟩ := hK.exists_clusterPt
    (f := map f (F ⊓ 𝓟 {a | ¬ dist ((g ∘ f) a) 0 < ε})) (le_principal_iff.2 (hfK.filter_mono hGF))
  have hw' : MapClusterPt w (F ⊓ 𝓟 {a | ¬ dist ((g ∘ f) a) 0 < ε}) f := hw
  have hev := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (hg w (hw'.mono hGF)) ε hε)
  obtain ⟨a, ha1, ha2, ha3⟩ := ((hw'.frequently hev).and_eventually ((hfS.filter_mono hGF).and hGbad)).exists
  exact ha3 (ha1 ha2)

/-- (d) Lines 2070-2074: "On `(r, 1]` the map `M` takes values in `(-1, 0]`, so as `z` tends to a point of `(r, 1]`,
from either side of the segment, every limit point of `√M(z)` lies on the imaginary axis strictly between `-i` and
`i`, where `v` tends to `0`, and `h(z) → 0`." From (b) `slitSqrt_slitMap_clusterPt` and (c) `tendsto_slitV_imaginary`,
with the compactness FILL `tendsto_comp_of_mapClusterPt` (`√M` takes values in the closed unit disk). -/
theorem tendsto_slitH_segment {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {t : ℝ} (ht : r < t) (ht1 : t ≤ 1) :
    Tendsto (slitH r) (𝓝[slitDomain r] (t : ℂ)) (𝓝 0) := by
  show Tendsto (slitV ∘ fun z => slitSqrt (slitMap r z)) (𝓝[slitDomain r] (t : ℂ)) (𝓝 0)
  refine tendsto_comp_of_mapClusterPt (S := rightHalfDisk) (K := closedBall 0 1) (isCompact_closedBall 0 1)
    ?_ ?_ fun w hw => ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_closedBall_zero_iff.2 (slitSqrt_slitMap_mem_rightHalfDisk hr0 hr1 hz).2.le
  · filter_upwards [self_mem_nhdsWithin] with z hz using slitSqrt_slitMap_mem_rightHalfDisk hr0 hr1 hz
  · obtain ⟨hre, him⟩ := slitSqrt_slitMap_clusterPt hr0 hr1 ht ht1 hw
    have hw' : w = ((w.im : ℝ) : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
    rw [hw']
    exact tendsto_slitV_imaginary him

/-! ### The value at `-1` (lines 2078-2083) -/

/-- Lines 2078-2083: `h(-1) = (4/π) arctan √(2r/(1 + r²))`, "since `M(-1) = 2r/(1 + r²)`, so
`√M(-1) = √(2r/(1 + r²))` is real and the two arctangents in `v` coincide there". -/
theorem slitH_neg_one {r : ℝ} (hr0 : 0 < r) :
    slitH r (-1) = 4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2))) := by
  have hM : slitMap r (-1) = ((2 * r / (1 + r ^ 2) : ℝ) : ℂ) := by
    have h := slitMap_ofReal r (-1)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at h
    rw [h]
    congr 1
    rw [div_eq_div_iff (ne_of_lt (by nlinarith [sq_nonneg r])) (by positivity)]
    ring
  have hpos : 0 < 2 * r / (1 + r ^ 2) := div_pos (by linarith) (by positivity)
  unfold slitH
  rw [hM, slitSqrt_ofReal hpos]
  unfold slitV
  rw [Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, div_one]
  ring

/-! ### The boundary of `D` (FILL, used at line 2074) -/

/-- FILL: the points of the segment are real. -/
theorem im_eq_zero_of_mem_slitSegment {r : ℝ} {z : ℂ} (hz : z ∈ slitSegment r) : z.im = 0 := by
  obtain ⟨t, -, rfl⟩ := hz
  exact Complex.ofReal_im t

/-- FILL: `-1 ∈ D`. -/
theorem neg_one_mem_slitDomain {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : (-1 : ℂ) ∈ slitDomain r := by
  refine ⟨?_, ?_⟩
  · show r < ‖(-1 : ℂ)‖
    rw [norm_neg, norm_one]
    exact hr1
  · rintro ⟨t, ht, h⟩
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h'
    linarith [ht.1]

/-- FILL: every point with `|y| ≥ r` is a limit of points of `D` (approach a real point along `y + iδ` and a point
off the real axis along `(1 + δ) y`, `δ ↓ 0`). -/
theorem mem_closure_slitDomain {r : ℝ} (hr0 : 0 < r) {y : ℂ} (hy : r ≤ ‖y‖) : y ∈ closure (slitDomain r) := by
  by_cases him : y.im = 0
  · have hc : Continuous fun δ : ℝ => y + (δ : ℂ) * I := by fun_prop
    have ht : Tendsto (fun δ : ℝ => y + (δ : ℂ) * I) (𝓝[>] 0) (𝓝 y) :=
      (hc.tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have him' : (y + (δ : ℂ) * I).im = δ := by simp [him]
    have hre' : (y + (δ : ℂ) * I).re = y.re := by simp
    refine ⟨?_, fun h => ?_⟩
    · show r < ‖y + (δ : ℂ) * I‖
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      have h1 : r ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hr0.le hy 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1 ⊢
      rw [him', hre']
      rw [him] at h1
      nlinarith [mul_pos hδ' hδ']
    · have h0 := im_eq_zero_of_mem_slitSegment h
      rw [him'] at h0
      exact hδ'.ne' h0
  · have hc : Continuous fun δ : ℝ => y + (δ : ℂ) * y := by fun_prop
    have ht : Tendsto (fun δ : ℝ => y + (δ : ℂ) * y) (𝓝[>] 0) (𝓝 y) :=
      (hc.tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have heq : y + (δ : ℂ) * y = ((1 + δ : ℝ) : ℂ) * y := by
      rw [Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [heq]
    refine ⟨?_, fun h => ?_⟩
    · show r < ‖((1 + δ : ℝ) : ℂ) * y‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [mul_pos hδ' (hr0.trans_le hy)]
    · have h0 := im_eq_zero_of_mem_slitSegment h
      rw [Complex.im_ofReal_mul] at h0
      exact him ((mul_eq_zero.1 h0).resolve_left (by linarith))

/-- FILL (the boundary of `D`, used at line 2074 for `E = {r} ⊂ ∂D` and for the boundary values):
`∂D = 𝔠_r ∪ [r, 1]`. -/
theorem frontier_slitDomain {r : ℝ} (hr0 : 0 < r) :
    frontier (slitDomain r) = sphere (0 : ℂ) r ∪ slitSegment r := by
  have hsub : closure (slitDomain r) ⊆ {z : ℂ | r ≤ ‖z‖} :=
    closure_minimal (fun z hz => (show r < ‖z‖ from hz.1).le) (isClosed_le continuous_const continuous_norm)
  ext z
  rw [(isOpen_slitDomain r).frontier_eq]
  constructor
  · rintro ⟨hcl, hnD⟩
    by_cases hs : z ∈ slitSegment r
    · exact Or.inr hs
    · left
      rw [mem_sphere_zero_iff_norm]
      have h1 : r ≤ ‖z‖ := hsub hcl
      have h2 : ¬ r < ‖z‖ := fun h => hnD ⟨h, hs⟩
      exact le_antisymm (not_lt.1 h2) h1
  · rintro (hs | hs)
    · rw [mem_sphere_zero_iff_norm] at hs
      exact ⟨mem_closure_slitDomain hr0 hs.ge, fun h => absurd (show r < ‖z‖ from h.1) (by rw [hs]; exact lt_irrefl r)⟩
    · refine ⟨?_, fun h => h.2 hs⟩
      obtain ⟨t, ht, rfl⟩ := hs
      apply mem_closure_slitDomain hr0
      rw [Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans ht.1)]
      exact ht.1

/-- FILL: `r` is a point of the segment. -/
theorem ofReal_mem_slitSegment {r : ℝ} (hr1 : r ≤ 1) : (r : ℂ) ∈ slitSegment r :=
  ⟨r, ⟨le_rfl, hr1⟩, rfl⟩

/-- FILL: the circle `𝔠_r` and the segment `[r, 1]` meet at `r` only. -/
theorem eq_of_mem_sphere_of_mem_slitSegment {r : ℝ} (hr0 : 0 < r) {z : ℂ} (hs : z ∈ sphere (0 : ℂ) r)
    (hk : z ∈ slitSegment r) : z = r := by
  obtain ⟨t, ht, rfl⟩ := hk
  rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans ht.1)] at hs
  rw [hs]

end LaplacianGrowth.Continuum.Brownian
