import LaplacianGrowth.Continuum.ExercisesConformalCylinder
import LaplacianGrowth.Continuum.Planar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# `x.growth-rate-in-cylinder`, part (b): the example `u_0 + w` (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Part (b) of Exercise `x.growth-rate-in-cylinder` (chapter line 2275): the hypothesis that `u` is bounded above cannot
be dropped. The example is the book's (`chapter-solutions.tex`, lines 391-406; the lines cited below are lines of that
file). `ℝ²` is `ℂ` here (`z = x + iy`), and the example is carried to `EucSpace 2` along `Planar.planarEquiv` at the
end.

* Lines 391-394 ("`w(x,y) = sinh(πy/2) cos(πx/2)` is harmonic and continuous on `Ω̄`, and it vanishes on the bottom
  edge and on both vertical edges, corners included"): `wfun`, `isMVHarmonicOn_wfun`, `continuous_wfun`,
  `wfun_eq_zero_of_im`, `xi_im_right`, `xi_im_left`. FILL: `w` is the imaginary part of `ξ = sin(π(x + iy)/2)`
  (`sin_re_im`, `wfun_eq`), hence harmonic by the library's `Planar.isMVHarmonicOn_im` (line 389 of the chapter).
* Lines 394-396 ("the map `ξ = sin(π(x + iy)/2)` sends `Ω` conformally onto the upper half-plane and the bottom edge
  onto `(-1,1)`"): `xi`, `xi_bijOn` (`ξ` maps `Ω` one-to-one onto the upper half-plane: `xi_im_pos`, `xi_injOn`,
  `xi_surjOn`), `xi_conformal` (`ξ' ≠ 0` there), `xi_bijOn_bottom` (the bottom edge one-to-one onto `(-1,1)`:
  `xi_bottom`, `xi_injOn`). FILL: the vertical edges go into `(1,∞)` and `(-∞,-1)` (`xi_re_right`, `xi_re_left`),
  which is how the sentence's correspondence of boundaries is used for the boundary value `0` below.
* Lines 396-401 ("the harmonic measure of the bottom edge `u_0 = (1/π)(arg(ξ - 1) - arg(ξ + 1))` is harmonic in `Ω`
  by Lemma `l.harmonic-holomorphic-composition`"): `hm`, `u0`, `isMVHarmonicOn_hm`, `isMVHarmonicOn_u0` (by the
  library's `Planar.isMVHarmonicOn_comp`). FILL: `(1/π)(arg(ζ - 1) - arg(ζ + 1))` is harmonic in the upper half-plane,
  being the imaginary part of `(1/π)(log(ζ - 1) - log(ζ + 1))`.
* Lines 402-403 ("with `0 ≤ u_0 ≤ 1`, boundary value `1` on the bottom edge and `0` on the vertical edges"):
  `hm_le_one`, `hm_nonneg` (FILL: `arg(ζ + 1) ≤ arg(ζ - 1)` for `Im ζ ≥ 0`, `div_sqrt_le_div_sqrt`), `u0_mem_Icc`
  (`0 ≤ u_0 ≤ 1` in `Ω`), `hm_bottom`, `hm_right`, `hm_left`, `tendsto_arg_comp`, `tendsto_u0`. FILL: the continuity of
  `arg` up to the real axis from the upper half-plane, off `0`.
* Lines 403-406 ("then `u_0 + w` satisfies every hypothesis except boundedness above, and
  `(u_0 + w)(0,y) ≥ sinh(πy/2)`, so no bound of the form `C e^{-y}` holds"): `exU`, `isMVHarmonicOn_exU`,
  `tendsto_exU_bottom`, `tendsto_exU_side`, `exU_corner`, `le_exU_axis`, and on `EucSpace 2`: `example_data`,
  `example_not_bounded`. FILL: the sum of two harmonic functions is harmonic (`isMVHarmonicOn_add`); `sinh t ≥ t`.
-/

open Filter Topology MeasureTheory

namespace LaplacianGrowth.Continuum.CylinderExample

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### General facts -/

/-- FILL (line 403): the sum of two harmonic functions (`d.harmonic`) is harmonic: on the intersection of the two
neighbourhoods the ball averages add. -/
theorem isMVHarmonicOn_add {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] {Ω : Set E} {f g : E → ℝ}
    (hf : IsMVHarmonicOn Ω f) (hg : IsMVHarmonicOn Ω g) : IsMVHarmonicOn Ω (fun x => f x + g x) := by
  intro x hx
  obtain ⟨U, hU, hUi, hUm⟩ := hf x hx
  obtain ⟨V, hV, hVi, hVm⟩ := hg x hx
  refine ⟨U ∩ V, inter_mem hU hV,
    (hUi.mono_set Set.inter_subset_left).add (hVi.mono_set Set.inter_subset_right), fun y r hr hsub => ?_⟩
  have h1 := hsub.trans Set.inter_subset_left
  have h2 := hsub.trans Set.inter_subset_right
  show f y + g y = ⨍ z in Metric.ball y r, (f z + g z)
  rw [hUm y r hr h1, hVm y r hr h2, setAverage_eq, setAverage_eq, setAverage_eq,
    integral_add (hUi.mono_set h1) (hVi.mono_set h2), smul_add]

/-- The real and imaginary parts of `sin(x + iy)`: `sin x cosh y` and `cos x sinh y`. -/
theorem sin_re_im (z : ℂ) : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im ∧
    (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  have h := Complex.sin_eq z
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  rw [h]
  constructor
  · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-! ### The half-strip in `ℂ` and the map `ξ` -/

/-- The half-strip `Ω = (-1,1) × (0,∞)` in `ℂ`. -/
def strip : Set ℂ := {z | |z.re| < 1 ∧ 0 < z.im}

theorem isOpen_strip : IsOpen strip := by
  show IsOpen ({z : ℂ | |z.re| < 1} ∩ {z : ℂ | 0 < z.im})
  exact (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem isOpen_upper : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im

/-- Line 394: `ξ = sin(π(x + iy)/2)`. -/
noncomputable def xi (z : ℂ) : ℂ := Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z)

theorem differentiable_xi : Differentiable ℂ xi :=
  (differentiable_id.const_mul (((Real.pi / 2 : ℝ) : ℂ))).csin

theorem continuous_xi : Continuous xi := differentiable_xi.continuous

theorem xi_re (z : ℂ) : (xi z).re = Real.sin (Real.pi / 2 * z.re) * Real.cosh (Real.pi / 2 * z.im) := by
  unfold xi
  rw [(sin_re_im _).1, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

theorem xi_im (z : ℂ) : (xi z).im = Real.cos (Real.pi / 2 * z.re) * Real.sinh (Real.pi / 2 * z.im) := by
  unfold xi
  rw [(sin_re_im _).2, Complex.re_ofReal_mul, Complex.im_ofReal_mul]

theorem half_pi_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos

/-- Lines 394-395: `ξ` maps `Ω` into the upper half-plane. -/
theorem xi_im_pos {z : ℂ} (hz : z ∈ strip) : 0 < (xi z).im := by
  have h := abs_lt.1 hz.1
  have h1 := mul_pos half_pi_pos (show (0 : ℝ) < 1 + z.re by linarith [h.1])
  have h2 := mul_pos half_pi_pos (show (0 : ℝ) < 1 - z.re by linarith [h.2])
  rw [xi_im]
  exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.sinh_pos_iff.2 (mul_pos half_pi_pos hz.2))

/-- Lines 395-396: `ξ` maps the bottom edge into `(-1,1)`. -/
theorem xi_bottom {z : ℂ} (h0 : |z.re| < 1) (h1 : z.im = 0) :
    (xi z).im = 0 ∧ -1 < (xi z).re ∧ (xi z).re < 1 := by
  have h := abs_lt.1 h0
  have ha := mul_pos half_pi_pos (show (0 : ℝ) < 1 + z.re by linarith [h.1])
  have hb := mul_pos half_pi_pos (show (0 : ℝ) < 1 - z.re by linarith [h.2])
  rw [xi_im, xi_re, h1, mul_zero, Real.sinh_zero, mul_zero, Real.cosh_zero, mul_one]
  refine ⟨rfl, ?_, ?_⟩
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -(Real.pi / 2)) (y := Real.pi / 2 * z.re) le_rfl
      (by linarith) (by linarith)
    rwa [Real.sin_neg, Real.sin_pi_div_two] at this
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.pi / 2 * z.re) (y := Real.pi / 2) (by linarith)
      le_rfl (by linarith)
    rwa [Real.sin_pi_div_two] at this

theorem xi_im_right {z : ℂ} (h0 : z.re = 1) : (xi z).im = 0 := by
  rw [xi_im, h0, mul_one, Real.cos_pi_div_two, zero_mul]

theorem xi_im_left {z : ℂ} (h0 : z.re = -1) : (xi z).im = 0 := by
  rw [xi_im, h0, mul_neg, mul_one, Real.cos_neg, Real.cos_pi_div_two, zero_mul]

/-- `ξ` maps the right vertical edge into `(1,∞)`. -/
theorem xi_re_right {z : ℂ} (h0 : z.re = 1) (h1 : 0 < z.im) : 1 < (xi z).re := by
  rw [xi_re, h0, mul_one, Real.sin_pi_div_two, one_mul]
  exact Real.one_lt_cosh.2 (mul_pos half_pi_pos h1).ne'

/-- `ξ` maps the left vertical edge into `(-∞,-1)`. -/
theorem xi_re_left {z : ℂ} (h0 : z.re = -1) (h1 : 0 < z.im) : (xi z).re < -1 := by
  rw [xi_re, h0, mul_neg, mul_one, Real.sin_neg, Real.sin_pi_div_two, neg_one_mul]
  exact neg_lt_neg (Real.one_lt_cosh.2 (mul_pos half_pi_pos h1).ne')

/-- Lines 394-396 (`ξ` is one-to-one): `ξ` is injective on `{z : |Re z| < 1}`, which contains `Ω` and the bottom edge.
FILL: if `sin a = sin b` then `b = a + 2kπ` or `b = (2k + 1)π - a`; with `|Re a|, |Re b| < π/2` only `b = a` is left. -/
theorem xi_injOn : Set.InjOn xi {z : ℂ | |z.re| < 1} := by
  intro z hz w hw h
  have hz' := abs_lt.1 (show |z.re| < 1 from hz)
  have hw' := abs_lt.1 (show |w.re| < 1 from hw)
  have hp := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Complex.sin_eq_sin_iff.1 h
  · have e : 2 * (k : ℂ) * (Real.pi : ℂ) = ((2 * k * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hre := congrArg Complex.re hk
    rw [Complex.re_ofReal_mul, Complex.add_re, e, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h1 : 2 * (k : ℝ) * Real.pi < 1 * Real.pi := by
      nlinarith [mul_lt_mul_of_pos_left hw'.2 hp, mul_lt_mul_of_pos_left hz'.1 hp]
    have h2 : -1 * Real.pi < 2 * (k : ℝ) * Real.pi := by
      nlinarith [mul_lt_mul_of_pos_left hw'.1 hp, mul_lt_mul_of_pos_left hz'.2 hp]
    have h1' : 2 * (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hp.le
    have h2' : -1 < 2 * (k : ℝ) := lt_of_mul_lt_mul_right h2 hp.le
    have h3 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    have h4 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, mul_zero, zero_mul, zero_add] at hk
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 half_pi_pos.ne') hk).symm
  · have e : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) = (((2 * k + 1) * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    have hre := congrArg Complex.re hk
    rw [Complex.re_ofReal_mul, Complex.sub_re, e, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h1 : (2 * (k : ℝ) + 1) * Real.pi < 1 * Real.pi := by
      nlinarith [mul_lt_mul_of_pos_left hw'.2 hp, mul_lt_mul_of_pos_left hz'.2 hp]
    have h2 : -1 * Real.pi < (2 * (k : ℝ) + 1) * Real.pi := by
      nlinarith [mul_lt_mul_of_pos_left hw'.1 hp, mul_lt_mul_of_pos_left hz'.1 hp]
    have h1' : 2 * (k : ℝ) + 1 < 1 := lt_of_mul_lt_mul_right h1 hp.le
    have h2' : -1 < 2 * (k : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hp.le
    have h3 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
    have h4 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    omega

/-- Lines 394-396 (`ξ` maps `Ω` onto the upper half-plane): every `ζ` with `Im ζ > 0` is `ξ(z)` for some `z ∈ Ω`.
FILL: `ζ = sin a` for some `a` (`Complex.sin_surjective`); replacing `a` by `π - a` if needed gives `Im a > 0`, then
`Im ζ = cos(Re a) sinh(Im a)` gives `cos(Re a) > 0`, and a shift by a multiple of `2π` puts `Re a` in `(-π/2, π/2)`. -/
theorem xi_surjOn : Set.SurjOn xi strip {ζ : ℂ | 0 < ζ.im} := by
  intro ζ hζ
  have hζ' : 0 < ζ.im := hζ
  have hp := Real.pi_pos
  obtain ⟨a, ha, hai⟩ : ∃ a : ℂ, Complex.sin a = ζ ∧ 0 < a.im := by
    obtain ⟨a, ha⟩ := Complex.sin_surjective ζ
    have him : 0 < Real.cos a.re * Real.sinh a.im := by rw [← (sin_re_im a).2, ha]; exact hζ'
    rcases lt_trichotomy a.im 0 with h | h | h
    · refine ⟨Real.pi - a, by rw [Complex.sin_pi_sub, ha], ?_⟩
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub]
      exact neg_pos.2 h
    · rw [h, Real.sinh_zero, mul_zero] at him
      exact absurd him (lt_irrefl 0)
    · exact ⟨a, ha, h⟩
  have hcos : 0 < Real.cos a.re := by
    have him : 0 < Real.cos a.re * Real.sinh a.im := by rw [← (sin_re_im a).2, ha]; exact hζ'
    by_contra hc
    have hc := le_of_not_gt hc
    nlinarith [Real.sinh_pos_iff.2 hai]
  have hrI := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) a.re
  have hrk := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) a.re
  set r := toIocMod Real.two_pi_pos (-Real.pi) a.re
  set k := toIocDiv Real.two_pi_pos (-Real.pi) a.re
  rw [zsmul_eq_mul] at hrk
  have hcr : 0 < Real.cos r := by
    have e : Real.cos a.re = Real.cos r := by rw [← hrk, Real.cos_add_int_mul_two_pi]
    linarith
  have hr1 : r < Real.pi / 2 := by
    by_contra h
    have h := le_of_not_gt h
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hrI.2])]
  have hr2 : -(Real.pi / 2) < r := by
    by_contra h
    have h := le_of_not_gt h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -r) (by linarith) (by linarith [hrI.1])
    rw [Real.cos_neg] at this
    linarith
  set b : ℂ := a - ((k * (2 * Real.pi) : ℝ) : ℂ) with hb
  have hbre : b.re = r := by
    rw [hb, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hbim : b.im = a.im := by rw [hb, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hsb : Complex.sin b = ζ := by
    have e : ((k * (2 * Real.pi) : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ)) := by
      push_cast; ring
    rw [hb, e, Complex.sin_sub_int_mul_two_pi, ha]
  have h2pi : 0 < 2 / Real.pi := by positivity
  refine ⟨((2 / Real.pi : ℝ) : ℂ) * b, ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.re_ofReal_mul, hbre, abs_mul, abs_of_pos h2pi]
    calc 2 / Real.pi * |r| < 2 / Real.pi * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (abs_lt.2 ⟨hr2, hr1⟩) h2pi
      _ = 1 := by rw [div_mul_div_comm, mul_comm 2 Real.pi, div_self (by positivity)]
  · rw [Complex.im_ofReal_mul, hbim]
    exact mul_pos h2pi hai
  · show Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (((2 / Real.pi : ℝ) : ℂ) * b)) = ζ
    rw [← mul_assoc, ← Complex.ofReal_mul,
      show Real.pi / 2 * (2 / Real.pi) = 1 by rw [div_mul_div_comm, mul_comm Real.pi 2, div_self (by positivity)],
      Complex.ofReal_one, one_mul, hsb]

/-- Lines 394-396: `ξ` maps `Ω` one-to-one onto the upper half-plane (`xi_im_pos`, `xi_injOn`, `xi_surjOn`). -/
theorem xi_bijOn : Set.BijOn xi strip {ζ : ℂ | 0 < ζ.im} :=
  ⟨fun _ hz => xi_im_pos hz, Set.InjOn.mono (fun _ hz => hz.1) xi_injOn, xi_surjOn⟩

/-- Lines 394-395 (`ξ` is conformal in `Ω`): `ξ` is holomorphic with `ξ'(z) = cos(πz/2) · π/2 ≠ 0` for `|Re z| < 1`.
FILL: `cos w = 0` only at `w = (2k + 1)π/2`, where `|Re w| ≥ π/2`. -/
theorem xi_conformal {z : ℂ} (hz : |z.re| < 1) :
    HasDerivAt xi (Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * z) * ((Real.pi / 2 : ℝ) : ℂ)) z ∧
      Complex.cos (((Real.pi / 2 : ℝ) : ℂ) * z) * ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
  refine ⟨?_, mul_ne_zero ?_ (Complex.ofReal_ne_zero.2 half_pi_pos.ne')⟩
  · have h := ((hasDerivAt_id z).const_mul (((Real.pi / 2 : ℝ) : ℂ))).csin
    rw [mul_one] at h
    exact h
  · intro h
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
    have e : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 = (((2 * k + 1) * Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hre := congrArg Complex.re hk
    rw [Complex.re_ofReal_mul, e, Complex.ofReal_re] at hre
    have h0 : (z.re - (2 * k + 1)) * (Real.pi / 2) = 0 := by linear_combination hre
    have h1 : z.re = 2 * k + 1 := by
      linarith [(mul_eq_zero.1 h0).resolve_right half_pi_pos.ne']
    have hz' := abs_lt.1 hz
    have h3 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
    have h4 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    omega

/-- Lines 395-396: `ξ` maps the bottom edge one-to-one onto `(-1,1)` (`xi_bottom`, `xi_injOn`; FILL for the onto
part: `t = ξ(x)` with `x = (2/π) arcsin t`). -/
theorem xi_bijOn_bottom :
    Set.BijOn xi {z : ℂ | |z.re| < 1 ∧ z.im = 0} {ζ : ℂ | ζ.im = 0 ∧ -1 < ζ.re ∧ ζ.re < 1} := by
  refine ⟨fun z hz => xi_bottom hz.1 hz.2, Set.InjOn.mono (fun _ hz => hz.1) xi_injOn, fun ζ hζ => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hζ
  have hp := Real.pi_pos
  have a1 := Real.neg_pi_div_two_lt_arcsin.2 h1
  have a2 := Real.arcsin_lt_pi_div_two.2 h2
  have h2pi : 0 < 2 / Real.pi := by positivity
  have e1 : Real.pi / 2 * (2 / Real.pi * Real.arcsin ζ.re) = Real.arcsin ζ.re := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm Real.pi 2, div_self (by positivity), one_mul]
  refine ⟨((2 / Real.pi * Real.arcsin ζ.re : ℝ) : ℂ), ⟨?_, Complex.ofReal_im _⟩, ?_⟩
  · rw [Complex.ofReal_re, abs_mul, abs_of_pos h2pi]
    calc 2 / Real.pi * |Real.arcsin ζ.re| < 2 / Real.pi * (Real.pi / 2) :=
          mul_lt_mul_of_pos_left (abs_lt.2 ⟨a1, a2⟩) h2pi
      _ = 1 := by rw [div_mul_div_comm, mul_comm 2 Real.pi, div_self (by positivity)]
  · show Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * ((2 / Real.pi * Real.arcsin ζ.re : ℝ) : ℂ)) = ζ
    rw [← Complex.ofReal_mul, e1, ← Complex.ofReal_sin, Real.sin_arcsin h1.le h2.le]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h0])

/-! ### The function `w` -/

/-- Line 392: `w(x,y) = sinh(πy/2) cos(πx/2)`. -/
noncomputable def wfun (z : ℂ) : ℝ := Real.sinh (Real.pi / 2 * z.im) * Real.cos (Real.pi / 2 * z.re)

/-- FILL (line 392): `w = Im ξ`. -/
theorem wfun_eq (z : ℂ) : wfun z = (xi z).im := by
  rw [xi_im, mul_comm]
  rfl

/-- Line 392: `w` is harmonic. FILL: it is the imaginary part of the holomorphic function `ξ`. -/
theorem isMVHarmonicOn_wfun {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsMVHarmonicOn Ω wfun := by
  have h := Planar.isMVHarmonicOn_im hΩ differentiable_xi.differentiableOn
  have e : (fun z : ℂ => (xi z).im) = wfun := funext fun z => (wfun_eq z).symm
  rwa [e] at h

/-- Line 392: `w` is continuous. -/
theorem continuous_wfun : Continuous wfun := by
  have e : wfun = fun z : ℂ => (xi z).im := funext wfun_eq
  rw [e]
  exact Complex.continuous_im.comp continuous_xi

/-- Line 393: `w` vanishes on the bottom edge, corners included. -/
theorem wfun_eq_zero_of_im {z : ℂ} (h1 : z.im = 0) : wfun z = 0 := by
  unfold wfun
  rw [h1, mul_zero, Real.sinh_zero, zero_mul]

/-! ### The harmonic measure `u_0` of the bottom edge -/

/-- Line 398, in the variable `ζ` of the upper half-plane: `(1/π)(arg(ζ - 1) - arg(ζ + 1))`. -/
noncomputable def hm (ζ : ℂ) : ℝ := 1 / Real.pi * (Complex.arg (ζ - 1) - Complex.arg (ζ + 1))

/-- Line 398: `u_0 = (1/π)(arg(ξ - 1) - arg(ξ + 1))`. -/
noncomputable def u0 (z : ℂ) : ℝ := hm (xi z)

/-- FILL (lines 398-401): `(1/π)(arg(ζ - 1) - arg(ζ + 1))` is harmonic in the upper half-plane: it is the imaginary
part of the holomorphic function `(1/π)(log(ζ - 1) - log(ζ + 1))`. -/
theorem isMVHarmonicOn_hm : IsMVHarmonicOn {ζ : ℂ | 0 < ζ.im} hm := by
  have hd : DifferentiableOn ℂ
      (fun ζ : ℂ => ((1 / Real.pi : ℝ) : ℂ) * (Complex.log (ζ - 1) - Complex.log (ζ + 1)))
      {ζ : ℂ | 0 < ζ.im} := by
    intro ζ hζ
    have hζ' : 0 < ζ.im := hζ
    have m1 : ζ - 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      exact hζ'.ne'))
    have m2 : ζ + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
      rw [Complex.add_im, Complex.one_im, add_zero]
      exact hζ'.ne'))
    have d1 : DifferentiableAt ℂ (fun t : ℂ => Complex.log (t - 1)) ζ :=
      (differentiableAt_id.sub_const (1 : ℂ)).clog m1
    have d2 : DifferentiableAt ℂ (fun t : ℂ => Complex.log (t + 1)) ζ :=
      (differentiableAt_id.add_const (1 : ℂ)).clog m2
    exact ((d1.sub d2).const_mul _).differentiableWithinAt
  have h := Planar.isMVHarmonicOn_im isOpen_upper hd
  have e : (fun ζ : ℂ => (((1 / Real.pi : ℝ) : ℂ) * (Complex.log (ζ - 1) - Complex.log (ζ + 1))).im) = hm :=
    funext fun ζ => by
      rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.log_im, Complex.log_im]
      rfl
  rwa [e] at h

/-- Lines 396-401: `u_0` is harmonic in `Ω`, by `l.harmonic-holomorphic-composition`, since `ξ` maps `Ω` conformally
onto the upper half-plane (`xi_bijOn`; lines 394-396). -/
theorem isMVHarmonicOn_u0 : IsMVHarmonicOn strip u0 :=
  Planar.isMVHarmonicOn_comp isOpen_strip isOpen_upper isMVHarmonicOn_hm
    (fun _ hz => (xi_conformal hz.1).1.differentiableAt.differentiableWithinAt) fun _ hz => xi_bijOn.mapsTo hz

/-- Line 402: `u_0 ≤ 1` (`arg(ξ - 1) ≤ π` and `arg(ξ + 1) ≥ 0` in the closed upper half-plane). -/
theorem hm_le_one {ζ : ℂ} (h : 0 ≤ ζ.im) : hm ζ ≤ 1 := by
  have h1 : Complex.arg (ζ - 1) ≤ Real.pi := Complex.arg_le_pi _
  have h2 : 0 ≤ Complex.arg (ζ + 1) := Complex.arg_nonneg_iff.2 (by
    rw [Complex.add_im, Complex.one_im, add_zero]
    exact h)
  have h3 : 1 / Real.pi * (Complex.arg (ζ - 1) - Complex.arg (ζ + 1)) ≤ 1 / Real.pi * Real.pi :=
    mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 Real.pi_pos).le
  rwa [one_div_mul_cancel Real.pi_ne_zero] at h3

/-- FILL (line 402, for `0 ≤ u_0`): `t ↦ t/√(t² + b²)` is nondecreasing. -/
theorem div_sqrt_le_div_sqrt {s t : ℝ} (b : ℝ) (hst : s ≤ t) : s / √(s ^ 2 + b ^ 2) ≤ t / √(t ^ 2 + b ^ 2) := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → s / √(s ^ 2 + b ^ 2) ≤ t / √(t ^ 2 + b ^ 2) := by
    intro s t hs hst
    rcases hs.eq_or_lt with h | h
    · rw [← h, zero_div]
      exact div_nonneg (hs.trans hst) (Real.sqrt_nonneg _)
    · have ht : 0 < t := h.trans_le hst
      have h1 : 0 < √(s ^ 2 + b ^ 2) := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg b))
      have h2 : 0 < √(t ^ 2 + b ^ 2) :=
        Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg b))
      rw [div_le_div_iff₀ h1 h2, mul_self_le_mul_self_iff (mul_nonneg h.le h2.le) (mul_nonneg ht.le h1.le)]
      have e1 := Real.mul_self_sqrt (show 0 ≤ t ^ 2 + b ^ 2 by positivity)
      have e2 := Real.mul_self_sqrt (show 0 ≤ s ^ 2 + b ^ 2 by positivity)
      have hb := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hs hst) (sq_nonneg b)
      calc s * √(t ^ 2 + b ^ 2) * (s * √(t ^ 2 + b ^ 2)) = s * s * (√(t ^ 2 + b ^ 2) * √(t ^ 2 + b ^ 2)) := by
            ring
        _ = s * s * (t ^ 2 + b ^ 2) := by rw [e1]
        _ ≤ t * t * (s ^ 2 + b ^ 2) := by nlinarith
        _ = t * t * (√(s ^ 2 + b ^ 2) * √(s ^ 2 + b ^ 2)) := by rw [e2]
        _ = t * √(s ^ 2 + b ^ 2) * (t * √(s ^ 2 + b ^ 2)) := by ring
  rcases le_total 0 s with hs | hs
  · exact key hs hst
  · rcases le_total 0 t with ht | ht
    · exact (div_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg _)).trans
        (div_nonneg ht (Real.sqrt_nonneg _))
    · have h := key (s := -t) (t := -s) (neg_nonneg.2 ht) (neg_le_neg hst)
      rw [neg_sq, neg_sq, neg_div, neg_div, neg_le_neg_iff] at h
      exact h

/-- `‖ζ + a‖ = √((Re ζ + a)² + (Im ζ)²)` for real `a`. -/
theorem norm_add_real (ζ : ℂ) (a : ℝ) : ‖ζ + a‖ = √((ζ.re + a) ^ 2 + ζ.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  congr 1
  ring

/-- Line 402 (`0 ≤ u_0`): `arg(ζ + 1) ≤ arg(ζ - 1)` in the closed upper half-plane. FILL: both arguments lie in
`[0, π]`, where `cos` is decreasing, and `cos arg(ζ ∓ 1) = (Re ζ ∓ 1)/√((Re ζ ∓ 1)² + (Im ζ)²)`
(`div_sqrt_le_div_sqrt`); the points `ζ = ±1` directly. -/
theorem hm_nonneg {ζ : ℂ} (h : 0 ≤ ζ.im) : 0 ≤ hm ζ := by
  have m1 : Complex.arg (ζ - 1) ∈ Set.Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 (by
    rw [Complex.sub_im, Complex.one_im, sub_zero]
    exact h), Complex.arg_le_pi _⟩
  have m2 : Complex.arg (ζ + 1) ∈ Set.Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 (by
    rw [Complex.add_im, Complex.one_im, add_zero]
    exact h), Complex.arg_le_pi _⟩
  have hle : Complex.arg (ζ + 1) ≤ Complex.arg (ζ - 1) := by
    by_cases h1 : ζ - 1 = 0
    · have h2 : ζ + 1 = 2 := by linear_combination h1
      rw [h1, h2, Complex.arg_zero]
      exact (Complex.arg_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩).le
    · by_cases h2 : ζ + 1 = 0
      · rw [h2, Complex.arg_zero]
        exact m1.1
      · rw [← Real.strictAntiOn_cos.le_iff_ge m1 m2, Complex.cos_arg h1, Complex.cos_arg h2]
        have e1 : ζ - 1 = ζ + ((-1 : ℝ) : ℂ) := by
          push_cast; ring
        have e2 : ζ + 1 = ζ + ((1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [e1, e2, norm_add_real, norm_add_real, Complex.add_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_re]
        exact div_sqrt_le_div_sqrt _ (by linarith)
  exact mul_nonneg (one_div_pos.2 Real.pi_pos).le (by linarith)

/-- Line 402: `0 ≤ u_0 ≤ 1` in `Ω`, since `ξ` maps `Ω` into the upper half-plane (`xi_bijOn`, lines 394-395). -/
theorem u0_mem_Icc {z : ℂ} (hz : z ∈ strip) : 0 ≤ u0 z ∧ u0 z ≤ 1 :=
  have h : 0 < (xi z).im := xi_bijOn.mapsTo hz
  ⟨hm_nonneg h.le, hm_le_one h.le⟩

/-- Line 402: the boundary value `1` of the harmonic measure on `(-1,1)`. -/
theorem hm_bottom {ζ : ℂ} (h0 : ζ.im = 0) (h1 : -1 < ζ.re) (h2 : ζ.re < 1) : hm ζ = 1 := by
  have a1 : Complex.arg (ζ - 1) = Real.pi := Complex.arg_eq_pi_iff.2
    ⟨by rw [Complex.sub_re, Complex.one_re]; linarith, by rw [Complex.sub_im, Complex.one_im, h0, sub_zero]⟩
  have a2 : Complex.arg (ζ + 1) = 0 := Complex.arg_eq_zero_iff.2
    ⟨by rw [Complex.add_re, Complex.one_re]; linarith, by rw [Complex.add_im, Complex.one_im, h0, add_zero]⟩
  unfold hm
  rw [a1, a2, sub_zero, one_div_mul_cancel Real.pi_ne_zero]

/-- Line 402: the boundary value `0` of the harmonic measure on `(1,∞)`. -/
theorem hm_right {ζ : ℂ} (h0 : ζ.im = 0) (h1 : 1 < ζ.re) : hm ζ = 0 := by
  have a1 : Complex.arg (ζ - 1) = 0 := Complex.arg_eq_zero_iff.2
    ⟨by rw [Complex.sub_re, Complex.one_re]; linarith, by rw [Complex.sub_im, Complex.one_im, h0, sub_zero]⟩
  have a2 : Complex.arg (ζ + 1) = 0 := Complex.arg_eq_zero_iff.2
    ⟨by rw [Complex.add_re, Complex.one_re]; linarith, by rw [Complex.add_im, Complex.one_im, h0, add_zero]⟩
  unfold hm
  rw [a1, a2, sub_self, mul_zero]

/-- Line 402: the boundary value `0` of the harmonic measure on `(-∞,-1)`. -/
theorem hm_left {ζ : ℂ} (h0 : ζ.im = 0) (h1 : ζ.re < -1) : hm ζ = 0 := by
  have a1 : Complex.arg (ζ - 1) = Real.pi := Complex.arg_eq_pi_iff.2
    ⟨by rw [Complex.sub_re, Complex.one_re]; linarith, by rw [Complex.sub_im, Complex.one_im, h0, sub_zero]⟩
  have a2 : Complex.arg (ζ + 1) = Real.pi := Complex.arg_eq_pi_iff.2
    ⟨by rw [Complex.add_re, Complex.one_re]; linarith, by rw [Complex.add_im, Complex.one_im, h0, add_zero]⟩
  unfold hm
  rw [a1, a2, sub_self, mul_zero]

/-- FILL (lines 402-403): `arg` is continuous up to the real axis from the closed upper half-plane, off `0`: if `g` is
continuous with `Im g ≥ 0` in `Ω` and `g(z₀)` is real and nonzero, then `arg g(z) → arg g(z₀)` as `z → z₀` in `Ω`. -/
theorem tendsto_arg_comp {g : ℂ → ℂ} (hg : Continuous g) (him : ∀ z ∈ strip, 0 ≤ (g z).im) {z₀ : ℂ}
    (h0 : (g z₀).im = 0) (hre : (g z₀).re ≠ 0) :
    Tendsto (fun z => Complex.arg (g z)) (𝓝[strip] z₀) (𝓝 (Complex.arg (g z₀))) := by
  have hgt : Tendsto g (𝓝[strip] z₀) (𝓝 (g z₀)) := (hg.tendsto z₀).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hre with h | h
  · have hw : Tendsto g (𝓝[strip] z₀) (𝓝[{w : ℂ | 0 ≤ w.im}] (g z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, eventually_nhdsWithin_of_forall him⟩
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h h0).tendsto.comp hw
  · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h))).tendsto.comp hgt

/-- Lines 402-403: `u_0(z) → (1/π)(arg(ξ₀ - 1) - arg(ξ₀ + 1))` as `z → z₀` in `Ω`, when `ξ₀ = ξ(z₀)` is real and
different from `±1`. -/
theorem tendsto_u0 {z₀ : ℂ} (h0 : (xi z₀).im = 0) (h1 : (xi z₀).re ≠ 1) (h2 : (xi z₀).re ≠ -1) :
    Tendsto u0 (𝓝[strip] z₀) (𝓝 (hm (xi z₀))) := by
  have t1 := tendsto_arg_comp (g := fun z => xi z - 1) (continuous_xi.sub continuous_const)
    (fun z hz => by
      show 0 ≤ (xi z - 1).im
      rw [Complex.sub_im, Complex.one_im, sub_zero]
      exact (xi_im_pos hz).le)
    (z₀ := z₀) (by
      show (xi z₀ - 1).im = 0
      rw [Complex.sub_im, Complex.one_im, sub_zero, h0])
    (by
      show (xi z₀ - 1).re ≠ 0
      rw [Complex.sub_re, Complex.one_re]
      exact sub_ne_zero.2 h1)
  have t2 := tendsto_arg_comp (g := fun z => xi z + 1) (continuous_xi.add continuous_const)
    (fun z hz => by
      show 0 ≤ (xi z + 1).im
      rw [Complex.add_im, Complex.one_im, add_zero]
      exact (xi_im_pos hz).le)
    (z₀ := z₀) (by
      show (xi z₀ + 1).im = 0
      rw [Complex.add_im, Complex.one_im, add_zero, h0])
    (by
      show (xi z₀ + 1).re ≠ 0
      rw [Complex.add_re, Complex.one_re]
      intro h
      exact h2 (by linarith))
  exact (t1.sub t2).const_mul (1 / Real.pi)

/-! ### The example `u_0 + w` in `ℂ` -/

/-- Line 403: the example `u_0 + w`. -/
noncomputable def exU (z : ℂ) : ℝ := u0 z + wfun z

/-- Line 403: `u_0 + w` is harmonic in `Ω`. -/
theorem isMVHarmonicOn_exU : IsMVHarmonicOn strip exU :=
  isMVHarmonicOn_add isMVHarmonicOn_u0 (isMVHarmonicOn_wfun isOpen_strip)

theorem tendsto_wfun (z₀ : ℂ) : Tendsto wfun (𝓝[strip] z₀) (𝓝 (wfun z₀)) :=
  (continuous_wfun.tendsto z₀).mono_left nhdsWithin_le_nhds

/-- Lines 402-403: `u_0 + w` has boundary value `1` on the open bottom edge (`ξ` maps it onto `(-1,1)`,
`xi_bijOn_bottom`, lines 395-396). -/
theorem tendsto_exU_bottom {z₀ : ℂ} (h0 : |z₀.re| < 1) (h1 : z₀.im = 0) :
    Tendsto exU (𝓝[strip] z₀) (𝓝 1) := by
  obtain ⟨a, b, c⟩ : xi z₀ ∈ {ζ : ℂ | ζ.im = 0 ∧ -1 < ζ.re ∧ ζ.re < 1} := xi_bijOn_bottom.mapsTo ⟨h0, h1⟩
  have t := (tendsto_u0 a c.ne b.ne').add (tendsto_wfun z₀)
  rwa [hm_bottom a b c, wfun_eq_zero_of_im h1, add_zero] at t

/-- Lines 402-403: `u_0 + w` has boundary value `0` on the open vertical edges. -/
theorem tendsto_exU_side {z₀ : ℂ} (h0 : |z₀.re| = 1) (h1 : 0 < z₀.im) :
    Tendsto exU (𝓝[strip] z₀) (𝓝 0) := by
  rcases (abs_eq zero_le_one).1 h0 with h | h
  · have a := xi_im_right h
    have b := xi_re_right h h1
    have t := (tendsto_u0 a b.ne' (by linarith)).add (tendsto_wfun z₀)
    rwa [hm_right a b, wfun_eq, a, add_zero] at t
  · have a := xi_im_left h
    have b := xi_re_left h h1
    have t := (tendsto_u0 a (by linarith) b.ne).add (tendsto_wfun z₀)
    rwa [hm_left a b, wfun_eq, a, add_zero] at t

/-- Lines 402-403: at the two bottom corners the limit superior of `u_0 + w` is at most `1` (`u_0 ≤ 1` and
`w → 0`). -/
theorem exU_corner {z₀ : ℂ} (h1 : z₀.im = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝[strip] z₀, exU z < 1 + ε := by
  have t := tendsto_wfun z₀
  rw [wfun_eq_zero_of_im h1] at t
  filter_upwards [t.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with z hz hzs
  have := (u0_mem_Icc hzs).2
  show u0 z + wfun z < 1 + ε
  linarith

/-- Line 405: `(u_0 + w)(0,y) ≥ sinh(πy/2)` for `y > 0` (`0 ≤ u_0` in `Ω`, line 402). -/
theorem le_exU_axis {z : ℂ} (h0 : z.re = 0) (h1 : 0 < z.im) : Real.sinh (Real.pi / 2 * z.im) ≤ exU z := by
  have hs : z ∈ strip := ⟨by rw [h0, abs_zero]; exact zero_lt_one, h1⟩
  have hn := (u0_mem_Icc hs).1
  have hw : wfun z = Real.sinh (Real.pi / 2 * z.im) := by
    unfold wfun
    rw [h0, mul_zero, Real.cos_zero, mul_one]
  show Real.sinh (Real.pi / 2 * z.im) ≤ u0 z + wfun z
  linarith

/-! ### The example on `EucSpace 2` -/

theorem eq_smul_add (p : EucSpace 2) : p = p 0 • eucBasis 2 0 + p 1 • eucBasis 2 1 := by
  ext i
  fin_cases i <;> simp [eucBasis]

/-- `Planar.planarEquiv` is `x + iy ↦ (x, y)`. -/
theorem planarEquiv_symm_apply (p : EucSpace 2) : Planar.planarEquiv.symm p = ⟨p 0, p 1⟩ := by
  have h := congrArg Planar.planarEquiv.symm (eq_smul_add p)
  rw [map_add, map_smul, map_smul, Planar.planarEquiv_symm_eucBasis_zero,
    Planar.planarEquiv_symm_eucBasis_one] at h
  rw [h]
  apply Complex.ext <;> simp

theorem symm_re (p : EucSpace 2) : (Planar.planarEquiv.symm p).re = p 0 := by
  rw [planarEquiv_symm_apply]

theorem symm_im (p : EucSpace 2) : (Planar.planarEquiv.symm p).im = p 1 := by
  rw [planarEquiv_symm_apply]

theorem symm_mem_strip {p : EucSpace 2} (hp : p ∈ Cylinder.cyl) : Planar.planarEquiv.symm p ∈ strip := by
  show |(Planar.planarEquiv.symm p).re| < 1 ∧ 0 < (Planar.planarEquiv.symm p).im
  rw [symm_re, symm_im]
  exact hp

/-- The example of line 403 as a function on `ℝ² = EucSpace 2`. -/
noncomputable def exE (p : EucSpace 2) : ℝ := exU (Planar.planarEquiv.symm p)

theorem tendsto_symm (q : EucSpace 2) :
    Tendsto (fun p : EucSpace 2 => Planar.planarEquiv.symm p) (𝓝[Cylinder.cyl] q)
      (𝓝[strip] (Planar.planarEquiv.symm q)) :=
  tendsto_nhdsWithin_iff.2
    ⟨(Planar.planarEquiv.symm.continuous.tendsto q).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hp => symm_mem_strip hp⟩

/-- Lines 403-404: `u_0 + w` satisfies every hypothesis of the exercise except boundedness above. -/
theorem example_data :
    IsMVHarmonicOn Cylinder.cyl exE ∧
    (∀ q : EucSpace 2, |q 0| < 1 → q 1 = 0 → Tendsto exE (𝓝[Cylinder.cyl] q) (𝓝 1)) ∧
    (∀ q : EucSpace 2, |q 0| = 1 → 0 < q 1 → Tendsto exE (𝓝[Cylinder.cyl] q) (𝓝 0)) ∧
    (∀ q : EucSpace 2, |q 0| = 1 → q 1 = 0 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p in 𝓝[Cylinder.cyl] q, exE p < 1 + ε) := by
  refine ⟨fun p hp => ?_, fun q h0 h1 => ?_, fun q h0 h1 => ?_, fun q _ h1 ε hε => ?_⟩
  · have h := (Planar.isMVHarmonicOn_planarEquiv_image_iff (Ω := strip) (u := exU)).2 isMVHarmonicOn_exU
    exact h p ⟨Planar.planarEquiv.symm p, symm_mem_strip hp, Planar.planarEquiv.apply_symm_apply p⟩
  · exact (tendsto_exU_bottom (by rw [symm_re]; exact h0) (by rw [symm_im]; exact h1)).comp (tendsto_symm q)
  · exact (tendsto_exU_side (by rw [symm_re]; exact h0) (by rw [symm_im]; exact h1)).comp (tendsto_symm q)
  · exact (tendsto_symm q).eventually (exU_corner (by rw [symm_im]; exact h1) hε)

/-- Lines 404-406: no bound `u_0 + w ≤ C e^{-y}` holds in `Ω`, since `(u_0 + w)(0,y) ≥ sinh(πy/2)`. FILL: at
`y = (|C| + 1)/(π/2)`, `sinh(πy/2) ≥ |C| + 1 > |C| ≥ C e^{-y}`. -/
theorem example_not_bounded : ¬ ∃ C : ℝ, ∀ p ∈ Cylinder.cyl, exE p ≤ C * Real.exp (-(p 1)) := by
  rintro ⟨C, hC⟩
  have hy : 0 < (|C| + 1) / (Real.pi / 2) := div_pos (by linarith [abs_nonneg C]) half_pi_pos
  have hs := planarEquiv_symm_apply (Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩)
  rw [Planar.planarEquiv.symm_apply_apply] at hs
  have h0 : (Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩ : EucSpace 2) 0 = 0 := (congrArg Complex.re hs).symm
  have h1 : (Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩ : EucSpace 2) 1 = (|C| + 1) / (Real.pi / 2) :=
    (congrArg Complex.im hs).symm
  have hmem : Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩ ∈ Cylinder.cyl := by
    show |(Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩ : EucSpace 2) 0| < 1 ∧
      0 < (Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩ : EucSpace 2) 1
    rw [h0, h1, abs_zero]
    exact ⟨zero_lt_one, hy⟩
  have hle := hC _ hmem
  rw [h1] at hle
  have hax := le_exU_axis (z := ⟨0, (|C| + 1) / (Real.pi / 2)⟩) rfl hy
  have hsinh : |C| + 1 ≤ Real.sinh (Real.pi / 2 * ((|C| + 1) / (Real.pi / 2))) := by
    rw [mul_div_cancel₀ _ half_pi_pos.ne']
    exact Real.self_le_sinh_iff.2 (by linarith [abs_nonneg C])
  have he : Real.exp (-((|C| + 1) / (Real.pi / 2))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hC1 : C * Real.exp (-((|C| + 1) / (Real.pi / 2))) ≤ |C| :=
    calc C * Real.exp (-((|C| + 1) / (Real.pi / 2)))
        ≤ |C| * Real.exp (-((|C| + 1) / (Real.pi / 2))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg C)
      _ = |C| := mul_one _
  have hex : exE (Planar.planarEquiv ⟨0, (|C| + 1) / (Real.pi / 2)⟩) = exU ⟨0, (|C| + 1) / (Real.pi / 2)⟩ := by
    unfold exE
    rw [Planar.planarEquiv.symm_apply_apply]
  rw [hex] at hle
  linarith

end LaplacianGrowth.Continuum.CylinderExample
