import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Exercise `x.disk-chords` (`chapter-continuous-potential-theory.tex`, line 2747, book pin `65beea4`)

"Let `|z| < 1` and `n ≥ 1`. Show that the chords through `z` from `n` equally spaced points of the unit circle end at
points that cut the circle into `n` arcs of equal harmonic measure (`eq:disk-exit-law`) seen from `z`." There is no
printed solution; the hint (line 2749) is the route: "if a chord through `z` has ends at distances `a` and `b` from `z`,
then `ab = 1 - |z|²`, and the chord meets the circle at the same angle at both ends. Hence, when the chord turns about
`z`, its end at distance `b` moves along the circle `b/a` times as fast as its end at distance `a`."
With `P(z, e^{iθ}) = (1 - |z|²)/|e^{iθ} - z|²` (`poissonUnit`), in the order of the hint:

* FILL (the chord end): the chord through `z` from `p` on the unit circle ends at `chordEnd z p = (z - p)/(1 - z̄p)`
  (`eq_chordEnd`: the only point `p + t(z - p)`, `t ≠ 0`, of the unit circle); `z` lies on the chord between its ends,
  `conj(p - z)(q - z) = -(1 - |z|²)` (`conj_sub_mul_chordEnd_sub`);
* hint, `ab = 1 - |z|²` (`norm_mul_norm_chordEnd_sub`);
* hint, the same angle at both ends (`angle_chord_radius_eq`: the triangle `0pq` is isosceles, so the chord makes the
  same angle with the radius, hence with the circle, at `p` and at `q`; `re_conj_mul_eq_neg_of_angle_eq`: the cosines
  of these angles, `Re(ē p) = -Re(ē q)` for the unit direction `e` of the chord);
* hint, the speed: when the chord turns about `z`, the components of the velocities of its ends normal to the chord are
  in the ratio `a : b`, and by the equal angles the speeds along the circle are in the same ratio, so the end at
  distance `b` moves `b/a` times as fast (`speed_eq_div_of_turn`; for the chords from `e^{iθ}`, `hasDerivAt_chordAngle`:
  the angle `chordAngle z θ` of the far end has derivative `chordSpeed z θ = b/a`). FILL: the far end moves smoothly
  (`differentiableAt_chordAngle`, from the formula `chordAngle z θ = θ + π - 2 arg(1 - z̄e^{iθ})`, `exp_chordAngle`);
* hence equal harmonic measure: by the change of variables `η = chordAngle z θ`, the density `(1 - |z|²)/b²` at the far
  end times the speed `b/a` is `(1 - |z|²)/(ab) = 1`, so the arc of the ends of the chords from the arc `[θ₁, θ₂]` has
  `∫ P(z, e^{iη}) dη = θ₂ - θ₁` (`integral_poissonUnit_chordAngle`).
-/

open Complex Real Set MeasureTheory
open scoped ComplexConjugate EuclideanGeometry

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

/-- The Poisson kernel of the unit disk, `P(z, e^{iθ}) = (1 - |z|²)/|e^{iθ} - z|²`. -/
def poissonUnit (z : ℂ) (θ : ℝ) : ℝ := (1 - ‖z‖ ^ 2) / ‖exp ((θ : ℂ) * I) - z‖ ^ 2

/-- FILL: the end of the chord through `z` from the point `p` of the unit circle. -/
def chordEnd (z p : ℂ) : ℂ := (z - p) / (1 - conj z * p)

section Chord

variable {z p : ℂ}

theorem mul_conj_of_norm_one (hp : ‖p‖ = 1) : p * conj p = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
  norm_num

theorem norm_sub_pos_of_norm_one (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) : 0 < ‖p - z‖ := by
  have := norm_sub_norm_le p z
  linarith

theorem norm_one_sub_conj_mul (hp : ‖p‖ = 1) : ‖1 - conj z * p‖ = ‖p - z‖ := by
  have hpp := mul_conj_of_norm_one hp
  have e : 1 - conj z * p = p * conj (p - z) := by
    rw [map_sub]
    linear_combination -hpp
  rw [e, norm_mul, hp, one_mul, Complex.norm_conj]

theorem one_sub_conj_mul_ne_zero (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) : 1 - conj z * p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_one_sub_conj_mul hp]
  exact (norm_sub_pos_of_norm_one hz hp).ne'

theorem norm_chordEnd (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) : ‖chordEnd z p‖ = 1 := by
  rw [chordEnd, norm_div, norm_one_sub_conj_mul hp, norm_sub_rev]
  exact div_self (norm_sub_pos_of_norm_one hz hp).ne'

theorem chordEnd_sub (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) :
    chordEnd z p - z = -p * (1 - ‖z‖ ^ 2) / (1 - conj z * p) := by
  have h0 := one_sub_conj_mul_ne_zero hz hp
  have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [chordEnd, div_sub' h0]
  push_cast at hzz
  congr 1
  linear_combination p * hzz

/-- Hint, `ab = 1 - |z|²`: the distances from `z` to the two ends of a chord through `z`. -/
theorem norm_mul_norm_chordEnd_sub (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) :
    ‖p - z‖ * ‖chordEnd z p - z‖ = 1 - ‖z‖ ^ 2 := by
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [chordEnd_sub hz hp, show (1 - (‖z‖ : ℂ) ^ 2) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div,
    norm_mul, norm_neg, hp, one_mul, norm_one_sub_conj_mul hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  field_simp [(norm_sub_pos_of_norm_one hz hp).ne']

/-- FILL (the chord through `z`): `z` lies on the chord between its ends, `conj(p - z)(q - z) = -(1 - |z|²)` is a
negative real number. -/
theorem conj_sub_mul_chordEnd_sub (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) :
    conj (p - z) * (chordEnd z p - z) = -(((1 - ‖z‖ ^ 2 : ℝ)) : ℂ) := by
  have h0 := one_sub_conj_mul_ne_zero hz hp
  have hpp := mul_conj_of_norm_one hp
  rw [chordEnd_sub hz hp, map_sub, mul_div_assoc', div_eq_iff h0]
  push_cast
  linear_combination (-(1 - (‖z‖ : ℂ) ^ 2)) * hpp

/-- FILL: the chord through `z` from `p` meets the unit circle again only at `chordEnd z p`. -/
theorem eq_chordEnd (hz : ‖z‖ < 1) (hp : ‖p‖ = 1) {t : ℝ} (ht : t ≠ 0) {q : ℂ} (hq : q = p + t * (z - p))
    (hq1 : ‖q‖ = 1) : q = chordEnd z p := by
  have h0 := one_sub_conj_mul_ne_zero hz hp
  have hpp := mul_conj_of_norm_one hp
  have hqq := mul_conj_of_norm_one hq1
  rw [chordEnd, eq_div_iff h0]
  subst hq
  simp only [map_add, map_mul, map_sub, Complex.conj_ofReal] at hqq
  have key : (t : ℂ) * ((p + t * (z - p)) * (1 - conj z * p) - (z - p)) = 0 := by
    linear_combination (-((t : ℂ) - 1) * (p + t * (z - p))) * hpp + (-p) * hqq
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (Complex.ofReal_eq_zero.1 h) ht
  · exact sub_eq_zero.1 h

end Chord

/-! ### The angle of the end of the chord -/

section Angle

variable {z : ℂ}

/-- `w(θ) = 1 - z̄ e^{iθ}`, in the right half plane. -/
def chordDen (z : ℂ) (θ : ℝ) : ℂ := 1 - conj z * exp ((θ : ℂ) * I)

/-- The angle of the end of the chord through `z` from `e^{iθ}`: `θ + π - 2 arg(1 - z̄ e^{iθ})`. -/
def chordAngle (z : ℂ) (θ : ℝ) : ℝ := θ + π - 2 * arg (chordDen z θ)

theorem norm_exp_mul_I' (θ : ℝ) : ‖exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem chordDen_re_pos (hz : ‖z‖ < 1) (θ : ℝ) : 0 < (chordDen z θ).re := by
  have h := Complex.re_le_norm (conj z * exp ((θ : ℂ) * I))
  rw [norm_mul, Complex.norm_conj, norm_exp_mul_I', mul_one] at h
  simp only [chordDen, Complex.sub_re, Complex.one_re]
  linarith

theorem chordDen_ne_zero (hz : ‖z‖ < 1) (θ : ℝ) : chordDen z θ ≠ 0 := fun h => by
  have := chordDen_re_pos hz θ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem chordDen_periodic (z : ℂ) : Function.Periodic (chordDen z) (2 * π) := fun θ => by
  simp only [chordDen]
  rw [show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

theorem chordAngle_add_int_mul (z : ℂ) (θ : ℝ) (m : ℤ) :
    chordAngle z (θ + m * (2 * π)) = chordAngle z θ + m * (2 * π) := by
  have h := (chordDen_periodic z).int_mul m θ
  simp only [chordAngle]
  rw [h]
  ring

theorem chordAngle_add_two_pi (z : ℂ) (θ : ℝ) : chordAngle z (θ + 2 * π) = chordAngle z θ + 2 * π := by
  simpa using chordAngle_add_int_mul z θ 1

/-- FILL: `chordAngle z θ` is an angle of the end of the chord through `z` from `e^{iθ}`. -/
theorem exp_chordAngle (hz : ‖z‖ < 1) (θ : ℝ) :
    exp ((chordAngle z θ : ℂ) * I) = chordEnd z (exp ((θ : ℂ) * I)) := by
  set e := exp ((θ : ℂ) * I) with he
  set w := chordDen z θ with hw
  set A := arg w
  set r : ℂ := ((‖w‖ : ℝ) : ℂ)
  have hA : r * exp ((A : ℂ) * I) = w := norm_mul_exp_arg_mul_I w
  have hAc : r * exp (-((A : ℂ) * I)) = conj w := by
    rw [← hA, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  have hinv : exp (-((A : ℂ) * I)) * exp ((A : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hee : e * conj e = 1 := mul_conj_of_norm_one (norm_exp_mul_I' θ)
  have hW : conj w = 1 - z * conj e := by
    rw [hw, chordDen, map_sub, map_one, map_mul, Complex.conj_conj]
  have hexp : exp ((chordAngle z θ : ℂ) * I) = -e * exp (-((A : ℂ) * I)) * exp (-((A : ℂ) * I)) := by
    rw [show -e = e * exp ((π : ℂ) * I) by rw [Complex.exp_pi_mul_I]; ring, he, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [chordAngle, A, w]
    push_cast
    ring
  rw [chordEnd, eq_div_iff (by simpa [chordDen] using chordDen_ne_zero hz θ), hexp]
  show -e * exp (-((A : ℂ) * I)) * exp (-((A : ℂ) * I)) * w = z - e
  linear_combination (e * exp (-((A : ℂ) * I)) * exp (-((A : ℂ) * I))) * hA +
    (-e * r * exp (-((A : ℂ) * I))) * hinv + (-e) * hAc + (-e) * hW + z * hee

theorem continuous_poissonUnit (hz : ‖z‖ < 1) : Continuous (poissonUnit z) :=
  continuous_const.div (by fun_prop) fun θ => (pow_pos (norm_sub_pos_of_norm_one hz (norm_exp_mul_I' θ)) 2).ne'

/-! ### The same angle at both ends, and the speed of the far end -/

/-- Hint ("the chord meets the circle at the same angle at both ends"): for `p`, `q` on the unit circle the triangle
`0pq` is isosceles, so the chord `pq` makes the same angle with the radius at `p` as with the radius at `q`. The angle
between the chord and the circle (its tangent) at an end is `π/2` minus this angle, so it is the same at both ends. -/
theorem angle_chord_radius_eq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ∠ (0 : ℂ) p q = ∠ (0 : ℂ) q p :=
  EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [dist_comm, dist_zero_right, dist_comm, dist_zero_right, hp, hq])

/-- The equal angles in coordinates: if the chord runs from `q` to `p` in the direction of the unit vector `e`,
`p - q = c e` with `c > 0`, the cosines of the equal angles of `angle_chord_radius_eq` say that `p` and `q` have
opposite components along the chord, `Re(ē p) = -Re(ē q)`. -/
theorem re_conj_mul_eq_neg_of_angle_eq {p q e : ℂ} {c : ℝ} (hc : 0 < c) (he : ‖e‖ = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hpq : p - q = c * e) (h : ∠ (0 : ℂ) p q = ∠ (0 : ℂ) q p) :
    (conj e * p).re = -(conj e * q).re := by
  have h2 := congrArg Real.cos h
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, zero_sub, norm_neg, hp, hq,
    Complex.inner, one_mul] at h2
  have hqp : q - p = -(c : ℂ) * e := by linear_combination -hpq
  have hnc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  rw [hqp, hpq, norm_mul, norm_mul, norm_neg, he, mul_one, hnc, div_left_inj' hc.ne'] at h2
  have k1 : -(c : ℂ) * e * conj (-p) = (c : ℂ) * conj (conj e * p) := by
    simp only [map_neg, map_mul, Complex.conj_conj]
    ring
  have k2 : (c : ℂ) * e * conj (-q) = -((c : ℂ) * conj (conj e * q)) := by
    simp only [map_neg, map_mul, Complex.conj_conj]
    ring
  rw [k1, k2, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re, Complex.conj_re] at h2
  have h3 : c * ((conj e * p).re + (conj e * q).re) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hc.ne'
  · linarith

/-- Hint ("when the chord turns about `z`, its end at distance `b` moves along the circle `b/a` times as fast as its
end at distance `a`"). Write the chord as `p = z + a e`, `q = z - b e` with `e` a unit vector. As the chord turns about
`z`, `z` stays on it, `Im(conj(p - z)(q - z)) = 0`; its derivative (`hturn`) is `b Im(p' ē) + a Im(q' ē) = 0`: the
components of the velocities `p'`, `q'` of the ends normal to the chord are in the ratio `a : b`.
Each end moves along the circle, `p' = i p` and `q' = i q D`, where `D` is the speed of the far end along the circle
when the near end moves at unit speed; the normal components are then `Re(ē p)` and `D Re(ē q)`, the cosines of the
angles between the chord and the radii, which are opposite by the equal angles (`hangle`). Hence `D = b/a`. -/
theorem speed_eq_div_of_turn {p q e : ℂ} {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (he : ‖e‖ = 1)
    (hp : p - z = a * e) (hq : q - z = -(b : ℂ) * e) (hangle : (conj e * p).re = -(conj e * q).re)
    (hturn : (conj (p * I) * (q - z) + conj (p - z) * (q * ((D : ℂ) * I))).im = 0) : D = b / a := by
  have hee : conj e * e = 1 := by
    rw [mul_comm]
    exact mul_conj_of_norm_one he
  -- the components of the ends along the chord: `Re(ē p) = Re(ē z) + a`, `Re(ē q) = Re(ē z) - b`
  have h1 : conj e * p = conj e * z + a := by linear_combination conj e * hp + (a : ℂ) * hee
  have h2 : conj e * q = conj e * z - b := by linear_combination conj e * hq - (b : ℂ) * hee
  have r1 := congrArg Complex.re h1
  have r2 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at r1 r2
  have hcpos : 0 < (conj e * p).re := by linarith
  -- the turning about `z`
  have key : conj (p * I) * (q - z) + conj (p - z) * (q * ((D : ℂ) * I)) =
      I * ((b : ℂ) * conj (conj e * p) + ((a * D : ℝ) : ℂ) * (conj e * q)) := by
    rw [hq, hp]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
    push_cast
    ring
  rw [key, Complex.I_mul_im, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re,
    show (conj e * q).re = -(conj e * p).re by linarith] at hturn
  have h3 : (conj e * p).re * (b - a * D) = 0 := by linear_combination hturn
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hcpos.ne'
  · rw [eq_div_iff ha.ne']
    linear_combination -h4

/-- The ratio `b/a` of the distances from `z` to the ends of the chord through `z` from `e^{iθ}`. -/
def chordSpeed (z : ℂ) (θ : ℝ) : ℝ := ‖chordEnd z (exp ((θ : ℂ) * I)) - z‖ / ‖exp ((θ : ℂ) * I) - z‖

theorem chordSpeed_pos (hz : ‖z‖ < 1) (θ : ℝ) : 0 < chordSpeed z θ :=
  div_pos (norm_sub_pos_of_norm_one hz (norm_chordEnd hz (norm_exp_mul_I' θ)))
    (norm_sub_pos_of_norm_one hz (norm_exp_mul_I' θ))

theorem continuous_chordSpeed (hz : ‖z‖ < 1) : Continuous (chordSpeed z) := by
  have he : Continuous fun θ : ℝ => exp ((θ : ℂ) * I) := by fun_prop
  have hq : Continuous fun θ : ℝ => chordEnd z (exp ((θ : ℂ) * I)) :=
    (continuous_const.sub he).div (continuous_const.sub (continuous_const.mul he))
      fun θ => one_sub_conj_mul_ne_zero hz (norm_exp_mul_I' θ)
  exact ((hq.sub continuous_const).norm).div ((he.sub continuous_const).norm)
    fun θ => (norm_sub_pos_of_norm_one hz (norm_exp_mul_I' θ)).ne'

/-- FILL (the far end moves smoothly, needed to speak of its speed): `chordAngle z` is differentiable, from the formula
`θ + π - 2 arg(1 - z̄e^{iθ})` with `1 - z̄e^{iθ}` in the right half plane. -/
theorem differentiableAt_chordAngle (hz : ‖z‖ < 1) (θ : ℝ) : DifferentiableAt ℝ (chordAngle z) θ := by
  have he : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) (exp ((θ : ℂ) * I) * I) θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
    simpa using this
  have hw : HasDerivAt (chordDen z) (-(conj z * (exp ((θ : ℂ) * I) * I))) θ :=
    (he.const_mul (conj z)).const_sub 1
  have hlog := hw.clog_real (Complex.mem_slitPlane_iff.2 (Or.inl (chordDen_re_pos hz θ)))
  have harg : HasDerivAt (fun t => arg (chordDen z t))
      ((-(conj z * (exp ((θ : ℂ) * I) * I)) / chordDen z θ).im) θ := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hlog
    have e : (fun t => arg (chordDen z t)) = (Complex.imCLM ∘ fun t => Complex.log (chordDen z t)) := by
      funext t
      simp [Complex.log_im]
    rw [e]
    exact h
  exact (((hasDerivAt_id θ).add_const π).sub (harg.const_mul 2)).differentiableAt

/-- Hint, the speed, for the chords through `z` from `p = e^{iθ}` to `q = e^{i chordAngle z θ}`: the far end moves
`b/a` times as fast as the near end (`speed_eq_div_of_turn`, with the turning about `z` from
`conj_sub_mul_chordEnd_sub`, `ab = 1 - |z|²` from `norm_mul_norm_chordEnd_sub`, and the equal angles from
`angle_chord_radius_eq`). -/
theorem hasDerivAt_chordAngle (hz : ‖z‖ < 1) (θ : ℝ) : HasDerivAt (chordAngle z) (chordSpeed z θ) θ := by
  have hψ := (differentiableAt_chordAngle hz θ).hasDerivAt
  set D := deriv (chordAngle z) θ
  suffices hD : D = chordSpeed z θ by
    rw [← hD]
    exact hψ
  -- the velocities of the two ends
  have hP : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * I)) (exp ((θ : ℂ) * I) * I) θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
    simpa using this
  have hQ : HasDerivAt (fun t : ℝ => exp ((chordAngle z t : ℂ) * I))
      (exp ((chordAngle z θ : ℂ) * I) * ((D : ℂ) * I)) θ :=
    (hψ.ofReal_comp.mul_const I).cexp
  -- the chord turns about `z`: `Im(conj(p - z)(q - z))` stays `0`, so its derivative vanishes
  have hF : HasDerivAt (fun t : ℝ => (conj (exp ((t : ℂ) * I) - z) * (exp ((chordAngle z t : ℂ) * I) - z)).im)
      ((conj (exp ((θ : ℂ) * I) * I) * (exp ((chordAngle z θ : ℂ) * I) - z) +
        conj (exp ((θ : ℂ) * I) - z) * (exp ((chordAngle z θ : ℂ) * I) * ((D : ℂ) * I))).im) θ := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (((hP.sub_const z).star).mul (hQ.sub_const z))
    simp only [Function.comp_def, Complex.imCLM_apply] at h
    simp only [starRingEnd_apply]
    exact h
  have hF0 : (fun t : ℝ => (conj (exp ((t : ℂ) * I) - z) * (exp ((chordAngle z t : ℂ) * I) - z)).im) =
      fun _ => 0 := by
    funext t
    rw [exp_chordAngle hz t, conj_sub_mul_chordEnd_sub hz (norm_exp_mul_I' t), Complex.neg_im, Complex.ofReal_im,
      neg_zero]
  rw [hF0] at hF
  have hturn := ((hasDerivAt_const θ (0 : ℝ)).unique hF).symm
  -- the chord: `p = z + a e`, `q = z - b e`
  have hspeed : chordSpeed z θ = ‖exp ((chordAngle z θ : ℂ) * I) - z‖ / ‖exp ((θ : ℂ) * I) - z‖ := by
    rw [chordSpeed, exp_chordAngle hz θ]
  have hqc := exp_chordAngle hz θ
  have hp1 : ‖exp ((θ : ℂ) * I)‖ = 1 := norm_exp_mul_I' θ
  have hab := norm_mul_norm_chordEnd_sub hz hp1
  have h1 := conj_sub_mul_chordEnd_sub hz hp1
  rw [hspeed]
  rw [← hqc] at hab h1
  set p := exp ((θ : ℂ) * I)
  set q := exp ((chordAngle z θ : ℂ) * I)
  have hq1 : ‖q‖ = 1 := norm_exp_mul_I' _
  set a := ‖p - z‖
  set b := ‖q - z‖
  have ha : 0 < a := norm_sub_pos_of_norm_one hz hp1
  have hb : 0 < b := norm_sub_pos_of_norm_one hz hq1
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set e := (p - z) / (a : ℂ) with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact div_self ha.ne'
  have hpe : p - z = (a : ℂ) * e := by
    rw [hedef, mul_div_assoc', mul_div_cancel_left₀ _ ha0]
  have hqe : q - z = -(b : ℂ) * e := by
    have h2 : (p - z) * conj (p - z) = ((a ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hab] at h1
    push_cast at h1 h2
    have h3 : (a : ℂ) * ((a : ℂ) * (q - z) + (b : ℂ) * (p - z)) = 0 := by
      linear_combination (-(q - z)) * h2 + (p - z) * h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h ha0
    · rw [hedef, mul_div_assoc', eq_div_iff ha0]
      linear_combination h
  -- the same angle at both ends
  have hangle : (conj e * p).re = -(conj e * q).re :=
    re_conj_mul_eq_neg_of_angle_eq (add_pos ha hb) he hp1 hq1 (by push_cast; linear_combination hpe - hqe)
      (angle_chord_radius_eq hp1 hq1)
  exact speed_eq_div_of_turn ha hb he hpe hqe hangle hturn

theorem strictMono_chordAngle (hz : ‖z‖ < 1) : StrictMono (chordAngle z) :=
  strictMono_of_deriv_pos fun θ => by
    rw [(hasDerivAt_chordAngle hz θ).deriv]
    exact chordSpeed_pos hz θ

/-- Hence equal harmonic measure (change of variables `η = chordAngle z θ`; the density `(1 - |z|²)/b²` at the far end
times the speed `b/a` is `(1 - |z|²)/(ab) = 1` by `ab = 1 - |z|²`): the arc of the ends of the chords from the arc
`[θ₁, θ₂]` has `∫ P(z, e^{iη}) dη = θ₂ - θ₁`. -/
theorem integral_poissonUnit_chordAngle (hz : ‖z‖ < 1) (θ₁ θ₂ : ℝ) :
    ∫ η in chordAngle z θ₁..chordAngle z θ₂, poissonUnit z η = θ₂ - θ₁ := by
  rw [← intervalIntegral.integral_comp_mul_deriv (fun θ _ => hasDerivAt_chordAngle hz θ)
    (continuous_chordSpeed hz).continuousOn (continuous_poissonUnit hz)]
  have h1 : ∀ θ : ℝ, (poissonUnit z ∘ chordAngle z) θ * chordSpeed z θ = 1 := fun θ => by
    have ha := norm_sub_pos_of_norm_one hz (norm_exp_mul_I' θ)
    have hb := norm_sub_pos_of_norm_one hz (norm_chordEnd hz (norm_exp_mul_I' θ))
    have hab := norm_mul_norm_chordEnd_sub hz (norm_exp_mul_I' θ)
    simp only [Function.comp, poissonUnit, chordSpeed]
    rw [exp_chordAngle hz θ, ← hab]
    field_simp
  simp only [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end Angle

end LaplacianGrowth.Continuum.ExercisesBrownian
