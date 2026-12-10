import LaplacianGrowth.Continuum.NewtonShell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The potential of a uniform ball (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Lemma `l.potentialofaball` (statement lines 1134-1148, `eq:ballpotential` lines 1137-1141 for `d ≥ 3` and
`eq:ballpotentialdim2` lines 1143-1147 for `d = 2`). The printed proof (lines 1150-1153) is "Exercise
`x.potentialofaballdg3`" (`d ≥ 3`) and "Exercise `x.potentialofaballd2`" (`d = 2`); the argument is the printed solutions
(`chapter-solutions.tex` lines 1152-1180 for `d ≥ 3` and lines 1183-1209 for `d = 2`): integrate Newton's shell theorem
(`l.newtonshell`, lines 992-1000) over `B` in spherical shells. The library form is for a ball `𝔹(c, r)` about any centre `c`
(`|x - c|` in place of `|x|`; the book's `B = 𝔹(0, r)` is `c = 0`). Map of the Lean names to the book (FILL = a step the book
leaves to the reader):

* Line 967 (`eq:thepotential`): `𝒢1_B(x) = ∫ 𝒢(x - y) 1_B(y) dy = ∫_B 𝒢(x - y) dy`: `contPotential_indicator_ball`.
* Solutions line 1154 (`d ≥ 3`; the solution for `d = 2`, lines 1184-1192, applies Newton's shell theorem to the whole ball), "integrating over `B` in
  spherical shells" (the first line of
  `eq:mixtureofspheres`, lines 327-330, for the function `y ↦ 𝒢(x - y)` which is integrable on balls but not continuous):
  `∫_B 𝒢(x - y) dy = d ω_d ∫_0^r s^{d-1} avg_s[𝒢(x - ·)](c) ds`, `integral_ball_contGreen_sub_polar`
  (`NewtonShell.setIntegral_ball_polar_of_integrableOn`, `NewtonShell.integrableOn_contGreen_sub_ball`; FILL: polar
  coordinates, the book writes `eq:mixtureofspheres` without proof).
* Solutions lines 1154, 1165 and 1185, "by Lemma `l.newtonshell`": the shell average
  `avg_s[𝒢(x - ·)](c)` is `𝒢(s𝐞_1)` if `|x - c| < s` and `𝒢(x - c)` if `|x - c| ≥ s`: `sphereAvg_contGreen_sub_radial`
  (`NewtonShell.sphereAvg_contGreen_sub`; `𝒢` is a function `G` of `|w|`, `eq:greenkernel`, lines 971-976, and `𝒢(s𝐞_1) =
  G(s)`).
* Solutions lines 1153-1164 and 1184-1192, `|x| ≥ r`: `integral_ball_contGreen_sub_of_le`,
  `∫_B 𝒢(x - y) dy = ∫_0^r d ω_d s^{d-1} 𝒢(x - c) ds = ω_d r^d 𝒢(x - c)`.
* Solutions lines 1165-1171 and 1194-1200, `|x| < r`: `integral_ball_contGreen_sub_of_lt`,
  `∫_B 𝒢(x - y) dy = ∫_0^{|x|} d ω_d s^{d-1} 𝒢(x - c) ds + ∫_{|x|}^r d ω_d s^{d-1} 𝒢(s𝐞_1) ds`. The case `x = c` (lines
  1180 and 1209, "direct integration") is the same computation, the first integral being `0`.
* `d ≥ 3`, solutions lines 1156-1164 and 1172-1178 (`contPotential_ball_of_three_le`): `a_d d ω_d = 1/(d - 2)`
  (`greenConstAd_mul`, FILL: from `a_d = 1/(d (d - 2) ω_d)`, line 977), so `d ω_d s^{d-1} 𝒢(s𝐞_1) = s/(d - 2)` and
  `d ω_d s^{d-1} 𝒢(x) = s^{d-1} |x|^{2-d}/(d - 2)`; the integrals are `r^d |x|^{2-d}/(d (d - 2))` and
  `|x|²/(d (d - 2)) + (r² - |x|²)/(2 (d - 2))`.
* `d = 2`, solutions lines 1184-1209 (`contPotential_ball_two`): `ω_2 = π` (`unitBallVolume_two`, FILL: Mathlib's volume of
  a ball of `ℝ²`), so `d ω_d = 2π`, `d ω_d s 𝒢(s𝐞_1) = -s log s`, and `∫_{|x|}^r s log s ds = [s²/2 log s - s²/4]_{|x|}^r`
  (the fundamental theorem of calculus, `integral_mul_log`, FILL: the book writes the value without computing it).
-/

open MeasureTheory Set Metric

namespace LaplacianGrowth.Continuum.BallPotential

open LaplacianGrowth.Continuum.NewtonShell

variable {d : ℕ}

/-! ### The potential of `1_B` is the integral of `𝒢(x - ·)` over `B` (line 967) -/

/-- Line 967 (`eq:thepotential`): `𝒢1_B(x) = ∫ 𝒢(x - y) 1_B(y) dy = ∫_B 𝒢(x - y) dy`. -/
theorem contPotential_indicator_ball (c : EucSpace d) (r : ℝ) (x : EucSpace d) :
    contPotential d ((ball c r).indicator fun _ => (1 : ℝ)) x = ∫ y in ball c r, contGreen d (x - y) := by
  rw [contPotential_apply, ← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : y ∈ ball c r
  · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

/-! ### Integrating over `B` in spherical shells -/

/-- Solutions line 1154 (and 1184-1192 for `d = 2`), "integrating over `B` in spherical shells": for `d ≥ 2`, `r > 0` and every `x`,
`∫_{𝔹(c, r)} 𝒢(x - y) dy = d ω_d ∫_0^r s^{d-1} avg_s[𝒢(x - ·)](c) ds`, the integrand being integrable on `(0, r)`
(the first line of `eq:mixtureofspheres`, lines 327-330, for the function `y ↦ 𝒢(x - y)`, integrable on balls,
`NewtonShell.integrableOn_contGreen_sub_ball`). -/
theorem integral_ball_contGreen_sub_polar (hd : 2 ≤ d) (r : ℝ) (c x : EucSpace d) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (d - 1) * sphereAvg (fun z => contGreen d (x - z)) c ρ) (Ioo 0 r) ∧
    ∫ y in ball c r, contGreen d (x - y) =
      (d * unitBallVolume d) * ∫ ρ in Ioo 0 r, ρ ^ (d - 1) * sphereAvg (fun z => contGreen d (x - z)) c ρ :=
  setIntegral_ball_polar_of_integrableOn (by omega) (integrableOn_contGreen_sub_ball hd x c r)

/-- Solutions lines 1154 and 1165 (and 1185 for `d = 2`), "by Lemma `l.newtonshell`": `𝒢(w) = G(|w|)` for a function `G` of the norm
(`eq:greenkernel`, lines 971-976; the book's `𝒢(s𝐞_1)` is `G(s)`); then for `s > 0` the shell average
`avg_s[𝒢(x - ·)](c)` is `G(s)` if `|x - c| < s` and `G(|x - c|)` if `|x - c| ≥ s`
(`NewtonShell.sphereAvg_contGreen_sub`, Newton's shell theorem for the sphere about `c`). -/
theorem sphereAvg_contGreen_sub_radial (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : ∀ w : EucSpace d, contGreen d w = G ‖w‖)
    {ρ : ℝ} (hρ : 0 < ρ) (c x : EucSpace d) :
    sphereAvg (fun z => contGreen d (x - z)) c ρ = if ‖x - c‖ < ρ then G ρ else G ‖x - c‖ := by
  haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
  obtain ⟨w, hw⟩ := exists_norm_eq (EucSpace d) hρ.le
  rw [sphereAvg_contGreen_sub hd hρ c x hw]
  simp only [hG, hw]

/-- Splitting `∫_0^r = ∫_0^a + ∫_a^r` for `0 ≤ a ≤ r`, `f` integrable on `(0, r)` (the split of the radial integral at
`s = |x|` in solutions lines 1169-1171 and 1198-1200). -/
theorem integral_Ioo_split {f : ℝ → ℝ} {a r : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hf : IntegrableOn f (Ioo 0 r)) :
    ∫ ρ in Ioo 0 r, f ρ = (∫ ρ in Ioc 0 a, f ρ) + ∫ ρ in Ioc a r, f ρ := by
  have hI : IntervalIntegrable f volume 0 r := (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha.trans har)).2 hf
  have h1 : IntervalIntegrable f volume 0 a :=
    hI.mono_set (by rw [uIcc_of_le ha, uIcc_of_le (ha.trans har)]; exact Icc_subset_Icc le_rfl har)
  have h2 : IntervalIntegrable f volume a r :=
    hI.mono_set (by rw [uIcc_of_le har, uIcc_of_le (ha.trans har)]; exact Icc_subset_Icc ha le_rfl)
  have e := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le har,
    intervalIntegral.integral_of_le (ha.trans har)] at e
  rw [← integral_Ioc_eq_integral_Ioo]
  exact e.symm

/-- Solutions lines 1153-1164 and 1184-1192, `|x| ≥ r`: every shell has `|x - c| ≥ s`, so
`∫_{𝔹(c, r)} 𝒢(x - y) dy = ∫_0^r d ω_d s^{d-1} 𝒢(x - c) ds = ω_d r^d 𝒢(x - c)`; here `𝒢(x - c) = G(|x - c|)`. -/
theorem integral_ball_contGreen_sub_of_le (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : ∀ w : EucSpace d, contGreen d w = G ‖w‖)
    {r : ℝ} (hr : 0 < r) (c x : EucSpace d) (h : r ≤ ‖x - c‖) :
    ∫ y in ball c r, contGreen d (x - y) = unitBallVolume d * r ^ d * G ‖x - c‖ := by
  obtain ⟨-, heq⟩ := integral_ball_contGreen_sub_polar hd r c x
  have hcongr : ∫ ρ in Ioo 0 r, ρ ^ (d - 1) * sphereAvg (fun z => contGreen d (x - z)) c ρ =
      ∫ ρ in Ioo 0 r, ρ ^ (d - 1) * G ‖x - c‖ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
    simp only [sphereAvg_contGreen_sub_radial hd hG hρ.1 c x, if_neg (not_lt.2 (hρ.2.le.trans h))]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [heq, hcongr, integral_mul_const, integral_Ioo_pow_pred (by omega) r hr.le]
  field_simp

/-- Solutions lines 1165-1171 and 1194-1200, `0 ≤ |x| < r`: the shells `s ≤ |x - c|` see `𝒢(x - c)` and the shells
`s > |x - c|` see `𝒢(s𝐞_1) = G(s)`, so with `a = |x - c|`,
`∫_{𝔹(c, r)} 𝒢(x - y) dy = ∫_0^a d ω_d s^{d-1} 𝒢(x - c) ds + ∫_a^r d ω_d s^{d-1} G(s) ds`
(`∫_0^a d ω_d s^{d-1} ds = ω_d a^d`; the case `x = c`, `a = 0`, is lines 1180 and 1209, "direct integration"). -/
theorem integral_ball_contGreen_sub_of_lt (hd : 2 ≤ d) {G : ℝ → ℝ} (hG : ∀ w : EucSpace d, contGreen d w = G ‖w‖)
    {r : ℝ} (c x : EucSpace d) (h : ‖x - c‖ < r) :
    ∫ y in ball c r, contGreen d (x - y) =
      unitBallVolume d * ‖x - c‖ ^ d * G ‖x - c‖ +
        (d * unitBallVolume d) * ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (d - 1) * G ρ := by
  obtain ⟨hint, heq⟩ := integral_ball_contGreen_sub_polar hd r c x
  have ha0 : 0 ≤ ‖x - c‖ := norm_nonneg _
  have hA : ∫ ρ in Ioc 0 ‖x - c‖, ρ ^ (d - 1) * sphereAvg (fun z => contGreen d (x - z)) c ρ =
      ∫ ρ in Ioc 0 ‖x - c‖, ρ ^ (d - 1) * G ‖x - c‖ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => ?_
    simp only [sphereAvg_contGreen_sub_radial hd hG hρ.1 c x, if_neg (not_lt.2 hρ.2)]
  have hB : ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (d - 1) * sphereAvg (fun z => contGreen d (x - z)) c ρ =
      ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (d - 1) * G ρ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => ?_
    simp only [sphereAvg_contGreen_sub_radial hd hG (ha0.trans_lt hρ.1) c x, if_pos hρ.1]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow : ∫ ρ in Ioc 0 ‖x - c‖, ρ ^ (d - 1) = ‖x - c‖ ^ d / d := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioo_pow_pred (by omega) _ ha0]
  rw [heq, integral_Ioo_split ha0 h.le hint, hA, hB, integral_mul_const, hpow]
  field_simp

/-! ### `d ≥ 3` (Exercise `x.potentialofaballdg3`, solutions lines 1152-1180) -/

/-- FILL (the value of `a_d d ω_d`): `a_d d ω_d = 1/(d - 2)` for `d ≥ 3`, from `a_d = 1/(d (d - 2) ω_d)` (line 977). -/
theorem greenConstAd_mul (hd : 3 ≤ d) : greenConstAd d * (d * unitBallVolume d) = 1 / ((d : ℝ) - 2) := by
  have hω := (GreenContinuum.unitBallVolume_pos d).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold greenConstAd
  field_simp

/-- FILL: `ρ^d ρ^{2-d} = ρ²` for `ρ ≥ 0` (`ρ = 0` is `0 = 0`). -/
theorem pow_mul_rpow_two_sub (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ ^ d * ρ ^ (2 - (d : ℝ)) = ρ ^ 2 := by
  rcases hρ.eq_or_lt with h | h
  · rw [← h, zero_pow (by omega : d ≠ 0), zero_mul, zero_pow two_ne_zero]
  · rw [← Real.rpow_natCast, ← Real.rpow_add h]
    norm_num

/-- Exercise `x.potentialofaballdg3`, solutions lines 1152-1180, `l.potentialofaball` for `d ≥ 3` (`eq:ballpotential`, lines
1137-1141) for a ball about any centre `c`: with `a = |x - c|`, `𝒢1_{𝔹(c, r)}(x)` is `r²/(2(d-2)) - a²/(2d)` for `a < r` and
`(r²/(d(d-2))) (a/r)^{2-d}` for `a ≥ r`. -/
theorem contPotential_ball_of_three_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) (c x : EucSpace d) :
    contPotential d ((ball c r).indicator fun _ => (1 : ℝ)) x =
      if ‖x - c‖ < r then r ^ 2 / (2 * ((d : ℝ) - 2)) - ‖x - c‖ ^ 2 / (2 * (d : ℝ))
      else r ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) * (‖x - c‖ / r) ^ (2 - (d : ℝ)) := by
  have hd2 : 2 ≤ d := by omega
  have hdne : d ≠ 2 := by omega
  have hG : ∀ w : EucSpace d, contGreen d w = (fun ρ : ℝ => greenConstAd d * ρ ^ (2 - (d : ℝ))) ‖w‖ := fun w => by
    unfold contGreen
    rw [if_neg hdne]
  have hω := (GreenContinuum.unitBallVolume_pos d).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdm : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha0 : 0 ≤ ‖x - c‖ := norm_nonneg _
  rw [contPotential_indicator_ball]
  split_ifs with h
  · -- `|x| < r`, lines 1165-1178
    rw [integral_ball_contGreen_sub_of_lt hd2 (G := fun ρ : ℝ => greenConstAd d * ρ ^ (2 - (d : ℝ))) hG c x h]
    have hint : ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (d - 1) * (greenConstAd d * ρ ^ (2 - (d : ℝ))) =
        greenConstAd d * ((r ^ 2 - ‖x - c‖ ^ 2) / 2) := by
      have hpt : ∀ ρ ∈ Ioc ‖x - c‖ r, ρ ^ (d - 1) * (greenConstAd d * ρ ^ (2 - (d : ℝ))) = greenConstAd d * ρ :=
        fun ρ hρ => by
          have hρ0 : 0 < ρ := ha0.trans_lt hρ.1
          have hexp : ((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ)) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d)]
            push_cast
            ring
          rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hρ0, hexp, Real.rpow_one]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul,
        ← intervalIntegral.integral_of_le h.le, integral_id]
    show unitBallVolume d * ‖x - c‖ ^ d * (greenConstAd d * ‖x - c‖ ^ (2 - (d : ℝ))) +
      (d * unitBallVolume d) * ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (d - 1) * (greenConstAd d * ρ ^ (2 - (d : ℝ))) = _
    rw [hint]
    have e : unitBallVolume d * ‖x - c‖ ^ d * (greenConstAd d * ‖x - c‖ ^ (2 - (d : ℝ))) =
        unitBallVolume d * greenConstAd d * ‖x - c‖ ^ 2 := by
      rw [← pow_mul_rpow_two_sub hd2 ha0]
      ring
    -- `a_d d ω_d = 1/(d - 2)` (FILL, `greenConstAd_mul`)
    have hK := greenConstAd_mul hd
    have e1 : unitBallVolume d * greenConstAd d = (greenConstAd d * (d * unitBallVolume d)) / d := by
      field_simp
    have e2 : ((d : ℝ) * unitBallVolume d) * (greenConstAd d * ((r ^ 2 - ‖x - c‖ ^ 2) / 2)) =
        (greenConstAd d * (d * unitBallVolume d)) * ((r ^ 2 - ‖x - c‖ ^ 2) / 2) := by ring
    rw [e, e1, e2, hK]
    field_simp
    ring
  · -- `|x| ≥ r`, lines 1153-1164
    rw [integral_ball_contGreen_sub_of_le hd2 (G := fun ρ : ℝ => greenConstAd d * ρ ^ (2 - (d : ℝ))) hG hr c x (not_lt.1 h)]
    show unitBallVolume d * r ^ d * (greenConstAd d * ‖x - c‖ ^ (2 - (d : ℝ))) = _
    rw [Real.div_rpow ha0 hr.le]
    have hrr : r ^ 2 = r ^ d * r ^ (2 - (d : ℝ)) := (pow_mul_rpow_two_sub hd2 hr.le).symm
    have hrpos : 0 < r ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hr _
    have hK := greenConstAd_mul hd
    have e1 : unitBallVolume d * greenConstAd d = (greenConstAd d * (d * unitBallVolume d)) / d := by
      field_simp
    have e3 : unitBallVolume d * r ^ d * (greenConstAd d * ‖x - c‖ ^ (2 - (d : ℝ))) =
        (unitBallVolume d * greenConstAd d) * r ^ d * ‖x - c‖ ^ (2 - (d : ℝ)) := by ring
    rw [e3, e1, hK, hrr]
    field_simp

/-! ### `d = 2` (Exercise `x.potentialofaballd2`, solutions lines 1183-1209) -/

/-- FILL: `ω_2 = π` (Mathlib's volume of a ball of `ℝ²`, `EuclideanSpace.volume_ball_fin_two`). -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  unfold unitBallVolume
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- FILL (solutions line 1204, "`∫_{|x|}^r s log s ds`", the book writes the value without computing it): for `0 ≤ a ≤ b`,
`∫_a^b s log s ds = [s²/2 log s - s²/4]_a^b` (fundamental theorem of calculus; `s²/2 log s - s²/4` is continuous on `ℝ`, with
`log 0 = 0`, and has derivative `s log s` on `(a, b) ⊂ (0, ∞)`). -/
theorem integral_mul_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, s * Real.log s = (b ^ 2 / 2 * Real.log b - b ^ 2 / 4) - (a ^ 2 / 2 * Real.log a - a ^ 2 / 4) := by
  have hcont : Continuous fun s : ℝ => s ^ 2 / 2 * Real.log s - s ^ 2 / 4 := by
    have : (fun s : ℝ => s ^ 2 / 2 * Real.log s - s ^ 2 / 4) = fun s => (s * (s * Real.log s)) / 2 - s ^ 2 / 4 := by
      funext s
      ring
    rw [this]
    exact ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub ((continuous_pow 2).div_const 4)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn (fun s hs => ?_)
    (Real.continuous_mul_log.intervalIntegrable _ _)
  have hs0 : 0 < s := ha.trans_lt hs.1
  have h := (((hasDerivAt_pow 2 s).div_const 2).mul (Real.hasDerivAt_log hs0.ne')).sub
    ((hasDerivAt_pow 2 s).div_const 4)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- Exercise `x.potentialofaballd2`, solutions lines 1183-1209, `l.potentialofaball` for `d = 2` (`eq:ballpotentialdim2`,
lines 1143-1147) for a ball about any centre `c`: with `a = |x - c|`, `𝒢1_{𝔹(c, r)}(x)` is `(r²/4)(1 - 2 log r) - a²/4` for
`a < r` and `-(r²/2) log a` for `a ≥ r`. -/
theorem contPotential_ball_two {r : ℝ} (hr : 0 < r) (c x : EucSpace 2) :
    contPotential 2 ((ball c r).indicator fun _ => (1 : ℝ)) x =
      if ‖x - c‖ < r then r ^ 2 / 4 * (1 - 2 * Real.log r) - ‖x - c‖ ^ 2 / 4
      else -(r ^ 2 / 2) * Real.log ‖x - c‖ := by
  have hG : ∀ w : EucSpace 2, contGreen 2 w = (fun ρ : ℝ => -(1 / (2 * Real.pi)) * Real.log ρ) ‖w‖ := fun w => by
    unfold contGreen
    rw [if_pos rfl]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ha0 : 0 ≤ ‖x - c‖ := norm_nonneg _
  rw [contPotential_indicator_ball]
  split_ifs with h
  · -- `|x| < r`, lines 1194-1206
    rw [integral_ball_contGreen_sub_of_lt le_rfl (G := fun ρ : ℝ => -(1 / (2 * Real.pi)) * Real.log ρ) hG c x h,
      unitBallVolume_two]
    have hint : ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log ρ) =
        -(1 / (2 * Real.pi)) * ((r ^ 2 / 2 * Real.log r - r ^ 2 / 4) -
          (‖x - c‖ ^ 2 / 2 * Real.log ‖x - c‖ - ‖x - c‖ ^ 2 / 4)) := by
      have hpt : ∀ ρ ∈ Ioc ‖x - c‖ r, ρ ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log ρ) =
          -(1 / (2 * Real.pi)) * (ρ * Real.log ρ) := fun ρ _ => by
        simp only [Nat.reduceSub, pow_one]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_const_mul, ← intervalIntegral.integral_of_le h.le,
        integral_mul_log ha0 h.le]
    show Real.pi * ‖x - c‖ ^ 2 * (-(1 / (2 * Real.pi)) * Real.log ‖x - c‖) +
      (((2 : ℕ) : ℝ) * Real.pi) * ∫ ρ in Ioc ‖x - c‖ r, ρ ^ (2 - 1) * (-(1 / (2 * Real.pi)) * Real.log ρ) = _
    rw [hint]
    push_cast
    field_simp
    ring
  · -- `|x| ≥ r`, lines 1184-1192
    rw [integral_ball_contGreen_sub_of_le le_rfl (G := fun ρ : ℝ => -(1 / (2 * Real.pi)) * Real.log ρ) hG hr c x
      (not_lt.1 h), unitBallVolume_two]
    show Real.pi * r ^ 2 * (-(1 / (2 * Real.pi)) * Real.log ‖x - c‖) = _
    field_simp

end LaplacianGrowth.Continuum.BallPotential
