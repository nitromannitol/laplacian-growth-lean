import LaplacianGrowth.Walk.Basic

/-!
# The biased random walk on `ℤ`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.optional.stopping.simple`, lines 2638-2640: a
random walk on `ℤ` started at zero in which "each increment `X_{t+1} - X_t` equals `1` with probability `p` and `-1`
with probability `1 - p`, independently". It is realized on the driver space of the library's walks (`driverLaw`:
independent instructions, uniform on `[0, 1)`): the increment at time `t` is `1` if the instruction `ω_t` is less
than `p` and `-1` otherwise.
-/

open MeasureTheory

namespace LaplacianGrowth

/-- The random walk on `ℤ` from zero whose increment at time `t` is `1` if the instruction `ω_t` is less than `p`,
and `-1` otherwise (book lines 2638-2640). Under `driverLaw` the increments are independent, and each equals `1` with
probability `p` (`driverLaw_coord_lt`). -/
noncomputable def biasedWalk (p : ℝ) (ω : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => biasedWalk p ω n + (if ω n < p then 1 else -1)

/-- An instruction is less than `p` with probability `p`, for `p ≤ 1` (for `p < 0` both sides are zero). -/
theorem driverLaw_coord_lt (n : ℕ) (p : ℝ) (hp1 : p ≤ 1) :
    driverLaw {ω | ω n < p} = ENNReal.ofReal p := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) n).measure_preimage
    (measurableSet_Iio (a := p)).nullMeasurableSet
  have hset : {ω : ℕ → ℝ | ω n < p} = (fun ω : ℕ → ℝ => ω n) ⁻¹' Set.Iio p := rfl
  have hinter : Set.Iio p ∩ Set.Ico 0 1 = Set.Ico 0 p := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  unfold driverLaw
  rw [hset, h]
  unfold stepLaw
  rw [Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, sub_zero]

end LaplacianGrowth
