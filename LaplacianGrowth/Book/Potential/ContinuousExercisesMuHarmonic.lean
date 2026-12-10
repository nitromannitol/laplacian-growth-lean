import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesMuHarmonic
import LaplacianGrowth.Continuum.ExercisesMuHarmonicMoments
import LaplacianGrowth.Continuum.ExercisesMuHarmonicSquare
import LaplacianGrowth.Continuum.ExercisesMuHarmonicStopping

/-!
# `chapter-continuous-potential-theory.tex`: the exercises on `μ`-harmonic functions

Sanity lemmas for the notions `muAvg`, `eMuAvg`, `IsMuSuperharmonicOn`, `IsMuHarmonicOn` of
`LaplacianGrowth/Book/Statements/ContinuousPotentialExercisesMuHarmonic.lean`, and the Book statements `x.muminimum`,
`x.mu-harmonic-quadratics`, `x.square-mu-harmonic`, `x.mu-convolution`, `x.mu-stopping-time`, proved from the library
(`LaplacianGrowth.Continuum.ExercisesMuHarmonicMinimum`, `...Moments`, `...Square`, `...Stopping`).
-/

open MeasureTheory

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### Sanity lemmas (the library lemmas of `LaplacianGrowth.Continuum.ExercisesMuHarmonicMinimum`, for the named
notions) -/

/-- Sanity (`muAvg`, `IsMuHarmonicOn`): a constant is `μ`-harmonic on every set, for a probability measure `μ`. -/
theorem isMuHarmonicOn_const {d : ℕ} (μ : Measure (EucSpace d)) [IsProbabilityMeasure μ] (Ω : Set (EucSpace d))
    (c : ℝ) : Statement.IsMuHarmonicOn μ Ω (fun _ => c) :=
  MuHarmonic.isMuHarmonicOn_const μ Ω c

/-- Sanity (`eMuAvg`): for a real function `u` with `y ↦ u(x + r y)` integrable, the average `eMuAvg` of `u` is the
average `muAvg`. -/
theorem eMuAvg_coe {d : ℕ} (μ : Measure (EucSpace d)) (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ)
    (hint : Integrable (fun y => u (x + r • y)) μ) :
    Statement.eMuAvg μ (fun y => (u y : EReal)) x r = (Statement.muAvg μ u x r : EReal) :=
  MuHarmonic.eMuAvg_coe μ u x r hint

/-- Sanity (`IsMuSuperharmonicOn`): a real constant is `μ`-superharmonic on every set, for a probability measure
`μ`. -/
theorem isMuSuperharmonicOn_const {d : ℕ} (μ : Measure (EucSpace d)) [IsProbabilityMeasure μ]
    (Ω : Set (EucSpace d)) (c : ℝ) : Statement.IsMuSuperharmonicOn μ Ω (fun _ => (c : EReal)) :=
  MuHarmonic.isMuSuperharmonicOn_const μ Ω c

/-- Sanity (`IsMuHarmonicOn`): a function `μ`-harmonic on `ℝ^d` is `μ`-harmonic on every set. -/
theorem isMuHarmonicOn_of_univ {d : ℕ} {μ : Measure (EucSpace d)} {u : EucSpace d → ℝ}
    (h : Statement.IsMuHarmonicOn μ Set.univ u) (Ω : Set (EucSpace d)) : Statement.IsMuHarmonicOn μ Ω u :=
  MuHarmonic.isMuHarmonicOn_of_univ h Ω

/-! ### The exercises -/

/-- `x.muminimum`. -/
theorem x_muminimum : Statement.x_muminimum := fun d hd μ hμ hK h0 Ω hbdd hΩ u hu hlsc hne => by
  haveI := hμ
  exact MuHarmonic.muMinimum hd hK h0 hbdd hΩ hu.1 hu.2.2 hlsc hne

/-- `x.mu-harmonic-quadratics`. -/
theorem x_mu_harmonic_quadratics : Statement.x_mu_harmonic_quadratics := fun d _ μ hμ hK hr hs => by
  haveI := hμ
  refine ⟨fun i => ⟨(by fun_prop : Continuous fun x : EucSpace d => x i).continuousOn,
    fun x _ r _ _ => MuHarmonic.integral_coord_add_smul hK (hr i) x r⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · exact ⟨(by fun_prop : Continuous fun x : EucSpace d => x i * x j).continuousOn,
      fun x _ r _ _ => MuHarmonic.integral_coord_mul_coord_add_smul hK (hr i) (hr j) hij x r⟩
  · exact ⟨(by fun_prop : Continuous fun x : EucSpace d => x i ^ 2 - x j ^ 2).continuousOn,
      fun x _ r _ _ => MuHarmonic.integral_sq_sub_sq_add_smul hK (hr i) (hr j) (hs i j hij) x r⟩

/-- `x.square-mu-harmonic`. -/
theorem x_square_mu_harmonic : Statement.x_square_mu_harmonic := by
  unfold Statement.x_square_mu_harmonic
  intro μ
  refine ⟨fun p hp hΔ => ⟨?_, fun x _ r _ _ => ?_⟩, ⟨?_, fun x _ r _ _ => ?_⟩, fun h => ?_⟩
  · exact ((MvPolynomial.continuous_eval p).comp
      (continuous_pi fun i => (by fun_prop : Continuous fun x : EucSpace 2 => x i))).continuousOn
  · exact MuHarmonic.integral_square_eval_of_harmonic x r p hp hΔ
  · exact (by fun_prop : Continuous fun x : EucSpace 2 => x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3).continuousOn
  · exact MuHarmonic.integral_square_cube_mul_sub x r
  · exact MuHarmonic.integral_square_re_pow_four_ne
      (h.2 0 (Set.mem_univ _) 1 one_pos fun _ _ => Set.mem_univ _)

/-- `x.mu-convolution`. -/
theorem x_mu_convolution : Statement.x_mu_convolution := fun d _ μ hμ hK h hh => by
  haveI := hμ
  exact ⟨hh.1, fun x _ r hr _ => MuHarmonic.integral_conv_eq hK (continuousOn_univ.1 hh.1)
    (fun x r hr => hh.2 x (Set.mem_univ x) r hr fun _ _ => Set.mem_univ _) x hr⟩

/-- `x.mu-stopping-time`. -/
theorem x_mu_stopping_time : Statement.x_mu_stopping_time.{u} :=
  fun d _ μ hμ hK S _ P hP X hX hX0 hind hlaw T hT ⟨N, hN⟩ h hh => by
    haveI := hμ
    haveI := hP
    exact ⟨hh.1, fun x _ r hr _ => MuHarmonic.integral_map_stopped_walk hK hX hX0 hind hlaw
      (continuousOn_univ.1 hh.1) (fun x r hr => hh.2 x (Set.mem_univ x) r hr fun _ _ => Set.mem_univ _)
      x hr hT hN⟩

end LaplacianGrowth.Book
