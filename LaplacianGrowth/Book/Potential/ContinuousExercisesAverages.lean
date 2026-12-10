import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesAverages
import LaplacianGrowth.Continuum.ExercisesAveragesSequence
import LaplacianGrowth.Continuum.ExercisesAveragesLocal
import LaplacianGrowth.Continuum.ExercisesAveragesSmooth
import LaplacianGrowth.Continuum.ExercisesAveragesPoissonMeanBall

/-!
# `chapter-continuous-potential-theory.tex`: exercises on averages and approximation of superharmonic functions

Sanity lemmas for the notions `eSphereAvg`, `convexityRadius`, `EConvexOn`, `BallAvgTendstoLocallyUniformly` and
`innerSet` of `LaplacianGrowth/Book/Statements/ContinuousPotentialExercisesAverages.lean`, and the Book statements
`x.sequenceinf`, `x.uniform-local-averages`, `x.supersmoothapprox` and `x.mvt-without-green`, proved from the library
(`LaplacianGrowth.Continuum.ExercisesAveragesSequence`, `...Local` (with `...Point`, `...Uniform`,
`...OneDimUniform`), `...Smooth`, `...PoissonMean`, `...PoissonMeanBall`).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### Sanity lemmas (the library lemmas of `LaplacianGrowth.Continuum.ExercisesAveragesLocal`, for the named notions) -/

/-- Sanity (`eSphereAvg`): the spherical average of the zero function is `0`. -/
theorem eSphereAvg_zero {d : ℕ} (x : EucSpace d) (r : ℝ) :
    Statement.eSphereAvg (fun _ : EucSpace d => (0 : EReal)) x r = 0 :=
  ExercisesAverages.eSphereAvg_zero x r

/-- Sanity (`convexityRadius`): `r(t) = t` for `d = 1`. -/
theorem convexityRadius_one (t : ℝ) : Statement.convexityRadius 1 t = t :=
  ExercisesAverages.convexityRadius_one t

/-- Sanity (`convexityRadius`): `r(t) = e^t` for `d = 2`. -/
theorem convexityRadius_two (t : ℝ) : Statement.convexityRadius 2 t = Real.exp t :=
  ExercisesAverages.convexityRadius_two t

/-- Sanity (`EConvexOn`): a real constant is convex on every set. -/
theorem eConvexOn_const (I : Set ℝ) (c : ℝ) : Statement.EConvexOn I (fun _ => (c : EReal)) :=
  ExercisesAverages.eConvexOn_const I c

/-- Sanity (`BallAvgTendstoLocallyUniformly`): the ball averages of a real constant converge to it uniformly on compact
sets. -/
theorem ballAvgTendstoLocallyUniformly_const {d : ℕ} (Ω : Set (EucSpace d)) (c : ℝ) :
    Statement.BallAvgTendstoLocallyUniformly Ω (fun _ => (c : EReal)) :=
  ExercisesAverages.ballAvgTendstoLocallyUniformly_const Ω c

/-- Sanity (`innerSet`): `Ω_ε = ℝ^d` for `Ω = ℝ^d`. -/
theorem innerSet_univ {d : ℕ} (ε : ℝ) : Statement.innerSet (Set.univ : Set (EucSpace d)) ε = Set.univ :=
  ExercisesAverages.innerSet_univ ε

/-! ### The exercises -/

/-- `x.sequenceinf`. -/
theorem x_sequenceinf : Statement.x_sequenceinf := fun d hd =>
  ⟨Metric.ball 0 1, fun _ => 0, ExercisesAverages.seqU d, Metric.isBounded_ball, Metric.isOpen_ball,
    ⟨0, fun z _ => by simp⟩,
    fun n => ⟨(ExercisesAverages.continuous_seqU hd n).continuousOn, ExercisesAverages.isSuperharmonicOn_seqU hd n,
      fun z hz => ExercisesAverages.zero_le_liminf_seqU hd n hz⟩,
    fun x hx => ExercisesAverages.bddBelow_range_seqU hd (mem_ball_zero_iff.1 hx).le,
    fun h => ExercisesAverages.not_continuousAt_iInf_seqU hd
      (h.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)))⟩

/-- `x.uniform-local-averages` (`ExercisesAverages.uniform_local_averages`). -/
theorem x_uniform_local_averages : Statement.x_uniform_local_averages :=
  ExercisesAverages.uniform_local_averages

/-- `x.supersmoothapprox`: `u_n` is the mollification of `u` at scale `1/(n+1)`. -/
theorem x_supersmoothapprox : Statement.x_supersmoothapprox := by
  intro d hd Ω hΩ u hu
  refine ⟨fun n x => ExercisesAverages.mollify d (1 / ((n : ℝ) + 1)) (ExercisesAverages.zeroExt Ω u) x,
    fun n => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x hx =>
      (ExercisesAverages.contDiffAt_mollify_zeroExt hΩ hu Nat.one_div_pos_of_nat hx.2).contDiffWithinAt
  · exact ⟨fun _ _ => EReal.coe_ne_bot _, fun x hx =>
      ExercisesAverages.isSuperharmonicAt_mollify hd hΩ hu Nat.one_div_pos_of_nat hx.2⟩
  · exact fun x hx => ExercisesAverages.mollify_le_self hd hΩ hu Nat.one_div_pos_of_nat hx.2
  · exact ExercisesAverages.ae_tendsto_mollify hd hΩ hu
  · exact fun w huw hw K hKΩ hK => ExercisesAverages.tendstoUniformlyOn_mollify hΩ hu huw hw hKΩ hK

/-- `x.mvt-without-green` (solution lines 778-805): (a) is `PoissonMean.mvt_part_a` (lines 779-794), (b) on `B` is
`PoissonMean.mvt_part_b` (lines 796-802), and the mean value inequality on every ball `𝔹̄(x, r) ⊂ Ω` is
`PoissonMean.sphereAvg_le_of_closedBall_subset` (line 803, translation and scaling). The connectedness and the
boundedness of `Ω` are not used. -/
theorem x_mvt_without_green : Statement.x_mvt_without_green := by
  intro d hd Ω hΩ _ _ u hu hΔ
  refine ⟨fun x r hr hsub => ExercisesAverages.PoissonMean.sphereAvg_le_of_closedBall_subset hd hΩ hu hΔ hr hsub,
    fun hB w hwB hwS => ⟨ExercisesAverages.PoissonMean.mvt_part_a hd (hu.continuousOn.mono hB) hwB hwS,
      ExercisesAverages.PoissonMean.mvt_part_b hd (hu.mono (Metric.ball_subset_closedBall.trans hB))
        (fun x hx => hΔ x (hB (Metric.ball_subset_closedBall hx))) (hu.continuousOn.mono hB) hwB hwS⟩⟩

end LaplacianGrowth.Book
