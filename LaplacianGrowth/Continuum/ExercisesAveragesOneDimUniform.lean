import LaplacianGrowth.Continuum.ExercisesAveragesOneDim
import LaplacianGrowth.Continuum.DiscontinuousExample
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening

/-!
# In one dimension the ball averages of a lower semicontinuous superharmonic function converge uniformly

For Exercise `x.uniform-local-averages` (b), `d = 1`, of `chapter-continuous-potential-theory.tex` (book pin `65beea4`,
chapter line 2553; solution in `chapter-solutions.tex`, lines 902-912): "`u` is continuous by the proof of Exercise
`x.superharmonicinonedimension`, which works on every interval contained in `Ω`" (solution of that exercise, lines
1251-1264: `u` lies above its chords, `ExercisesAveragesOneDim.chord_le`; it is finite everywhere; a finite concave
function is continuous). "If `L ⊂ Ω` is compact, then for `x ∈ L` and all sufficiently small `r`,
`|Avg_r u(x) - u(x)| ≤ sup_{|y - x| < r} |u(y) - u(x)|`, and by uniform continuity of `u` on a compact neighbourhood of
`L`, the right side tends to zero uniformly in `x ∈ L`."
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

variable {Ω : Set (EucSpace 1)} {u : EucSpace 1 → EReal}

/-- Solution of `x.superharmonicinonedimension`, lines 1259-1263: "By local integrability, `u` is finite almost
everywhere. So if `u(x₀) = +∞` at some point `x₀`, we can choose `x₀ < z < y` with `u` finite at `z` and `y`, and
concavity applied to `z` (a strict convex combination of `x₀` and `y`) would give `u(z) = +∞`. Thus `u` is finite
everywhere." FILL: `y` and `z` are found in nonempty open sets, which have positive measure. -/
theorem ne_top_of_superharmonic (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u) (hlsc : LowerSemicontinuousOn u Ω)
    {x₀ : EucSpace 1} (hx₀ : x₀ ∈ Ω) : u x₀ ≠ ⊤ := by
  obtain ⟨W, hW, ⟨hfin, -⟩, -⟩ := hu.2 x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hW (hΩ.mem_nhds hx₀))
  have hcoord : Continuous fun x : EucSpace 1 => x 0 := by fun_prop
  have hclΩ : closedBall x₀ (R / 2) ⊆ Ω := fun x hx =>
    (hball ((closedBall_subset_ball (by linarith : R / 2 < R)) hx)).2
  have key : ∀ S : Set (EucSpace 1), IsOpen S → S.Nonempty → S ⊆ W → ∃ y ∈ S, u y ≠ ⊤ := by
    intro S hS hne hSW
    by_contra h
    push Not at h
    have hnull : volume.restrict W {y | ¬ (u y ≠ ⊤ ∧ u y ≠ ⊥)} = 0 := ae_iff.1 hfin
    have hsub : S ⊆ {y | ¬ (u y ≠ ⊤ ∧ u y ≠ ⊥)} := fun y hy h' => h'.1 (h y hy)
    have h1 : volume.restrict W S = 0 := measure_mono_null hsub hnull
    rw [Measure.restrict_apply hS.measurableSet, inter_eq_left.2 hSW] at h1
    exact (hS.measure_pos volume hne).ne' h1
  have hS1 : IsOpen {x : EucSpace 1 | x₀ 0 < x 0 ∧ x 0 < x₀ 0 + R / 2} :=
    (isOpen_lt continuous_const hcoord).inter (isOpen_lt hcoord continuous_const)
  obtain ⟨y, ⟨hy1, hy2⟩, hyfin⟩ := key _ hS1
    ⟨line (x₀ 0 + R / 4), by
      rw [mem_setOf_eq, line_apply]
      constructor <;> linarith⟩
    (fun x hx => (hball (by
      rw [mem_ball, dist_eq_abs_coord, abs_lt]
      constructor <;> linarith [hx.1, hx.2])).1)
  have hS2 : IsOpen {x : EucSpace 1 | x₀ 0 < x 0 ∧ x 0 < y 0} :=
    (isOpen_lt continuous_const hcoord).inter (isOpen_lt hcoord continuous_const)
  obtain ⟨z, ⟨hz1, hz2⟩, hzfin⟩ := key _ hS2
    ⟨line ((x₀ 0 + y 0) / 2), by
      rw [mem_setOf_eq, line_apply]
      constructor <;> linarith⟩
    (fun x hx => (hball (by
      rw [mem_ball, dist_eq_abs_coord, abs_lt]
      constructor <;> linarith [hx.1, hx.2])).1)
  have hyΩ : y ∈ Ω := hclΩ (by
    rw [mem_closedBall, dist_eq_abs_coord, abs_le]
    constructor <;> linarith)
  have hzΩ : z ∈ Ω := hclΩ (by
    rw [mem_closedBall, dist_eq_abs_coord, abs_le]
    constructor <;> linarith)
  intro htop
  have hL : y 0 - x₀ 0 ≠ 0 := by linarith
  have hs : 0 < (y 0 - z 0) / (y 0 - x₀ 0) := div_pos (by linarith) (by linarith)
  have ht : 0 ≤ (z 0 - x₀ 0) / (y 0 - x₀ 0) := div_nonneg (by linarith) (by linarith)
  have hst : (y 0 - z 0) / (y 0 - x₀ 0) + (z 0 - x₀ 0) / (y 0 - x₀ 0) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hL]
    ring
  have hpt : (y 0 - z 0) / (y 0 - x₀ 0) * x₀ 0 + (z 0 - x₀ 0) / (y 0 - x₀ 0) * y 0 = z 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hL]
    ring
  have hG : u z = (((u z).toReal : ℝ) : EReal) := (EReal.coe_toReal hzfin (hu.1 z hzΩ)).symm
  have hA : ∀ M : ℝ, (M : EReal) ≤ u (line (x₀ 0)) := fun M => by
    rw [line_coord, htop]
    exact le_top
  have hB : (((u y).toReal : ℝ) : EReal) ≤ u (line (y 0)) := by
    rw [line_coord]
    exact (EReal.coe_toReal hyfin (hu.1 y hyΩ)).le
  have h := chord_le hu hlsc hclΩ (a := x₀ 0) (b := y 0) (by linarith [hy1]) (by
      rw [sub_self, abs_zero]
      linarith) (by
      rw [abs_le]
      constructor <;> linarith)
    (hA (((u z).toReal - (z 0 - x₀ 0) / (y 0 - x₀ 0) * (u y).toReal) / ((y 0 - z 0) / (y 0 - x₀ 0)) + 1)) hB
    hs.le ht hst
  rw [hpt, line_coord, hG, EReal.coe_le_coe_iff, mul_add, mul_one, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hs.ne'] at h
  have e : ((((u z).toReal : ℝ) : EReal)).toReal = (u z).toReal := EReal.toReal_coe _
  linarith

/-- Solution of `x.superharmonicinonedimension`, lines 1256-1257 and 1262-1264: `u` lies above its chords, so it is
concave; being finite everywhere it is continuous, "since every finite concave function on `ℝ` is continuous"
(Mathlib's `ConcaveOn.continuousOn`). Here on the interval `(x₀ - R/2, x₀ + R/2)` with `𝔹(x₀, R) ⊂ Ω`. -/
theorem continuousAt_toReal_of_superharmonic (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u)
    (hlsc : LowerSemicontinuousOn u Ω) {x₀ : EucSpace 1} (hx₀ : x₀ ∈ Ω) :
    ContinuousAt (fun x => (u x).toReal) x₀ := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hx₀)
  have hclΩ : closedBall x₀ (R / 2) ⊆ Ω := (closedBall_subset_ball (by linarith : R / 2 < R)).trans hball
  have hmem : ∀ t : ℝ, t ∈ Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2) → |t - x₀ 0| ≤ R / 2 := fun t ht => by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hfin : ∀ t : ℝ, t ∈ Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2) →
      u (line t) = (((u (line t)).toReal : ℝ) : EReal) := fun t ht => by
    have htΩ : line t ∈ Ω := hclΩ (by
      rw [mem_closedBall, dist_eq_abs_coord, line_apply]
      exact hmem t ht)
    exact (EReal.coe_toReal (ne_top_of_superharmonic hΩ hu hlsc htΩ) (hu.1 _ htΩ)).symm
  have hconc : ConcaveOn ℝ (Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2)) (fun t : ℝ => (u (line t)).toReal) := by
    refine ⟨convex_Ioo _ _, fun a ha b hb s t hs ht hst => ?_⟩
    by_cases hab : a = b
    · subst hab
      rw [← add_smul, ← add_smul, hst, one_smul, one_smul]
    · have hmid : s * a + t * b ∈ Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2) := by
        have := (convex_Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2)) ha hb hs ht hst
        simpa only [smul_eq_mul] using this
      have h := chord_le hu hlsc hclΩ hab (hmem a ha) (hmem b hb) (hfin a ha).ge (hfin b hb).ge hs ht hst
      rw [hfin _ hmid, EReal.coe_le_coe_iff] at h
      simp only [smul_eq_mul]
      exact h
  have hcont : ContinuousAt (fun t : ℝ => (u (line t)).toReal) (x₀ 0) :=
    (hconc.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hcoord : ContinuousAt (fun x : EucSpace 1 => x 0) x₀ :=
    (by fun_prop : Continuous fun x : EucSpace 1 => x 0).continuousAt
  have hfun : (fun x : EucSpace 1 => (u x).toReal) = (fun t : ℝ => (u (line t)).toReal) ∘ fun x => x 0 := by
    funext x
    show (u x).toReal = (u (line (x 0))).toReal
    rw [line_coord]
  rw [hfun]
  exact ContinuousAt.comp_of_eq hcont hcoord rfl

/-- `x.uniform-local-averages` (b), `d = 1` (solution lines 902-912): for `u` superharmonic and lower semicontinuous
on an open set `Ω ⊂ ℝ¹`, the ball averages converge to `u` uniformly on compact subsets of `Ω`. For a compact `K ⊂ Ω`
take a compact neighbourhood `K_δ ⊂ Ω` of `K`; `u` is uniformly continuous there, and for `x ∈ K` and small `r` the
average over `𝔹(x, r)` of a function within `ε` of `u(x)` is within `ε` of `u(x)`. -/
theorem ballAvg_tendsto_of_superharmonic (hΩ : IsOpen Ω) (hu : IsSuperharmonicOn Ω u)
    (hlsc : LowerSemicontinuousOn u Ω) :
    ∀ K : Set (EucSpace 1), K ⊆ Ω → IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ K,
        u x - (ε : EReal) ≤ ((eBallAvg u x r : ℝ) : EReal) ∧ ((eBallAvg u x r : ℝ) : EReal) ≤ u x + (ε : EReal) := by
  intro K hKΩ hK ε hε
  have hw : ContinuousOn (fun x => (u x).toReal) Ω := fun x hx =>
    (continuousAt_toReal_of_superharmonic hΩ hu hlsc hx).continuousWithinAt
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hunif : UniformContinuousOn (fun x => (u x).toReal) (cthickening δ₀ K) :=
    hK.cthickening.uniformContinuousOn_of_continuous (hw.mono hthick)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun r hr hrδ x hx => ?_⟩
  have hr0 : r < δ₀ := hrδ.trans_le (min_le_left _ _)
  have hr1 : r < δ₁ := hrδ.trans_le (min_le_right _ _)
  have hcl : closedBall x r ⊆ cthickening δ₀ K := fun y hy =>
    mem_cthickening_of_dist_le y x δ₀ K hx ((mem_closedBall.1 hy).trans hr0.le)
  have hxK' : x ∈ cthickening δ₀ K := self_subset_cthickening K hx
  have hint : IntegrableOn (fun y => (u y).toReal) (ball x r) :=
    ((hw.mono (hcl.trans hthick)).integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hnear : ∀ y ∈ ball x r, |(u x).toReal - (u y).toReal| < ε := fun y hy => by
    have h := huc x hxK' y (hcl (ball_subset_closedBall hy)) (by
      rw [dist_comm]
      exact (mem_ball.1 hy).trans hr1)
    rwa [Real.dist_eq] at h
  have hfinB : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hposB : volume (ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hlo := DiscontinuousExample.setAverage_mono_ae (f := fun _ => (u x).toReal - ε)
    (g := fun y => (u y).toReal) (integrableOn_const hfinB) hint
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
      have := abs_lt.1 (hnear y hy)
      linarith [this.1, this.2])
  have hhi := DiscontinuousExample.setAverage_mono_ae (f := fun y => (u y).toReal)
    (g := fun _ => (u x).toReal + ε) hint (integrableOn_const hfinB)
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy => by
      have := abs_lt.1 (hnear y hy)
      linarith [this.1, this.2])
  rw [setAverage_const hposB hfinB] at hlo hhi
  have hux : u x = (((u x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (ne_top_of_superharmonic hΩ hu hlsc (hKΩ hx)) (hu.1 x (hKΩ hx))).symm
  have hgoal : (((u x).toReal : ℝ) : EReal) - (ε : EReal) ≤ ((eBallAvg u x r : ℝ) : EReal) ∧
      ((eBallAvg u x r : ℝ) : EReal) ≤ (((u x).toReal : ℝ) : EReal) + (ε : EReal) := by
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨hlo, hhi⟩
  rw [← hux] at hgoal
  exact hgoal

end LaplacianGrowth.Continuum.ExercisesAverages
