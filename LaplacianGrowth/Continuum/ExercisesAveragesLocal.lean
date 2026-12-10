import LaplacianGrowth.Continuum.ExercisesAveragesPoint
import LaplacianGrowth.Continuum.ExercisesAveragesUniform
import LaplacianGrowth.Continuum.ExercisesAveragesOneDimUniform

/-!
# `x.uniform-local-averages`, and the sanity lemmas of the notions of the exercises on averages

The exercise `x.uniform-local-averages` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter
line 2553) as one theorem, from `ExercisesAveragesPoint` (part (a)), `ExercisesAveragesUniform` (part (b), `d ≥ 2`) and
`ExercisesAveragesOneDimUniform` (part (b), `d = 1`). The statement is the frozen statement
`Statement.x_uniform_local_averages` with `BallAvgTendstoLocallyUniformly` unfolded.

The sanity lemmas of the notions `eSphereAvg`, `convexityRadius`, `EConvexOn`, `BallAvgTendstoLocallyUniformly` and
`innerSet` of `Book/Statements/ContinuousPotentialExercisesAverages.lean`, each stated with the notion unfolded; the Book
file `Book/Potential/ContinuousExercisesAverages.lean` restates them for the named notions.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesAverages

/-! ### Sanity lemmas -/

/-- Sanity (`eSphereAvg`): the spherical average of the zero function is `0`. -/
theorem eSphereAvg_zero {d : ℕ} (x : EucSpace d) (r : ℝ) :
    (((∫⁻ y, ((fun _ : EucSpace d => (0 : EReal)) (x + r • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) /
          unitSphereMeasure d Set.univ : ℝ≥0∞) : EReal) -
      (((∫⁻ y, (-(fun _ : EucSpace d => (0 : EReal)) (x + r • (y : EucSpace d))).toENNReal
          ∂unitSphereMeasure d) / unitSphereMeasure d Set.univ : ℝ≥0∞) : EReal) = 0 := by
  simp

/-- Sanity (`convexityRadius`): `r(t) = t` for `d = 1`. -/
theorem convexityRadius_one (t : ℝ) :
    (if (1 : ℕ) = 1 then t else if (1 : ℕ) = 2 then Real.exp t else t ^ (-(1 : ℝ) / (((1 : ℕ) : ℝ) - 2))) = t := by
  simp

/-- Sanity (`convexityRadius`): `r(t) = e^t` for `d = 2`. -/
theorem convexityRadius_two (t : ℝ) :
    (if (2 : ℕ) = 1 then t else if (2 : ℕ) = 2 then Real.exp t else t ^ (-(1 : ℝ) / (((2 : ℕ) : ℝ) - 2))) =
      Real.exp t := by
  simp

/-- Sanity (`EConvexOn`): a real constant is convex on every set. -/
theorem eConvexOn_const (I : Set ℝ) (c : ℝ) :
    ∀ s ∈ I, ∀ t ∈ I, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (fun _ : ℝ => (c : EReal)) (a * s + b * t) ≤
        (a : EReal) * (fun _ : ℝ => (c : EReal)) s + (b : EReal) * (fun _ : ℝ => (c : EReal)) t := by
  intro s _ t _ a b _ _ hab
  show ((c : ℝ) : EReal) ≤ (a : EReal) * (c : EReal) + (b : EReal) * (c : EReal)
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← add_mul, hab, one_mul]

/-- Sanity (`BallAvgTendstoLocallyUniformly`): the ball averages of a real constant converge to it uniformly on compact
sets. -/
theorem ballAvgTendstoLocallyUniformly_const {d : ℕ} (Ω : Set (EucSpace d)) (c : ℝ) :
    ∀ K : Set (EucSpace d), K ⊆ Ω → IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ x ∈ K, (fun _ : EucSpace d => (c : EReal)) x - (ε : EReal) ≤
          (eBallAvg (fun _ : EucSpace d => (c : EReal)) x r : EReal) ∧
        (eBallAvg (fun _ : EucSpace d => (c : EReal)) x r : EReal) ≤
          (fun _ : EucSpace d => (c : EReal)) x + (ε : EReal) := by
  intro K _ _ ε hε
  refine ⟨1, one_pos, fun r hr _ x _ => ?_⟩
  rw [eBallAvg_const c x hr]
  show ((c : ℝ) : EReal) - (ε : EReal) ≤ ((c : ℝ) : EReal) ∧ ((c : ℝ) : EReal) ≤ ((c : ℝ) : EReal) + (ε : EReal)
  rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨by linarith, by linarith⟩

/-- Sanity (`innerSet`): `Ω_ε = ℝ^d` for `Ω = ℝ^d`. -/
theorem innerSet_univ {d : ℕ} (ε : ℝ) :
    {x | x ∈ (Set.univ : Set (EucSpace d)) ∧ Metric.closedBall x ε ⊆ Set.univ} = Set.univ := by
  ext x
  simp

/-! ### The exercise -/

/-- `x.uniform-local-averages`: parts (a), (b) for `d ≥ 2` and (b) for `d = 1`, from the library examples. -/
theorem uniform_local_averages :
    (∀ d : ℕ, 1 ≤ d → ¬ ∀ (Ω : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
      (∀ x ∈ Ω, u x ≠ ⊤) → ∀ K : Set (EucSpace d), K ⊆ Ω → IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ K,
          u x - (ε : EReal) ≤ (eBallAvg u x r : EReal) ∧ (eBallAvg u x r : EReal) ≤ u x + (ε : EReal)) ∧
    (∀ d : ℕ, 2 ≤ d → ¬ ∀ (Ω : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
      (∀ x ∈ Ω, u x ≠ ⊤) → LowerSemicontinuousOn u Ω → ∀ K : Set (EucSpace d), K ⊆ Ω → IsCompact K →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ K,
          u x - (ε : EReal) ≤ (eBallAvg u x r : EReal) ∧ (eBallAvg u x r : EReal) ≤ u x + (ε : EReal)) ∧
    ∀ (Ω : Set (EucSpace 1)) (u : EucSpace 1 → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
      LowerSemicontinuousOn u Ω → ∀ K : Set (EucSpace 1), K ⊆ Ω → IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ K,
          u x - (ε : EReal) ≤ (eBallAvg u x r : EReal) ∧ (eBallAvg u x r : EReal) ≤ u x + (ε : EReal) := by
  refine ⟨fun d hd H => ?_, fun d hd H => ?_, fun Ω u hΩ hu hlsc => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := H Set.univ (pointFn d) isOpen_univ
      (isSuperharmonicOn_pointFn hd) (fun x _ => by simp [pointFn]) {0} (Set.subset_univ _) isCompact_singleton (1 / 2)
      (by norm_num)
    exact not_pointFn_sub_le_eBallAvg hd (δ / 2)
      (h (δ / 2) (half_pos hδ) (half_lt_self hδ) 0 (Set.mem_singleton 0)).1
  · obtain ⟨u, hu, hlsc, hnot⟩ := exists_lsc_superharmonic_not_uniform hd
    exact hnot (H Set.univ (fun x => (u x : EReal)) isOpen_univ hu (fun _ _ => EReal.coe_ne_top _)
      (hlsc.lowerSemicontinuousOn _))
  · exact ballAvg_tendsto_of_superharmonic hΩ hu hlsc

end LaplacianGrowth.Continuum.ExercisesAverages
