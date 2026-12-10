import LaplacianGrowth.Continuum.Basic

/-!
# The function equal to `1` at the origin and `0` elsewhere

For Exercise `x.uniform-local-averages` (a) of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter
line 2553; solution in `chapter-solutions.tex`, lines 888-891): the function `u(0) = 1`, `u(x) = 0` for `x ≠ 0` is
superharmonic on `ℝ^d` (`d ≥ 1`), every ball average of `u` vanishes, and `Avg_r u(0) = 0` does not tend to `u(0) = 1`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Continuum.ExercisesAverages

variable {d : ℕ}

/-- The function of solution line 889: `u(0) = 1` and `u(x) = 0` for `x ≠ 0`. -/
noncomputable def pointFn (d : ℕ) (x : EucSpace d) : EReal := ((if x = 0 then (1 : ℝ) else 0 : ℝ) : EReal)

theorem pointFn_zero (d : ℕ) : pointFn d 0 = ((1 : ℝ) : EReal) := by
  rw [pointFn, if_pos rfl]

/-- Solution line 890 ("a point has Lebesgue measure zero"): `u = 0` almost everywhere, for `d ≥ 1`. -/
theorem ae_toReal_pointFn_eq_zero (hd : 1 ≤ d) : ∀ᵐ y : EucSpace d, (pointFn d y).toReal = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  haveI : Nontrivial (EucSpace (n + 1)) := ⟨⟨0, EuclideanSpace.single 0 1, fun h => by
    have h1 := congrArg (fun v : EucSpace (n + 1) => v 0) h
    simp at h1⟩⟩
  have h0 : ({0}ᶜ : Set (EucSpace (n + 1))) ∈ ae (volume : Measure (EucSpace (n + 1))) :=
    compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [h0] with y hy
  have hy0 : y ≠ 0 := hy
  rw [pointFn, if_neg hy0, EReal.toReal_coe]

/-- Solution line 890: "every ball average of `u` vanishes". -/
theorem eBallAvg_pointFn (hd : 1 ≤ d) (x : EucSpace d) (r : ℝ) : eBallAvg (pointFn d) x r = 0 := by
  have h : (fun y => (pointFn d y).toReal) =ᵐ[volume.restrict (Metric.ball x r)] fun _ => (0 : ℝ) :=
    ae_restrict_of_ae (ae_toReal_pointFn_eq_zero hd)
  unfold eBallAvg
  rw [average_congr h, average_zero]

/-- Solution lines 890-891: "so `u` is superharmonic". -/
theorem isSuperharmonicOn_pointFn (hd : 1 ≤ d) : IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (pointFn d) := by
  refine ⟨fun x _ => EReal.coe_ne_bot _, fun x _ => ⟨Set.univ, Filter.univ_mem, ⟨?_, ?_⟩, fun y r _ _ => ?_⟩⟩
  · exact Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · exact Integrable.congr (integrable_zero _ _ _)
      ((ae_restrict_of_ae (ae_toReal_pointFn_eq_zero hd)).mono fun y hy => hy.symm)
  · rw [eBallAvg_pointFn hd, pointFn]
    refine EReal.coe_le_coe_iff.2 ?_
    split_ifs
    · exact zero_le_one
    · exact le_rfl

/-- Solution line 891: "but `Avg_r u(0) = 0` for every `r > 0`", so `u(0) - 1/2 ≤ Avg_r u(0)` fails for every `r`. -/
theorem not_pointFn_sub_le_eBallAvg (hd : 1 ≤ d) (r : ℝ) :
    ¬ pointFn d 0 - (((1 / 2 : ℝ) : ℝ) : EReal) ≤ ((eBallAvg (pointFn d) 0 r : ℝ) : EReal) := by
  rw [eBallAvg_pointFn hd, pointFn_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  norm_num

end LaplacianGrowth.Continuum.ExercisesAverages
