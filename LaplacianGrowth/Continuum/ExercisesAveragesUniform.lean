import LaplacianGrowth.Continuum.ExercisesAveragesLsc
import LaplacianGrowth.Continuum.BallAverageContinuous

/-!
# The ball averages of the function of Example `E.discontinuous` do not converge uniformly

For Exercise `x.uniform-local-averages` (b), `d ≥ 2`, of `chapter-continuous-potential-theory.tex` (book pin
`65beea4`, chapter line 2553; solution in `chapter-solutions.tex`, lines 893-900): the function `u` of Example
`E.discontinuous` is superharmonic and lower semicontinuous; "each average `Avg_r u` is continuous by the remark after
Definition `d.ballaverage`, so a locally uniform limit of these averages would be continuous, whereas `u` is
discontinuous at `0`".
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

open DiscontinuousExample

variable {d : ℕ}

/-- Solution lines 897-900: if the averages `Avg_r u` of the function `u` of Example `E.discontinuous` converged to
`u` uniformly on `𝔹̄(0, 1)` as `r ↓ 0`, then `u`, a uniform limit there of the continuous functions `Avg_{1/(k+1)} u`
(the remark after `d.ballaverage`, `BallAverageContinuous.continuousOn_setAverage_ball`), would be continuous at `0`. -/
theorem not_uniform_exampleU {y : ℕ → EucSpace d} {m : ℕ → ℝ} (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0)
    (hyt : Tendsto y atTop (𝓝 0)) (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n))
    (hlt : ∑' n, m n * contGreen d (y n) < 1) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ closedBall (0 : EucSpace d) 1,
      exampleU d y m x - ε ≤ ⨍ z in ball x r, exampleU d y m z ∧
        ⨍ z in ball x r, exampleU d y m z ≤ exampleU d y m x + ε := by
  intro H
  have hsup := isSuperharmonicOn_exampleU hd hy0 hyt hm hs
  have hloc : LocallyIntegrableOn (exampleU d y m) univ := fun x _ => by
    obtain ⟨W, hW, ⟨-, hint⟩, -⟩ := hsup.2 x (mem_univ x)
    rw [nhdsWithin_univ]
    exact ⟨W, hW, by simpa only [EReal.toReal_coe] using hint⟩
  have hA : ∀ k : ℕ, Continuous (fun x => ⨍ z in ball x (1 / ((k : ℝ) + 1)), exampleU d y m z) := fun k => by
    have h := BallAverageContinuous.continuousOn_setAverage_ball (by omega : 1 ≤ d) isOpen_univ hloc
      (r := 1 / ((k : ℝ) + 1)) (by positivity)
    exact continuousOn_univ.1 (h.mono fun x _ => ⟨mem_univ x, subset_univ _⟩)
  have hunif : TendstoUniformlyOn (fun (k : ℕ) x => ⨍ z in ball x (1 / ((k : ℝ) + 1)), exampleU d y m z)
      (exampleU d y m) atTop (closedBall (0 : EucSpace d) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := H (ε / 2) (half_pos hε)
    have hr : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
    filter_upwards [hr] with k hk x hx
    obtain ⟨h1, h2⟩ := hH _ (by positivity) hk x hx
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hc : ContinuousOn (exampleU d y m) (closedBall (0 : EucSpace d) 1) :=
    hunif.continuousOn (Frequently.of_forall fun k => (hA k).continuousOn)
  exact not_continuousAt_exampleU hy0 hyt hlt (hc.continuousAt (closedBall_mem_nhds 0 one_pos))

/-- `x.uniform-local-averages` (b), `d ≥ 2` (solution lines 893-900): there is a real function `u` on `ℝ^d`,
superharmonic and lower semicontinuous, whose ball averages do not converge to `u` uniformly on compact sets (the
function of Example `E.discontinuous`, with the points and weights of `exists_points`, `exists_weights`). -/
theorem exists_lsc_superharmonic_not_uniform (hd : 2 ≤ d) : ∃ u : EucSpace d → ℝ,
    IsSuperharmonicOn (univ : Set (EucSpace d)) (fun x => (u x : EReal)) ∧
    LowerSemicontinuous (fun x => (u x : EReal)) ∧
    ¬ ∀ K : Set (EucSpace d), K ⊆ univ → IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → r < δ → ∀ x ∈ K,
        (u x : EReal) - (ε : EReal) ≤ ((eBallAvg (fun z => (u z : EReal)) x r : ℝ) : EReal) ∧
          ((eBallAvg (fun z => (u z : EReal)) x r : ℝ) : EReal) ≤ (u x : EReal) + (ε : EReal) := by
  obtain ⟨y, hy0, hyt⟩ := exists_points (d := d) (by omega)
  obtain ⟨m, hm, hs, hlt⟩ := exists_weights y
  refine ⟨exampleU d y m, isSuperharmonicOn_exampleU hd hy0 hyt hm hs,
    continuous_coe_real_ereal.comp_lowerSemicontinuous (lowerSemicontinuous_exampleU hd hy0 hyt hm hs)
      EReal.coe_strictMono.monotone,
    fun H => not_uniform_exampleU hd hy0 hyt hm hs hlt fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := H (closedBall 0 1) (subset_univ _) (isCompact_closedBall 0 1) ε hε
  refine ⟨δ, hδ, fun r hr hrδ x hx => ?_⟩
  have h1 := h r hr hrδ x hx
  simp only [eBallAvg, EReal.toReal_coe] at h1
  rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff] at h1
  exact h1

end LaplacianGrowth.Continuum.ExercisesAverages
