import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.LeastAction

/-!
# Stabilizable iff some toppling procedure stabilizes (`p.generalcond`)

`chapter-divisible-sandpile.tex` at 65beea4, lines 265-286 (statement 265-270, proof 272-286).
-/

open scoped ENNReal NNReal
open Filter Topology

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The step function `t ↦ if 1 ≤ t then c else 0` is continuous at every `t ≠ 1`. -/
theorem genCond_continuousAt_ne_one (c : ℝ) {t : ℝ≥0} (ht : t ≠ 1) :
    ContinuousAt (fun t : ℝ≥0 => if 1 ≤ t then c else 0) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) t).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.2 h)] with s hs
    simp [not_le.2 (Set.mem_Iio.1 hs)]
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => c) t).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 h)] with s hs
    simp [le_of_lt (Set.mem_Ioi.1 hs)]

/-- The step function `t ↦ if 1 ≤ t then c else 0` is right-continuous at every `t`. -/
theorem genCond_continuousWithinAt_Ici (c : ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (fun t : ℝ≥0 => if 1 ≤ t then c else 0) (Set.Ici t) t := by
  rcases lt_or_ge t 1 with h | h
  · exact (genCond_continuousAt_ne_one c h.ne).continuousWithinAt
  · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => c) (Set.Ici t) t).congr
      (fun s hs => ?_) (by simp [h])
    simp [le_trans h (Set.mem_Ici.1 hs)]

/-- The step function `t ↦ if 1 ≤ t then c else 0` is nondecreasing when `c ≥ 0`. -/
theorem genCond_monotone (c : ℝ) (hc : 0 ≤ c) : Monotone (fun t : ℝ≥0 => if 1 ≤ t then c else 0) := by
  intro s t hst
  show (if 1 ≤ s then c else 0) ≤ (if 1 ≤ t then c else 0)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1 hst) h2
  · exact hc
  · exact le_rfl

/-- The step function `t ↦ if 1 ≤ t then c else 0` is nonnegative when `c ≥ 0`. -/
theorem genCond_nonneg (c : ℝ) (hc : 0 ≤ c) (t : ℝ≥0) : 0 ≤ (if 1 ≤ t then c else 0) := by
  split_ifs
  · exact hc
  · exact le_rfl

/-- The step function is Borel measurable in `(t, σ)`. -/
theorem genCond_measurable_ite {α : Type*} [MeasurableSpace α] (c : ℝ) :
    Measurable fun p : ℝ≥0 × α => if 1 ≤ p.1 then c else 0 :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const

/-- A jump of the step function at `1` is a discontinuity: the left limit is `0` and the value is `c > 0`. -/
theorem genCond_not_continuousAt_one (c : ℝ) (hc : 0 < c) :
    ¬ ContinuousAt (fun t : ℝ≥0 => if 1 ≤ t then c else 0) 1 := by
  intro h
  haveI : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlim := h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ≥0) ≤ 𝓝 1)
  have hzero : Tendsto (fun t : ℝ≥0 => if 1 ≤ t then c else 0) (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(self_mem_nhdsWithin : Set.Iio (1 : ℝ≥0) ∈ 𝓝[<] (1 : ℝ≥0))] with s hs
    simp [not_le.2 (Set.mem_Iio.1 hs)]
  have heq := tendsto_nhds_unique hlim hzero
  have h1 : (if 1 ≤ (1 : ℝ≥0) then c else 0) = 0 := heq
  rw [if_pos le_rfl] at h1
  linarith

/-- A step function jumps (up) only across `1`: if it increases on `(s, r]`, then `1 ∈ (s, r]`, which is the
discontinuity required by condition (ii). -/
theorem genCond_jump (c : ℝ) (s r : ℝ≥0) (hsr : s < r)
    (hlt : (if 1 ≤ s then c else 0) < (if 1 ≤ r then c else 0)) :
    ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (fun t : ℝ≥0 => if 1 ≤ t then c else 0) t := by
  by_cases hr : 1 ≤ r
  · have hs : s < 1 := by
      by_contra hs
      rw [if_pos (not_lt.1 hs), if_pos hr] at hlt
      exact lt_irrefl _ hlt
    rw [if_neg (not_le.2 hs), if_pos hr] at hlt
    exact ⟨1, Set.mem_Ioc.2 ⟨hs, hr⟩, genCond_not_continuousAt_one c hlt⟩
  · rw [if_neg hr, if_neg (fun h => hr (le_trans h hsr.le))] at hlt
    exact absurd hlt (lt_irrefl _)

omit [DecidableEq V] in
/-- The single-jump procedure `U_t^η(v) = f(v) 1_{[1,∞)}(t)` (book lines 280-285) is a toppling procedure when `f ≥ 0`. -/
theorem isTopplingProcedure_singleJump (f : V → ℝ) (hf : 0 ≤ f) :
    G.IsTopplingProcedure (fun (t : ℝ≥0) (v : V) (_ : V → ℝ) => if 1 ≤ t then f v else 0) := by
  have hfv : ∀ v, 0 ≤ f v := fun v => Pi.le_def.1 hf v
  refine
    { measurable := fun v => genCond_measurable_ite (f v)
      nonneg := fun t v σ => genCond_nonneg (f v) (hfv v) t
      zero := fun v σ => by simp
      mono := fun v σ => genCond_monotone (f v) (hfv v)
      rightCont := fun v σ t => genCond_continuousWithinAt_Ici (f v) t
      jump := fun v σ s r hsr hlt => genCond_jump (f v) s r hsr hlt
      noBackwardChain := fun σ => by
        rintro ⟨w, τ, hanti, hdisc, -⟩
        have hone : ∀ i, τ i = 1 := fun i => by
          by_contra hne
          exact hdisc i (genCond_continuousAt_ne_one (f (w i)) hne)
        have h01 := hanti Nat.zero_lt_one
        rw [hone 1, hone 0] at h01
        exact lt_irrefl _ h01 }

omit [DecidableEq V] in
/-- The odometer of the single-jump procedure is `f(v)`: the supremum over `t` is attained at `t = 1`. -/
theorem genCond_odometer_singleJump (f : V → ℝ) (hf : 0 ≤ f) (σ : V → ℝ) (v : V) :
    procOdometer (fun (t : ℝ≥0) (v : V) (_ : V → ℝ) => if 1 ≤ t then f v else 0) σ v =
      ENNReal.ofReal (f v) := by
  unfold procOdometer
  refine le_antisymm (iSup_le fun t => ENNReal.ofReal_le_ofReal ?_) ?_
  · show (if 1 ≤ t then f v else 0) ≤ f v
    split_ifs
    · exact le_rfl
    · exact Pi.le_def.1 hf v
  · refine le_iSup_of_le (1 : ℝ≥0) (le_of_eq ?_)
    simp

/-- `p.generalcond` (line 265; proof lines 272-286). -/
theorem divStabilizes_iff_exists_isStabilizing (hs : G.IsSimple) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) : G.DivStabilizes σ ↔ ∃ U, G.IsTopplingProcedure U ∧ G.IsStabilizing U σ := by
  rw [G.divStabilizes_iff_nonempty hs hc σ]
  constructor
  · rintro ⟨f, hf⟩
    have hf0 : 0 ≤ f := hf.1
    refine ⟨_, G.isTopplingProcedure_singleJump f hf0, ?_⟩
    unfold IsStabilizing
    have hreal : (fun v => (procOdometer (fun (t : ℝ≥0) (v : V) (_ : V → ℝ) => if 1 ≤ t then f v else 0) σ v).toReal)
        = f := by
      funext v
      rw [genCond_odometer_singleJump f hf0 σ v, ENNReal.toReal_ofReal (Pi.le_def.1 hf0 v)]
    refine ⟨fun v => ?_, ?_⟩
    · rw [genCond_odometer_singleJump f hf0 σ v]
      exact ENNReal.ofReal_lt_top
    · rw [hreal]
      exact hf.2
  · rintro ⟨U, -, hstab⟩
    exact ⟨fun v => (procOdometer U σ v).toReal,
      ⟨Pi.le_def.2 fun v => ENNReal.toReal_nonneg, hstab.2⟩⟩

end LaplacianGrowth.Digraph
