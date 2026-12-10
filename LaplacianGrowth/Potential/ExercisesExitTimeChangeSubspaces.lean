import LaplacianGrowth.Potential.ExercisesExitTimeChangeWalk
import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Potential.KilledGreen

/-!
# Exercise `x.coordinate-subspaces` (`chapter-solutions.tex`, solution lines 1889-1894, book pin `65beea4`)

"Observed at the times when they change, which are almost surely infinitely many, the last `d - k` coordinates perform
simple random walk in `ℤ^{d-k}`, and the walk is in the set if and only if they vanish. Both claims follow from
`l.polya`."

* `mem_subspace_iff`: the walk is in the set iff the last `d - k` coordinates vanish (lines 1891-1892);
* `ae_finite_visits`: for `d ≥ 3`, almost surely finitely many visits (FILL: the transience of `l.polya` as finitely
  many visits, by Borel-Cantelli with `∑_n P{Y_n = z} = ∑_n Fker < ∞`, the expected number of visits of its proof);
* `subspace_infinite`, `subspace_finite`: the two claims (lines 1892-1893), transported by the time change
  (`map_PhiSeq`, `proj_walkPath`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LaplacianGrowth.TimeChange

open BallExit

variable {d m : ℕ}

/-- The walk is in `{x_{k+1} = ⋯ = x_d = 0}` iff its last `d - k` coordinates vanish. -/
theorem mem_subspace_iff (hm : m < d) (y : Fin d → ℤ) : (∀ i : Fin d, m ≤ i.val → y i = 0) ↔ proj hm y = 0 := by
  constructor
  · intro h
    funext i
    exact h _ (by simp)
  · intro h i hi
    have := congrFun h ⟨i.val - m, by have := i.isLt; omega⟩
    simp only [proj, Pi.zero_apply] at this
    rw [← this]
    congr 1
    ext
    simp only
    omega

/-- FILL (transience in `l.polya` as finitely many visits): for `d ≥ 3`, the walk visits `z` finitely often almost
surely, by Borel-Cantelli: `∑_n P{X_n = z} = ∑_n Fker_n(z - y) < ∞`. -/
theorem ae_finite_visits {e : ℕ} (he : 3 ≤ e) (y z : Fin e → ℤ) :
    ∀ᵐ ω ∂driverLaw, {n : ℕ | (zd e).walkPath y ω n = z}.Finite := by
  have hsum : ∑' n, driverLaw {ω | (zd e).walkPath y ω n = z} ≠ ∞ := by
    have h : ∀ n, driverLaw {ω | (zd e).walkPath y ω n = z} = ENNReal.ofReal (Polya.Fker e n (z - y)) :=
      fun n => Polya.pj_zd_Fker (by omega) n y z
    simp_rw [h]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Polya.Fker_nonneg n _) (KilledGreen.summable_Fker he _)]
    exact ENNReal.ofReal_ne_top
  have h0 := measure_setOf_frequently_eq_zero hsum
  have h1 : ∀ᵐ ω ∂driverLaw, ¬ ∃ᶠ n in atTop, (zd e).walkPath y ω n = z := by
    rw [ae_iff]
    simp only [not_not]
    exact h0
  filter_upwards [h1] with ω hω
  rw [Nat.frequently_atTop_iff_infinite] at hω
  exact Set.not_infinite.1 hω

/-- `d - k ≤ 2`: infinitely many visits almost surely (solution lines 1892-1893). -/
theorem subspace_infinite (hm : m < d) (he2 : d - m ≤ 2) (x : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, {n : ℕ | ∀ i : Fin d, m ≤ i.val → (zd d).walkPath x ω n i = 0}.Infinite := by
  have he : 1 ≤ d - m := by omega
  have hY : ∀ᵐ ω ∂driverLaw, {j : ℕ | (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) j = 0}.Infinite :=
    ae_of_ae_map measurable_PhiSeq.aemeasurable
      (by rw [map_PhiSeq hm]; exact Polya.ae_infinite_visits_zd he he2 (proj hm x) 0)
  filter_upwards [hY, ae_nice hm] with ω hY hω
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.2 fun B => ?_)
  obtain ⟨j, hj, hjB⟩ := not_bddAbove_iff.1 hY.not_bddAbove B
  obtain ⟨n0, hn0⟩ := N_unbounded hω j
  obtain ⟨n, -, hn⟩ := exists_eq_of_le (N d m ω) (N_zero ω) (N_succ_le ω) n0 j hn0
  refine ⟨n, ?_, ?_⟩
  · show ∀ i : Fin d, m ≤ i.val → (zd d).walkPath x ω n i = 0
    rw [mem_subspace_iff hm, proj_walkPath hm (by omega) he n ω hω x, hn]
    exact hj
  · have := N_le (d := d) (m := m) ω n
    omega

/-- `d - k ≥ 3`: finitely many visits almost surely (solution lines 1892-1893). -/
theorem subspace_finite (hm : m < d) (he3 : 3 ≤ d - m) (x : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, {n : ℕ | ∀ i : Fin d, m ≤ i.val → (zd d).walkPath x ω n i = 0}.Finite := by
  have he : 1 ≤ d - m := by omega
  have hY : ∀ᵐ ω ∂driverLaw, {j : ℕ | (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) j = 0}.Finite :=
    ae_of_ae_map measurable_PhiSeq.aemeasurable
      (by rw [map_PhiSeq hm]; exact ae_finite_visits he3 (proj hm x) 0)
  filter_upwards [hY, ae_nice hm] with ω hY hω
  obtain ⟨J, hJ⟩ := hY.bddAbove
  obtain ⟨n0, hn0⟩ := N_unbounded hω (J + 1)
  refine (Set.finite_lt_nat n0).subset fun n hn => ?_
  show n < n0
  by_contra hlt
  have hmono := N_mono (d := d) (m := m) ω (not_lt.1 hlt)
  have hmem : N d m ω n ∈ {j : ℕ | (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) j = 0} := by
    show _ = _
    rw [← proj_walkPath hm (by omega) he n ω hω x, ← mem_subspace_iff hm]
    exact hn
  have := hJ hmem
  omega

end LaplacianGrowth.TimeChange
