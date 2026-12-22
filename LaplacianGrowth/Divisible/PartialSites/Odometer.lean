/-
Stabilization, mass balance, and what an odometer above one forces.
-/
import LaplacianGrowth.Divisible.PartialSites.Lattice
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Growth.DivisibleScaling.ExercisesOdometerLeast

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph Finset

variable {d : ℕ} {m : ℝ} {v : ℕ → Site d}

theorem source_nonneg (hm : 0 ≤ m) (x : Site d) : 0 ≤ source d m x := by
  unfold source
  rcases eq_or_ne x 0 with rfl | h
  · simpa using hm
  · simp [h]

theorem source_of_ne {x : Site d} (h : x ≠ 0) : source d m x = 0 := by
  unfold source
  simp [h]

theorem source_zero : source d m 0 = m := by
  unfold source
  simp

theorem source_support_finite : (Function.support (source d m)).Finite :=
  (Set.finite_singleton (0 : Site d)).subset Pi.support_single_subset

/-- Mass balance. -/
theorem finalMass_eq (x : Site d) :
    finalMass d m v x = source d m x + nbSum (odom d m v) x - 2 * d * odom d m v x := by
  have h : finalMass d m v x = source d m x + (zd d).laplacian (odom d m v) x := rfl
  rw [h, laplacian_eq]
  ring

theorem odom_nonneg (x : Site d) : 0 ≤ odom d m v x := ENNReal.toReal_nonneg

theorem thoroughExists : ThoroughExists d := fun _ => Digraph.exists_isThorough

theorem stabilizes : Stabilizes d := by
  intro hd m v hv
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdeg : ∀ x, 1 ≤ (zd d).deg x := fun _ => by
    show 1 ≤ 2 * d
    omega
  obtain ⟨hstab, hpos⟩ := (zd d).divStabilizes_of_finite_support (zd_isSimple d) (zd_isSymmetric d)
    (zd_isStronglyConnected d) (source d m) source_support_finite
  refine ⟨((zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg _ hstab v hv).1, (hpos v hv).subset fun x hx => ?_⟩
  exact (ENNReal.toReal_pos_iff.1 hx).1

/-- The library's odometer conditions for a point source, and uniqueness. -/
theorem background (hd : 1 ≤ d) (_hm : 0 ≤ m) (hv : IsThorough v) :
    (∀ x, finalMass d m v x ≤ 1) ∧ (∀ x, 0 < odom d m v x → finalMass d m v x = 1) ∧
      ∀ u : Site d → ℝ, (Function.support u).Finite → (∀ x, 0 ≤ u x) →
        (∀ x, source d m x + nbSum u x - 2 * d * u x ≤ 1) →
        (∀ x, 0 < u x → source d m x + nbSum u x - 2 * d * u x = 1) → odom d m v = u := by
  have hcond := ExercisesOdometer.zd_odometer_conditions d hd (source d m) source_support_finite v hv
  obtain ⟨_, hsupp, h0', hle, heq⟩ := hcond
  have huniq := fun (u : Site d → ℝ) (hu : (Function.support u).Finite) hu0 hu2 hu3 =>
    ExercisesOdometer.zd_eq_of_conditions d hd (source d m) u _ hu hu0 hu2 hu3 hsupp h0' hle heq
  refine ⟨fun x => hle x, fun x hx => heq x hx, fun u hfin h0 h1 h2 => ?_⟩
  have h : ∀ x, source d m x + (zd d).laplacian u x = source d m x + nbSum u x - 2 * d * u x := fun x => by
    rw [laplacian_eq]
    ring
  exact (huniq u hfin h0 (fun x => by rw [Pi.add_apply, h]; exact h1 x) fun x hx => by
    rw [h]; exact h2 x hx).symm

/-- A site that sends more than one unit puts all of its neighbors into `T = {u > 0}`. -/
theorem odom_pos_of_one_lt (hd : 1 ≤ d) (hm : 0 ≤ m) (hv : IsThorough v) {z : Site d} (hz : 1 < odom d m v z)
    (k : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1) : 0 < odom d m v (z + Pi.single k s) := by
  set w := z + Pi.single k s with hw
  by_contra h
  have h0 : odom d m v w = 0 := le_antisymm (not_lt.1 h) (odom_nonneg w)
  have hle := (background hd hm hv).1 w
  rw [finalMass_eq, h0] at hle
  have hzw : w + Pi.single k (-s) = z := by
    rw [hw, Pi.single_neg, add_neg_cancel_right]
  have hnb := le_nbSum (odom_nonneg (m := m) (v := v)) w k (s := -s) (by omega)
  rw [hzw] at hnb
  have := source_nonneg (d := d) hm w
  linarith

/-- The origin sends more than one unit when `m > 2d+1`. -/
theorem one_lt_odom_zero (hd : 1 ≤ d) (hm : 2 * d + 1 < m) (hv : IsThorough v) : 1 < odom d m v 0 := by
  have hm0 : 0 ≤ m := le_trans (by positivity) hm.le
  have hle := (background hd hm0 hv).1 0
  rw [finalMass_eq, source_zero] at hle
  have hnb := nbSum_nonneg (odom_nonneg (m := m) (v := v)) 0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra h
  have := mul_le_mul_of_nonneg_left (not_lt.1 h) (show (0 : ℝ) ≤ 2 * d by positivity)
  linarith

end LaplacianGrowth.PartialSites
