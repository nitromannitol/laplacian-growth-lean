import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.FirstDifferences
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The lattice-point counts of `t.idlaweak` (`chapter-idla-single-source.tex`, book pin `65beea4`)

The two counts that the proof of `t.idlaweak` (lines 757-817) uses and does not prove (FILL):

* `paused_count` (lines 776-785): `n - #𝔹_{r-ρ} ≤ C ρ r^{d-1}` for `n = ω_d r^d`, "as we see by comparing the unit
  cubes centered at lattice points with the Euclidean shell between radii `r - ρ - √d` and `r`";
* `ncard_outerBoundary_zdBall_le` (line 807): `∂𝔹_R` is "a set of at most `C R^{d-1}` sites".

Both come from the comparison of unit cubes with Euclidean balls: the unit cubes `unitCell z` at the sites `z` of
`𝔹_R` are disjoint, have volume one, lie in the Euclidean ball of radius `R + √d` and cover the Euclidean ball of
radius `R - √d` (`ncard_zdBall_le`, `le_ncard_zdBall`). The unit cube at `z` is taken with corner `z`
(`z + [0, 1)^d`) instead of centre `z`: the comparison is the same, with the same `√d`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.Weak

open LaplacianGrowth.PolynomialGrowth

variable {d : ℕ}

/-! ### Unit cubes -/

/-- The unit cube `z + [0, 1)^d` at the lattice point `z` (`t.idlaweak`, proof lines 784-785: "the unit cubes"). -/
def unitCell (z : Fin d → ℤ) : Set (EucSpace d) := {x | ∀ i, (z i : ℝ) ≤ x i ∧ x i < z i + 1}

theorem unitCell_eq_preimage (z : Fin d → ℤ) :
    unitCell z = (WithLp.ofLp : EucSpace d → Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Ico (z i : ℝ) (z i + 1)) := by
  ext x
  simp [unitCell, Set.mem_pi]

theorem measurableSet_unitCell (z : Fin d → ℤ) : MeasurableSet (unitCell z) := by
  rw [unitCell_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

/-- A unit cube has volume one. -/
theorem volume_unitCell (z : Fin d → ℤ) : volume (unitCell z) = 1 := by
  rw [unitCell_eq_preimage, (PiLp.volume_preserving_ofLp (ι := Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- A point lies in the unit cube at its integer part. -/
theorem mem_unitCell_floor (x : EucSpace d) : x ∈ unitCell (fun i => ⌊x i⌋) :=
  fun _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- The unit cubes are disjoint: a point lies in the unit cube at its integer part only. -/
theorem eq_floor_of_mem_unitCell {z : Fin d → ℤ} {x : EucSpace d} (h : x ∈ unitCell z) : z = fun i => ⌊x i⌋ :=
  funext fun i => (Int.floor_eq_iff.2 ⟨(h i).1, (h i).2⟩).symm

/-- A point of the unit cube at `z` is within `√d` of `z`. -/
theorem norm_sub_le_of_mem_unitCell {z : Fin d → ℤ} {x : EucSpace d} (h : x ∈ unitCell z) :
    ‖x - zdToEuc d z‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin d)), ‖(x - zdToEuc d z) i‖ ^ 2 ≤ 1 := by
    intro i _
    have e : (x - zdToEuc d z) i = x i - (z i : ℝ) := rfl
    rw [e, Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ x i - (z i : ℝ) := by linarith [(h i).1]
    have h2 : x i - (z i : ℝ) ≤ 1 := by linarith [(h i).2]
    nlinarith
  calc ∑ i, ‖(x - zdToEuc d z) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum h1
    _ = d := by simp

/-- The volume of the Euclidean ball of radius `R` is `ω_d R^d`. -/
theorem volume_ball_eq (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball (0 : EucSpace d) R) = ENNReal.ofReal (unitBallVolume d * R ^ d) := by
  have h1 : volume (Metric.ball (0 : EucSpace d) 1) = ENNReal.ofReal (unitBallVolume d) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rcases hR.eq_or_lt with h0 | h0
  · rw [← h0, Metric.ball_zero, zero_pow (by omega)]
    simp
  · rw [Measure.addHaar_ball_of_pos volume _ h0, h1, finrank_euclideanSpace_fin, mul_comm (unitBallVolume d),
      ENNReal.ofReal_mul (by positivity)]

/-- Disjoint unit cubes inside a Euclidean ball of radius `R` number at most `ω_d R^d`. -/
theorem card_le_of_unitCell_subset (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) (S : Finset (Fin d → ℤ))
    (h : ∀ z ∈ S, unitCell z ⊆ Metric.ball (0 : EucSpace d) R) : (S.card : ℝ) ≤ unitBallVolume d * R ^ d := by
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint unitCell := by
    intro z _ w _ hzw
    refine Set.disjoint_left.2 fun x hz hw => hzw ?_
    rw [eq_floor_of_mem_unitCell hz, eq_floor_of_mem_unitCell hw]
  have h1 : volume (⋃ z ∈ S, unitCell z) = S.card := by
    rw [measure_biUnion_finset hdisj fun z _ => measurableSet_unitCell z]
    simp [volume_unitCell]
  have h2 : volume (⋃ z ∈ S, unitCell z) ≤ ENNReal.ofReal (unitBallVolume d * R ^ d) := by
    rw [← volume_ball_eq hd hR]
    exact measure_mono (Set.iUnion₂_subset h)
  rw [h1, ← ENNReal.ofReal_natCast] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (GreenContinuum.unitBallVolume_pos d).le (pow_nonneg hR d))).1 h2

/-- Unit cubes that cover a Euclidean ball of radius `R` number at least `ω_d R^d`. -/
theorem le_card_of_ball_subset (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) (S : Finset (Fin d → ℤ))
    (h : Metric.ball (0 : EucSpace d) R ⊆ ⋃ z ∈ S, unitCell z) : unitBallVolume d * R ^ d ≤ (S.card : ℝ) := by
  have h1 : volume (⋃ z ∈ S, unitCell z) ≤ S.card := by
    refine (measure_biUnion_finset_le S unitCell).trans ?_
    simp [volume_unitCell]
  have h2 := (measure_mono h).trans h1
  rw [volume_ball_eq hd hR, ← ENNReal.ofReal_natCast] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h2

/-! ### Lattice points of a ball -/

/-- `#𝔹_R ≤ ω_d (R + √d)^d`: the unit cubes at the sites of `𝔹_R` lie in the Euclidean ball of radius `R + √d`. -/
theorem ncard_zdBall_le (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    ((zdBall d R).ncard : ℝ) ≤ unitBallVolume d * (R + Real.sqrt d) ^ d := by
  rw [Set.ncard_eq_toFinset_card _ (finite_zdBall R)]
  refine card_le_of_unitCell_subset hd (add_nonneg hR (Real.sqrt_nonneg _)) _ fun z hz x hx => ?_
  have hz' : zdNorm z < R := (finite_zdBall R).mem_toFinset.1 hz
  rw [Metric.mem_ball, dist_zero_right]
  have h1 := norm_sub_le_of_mem_unitCell hx
  have h2 : ‖x‖ ≤ ‖x - zdToEuc d z‖ + ‖zdToEuc d z‖ := by
    simpa using norm_add_le (x - zdToEuc d z) (zdToEuc d z)
  rw [norm_zdToEuc] at h2
  linarith

/-- `ω_d (R - √d)^d ≤ #𝔹_R` for `R ≥ √d`: the unit cubes at the sites of `𝔹_R` cover the Euclidean ball of radius
`R - √d`. -/
theorem le_ncard_zdBall (hd : 1 ≤ d) {R : ℝ} (hR : Real.sqrt d ≤ R) :
    unitBallVolume d * (R - Real.sqrt d) ^ d ≤ ((zdBall d R).ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card _ (finite_zdBall R)]
  refine le_card_of_ball_subset hd (sub_nonneg.2 hR) _ fun x hx => ?_
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hc := mem_unitCell_floor x
  have h1 := norm_sub_le_of_mem_unitCell hc
  have h2 : ‖zdToEuc d (fun i => ⌊x i⌋)‖ ≤ ‖x - zdToEuc d (fun i => ⌊x i⌋)‖ + ‖x‖ := by
    have := norm_sub_le x (x - zdToEuc d (fun i => ⌊x i⌋))
    rw [sub_sub_cancel] at this
    linarith
  rw [norm_zdToEuc] at h2
  refine Set.mem_iUnion₂.2 ⟨fun i => ⌊x i⌋, (finite_zdBall R).mem_toFinset.2 ?_, hc⟩
  show zdNorm (fun i => ⌊x i⌋) < R
  linarith

/-- `a^{k+1} - b^{k+1} ≤ (k + 1)(a - b) a^k` for `0 ≤ b ≤ a`. -/
theorem pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * (a - b) * a ^ k := by
  have ha : 0 ≤ a := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hab _
    have h2 : a ^ (k + 1 + 1) - b ^ (k + 1 + 1) =
        a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
    have h3 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * ((k + 1) * (a - b) * a ^ k) :=
      mul_le_mul_of_nonneg_left ih ha
    have h4 : b ^ (k + 1) * (a - b) ≤ a ^ (k + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hab)
    rw [h2]
    push_cast
    calc a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b)
        ≤ a * ((k + 1) * (a - b) * a ^ k) + a ^ (k + 1) * (a - b) := add_le_add h3 h4
      _ = (k + 1 + 1) * (a - b) * a ^ (k + 1) := by ring

/-- `ω_d max(R - √d, 0)^d ≤ #𝔹_R`, the form of `le_ncard_zdBall` for every radius. -/
theorem max_le_ncard_zdBall (hd : 1 ≤ d) (R : ℝ) :
    unitBallVolume d * max (R - Real.sqrt d) 0 ^ d ≤ ((zdBall d R).ncard : ℝ) := by
  rcases le_total (Real.sqrt d) R with h | h
  · rw [max_eq_left (sub_nonneg.2 h)]
    exact le_ncard_zdBall hd h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow (by omega), mul_zero]
    exact Nat.cast_nonneg _

/-- The count of `t.idlaweak`, proof lines 776-785 (FILL): `ω_d r^d - #𝔹_{r-ρ} ≤ C ρ r^{d-1}` for `1 ≤ ρ ≤ r`,
by "comparing the unit
cubes centered at lattice points with the Euclidean shell between radii `r - ρ - √d` and `r`"; `C = ω_d d (1 + √d)`.
With `n = ω_d r^d` this is `n - #𝔹_{r-ρ} ≤ C ρ r^{d-1}`. -/
theorem paused_count (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ρ : ℝ, 1 ≤ ρ → ρ ≤ r →
      unitBallVolume d * r ^ d - ((zdBall d (r - ρ)).ncard : ℝ) ≤ C * ρ * r ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hω := GreenContinuum.unitBallVolume_pos (k + 1)
  have hs : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  refine ⟨unitBallVolume (k + 1) * (k + 1) * (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)), by positivity,
    fun r ρ hρ hρr => ?_⟩
  have hr : 0 ≤ r := by linarith
  set b : ℝ := max (r - ρ - Real.sqrt ((k + 1 : ℕ) : ℝ)) 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  have hbr : b ≤ r := max_le (by linarith) hr
  have h1 := max_le_ncard_zdBall hd (r - ρ)
  rw [← hb] at h1
  have h2 := pow_succ_sub_pow_succ_le hb0 hbr k
  have h3 : r - b ≤ (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * ρ := by
    have : r - ρ - Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ b := le_max_left _ _
    nlinarith
  have hrk : 0 ≤ r ^ k := pow_nonneg hr k
  have h4 : (k + 1 : ℝ) * (r - b) * r ^ k ≤ (k + 1) * ((1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * ρ) * r ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hrk
  rw [Nat.add_sub_cancel]
  calc unitBallVolume (k + 1) * r ^ (k + 1) - ((zdBall (k + 1) (r - ρ)).ncard : ℝ)
      ≤ unitBallVolume (k + 1) * (r ^ (k + 1) - b ^ (k + 1)) := by linarith
    _ ≤ unitBallVolume (k + 1) * ((k + 1) * ((1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * ρ) * r ^ k) :=
      mul_le_mul_of_nonneg_left (h2.trans h4) hω.le
    _ = unitBallVolume (k + 1) * (k + 1) * (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * ρ * r ^ k := by ring

/-! ### The outer boundary of a ball -/

/-- `∂𝔹_R ⊂ 𝔹_{R+1} ∖ 𝔹_R` for `R > 0` (`BallGreens.bdry_norm`). -/
theorem outerBoundary_zdBall_subset {R : ℝ} (hR : 0 < R) :
    (zd d).outerBoundary (zdBall d R) ⊆ zdBall d (R + 1) \ zdBall d R := fun x hx =>
  ⟨(BallGreens.bdry_norm R hR x hx).2, hx.1⟩

/-- `∂𝔹_R` is finite. -/
theorem finite_outerBoundary_zdBall {R : ℝ} (hR : 0 < R) : ((zd d).outerBoundary (zdBall d R)).Finite :=
  ((finite_zdBall (R + 1)).subset Set.sdiff_subset).subset (outerBoundary_zdBall_subset hR)

/-- The count of `t.idlaweak`, proof line 807 (FILL): `∂𝔹_R` is "a set of at most `C R^{d-1}` sites", for `R ≥ 1`.
The boundary lies in
`𝔹_{R+1} ∖ 𝔹_R`, and `#𝔹_{R+1} - #𝔹_R ≤ ω_d ((R + 1 + √d)^d - max(R - √d, 0)^d)` by the comparison with unit cubes;
`C = ω_d d (1 + 2√d) (2 + √d)^{d-1}`. -/
theorem ncard_outerBoundary_zdBall_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (((zd d).outerBoundary (zdBall d R)).ncard : ℝ) ≤ C * R ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hω := GreenContinuum.unitBallVolume_pos (k + 1)
  set q : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ) with hq
  have hs : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨unitBallVolume (k + 1) * (k + 1) * (1 + 2 * q) * (2 + q) ^ k, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hsub : zdBall (k + 1) R ⊆ zdBall (k + 1) (R + 1) := fun x (hx : zdNorm x < R) =>
    show zdNorm x < R + 1 by linarith
  have h0 : ((zd (k + 1)).outerBoundary (zdBall (k + 1) R)).ncard ≤
      (zdBall (k + 1) (R + 1) \ zdBall (k + 1) R).ncard :=
    Set.ncard_le_ncard (outerBoundary_zdBall_subset hR0) ((finite_zdBall (R + 1)).subset Set.sdiff_subset)
  have h1 : (zdBall (k + 1) (R + 1) \ zdBall (k + 1) R).ncard + (zdBall (k + 1) R).ncard =
      (zdBall (k + 1) (R + 1)).ncard := Set.ncard_sdiff_add_ncard_of_subset hsub (finite_zdBall (R + 1))
  have h2 := ncard_zdBall_le hd (show 0 ≤ R + 1 by linarith)
  have h3 := max_le_ncard_zdBall hd R
  rw [← hq] at h2 h3
  set b : ℝ := max (R - q) 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  have hbr : b ≤ R + 1 + q := max_le (by linarith) (by linarith)
  have h4 := pow_succ_sub_pow_succ_le hb0 hbr k
  have h5 : R + 1 + q - b ≤ 1 + 2 * q := by
    have : R - q ≤ b := le_max_left _ _
    linarith
  have h6 : (R + 1 + q) ^ k ≤ ((2 + q) * R) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
  have h7 : (k + 1 : ℝ) * (R + 1 + q - b) * (R + 1 + q) ^ k ≤ (k + 1) * (1 + 2 * q) * ((2 + q) * R) ^ k :=
    mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h6 (by positivity) (by positivity)
  have h8 : (((zd (k + 1)).outerBoundary (zdBall (k + 1) R)).ncard : ℝ) ≤
      ((zdBall (k + 1) (R + 1)).ncard : ℝ) - ((zdBall (k + 1) R).ncard : ℝ) := by
    have h0' : (((zd (k + 1)).outerBoundary (zdBall (k + 1) R)).ncard : ℝ) ≤
        ((zdBall (k + 1) (R + 1) \ zdBall (k + 1) R).ncard : ℝ) := by exact_mod_cast h0
    have h1' : ((zdBall (k + 1) (R + 1) \ zdBall (k + 1) R).ncard : ℝ) + ((zdBall (k + 1) R).ncard : ℝ) =
        ((zdBall (k + 1) (R + 1)).ncard : ℝ) := by exact_mod_cast h1
    linarith
  rw [Nat.add_sub_cancel]
  calc (((zd (k + 1)).outerBoundary (zdBall (k + 1) R)).ncard : ℝ)
      ≤ unitBallVolume (k + 1) * ((R + 1 + q) ^ (k + 1) - b ^ (k + 1)) := by linarith
    _ ≤ unitBallVolume (k + 1) * ((k + 1) * (1 + 2 * q) * ((2 + q) * R) ^ k) :=
      mul_le_mul_of_nonneg_left (h4.trans h7) hω.le
    _ = unitBallVolume (k + 1) * (k + 1) * (1 + 2 * q) * (2 + q) ^ k * R ^ k := by rw [mul_pow]; ring

end LaplacianGrowth.IDLA.Weak
