import LaplacianGrowth.Potential.BallExit

/-!
# The time change to the last coordinates: one instruction (`chapter-solutions.tex`, book pin `65beea4`)

The solutions of Exercises `x.halfspace-conditioning` (lines 1861-1869) and `x.coordinate-subspaces` (lines 1889-1894)
observe the last coordinates of simple random walk in `ℤ^d` "at the times when they change", where they "perform simple
random walk". This file treats one instruction (FILL: the solutions use the time change without construction).

Fix `m < d` and the block of the last `e = d - m` coordinates, with the projection `proj : ℤ^d → ℤ^e`. With the
library's step rule (instruction `u ∈ [0,1)`, index `k = ⌊2du⌋`, `+𝐞_k` for `k < d`, `-𝐞_{k-d}` for `k ≥ d`):

* `goodSet d m = [m/2d, 1/2) ∪ [(d+m)/2d, 1)`: the instructions whose step moves a coordinate of the block.
* `psi d m`: the new instruction, affine of slope `d/e` on each of the two intervals, onto `[0, 1/2)` and `[1/2, 1)`.
* `proj_step_of_good`, `proj_step_of_not_good`: a good instruction moves `proj x` by the step of `zd e` with instruction
  `psi u`; any other instruction (in `[0,1)`) leaves `proj x` fixed.
* `stepLaw_goodSet`, `stepLaw_good_psi`: `P{u ∈ goodSet} = e/d`, and `P{u ∈ goodSet, psi u ∈ B} = (e/d) P{u ∈ B}`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LaplacianGrowth.TimeChange

open BallExit

variable {d m : ℕ}

/-- The instructions whose step moves one of the last `d - m` coordinates. -/
def goodSet (d m : ℕ) : Set ℝ := Ico ((m : ℝ) / (2 * d)) (1 / 2) ∪ Ico (((d : ℝ) + m) / (2 * d)) 1

/-- The new instruction for the walk of the last `d - m` coordinates. -/
noncomputable def psi (d m : ℕ) (u : ℝ) : ℝ :=
  if u < 1 / 2 then (2 * d * u - m) / (2 * ((d : ℝ) - m)) else (2 * d * u - 2 * m) / (2 * ((d : ℝ) - m))

/-- The last `d - m` coordinates. -/
def proj (hm : m < d) (x : Fin d → ℤ) : Fin (d - m) → ℤ := fun i => x ⟨m + i.val, by omega⟩

theorem measurableSet_goodSet : MeasurableSet (goodSet d m) := measurableSet_Ico.union measurableSet_Ico

theorem measurable_psi : Measurable (psi d m) := by
  unfold psi
  exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)

theorem goodSet_subset (hm : m < d) : goodSet d m ⊆ Ico 0 1 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨le_trans (by positivity) h1, by linarith⟩
  · exact ⟨le_trans (by positivity) h1, h2⟩

/-! ### The step index -/

theorem idx_val (hd : 1 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : (idx hd u).val = ⌊2 * (d : ℝ) * u⌋₊ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlt : ⌊2 * (d : ℝ) * u⌋₊ < 2 * d := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith
  unfold idx Digraph.stepIndex
  simp only [zd]
  push_cast
  omega

theorem head_of_lt (x : Fin d → ℤ) (k : Fin (2 * d)) (h : k.val < d) :
    (zd d).head x k = x + Pi.single ⟨k.val, h⟩ 1 := by
  simp [zd, h]

theorem head_of_ge (x : Fin d → ℤ) (k : Fin (2 * d)) (h : d ≤ k.val) :
    (zd d).head x k = x - Pi.single ⟨k.val - d, by have := k.isLt; omega⟩ 1 := by
  simp [zd, not_lt.2 h]

/-! ### The projection -/

theorem proj_add_single_of_lt (hm : m < d) (x : Fin d → ℤ) (j : Fin d) (hj : j.val < m) :
    proj hm (x + Pi.single j 1) = proj hm x := by
  ext i
  simp only [proj, Pi.add_apply]
  rw [Pi.single_apply, if_neg (by rw [Fin.ext_iff]; simp; omega), add_zero]

theorem proj_sub_single_of_lt (hm : m < d) (x : Fin d → ℤ) (j : Fin d) (hj : j.val < m) :
    proj hm (x - Pi.single j 1) = proj hm x := by
  ext i
  simp only [proj, Pi.sub_apply]
  rw [Pi.single_apply, if_neg (by rw [Fin.ext_iff]; simp; omega), sub_zero]

theorem proj_add_single_of_ge (hm : m < d) (x : Fin d → ℤ) (j : Fin d) (hj : m ≤ j.val) :
    proj hm (x + Pi.single j 1) = proj hm x + Pi.single ⟨j.val - m, by have := j.isLt; omega⟩ 1 := by
  ext i
  simp only [proj, Pi.add_apply]
  congr 1
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : i.val = j.val - m
  · rw [if_pos (by rw [Fin.ext_iff]; simp; omega), if_pos (by rw [Fin.ext_iff]; exact h)]
  · rw [if_neg (by rw [Fin.ext_iff]; simp; omega), if_neg (by rw [Fin.ext_iff]; exact h)]

theorem proj_sub_single_of_ge (hm : m < d) (x : Fin d → ℤ) (j : Fin d) (hj : m ≤ j.val) :
    proj hm (x - Pi.single j 1) = proj hm x - Pi.single ⟨j.val - m, by have := j.isLt; omega⟩ 1 := by
  ext i
  simp only [proj, Pi.sub_apply]
  congr 1
  rw [Pi.single_apply, Pi.single_apply]
  by_cases h : i.val = j.val - m
  · rw [if_pos (by rw [Fin.ext_iff]; simp; omega), if_pos (by rw [Fin.ext_iff]; exact h)]
  · rw [if_neg (by rw [Fin.ext_iff]; simp; omega), if_neg (by rw [Fin.ext_iff]; exact h)]

/-- A step `+𝐞_k` with `m ≤ k < d` is the step `+𝐞_{k-m}` of the projection. -/
theorem proj_head_lt (hm : m < d) (x : Fin d → ℤ) (k : Fin (2 * d)) (k' : Fin (2 * (d - m))) (hk : k.val < d)
    (hmk : m ≤ k.val) (hk' : k'.val = k.val - m) :
    proj hm ((zd d).head x k) = (zd (d - m)).head (proj hm x) k' := by
  rw [head_of_lt x k hk, head_of_lt (proj hm x) k' (by omega),
    proj_add_single_of_ge hm x ⟨k.val, hk⟩ hmk]
  congr 2
  ext
  simp [hk']

/-- A step `-𝐞_{k-d}` with `d + m ≤ k` is the step `-𝐞_{k-d-m}` of the projection. -/
theorem proj_head_ge (hm : m < d) (x : Fin d → ℤ) (k : Fin (2 * d)) (k' : Fin (2 * (d - m))) (hmk : d + m ≤ k.val)
    (hk' : k'.val = k.val - 2 * m) :
    proj hm ((zd d).head x k) = (zd (d - m)).head (proj hm x) k' := by
  have hk2 := k.isLt
  rw [head_of_ge x k (by omega), head_of_ge (proj hm x) k' (by omega),
    proj_sub_single_of_ge hm x ⟨k.val - d, by omega⟩ (by simp; omega)]
  congr 2
  ext
  simp [hk']
  omega

theorem proj_head_small (hm : m < d) (x : Fin d → ℤ) (k : Fin (2 * d)) (hk : k.val < m) :
    proj hm ((zd d).head x k) = proj hm x := by
  rw [head_of_lt x k (by omega), proj_add_single_of_lt hm x _ hk]

theorem proj_head_mid (hm : m < d) (x : Fin d → ℤ) (k : Fin (2 * d)) (hk : d ≤ k.val) (hk2 : k.val < d + m) :
    proj hm ((zd d).head x k) = proj hm x := by
  rw [head_of_ge x k hk, proj_sub_single_of_lt hm x _ (by simp; omega)]

/-! ### One instruction -/

/-- FILL: a good instruction moves the last `d - m` coordinates by the step of `zd (d - m)` with instruction `psi u`. -/
theorem proj_step_of_good (hm : m < d) (hd : 1 ≤ d) (he : 1 ≤ d - m) (x : Fin d → ℤ) {u : ℝ}
    (hu : u ∈ goodSet d m) :
    proj hm ((zd d).head x (idx hd u)) = (zd (d - m)).head (proj hm x) (idx he (psi d m u)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : ((d - m : ℕ) : ℝ) = (d : ℝ) - m := Nat.cast_sub hm.le
  have hdm0 : (0 : ℝ) < (d : ℝ) - m := by rw [← hdm]; exact_mod_cast he
  obtain ⟨hu0, hu1⟩ := goodSet_subset hm hu
  rw [← sub_pos] at hdm0
  rw [sub_pos] at hdm0
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `m ≤ k < d`
    have hpsi : psi d m u = (2 * d * u - m) / (2 * ((d : ℝ) - m)) := if_pos h2
    have hm2 : (m : ℝ) ≤ 2 * d * u := by rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hk1 : m ≤ ⌊2 * (d : ℝ) * u⌋₊ := Nat.le_floor (by linarith)
    have hk2 : ⌊2 * (d : ℝ) * u⌋₊ < d := by rw [Nat.floor_lt (by positivity)]; nlinarith
    have hp0 : 0 ≤ psi d m u := by rw [hpsi]; exact div_nonneg (by linarith) (by linarith)
    have hp1 : psi d m u < 1 := by
      rw [hpsi, div_lt_one (by linarith)]; nlinarith
    have hval : (idx he (psi d m u)).val = ⌊2 * (d : ℝ) * u⌋₊ - m := by
      rw [idx_val he hp0 hp1, hdm, hpsi, mul_div_assoc', mul_div_cancel_left₀ _ (by linarith),
        Nat.floor_sub_natCast]
    exact proj_head_lt hm x _ _ (by rw [idx_val hd hu0 hu1]; exact hk2) (by rw [idx_val hd hu0 hu1]; exact hk1)
      (by rw [hval, idx_val hd hu0 hu1])
  · -- `d + m ≤ k < 2d`
    have hu2 : ¬ u < 1 / 2 := by
      intro h
      rw [div_le_iff₀ (by positivity)] at h1
      have : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
      nlinarith
    have hpsi : psi d m u = (2 * d * u - 2 * m) / (2 * ((d : ℝ) - m)) := if_neg hu2
    have hm2 : (d : ℝ) + m ≤ 2 * d * u := by rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hk1 : d + m ≤ ⌊2 * (d : ℝ) * u⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hp0 : 0 ≤ psi d m u := by
      rw [hpsi]; exact div_nonneg (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith) (by linarith)
    have hp1 : psi d m u < 1 := by
      rw [hpsi, div_lt_one (by linarith)]; nlinarith
    have hval : (idx he (psi d m u)).val = ⌊2 * (d : ℝ) * u⌋₊ - 2 * m := by
      rw [idx_val he hp0 hp1, hdm, hpsi, mul_div_assoc', mul_div_cancel_left₀ _ (by linarith)]
      have := Nat.floor_sub_natCast (2 * (d : ℝ) * u) (2 * m)
      push_cast at this
      exact this
    exact proj_head_ge hm x _ _ (by rw [idx_val hd hu0 hu1]; exact hk1) (by rw [hval, idx_val hd hu0 hu1])

/-- FILL: an instruction in `[0,1)` outside `goodSet` leaves the last `d - m` coordinates fixed. -/
theorem proj_step_of_not_good (hm : m < d) (hd : 1 ≤ d) (x : Fin d → ℤ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hu : u ∉ goodSet d m) : proj hm ((zd d).head x (idx hd u)) = proj hm x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hval := idx_val hd hu0 hu1
  have hlt := (idx hd u).isLt
  simp only [goodSet, mem_union, mem_Ico, not_or, not_and_or, not_le, not_lt] at hu
  obtain ⟨hA, hB⟩ := hu
  rcases lt_or_ge u (1 / 2) with h | h
  · -- then `u < m/2d`, so `k < m`
    have hum : u < (m : ℝ) / (2 * d) := hA.resolve_right (not_le.2 h)
    rw [lt_div_iff₀ (by positivity)] at hum
    refine proj_head_small hm x _ ?_
    rw [hval, Nat.floor_lt (by positivity)]
    linarith
  · -- then `u < (d+m)/2d`, so `d ≤ k < d + m`
    have hum : u < ((d : ℝ) + m) / (2 * d) := hB.resolve_right (not_le.2 hu1)
    rw [lt_div_iff₀ (by positivity)] at hum
    refine proj_head_mid hm x _ ?_ ?_
    · rw [hval]; exact Nat.le_floor (by nlinarith)
    · rw [hval, Nat.floor_lt (by positivity)]; push_cast; linarith

/-! ### The law of one instruction -/

/-- The volume of the preimage under an affine map of slope `d/(d-m)`. -/
theorem volume_preimage_affine (hm : m < d) (b : ℝ) (T : Set ℝ) :
    volume ((fun u => (2 * d * u - b) / (2 * ((d : ℝ) - m))) ⁻¹' T) =
      ENNReal.ofReal (((d : ℝ) - m) / d) * volume T := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdm0 : (0 : ℝ) < (d : ℝ) - m := by
    have : (m : ℝ) < d := by exact_mod_cast hm
    linarith
  set c : ℝ := (d : ℝ) / ((d : ℝ) - m) with hc
  have hc0 : c ≠ 0 := by positivity
  have hfun : (fun u => (2 * d * u - b) / (2 * ((d : ℝ) - m))) =
      (fun v => v + (-(b / (2 * ((d : ℝ) - m))))) ∘ (fun u => c * u) := by
    funext u
    simp only [Function.comp, hc]
    field_simp
    ring
  rw [hfun, Set.preimage_comp, Real.volume_preimage_mul_left hc0, measure_preimage_add_right]
  congr 2
  rw [hc, inv_div, abs_of_pos (by positivity)]

/-- FILL: `P{u ∈ goodSet, psi u ∈ B} = ((d - m)/d) P{u ∈ B}`: on `[m/2d, 1/2)` and on `[(d+m)/2d, 1)`, `psi` is affine of
slope `d/(d-m)` onto `[0, 1/2)` and `[1/2, 1)`. -/
theorem stepLaw_good_psi (hm : m < d) {B : Set ℝ} (hB : MeasurableSet B) :
    stepLaw (goodSet d m ∩ psi d m ⁻¹' B) = ENNReal.ofReal (((d : ℝ) - m) / d) * stepLaw B := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmd : (m : ℝ) < d := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD : (0 : ℝ) < 2 * ((d : ℝ) - m) := by linarith
  set a1 : ℝ → ℝ := fun u => (2 * d * u - m) / (2 * ((d : ℝ) - m)) with ha1
  set a2 : ℝ → ℝ := fun u => (2 * d * u - 2 * m) / (2 * ((d : ℝ) - m)) with ha2
  have hS : MeasurableSet (goodSet d m ∩ psi d m ⁻¹' B) := measurableSet_goodSet.inter (measurable_psi hB)
  have e1 : Ico ((m : ℝ) / (2 * d)) (1 / 2) ∩ psi d m ⁻¹' B = a1 ⁻¹' (Ico 0 (1 / 2) ∩ B) := by
    ext u
    simp only [mem_inter_iff, mem_Ico, mem_preimage, ha1]
    rw [div_le_iff₀ (by positivity), le_div_iff₀ hD, div_lt_iff₀ hD]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [psi, if_pos h2] at h3
      exact ⟨⟨by linarith, by nlinarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h2' : u < 1 / 2 := by nlinarith
      rw [psi, if_pos h2']
      exact ⟨⟨by linarith, h2'⟩, h3⟩
  have e2 : Ico (((d : ℝ) + m) / (2 * d)) 1 ∩ psi d m ⁻¹' B = a2 ⁻¹' (Ico (1 / 2) 1 ∩ B) := by
    ext u
    simp only [mem_inter_iff, mem_Ico, mem_preimage, ha2]
    rw [div_le_iff₀ (by positivity), div_le_div_iff₀ (by norm_num) hD, div_lt_iff₀ hD]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [psi, if_neg (by nlinarith)] at h3
      exact ⟨⟨by nlinarith, by nlinarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [psi, if_neg (by nlinarith)]
      exact ⟨⟨by nlinarith, by nlinarith⟩, h3⟩
  have hdisj : Disjoint (Ico ((m : ℝ) / (2 * d)) (1 / 2) ∩ psi d m ⁻¹' B)
      (Ico (((d : ℝ) + m) / (2 * d)) 1 ∩ psi d m ⁻¹' B) := by
    refine Set.disjoint_left.2 fun u h h' => ?_
    have h1 := h.1.2
    have h2 := h'.1.1
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith
  have hsplit : Ico (0 : ℝ) 1 ∩ B = (Ico 0 (1 / 2) ∩ B) ∪ (Ico (1 / 2) 1 ∩ B) := by
    rw [← union_inter_distrib_right, Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have hdisj2 : Disjoint (Ico (0 : ℝ) (1 / 2) ∩ B) (Ico (1 / 2) 1 ∩ B) :=
    Set.disjoint_left.2 fun u h h' => by linarith [h.1.2, h'.1.1]
  unfold stepLaw
  rw [Measure.restrict_apply hS, Measure.restrict_apply hB,
    inter_eq_left.2 (inter_subset_left.trans (goodSet_subset hm)), goodSet, union_inter_distrib_right,
    measure_union hdisj (measurableSet_Ico.inter (measurable_psi hB)), e1, e2,
    volume_preimage_affine hm, volume_preimage_affine hm, ← mul_add, inter_comm B, hsplit,
    measure_union hdisj2 (measurableSet_Ico.inter hB)]

/-- `P{u ∈ goodSet} = (d - m)/d`. -/
theorem stepLaw_goodSet (hm : m < d) : stepLaw (goodSet d m) = ENNReal.ofReal (((d : ℝ) - m) / d) := by
  have h := stepLaw_good_psi hm (B := univ) MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at h
  exact h

end LaplacianGrowth.TimeChange
