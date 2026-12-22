/-
The site just beyond an extremal site of `T = {u > 0}` is partially filled.
-/
import LaplacianGrowth.Divisible.PartialSites.Odometer

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph Finset

variable {d : ℕ} {m : ℝ} {v : ℕ → Site d}

theorem coord_add_single_same (x : Site d) (i : Fin d) (t : ℤ) : (x + Pi.single i t : Site d) i = x i + t := by
  simp

theorem coord_add_single_of_ne (x : Site d) {i k : Fin d} (h : i ≠ k) (t : ℤ) :
    (x + Pi.single k t : Site d) i = x i := by
  simp [h]

theorem extremalSite : ExtremalSite d := by
  intro hd m hm v hv i j hij s hs x hx hmax htie
  have hd1 : 1 ≤ d := by omega
  have hm0 : 0 ≤ m := le_trans (by positivity) hm.le
  have hbg := background hd1 hm0 hv
  have hu0 : ∀ y, 0 ≤ odom d m v y := odom_nonneg
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  have hs' : -s = 1 ∨ -s = -1 := by omega
  -- the neighbor `s e_i` of the origin is in `T`, so `x` is not the origin
  have hsx : 1 ≤ s * x i := by
    have h := odom_pos_of_one_lt hd1 hm0 hv (one_lt_odom_zero hd1 hm hv) i hs
    have := hmax _ h
    rwa [zero_add, Pi.single_eq_same, hss] at this
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hsx
  set y := x + Pi.single i s with hy
  have hsy : s * y i = s * x i + 1 := by
    rw [hy, coord_add_single_same, mul_add, hss]
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hsy
    simp at hsy
    omega
  have huy : odom d m v y = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (hu0 y)
    have := hmax y h
    omega
  -- `x + e_j` is outside `T`
  have huw : odom d m v (x + Pi.single j 1) = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (hu0 _)
    have h1 : s * (x + Pi.single j 1 : Site d) i = s * x i := by
      rw [coord_add_single_of_ne x hij]
    have := htie _ h h1
    rw [coord_add_single_same] at this
    omega
  -- the only neighbor of `y` in `T` is `x`
  have hyx : y + Pi.single i (-s) = x := by
    rw [hy, Pi.single_neg, add_neg_cancel_right]
  have hnby : nbSum (odom d m v) y = odom d m v x := by
    have hout : ∀ (k : Fin d) (t : ℤ), s * x i < s * (y + Pi.single k t : Site d) i →
        odom d m v (y + Pi.single k t) = 0 := by
      intro k t h
      refine le_antisymm (not_lt.1 fun h' => ?_) (hu0 _)
      have := hmax _ h'
      omega
    rw [nbSum_sign hs, sum_eq_single i]
    · rw [hyx, hout i s, zero_add]
      rw [coord_add_single_same, mul_add, hsy, hss]
      omega
    · intro k _ hk
      have h : ∀ t, s * x i < s * (y + Pi.single k t : Site d) i := fun t => by
        rw [coord_add_single_of_ne y hk.symm, hsy]
        omega
      rw [hout k s (h s), hout k (-s) (h (-s)), add_zero]
    · simp
  have hfy : finalMass d m v y = odom d m v x := by
    rw [finalMass_eq, source_of_ne hy0, hnby, huy]
    ring
  have hle : odom d m v x ≤ 1 := hfy ▸ hbg.1 y
  -- `u x = 1` is impossible
  have hne : odom d m v x ≠ 1 := by
    intro hx1
    have hnbx : nbSum (odom d m v) x = 2 * d + 1 := by
      have := hbg.2.1 x hx
      rw [finalMass_eq, source_of_ne hx0, hx1] at this
      linarith
    obtain ⟨k, t, ht, hz⟩ : ∃ (k : Fin d) (t : ℤ), (t = 1 ∨ t = -1) ∧ 1 < odom d m v (x + Pi.single k t) := by
      by_contra h
      push Not at h
      have : nbSum (odom d m v) x ≤ ∑ _k : Fin d, (2 : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        have h1 := h k 1 (Or.inl rfl)
        have h2 := h k (-1) (Or.inr rfl)
        linarith
      rw [hnbx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hznbr := fun (l : Fin d) (r : ℤ) (hr : r = 1 ∨ r = -1) => odom_pos_of_one_lt hd1 hm0 hv hz l hr
    -- the neighbor is `x - s e_i`
    have hki : k = i := by
      by_contra hk
      have := hmax _ (hznbr i s hs)
      rw [coord_add_single_same, coord_add_single_of_ne x (Ne.symm hk), mul_add, hss] at this
      omega
    subst hki
    have hts : t = -s := by
      rcases (show t = s ∨ t = -s by omega) with h | h
      · rw [h] at hz
        linarith
      · exact h
    subst hts
    have hz' := hznbr j 1 (Or.inl rfl)
    set w := x + Pi.single j 1 with hw
    have hwx : w + Pi.single j (-1) = x := by
      rw [hw, Pi.single_neg, add_neg_cancel_right]
    have hwz : w + Pi.single k (-s) = x + Pi.single k (-s) + Pi.single j 1 := by
      rw [hw, add_right_comm]
    have hw0 : w ≠ 0 := by
      intro h
      have : s * w k = s * x k := by
        rw [hw, coord_add_single_of_ne x hij]
      rw [h] at this
      simp at this
      rcases this with h' | h'
      · omega
      · rw [h', mul_zero] at hsx
        omega
    have hsum : odom d m v x + odom d m v (w + Pi.single k (-s)) ≤ nbSum (odom d m v) w := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {j, k}) fun _ _ _ =>
        add_nonneg (hu0 _) (hu0 _))
      rw [sum_pair hij.symm]
      refine add_le_add ?_ ?_
      · rw [hwx]
        exact le_add_of_nonneg_left (hu0 _)
      · rcases hs with h | h
        · rw [h]
          exact le_add_of_nonneg_left (hu0 _)
        · rw [h, neg_neg]
          exact le_add_of_nonneg_right (hu0 _)
    have := hbg.1 w
    rw [finalMass_eq, source_of_ne hw0, huw] at this
    rw [hwz] at hsum
    linarith
  show 0 < finalMass d m v y ∧ finalMass d m v y < 1
  rw [hfy]
  exact ⟨hx, lt_of_le_of_ne hle hne⟩

end LaplacianGrowth.PartialSites
