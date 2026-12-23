/-
A region which cannot hold a component: the path from a point of it to a side.
-/
import LaplacianGrowth.Rotor.Aligned.LongDefs

namespace AlignedRotor

/-- A sequence of real numbers that starts at most `3`, moves up by at most `3` at each step and reaches `L` comes within
`3` of every point `u` of `[0, L)` before it reaches `u`. -/
theorem exists_lt_abs_sub_le (f : ℕ → ℝ) (N : ℕ) (u : ℝ) (hu : 0 ≤ u) (h0 : |f 0| ≤ 3)
    (hstep : ∀ i < N, f (i + 1) - f i ≤ 3) (hN : u < f N) (h3 : 3 < f N) : ∃ i < N, |u - f i| ≤ 3 := by
  classical
  have hex : ∃ i, u ≤ f i := ⟨N, hN.le⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_le hN.le
  rw [abs_le] at h0
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h] at hspec
    refine ⟨0, Nat.pos_of_ne_zero ?_, ?_⟩
    · rintro rfl
      linarith
    · rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2 h
    have hlt : ¬ u ≤ f j := Nat.find_min hex (by omega)
    have hs := hstep j (by omega)
    rw [hj] at hspec
    refine ⟨j, by omega, ?_⟩
    rw [abs_le]
    exact ⟨by linarith [not_le.1 hlt], by linarith⟩

theorem SideExit_holds : SideExit := by
  classical
  intro R p t L x hL hx hpx htx hstep hexit hcomp
  -- the sites joined to `x` by steps inside `R` on which `p` holds
  set r : Z2 → Z2 → Prop := fun a b => b ∈ R ∧ p b ∧ ∃ d, b = a + step d with hr
  have hmem : ∀ z, Relation.ReflTransGen r x z → z ∈ R ∧ p z := by
    intro z hz
    induction hz with
    | refl => exact ⟨hx, hpx⟩
    | tail _ h _ => exact ⟨h.1, h.2.1⟩
  set C : Finset Z2 := R.filter (Relation.ReflTransGen r x) with hC
  have hxC : x ∈ C := Finset.mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
  obtain ⟨z, hz, d, hzd, hpd⟩ := hcomp C ⟨x, hxC⟩ (Finset.filter_subset _ _)
    (fun z hz => (hmem z (Finset.mem_filter.1 hz).2).2)
  have hxz := (Finset.mem_filter.1 hz).2
  have hzR := hmem z hxz
  have hout : z + step d ∉ R := fun h =>
    hzd (Finset.mem_filter.2 ⟨h, hxz.tail ⟨h, hpd, d, rfl⟩⟩)
  have hfar := hexit z hzR.1 d hout hzR.2 hpd
  -- a path from `x` to `z` with its values of `t`
  have hpath : ∀ z, Relation.ReflTransGen r x z → ∃ (n : ℕ) (g : ℕ → Z2), g 0 = x ∧ g n = z ∧
      (∀ i ≤ n, g i ∈ R ∧ p (g i)) ∧ ∀ i < n, ∃ d, g (i + 1) = g i + step d := by
    intro z hz
    induction hz with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => ⟨hx, hpx⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | @tail b c _ h ih =>
      obtain ⟨n, g, h0, hn, hg, hs⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then g i else c, by simpa using h0, by simp, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with h'
        · exact hg i h'
        · exact ⟨h.1, h.2.1⟩
      · intro i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h' | rfl
        · simpa [h'.le, Nat.succ_le_of_lt h'] using hs i h'
        · simpa [hn] using h.2.2
  obtain ⟨n, g, h0, hn, hg, hs⟩ := hpath z hxz
  -- the path continued by the step out of `R`
  set g' : ℕ → Z2 := fun i => if i ≤ n then g i else z + step d with hg'
  have hg'le : ∀ i ≤ n, g' i = g i := fun i hi => if_pos hi
  have hg'last : g' (n + 1) = z + step d := if_neg (by omega)
  have hchange : ∀ i < n + 1, |t (g' (i + 1)) - t (g' i)| ≤ 3 := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h' | h'
    · obtain ⟨e, he⟩ := hs i h'
      rw [hg'le i h'.le, hg'le (i + 1) h', he]
      exact hstep _ (hg i h'.le).1 e
    · rw [h', hg'le n le_rfl, hg'last, hn]
      exact hstep _ hzR.1 d
  obtain ⟨ω, hω, hωfar⟩ : ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧ L ≤ ω * t (z + step d) := by
    rcases le_abs.1 hfar with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hωabs : ∀ a : ℝ, |ω * a| = |a| := by
    intro a
    rcases hω with rfl | rfl <;> simp
  refine ⟨ω, hω, fun u hu => ?_⟩
  have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
  have huL : u < ω * t (z + step d) := lt_of_lt_of_le (lt_of_le_of_lt hu.2 (by linarith)) hωfar
  have hωu : ∀ i ≤ n, |u - ω * t (g i)| ≤ 10 → ∃ z ∈ R, p z ∧ |ω * u - t z| ≤ 10 := by
    intro i hi h
    refine ⟨g i, (hg i hi).1, (hg i hi).2, ?_⟩
    have e : ω * u - t (g i) = ω * (u - ω * t (g i)) := by
      rcases hω with rfl | rfl <;> ring
    rw [e, hωabs]
    exact h
  by_cases h3 : 3 < ω * t (z + step d)
  · obtain ⟨i, hi, h⟩ := exists_lt_abs_sub_le (fun i => ω * t (g' i)) (n + 1) u hu0
      (by simpa [hωabs, hg'le 0 (Nat.zero_le n), h0] using htx)
      (fun i hi => by
        refine le_trans (le_abs_self _) ?_
        rw [← mul_sub, hωabs]
        exact hchange i hi)
      (by simpa [hg'last] using huL) (by simpa [hg'last] using h3)
    have hin : i ≤ n := Nat.lt_succ_iff.1 hi
    rw [hg'le i hin] at h
    exact hωu i hin (h.trans (by norm_num))
  · -- a short region: the starting point already serves
    have h1 : |u - ω * t (g 0)| ≤ 10 := by
      have h2 := abs_le.1 (show |ω * t x| ≤ 3 by rwa [hωabs])
      rw [h0, abs_le]
      exact ⟨by linarith [h2.2], by linarith [h2.1, not_lt.1 h3]⟩
    exact hωu 0 (Nat.zero_le n) h1

end AlignedRotor
