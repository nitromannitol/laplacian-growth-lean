/-
All `2d` signed directions, finiteness, and the classification.
-/
import LaplacianGrowth.Divisible.PartialSites.Extremal
import LaplacianGrowth.Divisible.PartialSites.Equality

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph Finset

variable {d : ℕ} {m : ℝ} {v : ℕ → Site d}

/-- Only neighbors of the finite set `T` can be partially filled. -/
theorem partialSites_finite (hd : 1 ≤ d) (hm : 2 * d + 1 < m) (hv : IsThorough v) : (partialSites d m v).Finite := by
  have hm0 : 0 ≤ m := le_trans (by positivity) hm.le
  have hbg := background hd hm0 hv
  have hT := (stabilizes hd m v hv).2
  have hsigns : (({1, -1} : Set ℤ)).Finite := (Set.finite_singleton _).insert _
  refine (Set.Finite.image2 (fun y (p : Fin d × ℤ) => y + Pi.single p.1 p.2) hT
    ((Set.finite_univ (α := Fin d)).prod hsigns)).subset fun x hx => ?_
  have hx' : 0 < finalMass d m v x ∧ finalMass d m v x < 1 := hx
  have hux : odom d m v x = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (odom_nonneg x)
    rw [hbg.2.1 x h] at hx'
    exact lt_irrefl _ hx'.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := one_lt_odom_zero hd hm hv
    linarith
  have hnb : 0 < nbSum (odom d m v) x := by
    have h := hx'.1
    rw [finalMass_eq, source_of_ne hx0, hux] at h
    linarith
  obtain ⟨k, t, ht, hpos⟩ : ∃ (k : Fin d) (t : ℤ), (t = 1 ∨ t = -1) ∧ 0 < odom d m v (x + Pi.single k t) := by
    by_contra h
    push Not at h
    have : nbSum (odom d m v) x ≤ 0 := by
      refine sum_nonpos fun k _ => ?_
      have h1 := h k 1 (Or.inl rfl)
      have h2 := h k (-1) (Or.inr rfl)
      linarith
    linarith
  have hback : x + Pi.single k t + Pi.single k (-t) = x := by
    rw [Pi.single_neg, add_neg_cancel_right]
  have ht' : -t ∈ ({1, -1} : Set ℤ) := by
    rcases ht with rfl | rfl <;> simp
  generalize odom d m v = u at hpos ⊢
  exact Set.mem_image2.2 ⟨x + Pi.single k t, hpos, (k, -t), ⟨Set.mem_univ k, ht'⟩, hback⟩

theorem atLeast : AtLeast d := by
  intro hd m hm v hv
  have hd1 : 1 ≤ d := by omega
  have hm0 : 0 ≤ m := le_trans (by positivity) hm.le
  have hfin := partialSites_finite hd1 hm hv
  refine ⟨hfin, ?_⟩
  have hT := (stabilizes hd1 m v hv).2
  have h0T : (0 : Site d) ∈ hT.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact zero_lt_one.trans (one_lt_odom_zero hd1 hm hv)
  have hsign : ∀ b : Bool, (if b then (1 : ℤ) else -1) = 1 ∨ (if b then (1 : ℤ) else -1) = -1 := by
    intro b
    cases b <;> simp
  -- for each signed direction an extremal site, with ties broken by a second coordinate
  have hex : ∀ p : Fin d × Bool, ∃ x : Site d, 0 < odom d m v x ∧
      (∀ y, 0 < odom d m v y →
        (if p.2 then (1 : ℤ) else -1) * y p.1 ≤ (if p.2 then (1 : ℤ) else -1) * x p.1) ∧
      x + Pi.single p.1 (if p.2 then (1 : ℤ) else -1) ∈ partialSites d m v := by
    rintro ⟨i, b⟩
    set s : ℤ := if b then 1 else -1 with hsdef
    have hs : s = 1 ∨ s = -1 := hsign b
    haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨x₁, hx₁, hmax₁⟩ := hT.toFinset.exists_max_image (fun y => s * y i) ⟨0, h0T⟩
    obtain ⟨x, hx, hmax₂⟩ :=
      (hT.toFinset.filter fun y => s * y i = s * x₁ i).exists_max_image (fun y => y j)
        ⟨x₁, mem_filter.2 ⟨hx₁, rfl⟩⟩
    rw [mem_filter] at hx
    have hmem : ∀ y : Site d, y ∈ hT.toFinset ↔ 0 < odom d m v y := fun y => Set.Finite.mem_toFinset hT
    have hxpos : 0 < odom d m v x := (hmem x).1 hx.1
    have hmax : ∀ y, 0 < odom d m v y → s * y i ≤ s * x i := fun y hy => by
      rw [hx.2]
      exact hmax₁ y ((hmem y).2 hy)
    refine ⟨x, hxpos, hmax, extremalSite hd m hm v hv i j hj.symm s hs x hxpos hmax fun y hy hys => ?_⟩
    exact hmax₂ y (mem_filter.2 ⟨(hmem y).2 hy, hys.trans hx.2⟩)
  choose x hxpos hmax hpart using hex
  set f : Fin d × Bool → Site d := fun p => x p + Pi.single p.1 (if p.2 then (1 : ℤ) else -1) with hf
  have hinj : Function.Injective f := by
    intro p q h
    by_contra hpq
    -- `f p` is not beyond the range of `T` in the direction of `q`, while `f q` is
    have hq : (if q.2 then (1 : ℤ) else -1) * f q q.1 = (if q.2 then (1 : ℤ) else -1) * x q q.1 + 1 := by
      rw [hf]
      simp only [coord_add_single_same, mul_add]
      cases q.2 <;> simp
    have hp : (if q.2 then (1 : ℤ) else -1) * f p q.1 ≤ (if q.2 then (1 : ℤ) else -1) * x q q.1 := by
      have hle := hmax q (x p) (hxpos p)
      by_cases h1 : q.1 = p.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1.symm h2)
        have h3 : (if q.2 then (1 : ℤ) else -1) * (if p.2 then (1 : ℤ) else -1) = -1 := by
          revert h2
          cases p.2 <;> cases q.2 <;> simp
        have h4 : f p q.1 = x p q.1 + (if p.2 then (1 : ℤ) else -1) := by
          rw [hf, h1]
          exact coord_add_single_same _ _ _
        rw [h4, mul_add, h3]
        omega
      · have h4 : f p q.1 = x p q.1 := by
          rw [hf]
          exact coord_add_single_of_ne _ h1 _
        rwa [h4]
    rw [h] at hp
    omega
  have hsub : Set.range f ⊆ partialSites d m v := by
    rintro _ ⟨p, rfl⟩
    exact hpart p
  calc 2 * d = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hinj]
        simp [mul_comm]
    _ ≤ (partialSites d m v).ncard := Set.ncard_le_ncard hsub hfin

theorem classification : Classification d := by
  intro hd m hm v hv
  have hd1 : 1 ≤ d := by omega
  constructor
  · intro h
    have hnone : ¬(partialSites d m v).Nonempty := by
      rintro ⟨x, hx⟩
      have hx' : 0 < finalMass d m v x ∧ finalMass d m v x < 1 := hx
      rcases h x with h0 | h1
      · rw [h0] at hx'
        exact lt_irrefl _ hx'.1
      · rw [h1] at hx'
        exact lt_irrefl _ hx'.2
    by_contra hc
    rw [not_or] at hc
    rcases lt_trichotomy m (2 * d + 1) with hlt | heq | hgt
    · exact hnone (smallMass hd m hm hlt hc.1 v hv)
    · exact hc.2 heq
    · have := (atLeast hd m hgt v hv).2
      exact hnone (Set.nonempty_of_ncard_ne_zero (by omega))
  · intro h x
    exact zero_or_one_of_eq hd1 h hv x

end LaplacianGrowth.PartialSites
