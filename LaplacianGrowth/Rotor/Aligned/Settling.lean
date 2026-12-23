/-
Adding a particle to the aggregate adds one site. For particle number `j` this site has distance about `(j/π)^{1/2}`
from the origin.
-/
import LaplacianGrowth.Rotor.Aligned.Circularity
import LaplacianGrowth.Rotor.Aligned.Process

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-- After one more particle the counts grow by one at exactly one site, which was unoccupied. -/
theorem released_succ_σ (n : ℕ) :
    ∃ z, (released n).σ z = 0 ∧ (released (n + 1)).σ = (released n).σ + Pi.single z 1 :=
  ⟨(newWalk (released n) (stopTime (released n))).2, Nat.sInf_mem (alignedRelease_holds.1 n),
    stackWalk_σ alignedStack (s := ⟨(released n).σ + Pi.single 0 1, (released n).used⟩) (z := 0)
      (η := (released n).σ) rfl _⟩

/-- The aggregate of `n + 1` particles is the aggregate of `n` particles with one new site. -/
theorem aggregate_succ {n : ℕ} {A A' : Set (Fin 2 → ℤ)} {v v' : (Fin 2 → ℤ) → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v)
    (h' : IsStackAggregate alignedStack (Pi.single 0 ((n + 1 : ℕ) : ℤ)) A' v') : ∃ z, z ∉ A ∧ A' = insert z A := by
  obtain ⟨B, hσ, hB⟩ := alignedRelease_holds.2 n
  obtain ⟨B', hσ', hB'⟩ := alignedRelease_holds.2 (n + 1)
  obtain rfl := (h.unique hB).1
  obtain rfl := (h'.unique hB').1
  obtain ⟨z, hz, hs⟩ := released_succ_σ n
  rw [hσ] at hz
  rw [hσ, hσ'] at hs
  have hzA : z ∉ A := fun hzA => by
    rw [Set.indicator_of_mem hzA] at hz
    exact one_ne_zero hz
  refine ⟨z, hzA, Set.ext fun x => ?_⟩
  have hx := congrFun hs x
  rw [Pi.add_apply, Pi.single_apply] at hx
  rw [Set.mem_insert_iff]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, Set.indicator_of_notMem hzA, zero_add] at hx
    refine iff_of_true ?_ (Or.inl rfl)
    by_contra hc
    rw [Set.indicator_of_notMem hc] at hx
    exact zero_ne_one hx
  · rw [if_neg hxz, add_zero] at hx
    rw [or_iff_right hxz]
    by_cases hxA : x ∈ A
    · refine iff_of_true ?_ hxA
      by_contra hc
      rw [Set.indicator_of_notMem hc, Set.indicator_of_mem hxA] at hx
      exact zero_ne_one hx
    · refine iff_of_false (fun hc => ?_) hxA
      rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hxA] at hx
      exact one_ne_zero hx

/-- A single particle makes no departure. -/
theorem odometer_one {A : Set (Fin 2 → ℤ)} {v : (Fin 2 → ℤ) → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 ((1 : ℕ) : ℤ)) A v) : v = 0 := by
  obtain ⟨l, hl, -, -, hv⟩ := h
  cases l with
  | nil =>
    funext x
    rw [hv]
    rfl
  | cons x t =>
    have h2 : (2 : ℤ) ≤ (Pi.single 0 ((1 : ℕ) : ℤ) : (Fin 2 → ℤ) → ℤ) x := hl.1
    rw [Pi.single_apply] at h2
    split_ifs at h2 <;> omega

/-- With the constant `C` of the circularity bounds, the `j`-th particle settles within `C + 1` of the circle of radius
`√(j/π)`. -/
theorem settling_of_bounds {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
      (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
        zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C))
    (j : ℕ) (hj : 1 ≤ j) (A A' : Set (Fin 2 → ℤ)) (v v' : (Fin 2 → ℤ) → ℕ)
    (h : IsStackAggregate alignedStack (Pi.single 0 ((j - 1 : ℕ) : ℤ)) A v)
    (h' : IsStackAggregate alignedStack (Pi.single 0 (j : ℤ)) A' v') :
    A ⊆ A' ∧ (A' \ A).ncard = 1 ∧ ∀ x ∈ A' \ A, |zdNorm x - Real.sqrt (j / Real.pi)| ≤ C + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨z, hzA, rfl⟩ := aggregate_succ h h'
  have hdiff : insert z A \ A = {z} := by
    rw [Set.insert_sdiff_of_notMem _ hzA, Set.sdiff_self]
    exact insert_empty_eq z
  refine ⟨Set.subset_insert _ _, by rw [hdiff, Set.ncard_singleton], fun x hx => ?_⟩
  rw [hdiff, Set.mem_singleton_iff] at hx
  subst hx
  -- the constant is not negative: one particle makes no departure
  have hC0 : 0 ≤ C := by
    obtain ⟨⟨A₁, v₁, h₁⟩, hb⟩ := hC 1 le_rfl _ rfl
    have h0 : (0 : Fin 2 → ℤ) ∉ zdBall 2 (Real.sqrt ((1 : ℕ) / Real.pi) - C) := fun hm => by
      have := (hb A₁ v₁ h₁).1 hm
      rw [odometer_one h₁] at this
      exact lt_irrefl (0 : ℕ) this
    have h2 : Real.sqrt ((1 : ℕ) / Real.pi) - C ≤ zdNorm (0 : Fin 2 → ℤ) := not_lt.1 h0
    have h3 : zdNorm (0 : Fin 2 → ℤ) = 0 := by simp [zdNorm]
    linarith [Real.sqrt_nonneg ((1 : ℕ) / Real.pi)]
  have hout : zdNorm x < Real.sqrt ((n + 1 : ℕ) / Real.pi) + C :=
    ((hC (n + 1) hj _ rfl).2 _ v' h').2.2 (Set.mem_insert _ _)
  have hstep : Real.sqrt ((n + 1 : ℕ) / Real.pi) ≤ Real.sqrt (n / Real.pi) + 1 := by
    have hπ := Real.pi_gt_three
    have h1 : ((n + 1 : ℕ) : ℝ) / Real.pi ≤ (Real.sqrt (n / Real.pi) + 1) ^ 2 := by
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ n / Real.pi by positivity)
      have h3 : 1 / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        linarith
      have h4 := Real.sqrt_nonneg ((n : ℝ) / Real.pi)
      rw [Nat.cast_add, Nat.cast_one, add_div]
      nlinarith
    calc Real.sqrt ((n + 1 : ℕ) / Real.pi) ≤ Real.sqrt ((Real.sqrt (n / Real.pi) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (n / Real.pi) + 1 := Real.sqrt_sq (by positivity)
  have hin : Real.sqrt (n / Real.pi) - C ≤ zdNorm x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : 0 ≤ zdNorm x := Real.sqrt_nonneg _
      rw [Nat.cast_zero, zero_div, Real.sqrt_zero]
      linarith
    · by_contra hc
      have hb := (hC n hn _ rfl).2 A v h
      exact hzA (hb.2.1 (hb.1 (not_le.1 hc)))
  rw [abs_le]
  constructor <;> linarith

/-- **Where each particle settles.** -/
theorem alignedSettling_holds : alignedSettling := by
  obtain ⟨C, hC⟩ := alignedCircularity_holds
  exact ⟨C + 1, settling_of_bounds hC⟩

end AlignedRotor
