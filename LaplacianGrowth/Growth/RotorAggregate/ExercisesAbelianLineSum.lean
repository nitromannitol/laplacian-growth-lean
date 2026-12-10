import LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelianLine

/-!
# Rotor aggregation on `ℤ`: the endpoints of the aggregate (exercise `x.rotor-1d`, second step)

Solution `chapter-solutions.tex`, lines 3531-3550 ("S"), for the rotor mechanism `(East, West)` with all rotors initially
pointing West (the hypothesis `hρ`).

* `posSum σ` is the sum of the particle positions and `eastCount u` is the number of rotors pointing East when `u x`
  arrows have been used at `x` (the rotor at `x` points East exactly when `u x` is odd).
* `posSum_sub_eastCount`, `posSum_eq_eastCount` (S 3531-3536): each move changes the two quantities by the same amount,
  so they stay equal.
* `posSum_ind` (S 3539): the sum of the positions of the particles of `{a, …, b}` is `n(a + b)/2`.
* `exists_interval_endpoints` (S 3537-3544): `0 ≤ n(a + b)/2 ≤ n - 1`, hence `a + b ∈ {0, 1}`; and if `a + b = 0` then no
  rotor points East.
-/

namespace LaplacianGrowth.RotorAggregate.ExercisesAbelianLine

open LaplacianGrowth LaplacianGrowth.Stack

/-- FILL: adding the value `c` at one site adds `c` to a finite sum over all sites. -/
theorem finsum_add_single {V : Type*} [DecidableEq V] (f : V → ℤ) (hf : (Function.support f).Finite) (p : V)
    (c : ℤ) : ∑ᶠ x, (f x + (Pi.single p c : V → ℤ) x) = ∑ᶠ x, f x + c := by
  have hs : (Function.support fun x => (Pi.single p c : V → ℤ) x).Finite :=
    (Set.finite_singleton p).subset Pi.support_single_subset
  rw [finsum_add_distrib hf hs, finsum_eq_single (fun x => (Pi.single p c : V → ℤ) x) p fun x hx => by
      show (Pi.single p c : V → ℤ) x = 0
      rw [Pi.single_eq_of_ne hx],
    Pi.single_eq_same]

/-- The sum of the particle positions of the configuration `σ` (S 3533). -/
noncomputable def posSum (σ : (Fin 1 → ℤ) → ℤ) : ℤ := ∑ᶠ x, x 0 * σ x

/-- The number of rotors pointing East (S 3533-3534) when `u x` arrows of the stack at `x` have been used: a move from `x`
to `x + 1` turns the rotor at `x` from West to East and a move from `x` to `x - 1` turns it back (S 3531-3532), so the rotor
at `x` points East exactly when `u x` is odd. -/
noncomputable def eastCount (u : (Fin 1 → ℤ) → ℕ) : ℤ := ∑ᶠ x, ((u x % 2 : ℕ) : ℤ)

theorem coord_mul_single (p : Fin 1 → ℤ) (c : ℤ) (y : Fin 1 → ℤ) :
    y 0 * (Pi.single p c : (Fin 1 → ℤ) → ℤ) y = (Pi.single p (p 0 * c) : (Fin 1 → ℤ) → ℤ) y := by
  by_cases h : y = p
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

/-- Adding `c` particles at `p` adds `c` times the position of `p` to the sum of the positions. -/
theorem posSum_add_single (σ : (Fin 1 → ℤ) → ℤ) (hσ : (Function.support σ).Finite) (p : Fin 1 → ℤ) (c : ℤ) :
    posSum (σ + Pi.single p c) = posSum σ + p 0 * c := by
  unfold posSum
  have h : ∀ x : Fin 1 → ℤ,
      x 0 * (σ + Pi.single p c : (Fin 1 → ℤ) → ℤ) x = x 0 * σ x + (Pi.single p (p 0 * c) : (Fin 1 → ℤ) → ℤ) x :=
    fun x => by rw [Pi.add_apply, mul_add, coord_mul_single]
  simp only [h]
  exact finsum_add_single _ (hσ.subset fun x hx => by
    rw [Function.mem_support] at hx ⊢
    exact right_ne_zero_of_mul hx) p _

/-- One more arrow used at `x` turns the rotor at `x`: to the East if it pointed West (`u x` even), back to the West
otherwise. -/
theorem eastCount_add_single (u : (Fin 1 → ℤ) → ℕ) (hu : (Function.support u).Finite) (x : Fin 1 → ℤ) :
    eastCount (u + Pi.single x 1) = eastCount u + if Even (u x) then 1 else -1 := by
  unfold eastCount
  have h : ∀ y : Fin 1 → ℤ, (((u + Pi.single x 1 : (Fin 1 → ℤ) → ℕ) y % 2 : ℕ) : ℤ)
      = ((u y % 2 : ℕ) : ℤ) + (Pi.single x (if Even (u x) then 1 else -1) : (Fin 1 → ℤ) → ℤ) y := by
    intro y
    by_cases hy : y = x
    · subst hy
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
      split_ifs with he
      · obtain ⟨c, hc⟩ := he
        omega
      · obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 he
        omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy, add_zero, add_zero]
  simp only [h]
  exact finsum_add_single _ (hu.subset fun y hy => by
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp [h0]) x _

/-- No particle position is counted for `c` particles at the origin. -/
theorem posSum_single_zero (c : ℤ) : posSum (Pi.single 0 c) = 0 := by
  unfold posSum
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [coord_mul_single]
  simp

/-! ### Sums over an interval -/

theorem ind_support_finite (a b : ℤ) : (Function.support (ind a b)).Finite := by
  refine ((Finset.Icc a b).image ExercisesLine.site).finite_toSet.subset fun x hx => ?_
  rw [Function.mem_support] at hx
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hne
  exact hx (ind_of_notMem fun h => hne ⟨x 0, Finset.mem_Icc.2 h, Explodes.zs_eta x⟩)

theorem ind_empty (a : ℤ) : ind a (a - 1) = 0 := funext fun x => ind_of_notMem (by omega)

/-- S 3539: the sum of the positions of the `m` particles of the interval `{a, …, a + m - 1}` is `m(a + b)/2` with
`b = a + m - 1` (FILL: induction on `m`). -/
theorem posSum_ind (a : ℤ) (m : ℕ) : 2 * posSum (ind a (a + m - 1)) = (2 * a + m - 1) * m := by
  induction m with
  | zero =>
    have h : ind a (a + ((0 : ℕ) : ℤ) - 1) = 0 := by
      rw [Nat.cast_zero, add_zero]
      exact ind_empty a
    rw [h]
    simp [posSum]
  | succ m ih =>
    have e : a + ((m + 1 : ℕ) : ℤ) - 1 = (a + m - 1) + 1 := by
      push_cast
      ring
    have hp : (ExercisesLine.site (a + m)) 0 = (a + m - 1) + 1 := by simp
    rw [e, ← ind_add_single_right (by omega) hp, posSum_add_single _ (ind_support_finite _ _), mul_add, ih]
    push_cast
    ring

/-- The interval `{a, …, a + m - 1}` has `m` particles (FILL: induction on `m`). -/
theorem finsum_ind (a : ℤ) (m : ℕ) : ∑ᶠ x, ind a (a + m - 1) x = m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, ind_empty]
    simp
  | succ m ih =>
    have e : a + ((m + 1 : ℕ) : ℤ) - 1 = (a + m - 1) + 1 := by
      push_cast
      ring
    have hp : (ExercisesLine.site (a + m)) 0 = (a + m - 1) + 1 := by simp
    have h := finsum_add_single (ind a (a + m - 1)) (ind_support_finite _ _) (ExercisesLine.site (a + m)) 1
    rw [e, ← ind_add_single_right (by omega) hp]
    simp only [Pi.add_apply]
    rw [h, ih, Nat.cast_add, Nat.cast_one]

/-! ### The sum of the positions equals the number of rotors pointing East -/

/-- A move at `x` turns the rotor at `x`. -/
theorem eastCount_move (ρ : Stacks (zd 1)) (s : StackState (Fin 1 → ℤ)) (hu : (Function.support s.used).Finite)
    (x : Fin 1 → ℤ) : eastCount (move ρ s x).used = eastCount s.used + if Even (s.used x) then 1 else -1 :=
  eastCount_add_single s.used hu x

section West

variable {ρ : Stacks (zd 1)}
  (hρ : ∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x + 1 else x - 1)

include hρ

/-- A move at `x` sends one particle from `x` to `x + 1` if the rotor at `x` pointed West (an even number of arrows used
at `x`) and to `x - 1` otherwise. -/
theorem move_σ (s : StackState (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    (move ρ s x).σ = s.σ + Pi.single x (-1) + Pi.single (if Even (s.used x) then x + 1 else x - 1) 1 := by
  show s.σ - Pi.single x 1 + Pi.single ((zd 1).head x (ρ x (s.used x))) 1 = _
  rw [hρ, Pi.single_neg, ← sub_eq_add_neg]

/-- S 3531-3532: a move from `x` to `x + 1` adds one to the sum of the particle positions, a move from `x` to `x - 1`
subtracts one. -/
theorem posSum_move (s : StackState (Fin 1 → ℤ)) (hs : (Function.support s.σ).Finite) (x : Fin 1 → ℤ) :
    posSum (move ρ s x).σ = posSum s.σ + if Even (s.used x) then 1 else -1 := by
  have hs' : (Function.support (s.σ + Pi.single x (-1))).Finite :=
    (hs.union ((Set.finite_singleton x).subset Pi.support_single_subset)).subset (Function.support_add _ _)
  rw [move_σ hρ, posSum_add_single _ hs', posSum_add_single _ hs]
  split_ifs <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] <;> ring

/-- S 3532-3534: each move changes the sum of the particle positions and the number of rotors pointing East by the same
amount. -/
theorem posSum_sub_eastCount (s : StackState (Fin 1 → ℤ)) (hs : (Function.support s.σ).Finite)
    (hu : (Function.support s.used).Finite) (l : List (Fin 1 → ℤ)) :
    posSum (moveList ρ s l).σ - eastCount (moveList ρ s l).used = posSum s.σ - eastCount s.used := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have hu' : (Function.support (move ρ s x).used).Finite :=
      show (Function.support (s.used + Pi.single x 1)).Finite from
        (hu.union ((Set.finite_singleton x).subset Pi.support_single_subset)).subset (Function.support_add _ _)
    rw [moveList_cons, ih (move ρ s x) (support_moveList_finite ρ hs [x]) hu', posSum_move hρ s hs,
      eastCount_move ρ s hu]
    ring

/-- S 3534-3536: releasing a particle at the origin changes neither quantity, so after every sequence of moves from
`n` particles at the origin the sum of the particle positions equals the number of rotors pointing East. -/
theorem posSum_eq_eastCount (n : ℕ) (l : List (Fin 1 → ℤ)) :
    posSum (moveList ρ (start n) l).σ = eastCount (moveList ρ (start n) l).used := by
  have h := posSum_sub_eastCount hρ (start n) ((Set.finite_singleton 0).subset Pi.support_single_subset)
    (Set.finite_empty.subset fun x hx => (hx rfl).elim) l
  have h1 : posSum (start n).σ = 0 := posSum_single_zero _
  have h2 : eastCount (start n).used = 0 := by simp [eastCount, StackState.init]
  rw [h1, h2] at h
  linarith

/-- S 3537-3544: for every `n ≥ 1` some sequence of legal moves from `n` particles at the origin leaves the interval
`{a, …, b}` occupied, with `a ≤ 0 ≤ b` and `b - a + 1 = n` (`exists_interval`). Only rotors in `{a, …, b}` have turned,
and the rotor at the site occupied last has never turned, so at most `n - 1` rotors point East; the sum of the positions
is `n(a + b)/2` (`posSum_ind`) and equals the number of rotors pointing East (`posSum_eq_eastCount`), hence
`0 ≤ n(a + b)/2 ≤ n - 1` and `a + b` is `0` or `1`. If `a + b = 0` then no rotor points East: every site has used an even
number of arrows. -/
theorem exists_interval_endpoints (n : ℕ) (hn : 1 ≤ n) :
    ∃ (l : List (Fin 1 → ℤ)) (a b : ℤ),
      IsLegalSeq ρ (start n) l ∧ a ≤ 0 ∧ 0 ≤ b ∧ b - a + 1 = n ∧
      (moveList ρ (start n) l).σ = ind a b ∧
      (∀ x, ¬ (a ≤ x 0 ∧ x 0 ≤ b) → (moveList ρ (start n) l).used x = 0) ∧
      (a + b = 0 ∨ a + b = 1) ∧ (a + b = 0 → ∀ x, Even ((moveList ρ (start n) l).used x)) := by
  obtain ⟨l, a, b, p, hl, ha, hb, hab, hσ, hout, hp, hp0⟩ := exists_interval hρ n hn
  have hinv := posSum_eq_eastCount hρ n l
  rw [hσ] at hinv
  set u := (moveList ρ (start n) l).used with hu
  have hbe : b = a + n - 1 := by omega
  have hΦ : 2 * posSum (ind a b) = (a + b) * n := by
    rw [hbe, posSum_ind]
    ring
  have hufin : (Function.support fun x => ((u x % 2 : ℕ) : ℤ)).Finite := by
    refine (ind_support_finite a b).subset fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    have hx' : ¬ (a ≤ x 0 ∧ x 0 ≤ b) := fun h => by
      rw [ind_of_mem h] at h0
      exact one_ne_zero h0
    show ((u x % 2 : ℕ) : ℤ) = 0
    rw [hout x hx']
    norm_num
  have hE0 : 0 ≤ eastCount u := finsum_nonneg fun x => Int.natCast_nonneg _
  have hE1 : eastCount u ≤ n - 1 := by
    have hg : (Function.support fun x => ind a b x + (Pi.single p (-1) : (Fin 1 → ℤ) → ℤ) x).Finite :=
      ((ind_support_finite a b).union ((Set.finite_singleton p).subset Pi.support_single_subset)).subset
        (Function.support_add _ _)
    have hle : (fun x => ((u x % 2 : ℕ) : ℤ)) ≤ fun x => ind a b x + (Pi.single p (-1) : (Fin 1 → ℤ) → ℤ) x := by
      intro x
      show ((u x % 2 : ℕ) : ℤ) ≤ ind a b x + (Pi.single p (-1) : (Fin 1 → ℤ) → ℤ) x
      by_cases hxp : x = p
      · subst hxp
        rw [Pi.single_eq_same, ind_of_mem hp, hp0]
        norm_num
      · rw [Pi.single_eq_of_ne hxp, add_zero]
        by_cases hx : a ≤ x 0 ∧ x 0 ≤ b
        · rw [ind_of_mem hx]
          omega
        · rw [ind_of_notMem hx, hout x hx]
          norm_num
    have h1 := finsum_le_finsum' hufin hg hle
    rw [finsum_add_single _ (ind_support_finite a b), hbe, finsum_ind] at h1
    show (∑ᶠ x, ((u x % 2 : ℕ) : ℤ)) ≤ n - 1
    linarith
  have hmul : (a + b) * n = 2 * eastCount u := by rw [← hΦ, hinv]
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ a + b := by
    by_contra h
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ -(a + b) - 1 by omega) (show (0 : ℤ) ≤ n by omega)]
  have h1 : a + b ≤ 1 := by
    by_contra h
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ a + b - 2 by omega) (show (0 : ℤ) ≤ n by omega)]
  refine ⟨l, a, b, hl, ha, hb, hab, hσ, hout, by omega, fun hab0 x => ?_⟩
  have hE : eastCount u = 0 := by
    rw [hab0, zero_mul] at hmul
    omega
  have hx := single_le_finsum x hufin fun y => Int.natCast_nonneg _
  have hx' : ((u x % 2 : ℕ) : ℤ) ≤ 0 := by
    rw [← hE]
    exact hx
  show Even (u x)
  exact Nat.even_iff.2 (by omega)

end West

end LaplacianGrowth.RotorAggregate.ExercisesAbelianLine
