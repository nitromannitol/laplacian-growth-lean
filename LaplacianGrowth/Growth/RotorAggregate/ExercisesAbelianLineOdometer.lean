import LaplacianGrowth.Growth.RotorAggregate.ExercisesAbelianLineSum

/-!
# Rotor aggregation on `ℤ`: the aggregate and the odometer (exercise `x.rotor-1d`, all rotors initially West)

Solution `chapter-solutions.tex`, lines 3544-3590 ("S"), for the rotor mechanism `(East, West)` with all rotors initially
pointing West (the hypothesis `hρ`).

* `exists_odd` (S 3544-3550): for `n = 2k + 1` the aggregate is `{-k, …, k}` and no rotor points East.
* `moveList_σ_line`, `balance`: the particles at a site after a sequence of moves, from the numbers of particles that
  have left its two neighbours in each direction (S 3552-3557).
* `edge_differences`, `sum_differences`, `quadratic_of_site_counts`, `odometer_odd` (S 3552-3577): the odometer `v_{2k+1}`.
* `moveList_eastPath`, `isStackAggregate_succ_of_odd` (S 3546-3547, 3573-3574): particle `2k + 2` moves East from
  `0, 1, …, k` and stops at `k + 1`.
* `rotor_line_west`: the statement of the exercise for all rotors initially West.
-/

namespace LaplacianGrowth.RotorAggregate.ExercisesAbelianLine

open LaplacianGrowth LaplacianGrowth.Stack

/-- The number of arrows used at `x` after the moves of `l` from `n` particles at the origin is the odometer of `l`. -/
theorem used_start (ρ : Stacks (zd 1)) (n : ℕ) (l : List (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    (moveList ρ (start n) l).used x = odometer l x := by
  rw [moveList_used]
  exact Nat.zero_add _

/-- One more particle at the origin: the same moves give the same state with one more particle at the origin. -/
theorem moveList_start_succ (ρ : Stacks (zd 1)) (n : ℕ) (l : List (Fin 1 → ℤ)) :
    moveList ρ (start (n + 1)) l
      = ⟨(moveList ρ (start n) l).σ + Pi.single 0 1, (moveList ρ (start n) l).used⟩ := by
  have e : start (n + 1) = ⟨(start n).σ + Pi.single 0 1, (start n).used⟩ := by
    refine StackState.ext ?_ rfl
    show (Pi.single 0 ((n + 1 : ℕ) : ℤ) : (Fin 1 → ℤ) → ℤ) = Pi.single 0 (n : ℤ) + Pi.single 0 1
    rw [← Pi.single_add, Nat.cast_add, Nat.cast_one]
  rw [e, moveList_add_σ]

/-- A sequence of legal moves stays legal with one more particle at the origin. -/
theorem isLegalSeq_start_succ {ρ : Stacks (zd 1)} {n : ℕ} {l : List (Fin 1 → ℤ)} (hl : IsLegalSeq ρ (start n) l) :
    IsLegalSeq ρ (start (n + 1)) l := by
  have e : start (n + 1) = ⟨(start n).σ + Pi.single 0 1, (start n).used⟩ := by
    refine StackState.ext ?_ rfl
    show (Pi.single 0 ((n + 1 : ℕ) : ℤ) : (Fin 1 → ℤ) → ℤ) = Pi.single 0 (n : ℤ) + Pi.single 0 1
    rw [← Pi.single_add, Nat.cast_add, Nat.cast_one]
  have hc₀ : ∀ x, 0 ≤ (Pi.single 0 1 : (Fin 1 → ℤ) → ℤ) x := fun x => by
    rw [Pi.single_apply]
    split_ifs <;> omega
  rw [e]
  exact hl.add_σ hc₀

/-- S 3554-3564 (the displayed differences): let `f` vanish at `K` and `K + 1`, and suppose that each site `1 ≤ i ≤ K`
ends with one particle, in the form `f(i-1)/2 + f(i+1)/2 - f(i) = 1` for the even counts `f`. Then
`f(x) - f(x+1) = 2(K - x)` for `0 ≤ x < K`. FILL (the solution states the count across an edge without proof): the
number of moves from `x` to `x + 1` minus the number of moves back is `f(x)/2 - f(x+1)/2`, and it equals the number
`K - x` of particles ending in `{x+1, …, K}` by adding the particle counts of the sites `x + 1, …, K` (induction from
the endpoint `K`). -/
theorem edge_differences (f : ℤ → ℕ) (K : ℤ)
    (hrec : ∀ i : ℤ, 1 ≤ i → i ≤ K → (f (i - 1) : ℤ) = 2 + 2 * f i - f (i + 1))
    (h0 : f K = 0) (h1 : f (K + 1) = 0) :
    ∀ x : ℤ, 0 ≤ x → x < K → (f x : ℤ) - f (x + 1) = 2 * (K - x) := by
  have key : ∀ j : ℕ, (j : ℤ) + 1 ≤ K → (f (K - (j + 1)) : ℤ) - f (K - j) = 2 * (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hK
      simp only [Nat.cast_zero, zero_add, sub_zero] at hK ⊢
      have h := hrec K (by omega) le_rfl
      rw [h0, h1] at h
      rw [h, h0]
      norm_num
    | succ j ih =>
      intro hK
      push_cast at hK ⊢
      have h := hrec (K - (j + 1)) (by omega) (by omega)
      have e1 : K - ((j : ℤ) + 1 + 1) = K - (j + 1) - 1 := by ring
      have e2 : K - ((j : ℤ) + 1) + 1 = K - j := by ring
      have h' := ih (by omega)
      rw [e1, h, e2]
      linarith
  intro x hx0 hxK
  have h := key (K - x - 1).toNat (by omega)
  have e : ((K - x - 1).toNat : ℤ) = K - x - 1 := Int.toNat_of_nonneg (by omega)
  rw [e] at h
  have e1 : K - (K - x - 1 + 1) = x := by ring
  have e2 : K - (K - x - 1) = x + 1 := by ring
  rw [e1, e2] at h
  linarith

/-- S 3565-3572 ("summing the differences from the two endpoints"): if `f(K) = 0` and `f(x) - f(x+1) = 2(K - x)` for
`0 ≤ x < K`, then `f(i) = (K - i)(K - i + 1)` for `0 ≤ i ≤ K`. -/
theorem sum_differences (f : ℤ → ℕ) (K : ℤ)
    (hd : ∀ x : ℤ, 0 ≤ x → x < K → (f x : ℤ) - f (x + 1) = 2 * (K - x)) (h0 : f K = 0) :
    ∀ i : ℤ, 0 ≤ i → i ≤ K → (f i : ℤ) = (K - i) * (K - i + 1) := by
  have key : ∀ j : ℕ, (j : ℤ) ≤ K → (f (K - j) : ℤ) = j * (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [h0]
    | succ j ih =>
      intro hK
      push_cast at hK ⊢
      have h := hd (K - (j + 1)) (by omega) (by omega)
      have e : K - ((j : ℤ) + 1) + 1 = K - j := by ring
      rw [e, ih (by omega)] at h
      linear_combination h
  intro i hi0 hiK
  have h := key (K - i).toNat (by omega)
  have e : ((K - i).toNat : ℤ) = K - i := Int.toNat_of_nonneg (by omega)
  rw [e, sub_sub_cancel] at h
  exact h

/-- S 3554-3572 for one side: `edge_differences`, then `sum_differences`. -/
theorem quadratic_of_site_counts (f : ℤ → ℕ) (K : ℤ)
    (hrec : ∀ i : ℤ, 1 ≤ i → i ≤ K → (f (i - 1) : ℤ) = 2 + 2 * f i - f (i + 1))
    (h0 : f K = 0) (h1 : f (K + 1) = 0) :
    ∀ i : ℤ, 0 ≤ i → i ≤ K → (f i : ℤ) = (K - i) * (K - i + 1) :=
  sum_differences f K (edge_differences f K hrec h0 h1) h0

/-- The path of particle `2k + 2`: the moves from the sites `0, 1, …, j - 1`. -/
def eastPath (j : ℕ) : List (Fin 1 → ℤ) := (List.range j).map fun i => ExercisesLine.site (i : ℤ)

theorem eastPath_succ (j : ℕ) : eastPath (j + 1) = eastPath j ++ [ExercisesLine.site (j : ℤ)] := by
  simp [eastPath, List.range_succ]

section West

variable {ρ : Stacks (zd 1)}
  (hρ : ∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x + 1 else x - 1)

include hρ

/-! ### The aggregate for odd `n` -/

/-- S 3544-3550: if `n = 2k + 1`, then `a + b = 2b - 2k` is even, so `a + b = 0` and no rotor points East
(`exists_interval_endpoints`): some sequence of legal moves from `2k + 1` particles at the origin leaves the interval
`{-k, …, k}` occupied, with an even number of moves at every site, and no move outside the interval. -/
theorem exists_odd (k : ℕ) :
    ∃ l : List (Fin 1 → ℤ), IsLegalSeq ρ (start (2 * k + 1)) l ∧
      (moveList ρ (start (2 * k + 1)) l).σ = ind (-(k : ℤ)) k ∧
      (∀ x, ¬ (-(k : ℤ) ≤ x 0 ∧ x 0 ≤ (k : ℤ)) → odometer l x = 0) ∧ ∀ x, Even (odometer l x) := by
  obtain ⟨l, a, b, hl, ha, hb, hab, hσ, hout, h01, heven⟩ := exists_interval_endpoints hρ (2 * k + 1) (by omega)
  push_cast at hab
  have hab0 : a + b = 0 := by omega
  obtain rfl : a = -(k : ℤ) := by omega
  obtain rfl : b = (k : ℤ) := by omega
  refine ⟨l, hl, hσ, fun x hx => ?_, fun x => ?_⟩
  · rw [← used_start ρ (2 * k + 1) l x]
    exact hout x hx
  · rw [← used_start ρ (2 * k + 1) l x]
    exact heven hab0 x

/-! ### The particles at a site, from the moves at its neighbours -/

/-- No arrow at `y` points to a site other than `y + 1` and `y - 1`. -/
theorem arrowCount_other {x y : Fin 1 → ℤ} (h1 : x ≠ y + 1) (h2 : x ≠ y - 1) (m : ℕ) : arrowCount ρ y x m = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : (if Even m then y + 1 else y - 1) ≠ x := by
      split_ifs
      · exact fun h => h1 h.symm
      · exact fun h => h2 h.symm
    rw [arrowCount_succ, ih, hρ, if_neg hne]

/-- S 3552-3557: the particles at `x` after the moves of `l`: the initial number, minus the moves from `x`, plus the
moves from `x - 1` to the East (`⌈v(x-1)/2⌉`) and the moves from `x + 1` to the West (`⌊v(x+1)/2⌋`), `v` the odometer of
`l` (the library `moveList_σ` for the arrows East, West, East, …). -/
theorem moveList_σ_line (σ₀ : (Fin 1 → ℤ) → ℤ) (l : List (Fin 1 → ℤ)) (x : Fin 1 → ℤ) :
    (moveList ρ (StackState.init σ₀) l).σ x
      = σ₀ x - odometer l x + (((odometer l (x - 1) + 1) / 2 : ℕ) : ℤ) + ((odometer l (x + 1) / 2 : ℕ) : ℤ) := by
  have hne : x - 1 ≠ x + 1 := sub_one_ne_add_one x
  have hsum : ∑ᶠ y, (arrowCount ρ y x (odometer l y) : ℤ)
      = ∑ y ∈ ({x - 1, x + 1} : Finset (Fin 1 → ℤ)), (arrowCount ρ y x (odometer l y) : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    rw [Function.mem_support] at hy
    rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hcon
    rw [not_or] at hcon
    apply hy
    rw [arrowCount_other hρ (fun h => hcon.1 (by rw [h, add_sub_cancel_right]))
      (fun h => hcon.2 (by rw [h, sub_add_cancel])), Nat.cast_zero]
  rw [moveList_σ, hsum, Finset.sum_pair hne, arrowCount_east hρ (sub_add_cancel x 1).symm,
    arrowCount_west hρ (add_sub_cancel_right x 1).symm]
  ring

/-- `moveList_σ_line` at the site with coordinate `i`, from `n` particles at the origin. -/
theorem balance (n : ℕ) (l : List (Fin 1 → ℤ)) (i : ℤ) :
    (moveList ρ (start n) l).σ (ExercisesLine.site i)
      = (if i = 0 then (n : ℤ) else 0) - odometer l (ExercisesLine.site i) + (((odometer l (ExercisesLine.site (i - 1)) + 1) / 2 : ℕ) : ℤ)
        + ((odometer l (ExercisesLine.site (i + 1)) / 2 : ℕ) : ℤ) := by
  have h : (Pi.single 0 (n : ℤ) : (Fin 1 → ℤ) → ℤ) (ExercisesLine.site i) = if i = 0 then (n : ℤ) else 0 := by
    rw [Pi.single_apply]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos pt_zero, if_pos rfl]
    · rw [if_neg hi, if_neg fun h => hi (pt_injective (h.trans pt_zero.symm))]
  rw [moveList_σ_line hρ, pt_sub_one, pt_add_one, h]

/-! ### The odometer for odd `n` -/

/-- S 3552-3577: the odometer `v_{2k+1}`. Every rotor ends pointing West, so `v(x)/2` particles have left each site `x`
in each direction. Every site `1 ≤ x ≤ k` ends with one particle, so by `edge_differences` (the count of the particles
ending in `{x+1, …, k}`, S 3554-3557) `v(x) - v(x+1) = 2(k - x)` for `0 ≤ x < k`, and the same on the negative side.
No particle reaches `k + 1` or `-k - 1`, so `v(k) = v(-k) = 0`, and summing the differences from the two endpoints
(`sum_differences`) gives `v(x) = (k - |x|)(k - |x| + 1)` for `|x| ≤ k`, and `v(x) = 0` for `|x| > k`. -/
theorem odometer_odd (k : ℕ) {l : List (Fin 1 → ℤ)}
    (hσ : (moveList ρ (start (2 * k + 1)) l).σ = ind (-(k : ℤ)) k)
    (hout : ∀ x, ¬ (-(k : ℤ) ≤ x 0 ∧ x 0 ≤ (k : ℤ)) → odometer l x = 0) (heven : ∀ x, Even (odometer l x))
    (x : Fin 1 → ℤ) :
    (odometer l x : ℤ) = if |x 0| ≤ (k : ℤ) then ((k : ℤ) - |x 0|) * ((k : ℤ) - |x 0| + 1) else 0 := by
  have hbal := balance hρ (2 * k + 1) l
  rw [hσ] at hbal
  have hin : ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ (k : ℤ) → ind (-(k : ℤ)) k (ExercisesLine.site i) = 1 := fun i h1 h2 =>
    ind_of_mem (x := ExercisesLine.site i) ⟨h1, h2⟩
  have hnotin : ∀ i : ℤ, ¬ (-(k : ℤ) ≤ i ∧ i ≤ (k : ℤ)) → ind (-(k : ℤ)) k (ExercisesLine.site i) = 0 := fun i h =>
    ind_of_notMem (x := ExercisesLine.site i) h
  have hzero : ∀ i : ℤ, ¬ (-(k : ℤ) ≤ i ∧ i ≤ (k : ℤ)) → odometer l (ExercisesLine.site i) = 0 := fun i h => hout (ExercisesLine.site i) h
  -- the positive side
  have hf := quadratic_of_site_counts (fun i => odometer l (ExercisesLine.site i)) k
    (fun i hi1 hik => by
      have h := hbal i
      rw [hin i (by omega) hik, if_neg (by omega)] at h
      obtain ⟨c0, h0⟩ := heven (ExercisesLine.site (i - 1))
      obtain ⟨c1, h1⟩ := heven (ExercisesLine.site i)
      obtain ⟨c2, h2⟩ := heven (ExercisesLine.site (i + 1))
      show (odometer l (ExercisesLine.site (i - 1)) : ℤ) = 2 + 2 * odometer l (ExercisesLine.site i) - odometer l (ExercisesLine.site (i + 1))
      omega)
    (by
      have h := hbal (k + 1)
      rw [hnotin _ (by omega), if_neg (by omega), add_sub_cancel_right] at h
      have hz := hzero ((k : ℤ) + 1) (by omega)
      show odometer l (ExercisesLine.site (k : ℤ)) = 0
      omega)
    (hzero _ (by omega))
  -- the negative side
  have hg := quadratic_of_site_counts (fun i => odometer l (ExercisesLine.site (-i))) k
    (fun i hi1 hik => by
      have h := hbal (-i)
      rw [hin (-i) (by omega) (by omega), if_neg (by omega)] at h
      obtain ⟨c0, h0⟩ := heven (ExercisesLine.site (-i + 1))
      obtain ⟨c1, h1⟩ := heven (ExercisesLine.site (-i))
      obtain ⟨c2, h2⟩ := heven (ExercisesLine.site (-i - 1))
      have e1 : -(i - 1) = -i + 1 := by ring
      have e2 : -(i + 1) = -i - 1 := by ring
      show (odometer l (ExercisesLine.site (-(i - 1))) : ℤ) = 2 + 2 * odometer l (ExercisesLine.site (-i)) - odometer l (ExercisesLine.site (-(i + 1)))
      rw [e1, e2]
      omega)
    (by
      have h := hbal (-(k : ℤ) - 1)
      rw [hnotin _ (by omega), if_neg (by omega), sub_add_cancel] at h
      have hz := hzero (-(k : ℤ) - 1) (by omega)
      obtain ⟨c, hc⟩ := heven (ExercisesLine.site (-(k : ℤ)))
      show odometer l (ExercisesLine.site (-(k : ℤ))) = 0
      omega)
    (hzero _ (by omega))
  have hx : odometer l x = odometer l (ExercisesLine.site (x 0)) := by rw [Explodes.zs_eta]
  by_cases hk : |x 0| ≤ (k : ℤ)
  · rw [if_pos hk, hx]
    have hk' := abs_le.1 hk
    rcases le_total 0 (x 0) with h | h
    · rw [abs_of_nonneg h]
      exact hf (x 0) h hk'.2
    · have h' := hg (-(x 0)) (by omega) (by omega)
      rw [neg_neg] at h'
      rw [abs_of_nonpos h]
      exact h'
  · rw [if_neg hk, hout x fun h => hk (abs_le.2 h), Nat.cast_zero]

/-! ### Particle `2k + 2` -/

/-- S 3546-3547, 3573-3574: when the interval `{a, …, b}` with `a ≤ 0` is occupied, no rotor points East and one more
particle is at the origin, the moves from the sites `0, 1, …, j - 1` (`j ≤ b + 1`) are legal and bring the particle to
the site `j`: each of these rotors turns East. -/
theorem moveList_eastPath {s : StackState (Fin 1 → ℤ)} {a b : ℤ} (hσ : s.σ = ind a b + Pi.single 0 1) (ha : a ≤ 0)
    (heven : ∀ x, Even (s.used x)) (j : ℕ) (hj : (j : ℤ) ≤ b + 1) :
    IsLegalSeq ρ s (eastPath j) ∧ (moveList ρ s (eastPath j)).σ = ind a b + Pi.single (ExercisesLine.site (j : ℤ)) 1 ∧
      ∀ x, (moveList ρ s (eastPath j)).used x = s.used x + if 0 ≤ x 0 ∧ x 0 < (j : ℤ) then 1 else 0 := by
  induction j with
  | zero =>
    refine ⟨trivial, ?_, fun x => ?_⟩
    · rw [Nat.cast_zero, pt_zero]
      exact hσ
    · have hx : ¬ (0 ≤ x 0 ∧ x 0 < ((0 : ℕ) : ℤ)) := by
        push_cast
        omega
      simp [eastPath]
  | succ j ih =>
    have hjb : (j : ℤ) ≤ b := by
      push_cast at hj
      omega
    obtain ⟨hl, hσj, huj⟩ := ih (by omega)
    have hu : (moveList ρ s (eastPath j)).used (ExercisesLine.site (j : ℤ)) = s.used (ExercisesLine.site (j : ℤ)) := by
      rw [huj, if_neg (by simp), Nat.add_zero]
    have hhead : (zd 1).head (ExercisesLine.site (j : ℤ)) (ρ (ExercisesLine.site (j : ℤ)) ((moveList ρ s (eastPath j)).used (ExercisesLine.site (j : ℤ))))
        = ExercisesLine.site ((j + 1 : ℕ) : ℤ) := by
      rw [hu, hρ, if_pos (heven _), pt_add_one, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, fun x => ?_⟩
    · rw [eastPath_succ, isLegalSeq_concat]
      refine ⟨hl, ?_⟩
      rw [hσj, Pi.add_apply, Pi.single_eq_same, ind_of_mem (x := ExercisesLine.site (j : ℤ)) ⟨by show a ≤ (j : ℤ); omega, hjb⟩]
      norm_num
    · rw [eastPath_succ, moveList_concat]
      show (moveList ρ s (eastPath j)).σ - Pi.single (ExercisesLine.site (j : ℤ)) 1 + Pi.single ((zd 1).head (ExercisesLine.site (j : ℤ))
        (ρ (ExercisesLine.site (j : ℤ)) ((moveList ρ s (eastPath j)).used (ExercisesLine.site (j : ℤ))))) 1 = _
      rw [hhead, hσj]
      abel
    · rw [eastPath_succ, moveList_concat]
      show ((moveList ρ s (eastPath j)).used + Pi.single (ExercisesLine.site (j : ℤ)) 1 : (Fin 1 → ℤ) → ℕ) x = _
      have hiff : x = ExercisesLine.site (j : ℤ) ↔ x 0 = (j : ℤ) := ⟨fun h => by rw [h], fun h => ext0 h⟩
      rw [Pi.add_apply, huj, Pi.single_apply]
      simp only [hiff]
      push_cast
      split_ifs <;> omega

/-- S 3546-3550, 3573-3574: after `2k + 1` particles (the interval `{-k, …, k}` occupied, no rotor pointing East),
particle `2k + 2` moves East from `0, 1, …, k` and stops at `k + 1`. Hence `A^R_{2k+2} = {-k, …, k + 1}` and
`v_{2k+2} = v_{2k+1} + 𝟙_{{0, …, k}}`. -/
theorem isStackAggregate_succ_of_odd (k : ℕ) {l : List (Fin 1 → ℤ)} (hl : IsLegalSeq ρ (start (2 * k + 1)) l)
    (hσ : (moveList ρ (start (2 * k + 1)) l).σ = ind (-(k : ℤ)) k) (heven : ∀ x, Even (odometer l x)) :
    IsStackAggregate ρ (Pi.single 0 ((2 * k + 1 + 1 : ℕ) : ℤ)) {x | -(k : ℤ) ≤ x 0 ∧ x 0 ≤ (k : ℤ) + 1}
      (fun x => odometer l x + if 0 ≤ x 0 ∧ x 0 ≤ (k : ℤ) then 1 else 0) := by
  have hm := moveList_start_succ ρ (2 * k + 1) l
  have hmσ : (moveList ρ (start (2 * k + 1 + 1)) l).σ = ind (-(k : ℤ)) k + Pi.single 0 1 := by rw [hm, hσ]
  have hmu : ∀ x, Even ((moveList ρ (start (2 * k + 1 + 1)) l).used x) := fun x => by
    rw [used_start]
    exact heven x
  obtain ⟨hP, hσP, huP⟩ := moveList_eastPath hρ hmσ (by omega) hmu (k + 1) (by push_cast; omega)
  have hfinal : (moveList ρ (start (2 * k + 1 + 1)) (l ++ eastPath (k + 1))).σ = ind (-(k : ℤ)) (k + 1) := by
    rw [moveList_append, hσP, ind_add_single_right (by omega) (by simp)]
  refine ⟨l ++ eastPath (k + 1), (isLegalSeq_append ρ _ l _).2 ⟨isLegalSeq_start_succ hl, hP⟩, fun x => ?_, ?_, ?_⟩
  · rw [hfinal]
    exact ind_le_one _ _ _
  · ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hfinal, ind_eq_one_iff]
  · funext x
    have h := huP x
    rw [moveList_used ρ (moveList ρ (start (2 * k + 1 + 1)) l) (eastPath (k + 1)) x] at h
    unfold odometer at h ⊢
    rw [List.count_append]
    push_cast at h
    split_ifs at h ⊢ <;> omega

/-! ### The exercise, all rotors initially West -/

/-- `x.rotor-1d`, all rotors initially pointing West (S 3516-3590): for every `n ≥ 1` the rotor aggregate exists, it is
the interval `{-⌊(n-1)/2⌋, …, ⌊n/2⌋}` (that is `{-k, …, k}` for `n = 2k + 1` and `{-k, …, k + 1}` for `n = 2k + 2`), and
the odometer is `v_{2k+1}(x) = (k - |x|)(k - |x| + 1)` for `|x| ≤ k` and `0` otherwise, and for `n = 2k`,
`v_{2k} = v_{2k-1} + 𝟙_{{0, …, k-1}}`, the printed formula. By `c.abelianproperty` (`IsStackAggregate.unique`) the aggregate
and the odometer of every complete sequence of legal moves are those of the sequence that releases the particles one at
a time (`exists_odd`, `odometer_odd`, `isStackAggregate_succ_of_odd`). -/
theorem rotor_line_west (n : ℕ) (hn : 1 ≤ n) :
    (∃ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
      A = {x | -(((n - 1) / 2 : ℕ) : ℤ) ≤ x 0 ∧ x 0 ≤ ((n / 2 : ℕ) : ℤ)} ∧
      (∀ k : ℕ, n = 2 * k + 1 → ∀ x : Fin 1 → ℤ,
        (v x : ℤ) = if |x 0| ≤ (k : ℤ) then ((k : ℤ) - |x 0|) * ((k : ℤ) - |x 0| + 1) else 0) ∧
      (∀ k : ℕ, n = 2 * k → ∀ x : Fin 1 → ℤ,
        (v x : ℤ) =
          if -((k : ℤ) - 1) ≤ x 0 ∧ x 0 ≤ -1 then (x 0 + (k : ℤ) - 1) * (x 0 + (k : ℤ))
          else if 0 ≤ x 0 ∧ x 0 ≤ (k : ℤ) - 1 then ((k : ℤ) - x 0) * ((k : ℤ) - x 0 - 1) + 1
          else 0) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- `n = 2 (m + 1)`
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e]
    obtain ⟨l, hl, hσ, hout, heven⟩ := exists_odd hρ m
    have hodo := odometer_odd hρ m hσ hout heven
    have hagg := isStackAggregate_succ_of_odd hρ m hl hσ heven
    refine ⟨⟨_, _, hagg⟩, fun A v h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.unique hagg
    refine ⟨?_, fun k' hk' x => ?_, fun k' hk' x => ?_⟩
    · have e1 : (2 * m + 1 + 1 - 1) / 2 = m := by omega
      have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [e1, e2, Nat.cast_add, Nat.cast_one]
    · omega
    · obtain rfl : k' = m + 1 := by omega
      show ((odometer l x + if 0 ≤ x 0 ∧ x 0 ≤ (m : ℤ) then 1 else 0 : ℕ) : ℤ) = _
      rw [Nat.cast_add, hodo x]
      push_cast
      rcases lt_or_ge (x 0) 0 with h0 | h0
      · rw [abs_of_neg h0]
        split_ifs <;> first | omega | ring
      · rw [abs_of_nonneg h0]
        split_ifs <;> first | omega | ring
  · -- `n = 2k + 1`
    obtain ⟨l, hl, hσ, hout, heven⟩ := exists_odd hρ k
    have hodo := odometer_odd hρ k hσ hout heven
    have hagg : IsStackAggregate ρ (Pi.single 0 ((2 * k + 1 : ℕ) : ℤ)) {x | -(k : ℤ) ≤ x 0 ∧ x 0 ≤ (k : ℤ)}
        (odometer l) :=
      ⟨l, hl, fun x => by rw [hσ]; exact ind_le_one _ _ _,
        Set.ext fun x => by rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hσ, ind_eq_one_iff], rfl⟩
    refine ⟨⟨_, _, hagg⟩, fun A v h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.unique hagg
    refine ⟨?_, fun k' hk' x => ?_, fun k' hk' x => ?_⟩
    · have e1 : (2 * k + 1 - 1) / 2 = k := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      rw [e1, e2]
    · obtain rfl : k' = k := by omega
      exact hodo x
    · omega

end West

end LaplacianGrowth.RotorAggregate.ExercisesAbelianLine
