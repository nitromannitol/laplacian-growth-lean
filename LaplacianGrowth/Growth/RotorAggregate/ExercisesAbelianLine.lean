import LaplacianGrowth.Stack.Existence

/-!
# Rotor aggregation on `ℤ`: the aggregate is an interval (exercise `x.rotor-1d`, first step)

`chapter-rotor-router-single-source.tex`, lines 733-742; solution `chapter-solutions.tex`, lines 3515-3601 ("S"). This file
has the first paragraph of the solution (S 3516-3529).

`ℤ` is `ℤ^1 = Fin 1 → ℤ` with the digraph `zd 1`; `pt i` is the site with coordinate `i`, East of `x` is `x + 1` and West
of `x` is `x - 1`. The rotor mechanism `(East, West)` with all rotors initially pointing West is the stack `ρ` whose
successive arrows at every site point East, West, East, West, … (S 3516-3517): the hypothesis `hρ` of the lemmas.

* `isRotorStack`: such a stack is a rotor stack.
* `arrowCount_east`, `arrowCount_west`, `unbounded_neighbours`, `unbounded_east` (S 3520-3525): a site left infinitely
  often sends the particle to both neighbours infinitely often, and so on along the interval.
* `exists_release` (S 3518-3527): if the occupied sites form an interval, a particle released in it moves only from sites
  of the interval and stops at one of the two sites neighbouring the interval.
* `exists_interval` (S 3517-3529): by induction on `n`, releasing `n` particles at the origin one at a time gives
  `A^R_n = {a, …, b}` with `a ≤ 0 ≤ b` and `b - a + 1 = n`; only rotors in `{a, …, b}` have turned, and the rotor at the
  site occupied last has never turned (S 3537-3538).
-/

namespace LaplacianGrowth.RotorAggregate.ExercisesAbelianLine

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### Sites of `ℤ^1` -/

/-- Two sites of `ℤ^1` with the same coordinate are equal. -/
theorem ext0 {x y : Fin 1 → ℤ} (h : x 0 = y 0) : x = y :=
  funext fun i => by rw [Subsingleton.elim i 0]; exact h

theorem pt_add_one (i : ℤ) : ExercisesLine.site i + 1 = ExercisesLine.site (i + 1) := ext0 (by simp)

theorem pt_sub_one (i : ℤ) : ExercisesLine.site i - 1 = ExercisesLine.site (i - 1) := ext0 (by simp)

theorem pt_zero : ExercisesLine.site 0 = 0 := ext0 (by simp)

theorem pt_injective {i j : ℤ} (h : ExercisesLine.site i = ExercisesLine.site j) : i = j := congrFun h 0

/-- West of `x` is not East of `x`. -/
theorem sub_one_ne_add_one (x : Fin 1 → ℤ) : x - 1 ≠ x + 1 := fun h => by
  have h0 := congrFun h 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h0
  omega

/-- The initial state of `n` particles at the origin. -/
abbrev start (n : ℕ) : StackState (Fin 1 → ℤ) := StackState.init (Pi.single 0 (n : ℤ))

/-! ### The indicator of an interval -/

/-- The configuration with one particle at each site of the interval `{a, …, b}` and none elsewhere. -/
def ind (a b : ℤ) : (Fin 1 → ℤ) → ℤ := fun x => if a ≤ x 0 ∧ x 0 ≤ b then 1 else 0

theorem ind_of_mem {a b : ℤ} {x : Fin 1 → ℤ} (h : a ≤ x 0 ∧ x 0 ≤ b) : ind a b x = 1 := if_pos h

theorem ind_of_notMem {a b : ℤ} {x : Fin 1 → ℤ} (h : ¬ (a ≤ x 0 ∧ x 0 ≤ b)) : ind a b x = 0 := if_neg h

theorem ind_le_one (a b : ℤ) (x : Fin 1 → ℤ) : ind a b x ≤ 1 := by
  unfold ind
  split_ifs <;> omega

theorem ind_eq_one_iff {a b : ℤ} {x : Fin 1 → ℤ} : ind a b x = 1 ↔ a ≤ x 0 ∧ x 0 ≤ b := by
  unfold ind
  split_ifs with h <;> simp [h]

/-- Adding a particle at the site East of the interval `{a, …, b}` gives the interval `{a, …, b + 1}`. -/
theorem ind_add_single_right {a b : ℤ} (hab : a ≤ b + 1) {p : Fin 1 → ℤ} (hp : p 0 = b + 1) :
    ind a b + Pi.single p 1 = ind a (b + 1) := by
  funext x
  simp only [ind, Pi.add_apply, Pi.single_apply]
  by_cases hx : x = p
  · subst hx
    rw [if_pos rfl]
    split_ifs <;> omega
  · have hne : x 0 ≠ p 0 := fun h => hx (ext0 h)
    rw [if_neg hx]
    split_ifs <;> omega

/-- Adding a particle at the site West of the interval `{a, …, b}` gives the interval `{a - 1, …, b}`. -/
theorem ind_add_single_left {a b : ℤ} (hab : a ≤ b + 1) {p : Fin 1 → ℤ} (hp : p 0 = a - 1) :
    ind a b + Pi.single p 1 = ind (a - 1) b := by
  funext x
  simp only [ind, Pi.add_apply, Pi.single_apply]
  by_cases hx : x = p
  · subst hx
    rw [if_pos rfl]
    split_ifs <;> omega
  · have hne : x 0 ≠ p 0 := fun h => hx (ext0 h)
    rw [if_neg hx]
    split_ifs <;> omega

/-- One particle at the origin is the interval `{0}`. -/
theorem single_zero_eq_ind : (Pi.single 0 1 : (Fin 1 → ℤ) → ℤ) = ind 0 0 := by
  funext x
  simp only [ind, Pi.single_apply]
  by_cases hx : x = 0
  · subst hx
    simp
  · have hne : x 0 ≠ 0 := fun h => hx (ext0 h)
    rw [if_neg hx, if_neg (by omega)]

/-- A site where the particle that follows the successive arrows has made a move before time `t` is visited before
time `t`. -/
theorem exists_eq_of_odometer_pos {ρ : Stacks (zd 1)} {s : StackState (Fin 1 → ℤ)} {z y : Fin 1 → ℤ} {t : ℕ}
    (h : 1 ≤ odometer (stackPath ρ s z t) y) : ∃ r < t, (stackWalk ρ s z r).2 = y := by
  have hmem : y ∈ stackPath ρ s z t := List.count_pos_iff.1 h
  simp only [stackPath, List.mem_map, List.mem_range] at hmem
  exact hmem

/-! ### The stacks of the rotor mechanism `(East, West)`, all rotors initially West -/

section West

variable {ρ : Stacks (zd 1)}
  (hρ : ∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x + 1 else x - 1)

include hρ

/-- The stack whose successive arrows at every site point East, West, East, … is a rotor stack (RR 98-99): it has period
`2` and its first two arrows are the two out-edges. -/
theorem isRotorStack : IsRotorStack ρ := by
  intro x
  have hinj := (zd_isSimple 1).2 x
  refine ⟨fun j => hinj ?_, fun i i' h => ?_⟩
  · have hE : Even (j + (zd 1).deg x) ↔ Even j := by
      show Even (j + 2 * 1) ↔ Even j
      simp [Nat.even_add]
    rw [hρ, hρ]
    simp only [hE]
  · have h' : ρ x i = ρ x i' := h
    have h1 : (zd 1).head x (ρ x i) = (zd 1).head x (ρ x i') := congrArg _ h'
    rw [hρ, hρ] at h1
    have hi : (i : ℕ) < 2 * 1 := i.isLt
    have hi' : (i' : ℕ) < 2 * 1 := i'.isLt
    apply Fin.ext
    by_cases e : Even (i : ℕ) <;> by_cases e' : Even (i' : ℕ)
    · obtain ⟨c, hc⟩ := e
      obtain ⟨c', hc'⟩ := e'
      omega
    · rw [if_pos e, if_neg e'] at h1
      exact absurd h1.symm (sub_one_ne_add_one x)
    · rw [if_neg e, if_pos e'] at h1
      exact absurd h1 (sub_one_ne_add_one x)
    · obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 e
      obtain ⟨c', hc'⟩ := Nat.not_even_iff_odd.1 e'
      omega

/-- Each step of a particle that follows the successive arrows is to the East or to the West neighbour. -/
theorem stackWalk_step (s : StackState (Fin 1 → ℤ)) (z : Fin 1 → ℤ) (t : ℕ) :
    (stackWalk ρ s z (t + 1)).2 0 = (stackWalk ρ s z t).2 0 + 1 ∨
      (stackWalk ρ s z (t + 1)).2 0 = (stackWalk ρ s z t).2 0 - 1 := by
  rw [stackWalk_succ]
  dsimp only
  rw [hρ]
  split_ifs
  · left
    simp
  · right
    simp

/-- From `y`, the arrows number `1, 3, 5, …` point East: `⌈m/2⌉` of the first `m` arrows. -/
theorem arrowCount_east {x y : Fin 1 → ℤ} (hx : x = y + 1) (m : ℕ) : arrowCount ρ y x m = (m + 1) / 2 := by
  subst hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [arrowCount_succ, ih, hρ]
    by_cases he : Even m
    · rw [if_pos he, if_pos rfl]
      obtain ⟨c, hc⟩ := he
      omega
    · rw [if_neg he, if_neg (sub_one_ne_add_one y)]
      obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 he
      omega

/-- From `y`, the arrows number `2, 4, 6, …` point West: `⌊m/2⌋` of the first `m` arrows. -/
theorem arrowCount_west {x y : Fin 1 → ℤ} (hx : x = y - 1) (m : ℕ) : arrowCount ρ y x m = m / 2 := by
  subst hx
  induction m with
  | zero => simp
  | succ m ih =>
    rw [arrowCount_succ, ih, hρ]
    by_cases he : Even m
    · rw [if_pos he, if_neg (sub_one_ne_add_one y).symm]
      obtain ⟨c, hc⟩ := he
      omega
    · rw [if_neg he, if_pos rfl]
      obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 he
      omega

/-- S 3522-3523 ("since the rotor at `x` alternates between East and West, it moves from `x` to both neighbors of `x`
infinitely often"): if the particle leaves `x` unboundedly often, it moves from `x` to `x + 1` and to `x - 1` unboundedly
often. Among `2N` more departures from `x`, the arrows East, West, East, … send it at least `N` times to each neighbour
(`arrowCount_east`, `arrowCount_west`, with the library `arrowCount_le_odometer_stackPath`). -/
theorem unbounded_neighbours {s : StackState (Fin 1 → ℤ)} {z x : Fin 1 → ℤ}
    (hx : ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) x) :
    (∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) (x + 1)) ∧ ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) (x - 1) := by
  refine ⟨fun N => ?_, fun N => ?_⟩
  · obtain ⟨t, ht⟩ := hx (2 * N)
    refine ⟨t + 1, ?_⟩
    have h := arrowCount_le_odometer_stackPath ρ s z x (x + 1) t
    rw [arrowCount_east hρ rfl, arrowCount_east hρ rfl] at h
    omega
  · obtain ⟨t, ht⟩ := hx (2 * N)
    refine ⟨t + 1, ?_⟩
    have h := arrowCount_le_odometer_stackPath ρ s z x (x - 1) t
    rw [arrowCount_west hρ rfl, arrowCount_west hρ rfl] at h
    omega

/-- S 3523-3525 ("Repeating this along the interval"): if the particle leaves the site `i` unboundedly often, it leaves
every site `i + k`, `k ≥ 0`, unboundedly often (`unbounded_neighbours` for the East neighbour, `k` times). -/
theorem unbounded_east {s : StackState (Fin 1 → ℤ)} {z : Fin 1 → ℤ} {i : ℤ}
    (hx : ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) (ExercisesLine.site i)) (k : ℕ) :
    ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) (ExercisesLine.site (i + k)) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := (unbounded_neighbours hρ ih).1
    rw [pt_add_one] at h
    push_cast
    rwa [← add_assoc]

/-- S 3518-3527: suppose that the occupied sites form the interval `{a, …, b}` and release one more particle at a site
`z` of it. Then the particle moves (by legal moves) only from sites of the interval until it stops, and it must leave the
interval (S 3520-3525): otherwise it stays in the finite interval, so it visits (and leaves) some site `x` of it
infinitely often (the library `exists_unbounded_of_forall_mem`), the rotor at `x` sends it to both neighbours of `x`
infinitely often (`unbounded_neighbours`), and repeating this along the interval (`unbounded_east`) it visits the site
`b + 1` next to the interval, a contradiction. It stops at the first site `p` outside the interval that it reaches, one
of the two sites neighbouring the interval. The rotors outside the interval have not turned. -/
theorem exists_release {s : StackState (Fin 1 → ℤ)} {a b : ℤ} {z : Fin 1 → ℤ}
    (hσ : s.σ = ind a b + Pi.single z 1) (hz : a ≤ z 0 ∧ z 0 ≤ b) :
    ∃ (l : List (Fin 1 → ℤ)) (p : Fin 1 → ℤ), IsLegalSeq ρ s l ∧ (p 0 = a - 1 ∨ p 0 = b + 1) ∧
      (moveList ρ s l).σ = ind a b + Pi.single p 1 ∧
      ∀ x, ¬ (a ≤ x 0 ∧ x 0 ≤ b) → (moveList ρ s l).used x = s.used x := by
  classical
  have hex : ∃ t, ¬ (a ≤ (stackWalk ρ s z t).2 0 ∧ (stackWalk ρ s z t).2 0 ≤ b) := by
    by_contra hcon
    have hin : ∀ t, a ≤ (stackWalk ρ s z t).2 0 ∧ (stackWalk ρ s z t).2 0 ≤ b :=
      fun t => not_not.1 fun h => hcon ⟨t, h⟩
    -- a site of the finite interval is left infinitely often
    obtain ⟨x, hxS, hx⟩ := exists_unbounded_of_forall_mem ρ s z ((Finset.Icc a b).image ExercisesLine.site) fun t =>
      Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 (hin t), Explodes.zs_eta _⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxS
    have hi' := Finset.mem_Icc.1 hi
    -- along the interval, the particle reaches `b + 1`
    obtain ⟨t, ht⟩ := unbounded_east hρ hx (b + 1 - i).toNat 1
    rw [show i + ((b + 1 - i).toNat : ℤ) = b + 1 by omega] at ht
    obtain ⟨r, -, hr⟩ := exists_eq_of_odometer_pos ht
    have h := (hin r).2
    rw [hr] at h
    exact absurd h (show ¬ (b + 1 ≤ b) by omega)
  have hmin : ∀ i < Nat.find hex, a ≤ (stackWalk ρ s z i).2 0 ∧ (stackWalk ρ s z i).2 0 ≤ b :=
    fun i hi => not_not.1 (Nat.find_min hex hi)
  have hspec := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    exact hspec hz
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨stackPath ρ s z (Nat.find hex), (stackWalk ρ s z (Nat.find hex)).2,
    isLegalSeq_stackPath ρ hσ fun i hi => ind_of_mem (hmin i hi), ?_, ?_, ?_⟩
  · have hstep := stackWalk_step hρ s z t
    have hin := hmin t (by omega)
    rw [ht] at hspec ⊢
    omega
  · rw [← stackWalk_fst, stackWalk_σ ρ hσ]
  · intro x hx
    rw [moveList_used]
    have h0 : odometer (stackPath ρ s z (Nat.find hex)) x = 0 := by
      refine List.count_eq_zero.2 fun hin => ?_
      simp only [stackPath, List.mem_map, List.mem_range] at hin
      obtain ⟨i, hi, rfl⟩ := hin
      exact hx (hmin i hi)
    rw [h0, Nat.add_zero]

/-- S 3517-3529, 3537-3538: for every `n ≥ 1`, releasing `n` particles at the origin one at a time gives a sequence of
legal moves after which the occupied sites are an interval `{a, …, b}` with `a ≤ 0 ≤ b` and `b - a + 1 = n` (induction
on `n`: the first particle stays at the origin, and particle `n + 1` stops at one of the two sites neighbouring the
interval of the first `n`, `exists_release`). Particles move only from occupied sites, so only rotors in `{a, …, b}`
have turned, and the rotor at the site `p` occupied last has never turned. -/
theorem exists_interval (n : ℕ) (hn : 1 ≤ n) :
    ∃ (l : List (Fin 1 → ℤ)) (a b : ℤ) (p : Fin 1 → ℤ),
      IsLegalSeq ρ (start n) l ∧ a ≤ 0 ∧ 0 ≤ b ∧ b - a + 1 = n ∧
      (moveList ρ (start n) l).σ = ind a b ∧
      (∀ x, ¬ (a ≤ x 0 ∧ x 0 ≤ b) → (moveList ρ (start n) l).used x = 0) ∧
      (a ≤ p 0 ∧ p 0 ≤ b) ∧ (moveList ρ (start n) l).used p = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨[], 0, 0, 0, trivial, le_refl _, le_refl _, by norm_num, ?_, fun x _ => rfl, by simp, rfl⟩
    show (Pi.single 0 ((1 : ℕ) : ℤ) : (Fin 1 → ℤ) → ℤ) = ind 0 0
    rw [Nat.cast_one]
    exact single_zero_eq_ind
  | succ n hn ih =>
    obtain ⟨l, a, b, p, hl, ha, hb, hab, hσ, hout, hp, hp0⟩ := ih
    have e : start (n + 1) = ⟨(start n).σ + Pi.single 0 1, (start n).used⟩ := by
      refine StackState.ext ?_ rfl
      show (Pi.single 0 ((n + 1 : ℕ) : ℤ) : (Fin 1 → ℤ) → ℤ) = Pi.single 0 (n : ℤ) + Pi.single 0 1
      rw [← Pi.single_add, Nat.cast_add, Nat.cast_one]
    have hc₀ : ∀ x, 0 ≤ (Pi.single 0 1 : (Fin 1 → ℤ) → ℤ) x := fun x => by
      rw [Pi.single_apply]
      split_ifs <;> omega
    have hl₁ : IsLegalSeq ρ (start (n + 1)) l := by
      rw [e]
      exact hl.add_σ hc₀
    have hm : moveList ρ (start (n + 1)) l = ⟨ind a b + Pi.single 0 1, (moveList ρ (start n) l).used⟩ := by
      rw [e, moveList_add_σ, hσ]
    have hmσ : (moveList ρ (start (n + 1)) l).σ = ind a b + Pi.single 0 1 := by rw [hm]
    have hmu : ∀ x, (moveList ρ (start (n + 1)) l).used x = (moveList ρ (start n) l).used x := fun x => by rw [hm]
    obtain ⟨l', q, hl', hq, hσ', hused'⟩ := exists_release hρ hmσ (z := 0) ⟨ha, hb⟩
    have hlegal : IsLegalSeq ρ (start (n + 1)) (l ++ l') := (isLegalSeq_append ρ _ l l').2 ⟨hl₁, hl'⟩
    have hqout : ¬ (a ≤ q 0 ∧ q 0 ≤ b) := by omega
    have hq0 : (moveList ρ (start (n + 1)) (l ++ l')).used q = 0 := by
      rw [moveList_append, hused' q hqout, hmu, hout q hqout]
    rcases hq with hq | hq
    · refine ⟨l ++ l', a - 1, b, q, hlegal, by omega, hb, by push_cast; omega, ?_, fun x hx => ?_, by omega, hq0⟩
      · rw [moveList_append, hσ', ind_add_single_left (by omega) hq]
      · have hx' : ¬ (a ≤ x 0 ∧ x 0 ≤ b) := by omega
        rw [moveList_append, hused' x hx', hmu, hout x hx']
    · refine ⟨l ++ l', a, b + 1, q, hlegal, ha, by omega, by push_cast; omega, ?_, fun x hx => ?_, by omega, hq0⟩
      · rw [moveList_append, hσ', ind_add_single_right (by omega) hq]
      · have hx' : ¬ (a ≤ x 0 ∧ x 0 ≤ b) := by omega
        rw [moveList_append, hused' x hx', hmu, hout x hx']

end West

end LaplacianGrowth.RotorAggregate.ExercisesAbelianLine
