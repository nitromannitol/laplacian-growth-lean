import LaplacianGrowth.Stack.Discrepancy
import LaplacianGrowth.Stack.Abelian

/-!
# Existence of the stack aggregate for stacks of bounded discrepancy

`chapter-rotor-router-single-source.tex`, lines 15-20 (rotor aggregation: each particle stops after finitely many
steps) and 172-185 (stacks of bounded discrepancy: a particle that follows the successive arrows of the stacks leaves
every finite set).

* `stackWalk ρ s z`: the particle that follows the successive arrows of the stacks from `z` (RR 182-183); each step is a
  stack move at its site. `stackPath ρ s z t` lists its first `t` sites, so the state after `t` steps is
  `moveList ρ s (stackPath ρ s z t)` (`stackWalk_fst`) and the particle has moved `odometer (stackPath ρ s z t) x` times
  from `x`.
* `exists_stackWalk_notMem` (RR 181-185): with bounded discrepancy on `ℤ^d`, the particle leaves every finite set.
  Otherwise its infinitely visited sites form a nonempty finite set (`exists_unbounded_of_forall_mem`, FILL: the
  pigeonhole on a finite set), closed under taking neighbours (`unbounded_of_adj`: a site from which the particle moves
  infinitely often sends it to every neighbour infinitely often, since the first `m` arrows at `x` contain at least
  `m/(2d) - b` arrows to `y`), and such a set containing `x` contains `x + k e₁` for every `k ≥ 1`.
* `exists_isLegalSeq_release`: a particle released at a site of a configuration with at most one particle at each site
  and finitely many occupied sites makes legal moves along the next arrows while its site is occupied, and stops at an
  unoccupied site after finitely many steps.
* `exists_isStackAggregate_zd` (RR 15-20, 181-185): releasing the extra particles one at a time (FILL: the induction
  over the number `∑ (σ₀ - 1)⁺` of extra particles) gives a complete sequence of legal moves from every initial
  configuration `σ₀ ≥ 0` with finite support, for stacks of bounded discrepancy.
* `IsRotorStack.exists_isStackAggregate`, `IsStackAggregate.unique`: rotor stacks have bounded discrepancy
  (`eq:rotor-discrepancy-bound`, RR 98-110), so rotor aggregation from `σ₀` ends; and by `c.abelianproperty` two stack
  aggregates for the same stacks and initial configuration are equal (RR 115-118, IDLA 151-155).
-/

namespace LaplacianGrowth.Stack

open Finset

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-! ### Moves do not depend on the particles present -/

/-- Adding particles `c` to a state commutes with a stack move: the move uses the same arrow. -/
theorem move_add_σ (ρ : Stacks G) (s : StackState V) (c : V → ℤ) (x : V) :
    move ρ ⟨s.σ + c, s.used⟩ x = ⟨(move ρ s x).σ + c, (move ρ s x).used⟩ :=
  StackState.ext (funext fun y => by simp only [move, Pi.add_apply, Pi.sub_apply]; ring) rfl

/-- Adding particles `c` to the initial state adds `c` to the state after every sequence of moves. -/
theorem moveList_add_σ (ρ : Stacks G) (s : StackState V) (c : V → ℤ) (l : List V) :
    moveList ρ ⟨s.σ + c, s.used⟩ l = ⟨(moveList ρ s l).σ + c, (moveList ρ s l).used⟩ := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [moveList_cons, moveList_cons, move_add_σ, ih]

/-- A sequence of legal moves stays legal when particles `c ≥ 0` are added to the initial state. -/
theorem IsLegalSeq.add_σ {ρ : Stacks G} {s : StackState V} {c : V → ℤ} (hc : ∀ x, 0 ≤ c x) {l : List V}
    (hl : IsLegalSeq ρ s l) : IsLegalSeq ρ ⟨s.σ + c, s.used⟩ l := by
  induction l generalizing s with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx, hl'⟩ : 2 ≤ s.σ x ∧ IsLegalSeq ρ (move ρ s x) l := hl
    have hl'' := ih hl'
    rw [← move_add_σ] at hl''
    exact (show 2 ≤ s.σ x + c x ∧ IsLegalSeq ρ (move ρ ⟨s.σ + c, s.used⟩ x) l from
      ⟨by linarith [hc x], hl''⟩)

/-- A sequence of moves from a configuration with finitely many particles leaves finitely many particles: a move adds
particles only at the head of one arrow. -/
theorem support_moveList_finite (ρ : Stacks G) {s : StackState V} (hs : (Function.support s.σ).Finite)
    (l : List V) : (Function.support (moveList ρ s l).σ).Finite := by
  induction l generalizing s with
  | nil => exact hs
  | cons x l ih =>
    refine ih (((hs.union (Set.finite_singleton x)).union
      (Set.finite_singleton (G.head x (ρ x (s.used x))))).subset fun y hy => ?_)
    rw [Function.mem_support] at hy
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    apply hy
    simp [move, h1, h2, h3]

/-! ### The particle that follows the successive arrows of the stacks -/

/-- The particle that follows the successive arrows of the stacks (RR 182-183) from the site `z` and the state `s`:
`stackWalk ρ s z t` is the state and the site of the particle after `t` steps. Each step is a stack move at the
particle's site, which sends it along the first unused arrow there; the moves need not be legal. -/
def stackWalk (ρ : Stacks G) (s : StackState V) (z : V) : ℕ → StackState V × V
  | 0 => (s, z)
  | t + 1 =>
    let p := stackWalk ρ s z t
    (move ρ p.1 p.2, G.head p.2 (ρ p.2 (p.1.used p.2)))

/-- The first `t` sites of the particle that follows the successive arrows of the stacks: the sites of its first `t`
moves. -/
def stackPath (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) : List V :=
  (List.range t).map fun i => (stackWalk ρ s z i).2

@[simp] theorem stackWalk_zero (ρ : Stacks G) (s : StackState V) (z : V) : stackWalk ρ s z 0 = (s, z) := rfl

theorem stackWalk_succ (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) :
    stackWalk ρ s z (t + 1) =
      (move ρ (stackWalk ρ s z t).1 (stackWalk ρ s z t).2,
        G.head (stackWalk ρ s z t).2 (ρ (stackWalk ρ s z t).2 ((stackWalk ρ s z t).1.used (stackWalk ρ s z t).2))) :=
  rfl

@[simp] theorem stackPath_zero (ρ : Stacks G) (s : StackState V) (z : V) : stackPath ρ s z 0 = [] := rfl

theorem stackPath_succ (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) :
    stackPath ρ s z (t + 1) = stackPath ρ s z t ++ [(stackWalk ρ s z t).2] := by
  simp [stackPath, List.range_succ]

/-- The state after `t` steps of the particle is the state after the moves at its first `t` sites. -/
theorem stackWalk_fst (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) :
    (stackWalk ρ s z t).1 = moveList ρ s (stackPath ρ s z t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stackPath_succ, moveList_concat, ← ih]; rfl

/-- The number of moves of the particle from `x` grows by one at each visit to `x`. -/
theorem odometer_stackPath_succ (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) (y : V) :
    odometer (stackPath ρ s z (t + 1)) y =
      odometer (stackPath ρ s z t) y + if y = (stackWalk ρ s z t).2 then 1 else 0 := by
  rw [stackPath_succ, odometer_concat]

/-- The `(t+1)`-th site of the particle: from its `t`-th site `x` it follows the arrow of the stack at `x` after the
`s.used x` arrows already used and the arrows of its own earlier moves from `x`. -/
theorem stackWalk_snd_succ (ρ : Stacks G) (s : StackState V) (z : V) (t : ℕ) :
    (stackWalk ρ s z (t + 1)).2 = G.head (stackWalk ρ s z t).2 (ρ (stackWalk ρ s z t).2
      (s.used (stackWalk ρ s z t).2 + odometer (stackPath ρ s z t) (stackWalk ρ s z t).2)) := by
  rw [stackWalk_succ]
  dsimp only
  rw [stackWalk_fst, moveList_used]

/-- The moves of the particle from `x` to `y` (RR 182-183): when the particle has moved `c` times from `x` it has used
the arrows of the stack at `x` up to index `s.used x + c`, and each of these arrows that points to `y` brought it to
`y`. So the number of visits to `y` up to time `t + 1`, plus the arrows to `y` among the first `s.used x`, is at least
the number of arrows to `y` among the first `s.used x + c` arrows at `x`, `c` the number of moves from `x` before time
`t`. -/
theorem arrowCount_le_odometer_stackPath (ρ : Stacks G) (s : StackState V) (z x y : V) (t : ℕ) :
    arrowCount ρ x y (s.used x + odometer (stackPath ρ s z t) x)
      ≤ odometer (stackPath ρ s z (t + 1)) y + arrowCount ρ x y (s.used x) := by
  induction t with
  | zero => simp [odometer]
  | succ t ih =>
    rw [odometer_stackPath_succ ρ s z t x, odometer_stackPath_succ ρ s z (t + 1) y]
    by_cases hx : x = (stackWalk ρ s z t).2
    · have hpos := stackWalk_snd_succ ρ s z t
      rw [← hx] at hpos
      rw [if_pos hx, ← Nat.add_assoc, arrowCount_succ]
      have hiff : G.head x (ρ x (s.used x + odometer (stackPath ρ s z t) x)) = y ↔
          y = (stackWalk ρ s z (t + 1)).2 := by
        rw [hpos]
        exact eq_comm
      by_cases hy : y = (stackWalk ρ s z (t + 1)).2
      · rw [if_pos hy, if_pos (hiff.2 hy)]
        omega
      · rw [if_neg hy, if_neg (fun h => hy (hiff.1 h))]
        omega
    · rw [if_neg hx, Nat.add_zero]
      omega

/-- FILL (the pigeonhole on a finite set, RR 183-184): if the particle stays in the finite set `S`, it visits some site of
`S` infinitely often (the numbers of visits to the sites of `S` up to time `t` add up to `t`). -/
theorem exists_unbounded_of_forall_mem (ρ : Stacks G) (s : StackState V) (z : V) (S : Finset V)
    (hS : ∀ t, (stackWalk ρ s z t).2 ∈ S) : ∃ x ∈ S, ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) x := by
  have hsum : ∀ t, ∑ x ∈ S, odometer (stackPath ρ s z t) x = t := by
    intro t
    induction t with
    | zero => simp [odometer]
    | succ t ih =>
      simp only [odometer_stackPath_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', if_pos (hS t)]
  by_contra hcon
  push Not at hcon
  choose! Nf hNf using hcon
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨_, hS 0⟩ fun x hx => hNf x hx (∑ x ∈ S, Nf x)
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

/-- The infinitely visited sites are closed under taking neighbours (RR 181-184, "bounded discrepancy ensures"; the same
step for rotors is RR 18-19, "the walker would move from it to every neighbor infinitely often"): with bounded
discrepancy on `ℤ^d`, a site `x` from which the particle moves infinitely often sends it to every neighbour `y`
infinitely often. The bound `|Disc_ρ(x, y, m)| ≤ b` gives at least `m/(2d) - b` arrows to `y` among the first `m` arrows
at `x` (`stackDisc_zd`), and these bring the particle to `y` (`arrowCount_le_odometer_stackPath`). -/
theorem unbounded_of_adj {d : ℕ} {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) (s : StackState (Fin d → ℤ)) (z : Fin d → ℤ)
    {x y : Fin d → ℤ} (hxy : (zd d).Adj x y) (hx : ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) x) :
    ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) y := by
  intro N
  have hd : 0 < 2 * d := (ρ x 0).pos
  have hD : (0 : ℝ) < 2 * d := by exact_mod_cast hd
  have hlow : ∀ m : ℕ, (m : ℝ) / (2 * d) - b ≤ arrowCount ρ x y m := by
    intro m
    have h1 := (abs_le.1 (hb x y hxy m)).1
    rw [stackDisc_zd ρ hxy m] at h1
    unfold arrowCount
    linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * d * (N + b + arrowCount ρ x y (s.used x)))
  obtain ⟨t, ht⟩ := hx M
  refine ⟨t + 1, ?_⟩
  have key : (arrowCount ρ x y (s.used x + odometer (stackPath ρ s z t) x) : ℝ)
      ≤ odometer (stackPath ρ s z (t + 1)) y + arrowCount ρ x y (s.used x) := by
    exact_mod_cast arrowCount_le_odometer_stackPath ρ s z x y t
  have h3 := hlow (s.used x + odometer (stackPath ρ s z t) x)
  have hc : (M : ℝ) ≤ odometer (stackPath ρ s z t) x := by exact_mod_cast ht
  have h4 : (N : ℝ) + b + arrowCount ρ x y (s.used x)
      ≤ ((s.used x + odometer (stackPath ρ s z t) x : ℕ) : ℝ) / (2 * d) := by
    rw [le_div_iff₀ hD]
    push_cast
    have : (0 : ℝ) ≤ s.used x := Nat.cast_nonneg _
    linarith
  have : (N : ℝ) ≤ odometer (stackPath ρ s z (t + 1)) y := by linarith
  exact_mod_cast this

/-- RR 181-185: with bounded discrepancy on `ℤ^d` (`d ≥ 1` because the stacks need an out-edge at each site), a
particle that follows the successive arrows of the stacks leaves every finite set `S`. Otherwise its infinitely visited
sites form a nonempty finite set (`exists_unbounded_of_forall_mem`) closed under taking neighbours (`unbounded_of_adj`);
if it contains `x`, then it contains `x + k e₁` for every `k ≥ 1`, and these sites are all distinct. -/
theorem exists_stackWalk_notMem {d : ℕ} {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) (s : StackState (Fin d → ℤ)) (z : Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) : ∃ t, (stackWalk ρ s z t).2 ∉ S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, -, hx⟩ := exists_unbounded_of_forall_mem ρ s z S hcon
  have hd : 0 < d := by
    have h2 : 0 < 2 * d := (ρ x 0).pos
    omega
  set e₁ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1 with he₁
  have hadj : ∀ w : Fin d → ℤ, (zd d).Adj w (w + e₁) :=
    fun w => ⟨⟨0, by show 0 < 2 * d; omega⟩, zdAux_head_lt w 0 (by omega) hd⟩
  have hk : ∀ k : ℕ, ∀ N, ∃ t, N ≤ odometer (stackPath ρ s z t) (x + (k : ℤ) • e₁) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have e : x + ((k + 1 : ℕ) : ℤ) • e₁ = (x + (k : ℤ) • e₁) + e₁ := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [e]
      exact unbounded_of_adj hb s z (hadj _) ih
  have hmem : ∀ k : ℕ, x + (k : ℤ) • e₁ ∈ (S : Set (Fin d → ℤ)) := by
    intro k
    obtain ⟨t, ht⟩ := hk k 1
    have hin : x + (k : ℤ) • e₁ ∈ stackPath ρ s z t := List.count_pos_iff.1 (by unfold odometer at ht; omega)
    simp only [stackPath, List.mem_map, List.mem_range] at hin
    obtain ⟨i, -, hi⟩ := hin
    rw [Finset.mem_coe, ← hi]
    exact hcon i
  have hinj : Function.Injective fun k : ℕ => x + (k : ℤ) • e₁ := by
    intro k k' hkk
    have h0 := congrFun hkk ⟨0, hd⟩
    simp only [he₁, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, add_right_inj] at h0
    exact_mod_cast h0
  exact Set.infinite_of_injective_forall_mem hinj hmem S.finite_toSet

/-! ### Releasing one particle -/

/-- During the walk of a particle released at `z` on top of the configuration `η`, the configuration is `η` plus one
particle at the site of the walker: each step moves the walker. -/
theorem stackWalk_σ (ρ : Stacks G) {s : StackState V} {z : V} {η : V → ℤ} (hη : s.σ = η + Pi.single z 1) (t : ℕ) :
    (stackWalk ρ s z t).1.σ = η + Pi.single (stackWalk ρ s z t).2 1 := by
  induction t with
  | zero => exact hη
  | succ t ih =>
    rw [stackWalk_succ]
    simp only [move, ih]
    abel

/-- While the walker of a particle released on top of `η` is at sites occupied in `η`, its site holds two particles,
so its moves are legal (RR 83-84). -/
theorem isLegalSeq_stackPath (ρ : Stacks G) {s : StackState V} {z : V} {η : V → ℤ}
    (hη : s.σ = η + Pi.single z 1) {t : ℕ} (ht : ∀ i < t, η (stackWalk ρ s z i).2 = 1) :
    IsLegalSeq ρ s (stackPath ρ s z t) := by
  induction t with
  | zero => trivial
  | succ t ih =>
    rw [stackPath_succ, isLegalSeq_concat]
    refine ⟨ih fun i hi => ht i (by omega), ?_⟩
    have hv := ht t (by omega)
    rw [← stackWalk_fst, stackWalk_σ ρ hη t, Pi.add_apply, Pi.single_eq_same]
    omega

/-- RR 15-20, 181-185: release one particle at `z` on top of a configuration `η` with `0 ≤ η ≤ 1` and finitely many
occupied sites. While its site is occupied, it makes a legal move along the next arrow of the stack there; it stops at
an unoccupied site after finitely many steps, since the particle that follows the successive arrows of the stacks leaves
the finite set of occupied sites (`exists_stackWalk_notMem`). This gives a sequence of legal moves after which every site
holds at most one particle. -/
theorem exists_isLegalSeq_release {d : ℕ} {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) {s : StackState (Fin d → ℤ)} {z : Fin d → ℤ}
    {η : (Fin d → ℤ) → ℤ} (hη : s.σ = η + Pi.single z 1) (h0 : ∀ x, 0 ≤ η x) (h1 : ∀ x, η x ≤ 1)
    (hfin : {x | η x = 1}.Finite) : ∃ l, IsLegalSeq ρ s l ∧ ∀ x, (moveList ρ s l).σ x ≤ 1 := by
  classical
  have hex : ∃ t, η (stackWalk ρ s z t).2 ≠ 1 := by
    obtain ⟨t, ht⟩ := exists_stackWalk_notMem hb s z hfin.toFinset
    exact ⟨t, by simpa using ht⟩
  refine ⟨stackPath ρ s z (Nat.find hex), isLegalSeq_stackPath ρ hη fun i hi => not_not.1 (Nat.find_min hex hi),
    fun x => ?_⟩
  rw [← stackWalk_fst, stackWalk_σ ρ hη]
  have hne := Nat.find_spec hex
  have hz0 := h0 (stackWalk ρ s z (Nat.find hex)).2
  have hz1 := h1 (stackWalk ρ s z (Nat.find hex)).2
  have hx1 := h1 x
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs with hx
  · rw [hx]
    omega
  · omega

/-! ### Releasing the extra particles one at a time -/

/-- FILL (the induction over particles, RR 11-13, 15-20, 181-185): from a state with `N` extra particles `∑ (σ - 1)⁺` (the sum
over a finite set `T` holding all particles), releasing the extra particles one at a time gives a sequence of legal
moves after which every site holds at most one particle. The first `N` released particles are settled by induction
(their moves stay legal with the last extra particle added, `IsLegalSeq.add_σ`), then the last one is released
(`exists_isLegalSeq_release`). -/
theorem exists_isLegalSeq_le_one {d : ℕ} {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) (N : ℕ) :
    ∀ (s : StackState (Fin d → ℤ)) (T : Finset (Fin d → ℤ)), (∀ x, 0 ≤ s.σ x) → (∀ x, s.σ x ≠ 0 → x ∈ T) →
      ∑ x ∈ T, (s.σ x - 1).toNat = N → ∃ l, IsLegalSeq ρ s l ∧ ∀ x, (moveList ρ s l).σ x ≤ 1 := by
  induction N with
  | zero =>
    intro s T _ hT hN
    refine ⟨[], trivial, fun x => ?_⟩
    by_cases hx : x ∈ T
    · have := (Finset.sum_eq_zero_iff.1 hN) x hx
      simp only [moveList_nil]
      omega
    · have : s.σ x = 0 := by
        by_contra h
        exact hx (hT x h)
      simp [this]
  | succ N ih =>
    intro s T h0 hT hN
    have hne : ∑ x ∈ T, (s.σ x - 1).toNat ≠ 0 := by
      rw [hN]
      omega
    obtain ⟨x₀, hx₀T, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h2 : 2 ≤ s.σ x₀ := by omega
    -- the state without the last extra particle at `x₀`
    set s' : StackState (Fin d → ℤ) := ⟨s.σ - Pi.single x₀ 1, s.used⟩ with hs'
    have hσ' : ∀ x, s'.σ x = s.σ x - if x = x₀ then 1 else 0 := fun x => by
      simp [hs', Pi.single_apply]
    have h0' : ∀ x, 0 ≤ s'.σ x := fun x => by
      rw [hσ']
      split_ifs with hx
      · rw [hx]; omega
      · simpa using h0 x
    have hT' : ∀ x, s'.σ x ≠ 0 → x ∈ T := fun x hx => by
      by_cases hxx : x = x₀
      · rw [hxx]; exact hx₀T
      · rw [hσ', if_neg hxx, sub_zero] at hx
        exact hT x hx
    have hN' : ∑ x ∈ T, (s'.σ x - 1).toNat = N := by
      have hrest : ∑ x ∈ T.erase x₀, (s'.σ x - 1).toNat = ∑ x ∈ T.erase x₀, (s.σ x - 1).toNat :=
        Finset.sum_congr rfl fun x hx => by rw [hσ', if_neg (Finset.ne_of_mem_erase hx), sub_zero]
      rw [← Finset.add_sum_erase T _ hx₀T] at hN
      rw [← Finset.add_sum_erase T _ hx₀T, hrest, hσ', if_pos rfl]
      omega
    obtain ⟨l', hl', hc'⟩ := ih s' T h0' hT' hN'
    -- the first `N` extra particles, with the last one waiting at `x₀`
    have hc₀ : ∀ x, 0 ≤ (Pi.single x₀ 1 : (Fin d → ℤ) → ℤ) x := fun x => by
      rw [Pi.single_apply]; split_ifs <;> omega
    have e : (⟨s'.σ + Pi.single x₀ 1, s'.used⟩ : StackState (Fin d → ℤ)) = s :=
      StackState.ext (by simp [hs']) rfl
    have hl₁ : IsLegalSeq ρ s l' := e ▸ hl'.add_σ hc₀
    have hm₁ : (moveList ρ s l').σ = (moveList ρ s' l').σ + Pi.single x₀ 1 := by
      rw [← e, moveList_add_σ]
    -- release the last particle
    have hfin : {x | (moveList ρ s' l').σ x = 1}.Finite := by
      refine (support_moveList_finite ρ ((T.finite_toSet).subset fun x hx => hT' x hx) l').subset
        fun x hx => ?_
      rw [Function.mem_support, show (moveList ρ s' l').σ x = 1 from hx]
      exact one_ne_zero
    obtain ⟨l'', hl'', hc''⟩ := exists_isLegalSeq_release hb hm₁ (moveList_σ_nonneg ρ h0' hl') hc' hfin
    exact ⟨l' ++ l'', (isLegalSeq_append ρ s l' l'').2 ⟨hl₁, hl''⟩, fun x => by rw [moveList_append]; exact hc'' x⟩

/-- Existence of a complete sequence of legal moves for stacks of bounded discrepancy (RR 15-20, 172-185): on `ℤ^d`,
if `|Disc_ρ(x, y, m)| ≤ b` for every edge `(x, y)` and every `m ≥ 0`, then from every initial configuration `σ₀ ≥ 0`
with finite support (for instance `n δ₀`, or several sources) some finite sequence of legal moves is complete, so the
stack aggregate `A` and its odometer `v` exist. Proof: release the extra particles one at a time
(`exists_isLegalSeq_le_one`, FILL); each stops after finitely many steps because a particle that follows the successive
arrows of the stacks leaves every finite set (`exists_stackWalk_notMem`). -/
theorem exists_isStackAggregate_zd {d : ℕ} (ρ : Stacks (zd d)) {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) {σ₀ : (Fin d → ℤ) → ℤ} (h₀ : ∀ x, 0 ≤ σ₀ x)
    (hfin : (Function.support σ₀).Finite) : ∃ A v, IsStackAggregate ρ σ₀ A v := by
  obtain ⟨l, hl, hc⟩ := exists_isLegalSeq_le_one hb _ (StackState.init σ₀) hfin.toFinset h₀
    (fun x hx => by simpa [StackState.init] using hx) rfl
  exact ⟨_, _, l, hl, hc, rfl, rfl⟩

/-! ### Rotor stacks -/

/-- `c.abelianproperty` for the aggregate (RR 115-118, IDLA 151-155): two stack aggregates for the same stacks `ρ` and
initial configuration `σ₀` are equal, sets and odometers (`moveList_eq_of_isCompleteSeq`,
`odometer_eq_of_isCompleteSeq`). -/
theorem IsStackAggregate.unique {ρ : Stacks G} {σ₀ : V → ℤ} {A A' : Set V} {v v' : V → ℕ}
    (h : IsStackAggregate ρ σ₀ A v) (h' : IsStackAggregate ρ σ₀ A' v') : A = A' ∧ v = v' := by
  obtain ⟨l, hl, hc, rfl, rfl⟩ := h
  obtain ⟨l', hl', hc', rfl, rfl⟩ := h'
  exact ⟨by rw [moveList_eq_of_isCompleteSeq ρ σ₀ hl hc hl' hc'],
    funext (odometer_eq_of_isCompleteSeq ρ σ₀ hl hc hl' hc')⟩

/-- Rotor aggregation ends (RR 15-20, 98-110): for rotor stacks on `ℤ^d` and every initial configuration `σ₀ ≥ 0` with
finite support, the stack aggregate exists, since rotor stacks have discrepancy at most `1 - 1/(2d)`
(`IsRotorStack.abs_stackDisc_le`, `eq:rotor-discrepancy-bound`) and `exists_isStackAggregate_zd` applies. -/
theorem IsRotorStack.exists_isStackAggregate {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ)
    {σ₀ : (Fin d → ℤ) → ℤ} (h₀ : ∀ x, 0 ≤ σ₀ x) (hfin : (Function.support σ₀).Finite) :
    ∃ A v, IsStackAggregate ρ σ₀ A v :=
  exists_isStackAggregate_zd ρ (fun _ _ hxy m => h.abs_stackDisc_le hxy m) h₀ hfin

end LaplacianGrowth.Stack
