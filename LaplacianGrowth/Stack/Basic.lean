import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# Stacks of instructions, stack moves, the odometer, the discrepancy and the mass balance

The stack picture of `chapter-idla-single-source.tex`, lines 48-165 (Sections `s.idla-stacks` and
`s.idla-stack-mass-balance`) and `chapter-rotor-router-single-source.tex`, lines 65-110, on a general digraph `G`.

* A *stack of instructions* at `x` is a sequence of arrows from `x` (IDLA 53-55); an arrow is an out-edge index
  `Fin (G.deg x)`, as for `RotorConfig`, so the same definitions serve multigraphs.
* A *stack move* at `x` sends one particle along the first unused arrow of the stack at `x` and discards that arrow
  (IDLA 56-57, RR 81-83). Particle counts are integers and moves are not required to be legal (IDLA 132-136, the remark
  after `c.abelianproperty`); a move is *legal* when the site holds at least two particles (IDLA 56, RR 83-84), and a
  finite sequence of moves is *complete* when it leaves at most one particle at each site (IDLA 57-59, RR 84-85).
* The *odometer* of a sequence is the number of moves at each site (IDLA 153-155, RR 85-86).
* The *discrepancy* `Disc_ρ(x, y, m)` is `stackDisc` (`eq:stack-discrepancy`, IDLA 138-145).
* The mass balance (IDLA 155-165) holds for every sequence of moves, legal or not: `moveList_σ` and `massBalance` on a
  digraph, `massBalance_zd` on `ℤ^d` (the displayed identity IDLA 159-165).

Stacks need an out-edge at every site (a site of out-degree zero has no arrow to follow), so `Stacks G` is empty when `G`
has a sink; this is the setting of the book, where every site of `ℤ^d` has `2d` neighbours.
-/

namespace LaplacianGrowth.Stack

open Finset

variable {V : Type*} [DecidableEq V]

/-- Stacks of instructions (IDLA 53-55): `ρ x j` is the out-edge index of the arrow `ρ_{j+1}(x)` (the arrows are numbered
from `0` here, from `1` in the book), a directed edge from `x`; its head is `G.head x (ρ x j)`. -/
abbrev Stacks (G : Digraph V) := (x : V) → ℕ → Fin (G.deg x)

/-- The state of a stack process: the (integer) number `σ x` of particles at `x` and the number `used x` of arrows of
the stack at `x` already discarded (IDLA 56-57). -/
@[ext]
structure StackState (V : Type*) where
  /-- The number of particles at each site. -/
  σ : V → ℤ
  /-- The number of arrows already discarded at each site. -/
  used : V → ℕ

/-- The initial state: the configuration `σ₀` of particles, no arrow used (IDLA 86-87, "fix an initial
configuration"). -/
def StackState.init (σ₀ : V → ℤ) : StackState V := ⟨σ₀, fun _ => 0⟩

variable {G : Digraph V}

/-- A stack move at `x` (IDLA 56-57, RR 81-83): one particle leaves `x` along the first unused arrow of the stack at `x`,
that arrow is discarded. The move need not be legal. -/
def move (ρ : Stacks G) (s : StackState V) (x : V) : StackState V where
  σ := s.σ - Pi.single x 1 + Pi.single (G.head x (ρ x (s.used x))) 1
  used := s.used + Pi.single x 1

/-- The state after the moves of `l`, in order, from `s`. -/
def moveList (ρ : Stacks G) (s : StackState V) (l : List V) : StackState V := l.foldl (move ρ) s

/-- Every move of `l`, from `s`, is legal (IDLA 56, RR 83-84): the site holds at least two particles just before the
move. -/
def IsLegalSeq (ρ : Stacks G) : StackState V → List V → Prop
  | _, [] => True
  | s, x :: l => 2 ≤ s.σ x ∧ IsLegalSeq ρ (move ρ s x) l

/-- The sequence `l` leaves at most one particle at each site (IDLA 57-59, RR 84-85). The book's *complete sequence of
legal moves* is a list `l` with `IsLegalSeq ρ s l` and `IsCompleteSeq ρ s l`. -/
def IsCompleteSeq (ρ : Stacks G) (s : StackState V) (l : List V) : Prop := ∀ x, (moveList ρ s l).σ x ≤ 1

/-- The odometer of a sequence of moves: the number of moves made at each site (IDLA 153-155, RR 85-86). -/
def odometer (l : List V) (x : V) : ℕ := l.count x

/-- The number of the first `m` arrows of the stack at `x` that point to `y`, the first term of `eq:stack-discrepancy`
(IDLA 143, `#{1 ≤ j ≤ m : ρ_j(x) = (x, y)}`): the arrows `ρ x 0, …, ρ x (m - 1)` whose head is `y`. -/
def arrowCount (ρ : Stacks G) (x y : V) (m : ℕ) : ℕ := #{j ∈ range m | G.head x (ρ x j) = y}

/-- The discrepancy `Disc_ρ(x, y, m)` (`eq:stack-discrepancy`, IDLA 138-145; RR 73-80): the number of the first `m` arrows at
`x` that point to `y`, minus `m * adj x y / deg x`, the number expected for a random walk. On `ℤ^d` this is the book's
`#{…} - m / (2d)` for `y ∼ x` (`stackDisc_zd`). -/
noncomputable def stackDisc (ρ : Stacks G) (x y : V) (m : ℕ) : ℝ :=
  (arrowCount ρ x y m : ℝ) - m * G.adj x y / G.deg x

/-! ### Moves and sequences -/

@[simp] theorem moveList_nil (ρ : Stacks G) (s : StackState V) : moveList ρ s [] = s := rfl

@[simp] theorem moveList_cons (ρ : Stacks G) (s : StackState V) (x : V) (l : List V) :
    moveList ρ s (x :: l) = moveList ρ (move ρ s x) l := rfl

theorem moveList_append (ρ : Stacks G) (s : StackState V) (l m : List V) :
    moveList ρ s (l ++ m) = moveList ρ (moveList ρ s l) m := List.foldl_append

theorem moveList_concat (ρ : Stacks G) (s : StackState V) (l : List V) (x : V) :
    moveList ρ s (l ++ [x]) = move ρ (moveList ρ s l) x := by
  rw [moveList_append]; rfl

theorem isLegalSeq_append (ρ : Stacks G) (s : StackState V) (l m : List V) :
    IsLegalSeq ρ s (l ++ m) ↔ IsLegalSeq ρ s l ∧ IsLegalSeq ρ (moveList ρ s l) m := by
  induction l generalizing s with
  | nil => simp [IsLegalSeq]
  | cons y l ih => simp [IsLegalSeq, ih, and_assoc]

theorem isLegalSeq_concat (ρ : Stacks G) (s : StackState V) (l : List V) (x : V) :
    IsLegalSeq ρ s (l ++ [x]) ↔ IsLegalSeq ρ s l ∧ 2 ≤ (moveList ρ s l).σ x := by
  rw [isLegalSeq_append]
  simp [IsLegalSeq]

/-- Appending a move at `z` adds one to the odometer at `z`. -/
theorem odometer_concat (l : List V) (z y : V) :
    odometer (l ++ [z]) y = odometer l y + if y = z then 1 else 0 := by
  by_cases h : y = z
  · subst h; simp [odometer]
  · simp [odometer, List.count_append, h, Ne.symm h]

/-- The arrows used so far at `x`: the initial number, plus the number of moves at `x` (the stacks are used in order). -/
theorem moveList_used (ρ : Stacks G) (s : StackState V) (l : List V) (x : V) :
    (moveList ρ s l).used x = s.used x + odometer l x := by
  induction l generalizing s with
  | nil => simp [odometer]
  | cons y l ih =>
    rw [moveList_cons, ih]
    by_cases h : y = x
    · subst h
      simp [move, odometer]
      omega
    · simp [move, odometer, Ne.symm h, h]

/-- FILL (IDLA 56-59, used at 153 and 160): legal moves keep the number of particles at each site nonnegative, since a
legal move takes one particle from a site holding at least two. -/
theorem moveList_σ_nonneg (ρ : Stacks G) {s : StackState V} {l : List V} (hs : ∀ x, 0 ≤ s.σ x)
    (hl : IsLegalSeq ρ s l) (x : V) : 0 ≤ (moveList ρ s l).σ x := by
  induction l generalizing s with
  | nil => exact hs x
  | cons y l ih =>
    obtain ⟨hy, hl'⟩ : 2 ≤ s.σ y ∧ IsLegalSeq ρ (move ρ s y) l := hl
    refine ih (fun z => ?_) hl'
    have hz := hs z
    simp only [move, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    by_cases h : z = y
    · subst h
      split_ifs <;> omega
    · rw [if_neg h]
      split_ifs <;> omega

/-- FILL (IDLA 153, 160): a complete sequence of legal moves from a nonnegative configuration leaves `0` or `1` particle
at each site, so its final configuration is the indicator `𝟙_A` of the set `A` of sites it leaves occupied. -/
theorem moveList_σ_eq_zero_or_one (ρ : Stacks G) {σ₀ : V → ℤ} {l : List V} (h₀ : ∀ x, 0 ≤ σ₀ x)
    (hl : IsLegalSeq ρ (StackState.init σ₀) l) (hc : IsCompleteSeq ρ (StackState.init σ₀) l) (x : V) :
    (moveList ρ (StackState.init σ₀) l).σ x = 0 ∨ (moveList ρ (StackState.init σ₀) l).σ x = 1 := by
  have h1 := moveList_σ_nonneg ρ h₀ hl x
  have h2 := hc x
  omega

/-! ### Arrow counts and discrepancies -/

@[simp] theorem arrowCount_zero (ρ : Stacks G) (x y : V) : arrowCount ρ x y 0 = 0 := by
  simp [arrowCount]

theorem arrowCount_succ (ρ : Stacks G) (x y : V) (m : ℕ) :
    arrowCount ρ x y (m + 1) = arrowCount ρ x y m + if G.head x (ρ x m) = y then 1 else 0 := by
  unfold arrowCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem arrowCount_mono (ρ : Stacks G) (x y : V) {m n : ℕ} (h : m ≤ n) :
    arrowCount ρ x y m ≤ arrowCount ρ x y n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem arrowCount_eq_zero_of_not_adj (ρ : Stacks G) {x y : V} (h : ¬ G.Adj x y) (m : ℕ) :
    arrowCount ρ x y m = 0 := by
  unfold arrowCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  exact h ⟨ρ x j, hj⟩

@[simp] theorem stackDisc_zero (ρ : Stacks G) (x y : V) : stackDisc ρ x y 0 = 0 := by
  simp [stackDisc]

/-- The discrepancy of a pair that is not an edge is zero, so a sum of discrepancies over all `y` is the book's sum over
the neighbours `y ∼ x`. -/
theorem stackDisc_eq_zero_of_not_adj (ρ : Stacks G) {x y : V} (h : ¬ G.Adj x y) (m : ℕ) :
    stackDisc ρ x y m = 0 := by
  simp [stackDisc, arrowCount_eq_zero_of_not_adj ρ h, Digraph.divSupp_adj_eq_zero _ _ _ h]

/-- On `ℤ^d`, `eq:stack-discrepancy` is the book's `#{1 ≤ j ≤ m : ρ_j(x) = (x, y)} - m / (2d)` for `y ∼ x` (IDLA 138-145). -/
theorem stackDisc_zd {d : ℕ} (ρ : Stacks (zd d)) {x y : Fin d → ℤ} (h : (zd d).Adj x y) (m : ℕ) :
    stackDisc ρ x y m = (#{j ∈ range m | (zd d).head x (ρ x j) = y} : ℕ) - (m : ℝ) / (2 * d) := by
  unfold stackDisc arrowCount
  rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), if_pos h, zd_deg]
  push_cast
  ring

/-! ### The mass balance (IDLA 155-165) -/

/-- A sum over all sites of a function that vanishes where the sequence `l` makes no move is a sum over the sites of
`l`. -/
theorem finsum_eq_sum_toFinset {M : Type*} [AddCommMonoid M] (l : List V) (f : V → M)
    (h : ∀ y, odometer l y = 0 → f y = 0) : ∑ᶠ y, f y = ∑ y ∈ l.toFinset, f y := by
  refine finsum_eq_sum_of_support_subset f fun y hy => ?_
  rw [Function.mem_support] at hy
  have : y ∈ l := by
    by_contra hyl
    exact hy (h y (List.count_eq_zero.2 hyl))
  simpa using this

/-- The particles at `x` after the moves of `l` (IDLA 122-125): the initial number, minus the moves at `x`, plus the
arrows pointing to `x` among those used at the sites `y` (the first `l.count y` arrows of the stack at `y`). The sum
runs over any finite set of sites containing those of `l`. -/
theorem moveList_σ_eq_sum (ρ : Stacks G) (σ₀ : V → ℤ) (l : List V) (S : Finset V) (hS : ∀ y ∈ l, y ∈ S) (x : V) :
    (moveList ρ (StackState.init σ₀) l).σ x
      = σ₀ x - odometer l x + ∑ y ∈ S, (arrowCount ρ y x (odometer l y) : ℤ) := by
  induction l using List.reverseRecOn with
  | nil => simp [StackState.init, odometer]
  | append_singleton l z ih =>
    have ih' := ih fun y hy => hS y (List.mem_append_left _ hy)
    have hz : z ∈ S := hS z (by simp)
    have hu : (moveList ρ (StackState.init σ₀) l).used z = odometer l z := by
      rw [moveList_used]; simp [StackState.init]
    have hcnt := odometer_concat l z
    have hsum : ∀ y, (arrowCount ρ y x (odometer (l ++ [z]) y) : ℤ)
        = arrowCount ρ y x (odometer l y)
          + if y = z then (if G.head z (ρ z (odometer l z)) = x then 1 else 0) else 0 := by
      intro y
      by_cases hy : y = z
      · subst hy
        rw [hcnt]
        simp [arrowCount_succ]
      · simp [hcnt, hy]
    have hsumS : ∑ y ∈ S, (arrowCount ρ y x (odometer (l ++ [z]) y) : ℤ)
        = ∑ y ∈ S, (arrowCount ρ y x (odometer l y) : ℤ) + if G.head z (ρ z (odometer l z)) = x then 1 else 0 := by
      simp only [hsum, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' S z, if_pos hz]
    have hmove : (move ρ (moveList ρ (StackState.init σ₀) l) z).σ x
        = (moveList ρ (StackState.init σ₀) l).σ x - (if x = z then 1 else 0)
          + (if G.head z (ρ z (odometer l z)) = x then 1 else 0) := by
      simp only [move, hu, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases h : G.head z (ρ z (odometer l z)) = x
      · simp [h]
      · simp [h, Ne.symm h]
    rw [moveList_concat, hmove, ih', hsumS, hcnt]
    push_cast
    split_ifs <;> omega

/-- The particles at `x` after the moves of `l`: `moveList_σ_eq_sum`, with the sum over all sites (only the sites of `l`
contribute). -/
theorem moveList_σ (ρ : Stacks G) (σ₀ : V → ℤ) (l : List V) (x : V) :
    (moveList ρ (StackState.init σ₀) l).σ x
      = σ₀ x - odometer l x + ∑ᶠ y, (arrowCount ρ y x (odometer l y) : ℤ) := by
  rw [finsum_eq_sum_toFinset l _ (fun y hy => by simp [hy]),
    moveList_σ_eq_sum ρ σ₀ l l.toFinset (fun y hy => List.mem_toFinset.2 hy)]

/-- The mass balance on a digraph (IDLA 155-165, in the form with edge counts): the effect of the `v(y)` moves at `y` is
to send `v(y) * adj y x / deg y + Disc_ρ(y, x, v(y))` particles to `x` (`v` the odometer of `l`), so the final minus the
initial number of particles at `x` is the particles received at `x` minus those sent from `x`. No move is required to be
legal. -/
theorem massBalance (ρ : Stacks G) (σ₀ : V → ℤ) (l : List V) (x : V) :
    (((moveList ρ (StackState.init σ₀) l).σ x - σ₀ x : ℤ) : ℝ)
      = ∑ᶠ y, ((G.adj y x : ℝ) / G.deg y * odometer l y) + ∑ᶠ y, stackDisc ρ y x (odometer l y)
        - odometer l x := by
  rw [finsum_eq_sum_toFinset l (fun y => (G.adj y x : ℝ) / G.deg y * odometer l y) (fun y hy => by simp [hy]),
    finsum_eq_sum_toFinset l (fun y => stackDisc ρ y x (odometer l y)) (fun y hy => by simp [hy]),
    ← Finset.sum_add_distrib]
  have h := moveList_σ_eq_sum ρ σ₀ l l.toFinset (fun y hy => List.mem_toFinset.2 hy) x
  have h' : (moveList ρ (StackState.init σ₀) l).σ x - σ₀ x
      = -(odometer l x : ℤ) + ∑ y ∈ l.toFinset, (arrowCount ρ y x (odometer l y) : ℤ) := by
    rw [h]; ring
  have hpt : ∀ y, (G.adj y x : ℝ) / G.deg y * odometer l y + stackDisc ρ y x (odometer l y)
      = (arrowCount ρ y x (odometer l y) : ℝ) := by
    intro y; unfold stackDisc; ring
  rw [h', Finset.sum_congr rfl fun y _ => hpt y]
  push_cast
  ring

/-- The displayed identity of IDLA 159-165, on `ℤ^d`: with `v` the odometer of `l` and `Δ` the discrete Laplacian,
`final(x) - σ(x) = (2d)⁻¹ Δv(x) + ∑_{y∼x} Disc_ρ(y, x, v(y))`. No move is required to be legal. For a complete
sequence of legal moves from a nonnegative configuration, `final = 𝟙_A` with `A = {final = 1}` (`moveList_σ_eq_zero_or_one`,
FILL: the book writes `𝟙_A(x)` for the final configuration at IDLA 160). -/
theorem massBalance_zd {d : ℕ} (ρ : Stacks (zd d)) (σ₀ : (Fin d → ℤ) → ℤ) (l : List (Fin d → ℤ)) (x : Fin d → ℤ) :
    (((moveList ρ (StackState.init σ₀) l).σ x - σ₀ x : ℤ) : ℝ)
      = (2 * d : ℝ)⁻¹ * (zd d).laplacian (fun y => (odometer l y : ℝ)) x
        + ∑ y ∈ zdNbrs d x, stackDisc ρ y x (odometer l y) := by
  have hd : 0 < d := by
    have h2 : 0 < 2 * d := (ρ x 0).pos
    omega
  have hd' : (2 * (d : ℝ)) ≠ 0 := by positivity
  have hsymm : ∀ y, (zd d).adj y x ≠ 0 → y ∈ zdNbrs d x := fun y hy => by
    refine mem_zdNbrs.2 ((zd_isSymmetric d y x).1 ?_)
    by_contra h
    exact hy (Digraph.divSupp_adj_eq_zero _ _ _ h)
  have h2 : ∑ᶠ y, stackDisc ρ y x (odometer l y) = ∑ y ∈ zdNbrs d x, stackDisc ρ y x (odometer l y) := by
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    rw [Function.mem_support] at hy
    refine mem_zdNbrs.2 ((zd_isSymmetric d y x).1 ?_)
    by_contra h
    exact hy (stackDisc_eq_zero_of_not_adj ρ h _)
  have h1 : ∑ᶠ y, ((zd d).adj y x : ℝ) / (zd d).deg y * odometer l y
      = (2 * d : ℝ)⁻¹ * ∑ i : Fin ((zd d).deg x), (odometer l ((zd d).head x i) : ℝ) := by
    have e := zd_sum_head_nbrs (fun y => (odometer l y : ℝ)) x
    rw [e, finsum_eq_sum_of_support_subset (s := zdNbrs d x), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [zd_adj_comm, Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), if_pos (mem_zdNbrs.1 hy), zd_deg]
      push_cast
      ring
    · intro y hy
      rw [Function.mem_support] at hy
      exact hsymm y fun h => hy (by simp [h])
  have hlap : (zd d).laplacian (fun y => (odometer l y : ℝ)) x
      = ∑ i : Fin ((zd d).deg x), (odometer l ((zd d).head x i) : ℝ) - 2 * d * odometer l x := by
    have hdeg : ((zd d).deg x : ℝ) = 2 * d := by simp [zd_deg]
    unfold Digraph.laplacian
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdeg]
  rw [massBalance, h1, h2, hlap]
  field_simp
  ring

end LaplacianGrowth.Stack

/-! Moved from `Growth/RotorAggregate/InnerBound.lean` (shared by several modules). -/

namespace LaplacianGrowth.RotorAggregate

noncomputable section

open LaplacianGrowth.Stack
variable {d : ℕ}

/-- FILL (RR 488-489, "a site at which a legal move is made is occupied in the final aggregate"): after a sequence of
legal moves from `s`, a site `z` at which a move was made, or which held a particle at the start, holds at least one
particle. A legal move at `z` leaves at least one particle there (it held at least two), and a later legal move at `z`
again needs two particles there. -/
theorem one_le_moveList_σ_of_mem {V : Type*} [DecidableEq V] {G : Digraph V} (ρ : Stacks G) (z : V) :
    ∀ (s : StackState V) (l : List V), IsLegalSeq ρ s l → (z ∈ l ∨ 1 ≤ s.σ z) → 1 ≤ (moveList ρ s l).σ z := by
  intro s l
  induction l generalizing s with
  | nil =>
    intro _ h
    rcases h with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  | cons y l ih =>
    intro hl h
    obtain ⟨hy, hl'⟩ : 2 ≤ s.σ y ∧ IsLegalSeq ρ (move ρ s y) l := hl
    rw [moveList_cons]
    refine ih _ hl' ?_
    by_cases hzl : z ∈ l
    · exact Or.inl hzl
    · right
      simp only [move, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases hzy : z = y
      · subst hzy
        split_ifs <;> omega
      · have hz1 : 1 ≤ s.σ z := by
          rcases h with h | h
          · rcases List.mem_cons.1 h with h' | h'
            · exact absurd h' hzy
            · exact absurd h' hzl
          · exact h
        rw [if_neg hzy]
        split_ifs <;> omega

end

end LaplacianGrowth.RotorAggregate
