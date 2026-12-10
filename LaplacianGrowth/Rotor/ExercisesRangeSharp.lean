import LaplacianGrowth.Rotor.SquareTrap
import LaplacianGrowth.Rotor.CircuitConverse

/-!
# A rotor configuration on `ℤ^2` whose `n`th circuit is the diamond `B(0, n)`

The solution of `x.rotor-range-sharp` (`chapter-solutions.tex` at `65beea4`, lines 5173-5201), first paragraph
(lines 5174-5181): the diamond `B(0, r) = {x : ‖x‖₁ ≤ r}`; at every vertex of `∂B(0, r)` the edges leading into `B(0, r)`
are consecutive in the clockwise order; the proof of `p.circuitconverse` with the clockwise mechanism and
`S_n = B(0, n - 1)` produces an initial rotor configuration whose `n`th circuit traverses exactly the edges incident to
`B(0, n - 1)`.

The clockwise mechanism is `squareClockwise`: the out-edges `0, 1, 2, 3` of `x` lead north, east, south, west.
-/

namespace LaplacianGrowth.ExercisesRangeSharp

open Digraph Fin.NatCast

/-- The `ℓ¹` norm `‖x‖₁ = |x₀| + |x₁|` on `ℤ^2`. -/
def nrm (x : Fin 2 → ℤ) : ℤ := |x 0| + |x 1|

/-- The diamond `B(0, r) = {x ∈ ℤ^2 : ‖x‖₁ ≤ r}` (`chapter-solutions.tex` line 5174). -/
def diamond (r : ℤ) : Set (Fin 2 → ℤ) := {x | nrm x ≤ r}

theorem nrm_eq (x : Fin 2 → ℤ) : nrm x = max (x 0) (-x 0) + max (x 1) (-x 1) := by
  rw [nrm, abs_eq_max_neg, abs_eq_max_neg]

/-- The first coordinate of the head of the `k`th out-edge (north, east, south, west). -/
theorem head_zero (x : Fin 2 → ℤ) (k : Fin 4) :
    (squareClockwise.head x k) 0 = x 0 + (if k = 1 then 1 else if k = 3 then -1 else 0) := by
  fin_cases k <;> simp [squareClockwise]

/-- The second coordinate of the head of the `k`th out-edge. -/
theorem head_one (x : Fin 2 → ℤ) (k : Fin 4) :
    (squareClockwise.head x k) 1 = x 1 + (if k = 0 then 1 else if k = 2 then -1 else 0) := by
  fin_cases k <;> simp [squareClockwise]

/-- The initial rotor at `y` (`chapter-rotor-basic.tex` lines 1127-1129, in the proof of `p.circuitconverse`): the edge
just before the edges from `y` into `B(0, ‖y‖₁ - 1)`, which are consecutive in the clockwise order (line 5175). Into the
smaller diamond lead south and west if `y` is in the open first quadrant (rotor east), and so on; at the origin the rotor is
north (any choice). -/
def rotIdx (x : Fin 2 → ℤ) : Fin 4 :=
  if 0 < x 1 ∧ 0 ≤ x 0 then 1 else if 0 < x 0 ∧ x 1 ≤ 0 then 2 else if x 1 < 0 ∧ x 0 ≤ 0 then 3 else 0

/-- The initial rotor configuration of the solution (lines 5177-5180). -/
def rho0 : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ)) := fun x => rotIdx x.1

/-- A neighbor of a vertex of `B(0, r)` lies in `B(0, r + 1)`. -/
theorem nrm_head_le (x : Fin 2 → ℤ) (k : Fin 4) : nrm (squareClockwise.head x k) ≤ nrm x + 1 := by
  rw [nrm_eq, nrm_eq, head_zero, head_one]
  fin_cases k <;> simp <;> omega

/-- The outer boundary of `B(0, r)` is the sphere `‖y‖₁ = r + 1`. -/
theorem nrm_of_mem_outerBoundary {r : ℤ} {y : Fin 2 → ℤ} (hy : y ∈ squareClockwise.outerBoundary (diamond r)) :
    nrm y = r + 1 := by
  obtain ⟨hyS, x, hx, k, rfl⟩ := hy
  have h1 := nrm_head_le x k
  simp only [diamond, Set.mem_setOf_eq] at hyS hx
  omega

/-- Every vertex `y` with `‖y‖₁ = r + 1`, `r ≥ 0`, is in the outer boundary of `B(0, r)`: one of its neighbors is in
`B(0, r)`. -/
theorem mem_outerBoundary {r : ℤ} (hr : 0 ≤ r) {y : Fin 2 → ℤ} (hy : nrm y = r + 1) :
    y ∈ squareClockwise.outerBoundary (diamond r) := by
  refine ⟨by simp only [diamond, Set.mem_setOf_eq]; omega, ?_⟩
  have hk : ∃ k : Fin 4, nrm (squareClockwise.head y k) = r := by
    rw [nrm_eq] at hy
    by_cases h0 : 0 < y 0
    · refine ⟨3, ?_⟩
      rw [nrm_eq, head_zero, head_one]
      simp
      omega
    by_cases h0' : y 0 < 0
    · refine ⟨1, ?_⟩
      rw [nrm_eq, head_zero, head_one]
      simp
      omega
    by_cases h1 : 0 < y 1
    · refine ⟨2, ?_⟩
      rw [nrm_eq, head_zero, head_one]
      simp
      omega
    · refine ⟨0, ?_⟩
      rw [nrm_eq, head_zero, head_one]
      simp
      omega
  obtain ⟨k, hk⟩ := hk
  refine ⟨squareClockwise.head y k, by simp only [diamond, Set.mem_setOf_eq]; omega, ?_⟩
  exact (SquareTrap.sc_symmetric y (squareClockwise.head y k)).1 ⟨k, rfl⟩

/-- `m` advances of the rotor from the index `c` give the index `c + m` in `Fin 4`. -/
theorem iterate_rotIdx (y : Fin 2 → ℤ) (m : ℕ) :
    (finRotate (squareClockwise.deg y))^[m] (rho0 ⟨y, by simp⟩) = (rotIdx y + (m : Fin 4) : Fin 4) :=
  finRotate_iterate_eq 4 (rotIdx y) m

/-- The number of edges from `y` into the smaller diamond: one on the axes, two off them. -/
def inCount (y : Fin 2 → ℤ) : ℕ := if y 0 = 0 ∨ y 1 = 0 then 1 else 2

/-- At `y` with `‖y‖₁ = r + 1`, the edge north, east, south, west leads into `B(0, r)` iff `y` is below, left of, above,
right of the horizontal or vertical axis. -/
theorem dir_in {r : ℤ} {y : Fin 2 → ℤ} (hy : nrm y = r + 1) (i : Fin 4) :
    squareClockwise.head y i ∈ diamond r ↔
      (if i = 0 then y 1 < 0 else if i = 1 then y 0 < 0 else if i = 2 then 0 < y 1 else 0 < y 0) := by
  simp only [diamond, Set.mem_setOf_eq, nrm_eq, head_zero, head_one] at hy ⊢
  fin_cases i <;> simp <;> omega

/-- The clockwise offset of the edge `i` after the edge `c`. -/
def offs (i c : Fin 4) : ℕ := ((i : ℕ) + 4 - c) % 4

theorem add_offs (i c : Fin 4) : c + ((offs i c : ℕ) : Fin 4) = i := by
  fin_cases i <;> fin_cases c <;> rfl

theorem offs_add (c : Fin 4) (k : ℕ) : offs (c + (k : Fin 4)) c = k % 4 := by
  unfold offs
  rw [Fin.val_add, Fin.val_natCast]
  have := c.isLt
  omega

/-- `chapter-solutions.tex` lines 5175-5177: at a vertex `y` with `‖y‖₁ = r + 1`, `r ≥ 0`, the edges into `B(0, r)` are
consecutive in the clockwise order: they are the `inCount y` edges just after the rotor `rotIdx y`. -/
theorem in_iff {r : ℤ} (hr : 0 ≤ r) {y : Fin 2 → ℤ} (hy : nrm y = r + 1) (i : Fin 4) :
    squareClockwise.head y i ∈ diamond r ↔ 1 ≤ offs i (rotIdx y) ∧ offs i (rotIdx y) ≤ inCount y := by
  rw [dir_in hy]
  rw [nrm_eq] at hy
  unfold rotIdx inCount
  by_cases a : 0 < y 1 ∧ 0 ≤ y 0
  · rw [if_pos a]
    fin_cases i <;> simp [offs] <;> (try split_ifs) <;> omega
  by_cases b : 0 < y 0 ∧ y 1 ≤ 0
  · rw [if_neg a, if_pos b]
    fin_cases i <;> simp [offs] <;> (try split_ifs) <;> omega
  by_cases c : y 1 < 0 ∧ y 0 ≤ 0
  · rw [if_neg a, if_neg b, if_pos c]
    fin_cases i <;> simp [offs] <;> (try split_ifs) <;> omega
  · rw [if_neg a, if_neg b, if_neg c]
    fin_cases i <;> simp [offs] <;> (try split_ifs) <;> omega

/-- `chapter-solutions.tex` lines 5174-5178: `B(0, r)` has a reflecting boundary for `rho0`. At `y ∈ ∂B(0, r)` the edges
into `B(0, r)` are consecutive in the clockwise order and the rotor is the edge just before them (`in_iff`), so advancing
the rotor sends `y` to every neighbor in `B(0, r)` before it first sends it outside. -/
theorem reflecting (r : ℤ) : squareClockwise.HasReflectingBoundary (diamond r) rho0 := by
  intro y hy k hk1 hk4 hout w hw hadj
  have hy' := nrm_of_mem_outerBoundary hy
  have hr : 0 ≤ r := by
    obtain ⟨-, x, hx, -⟩ := hy
    simp only [diamond, Set.mem_setOf_eq, nrm_eq] at hx
    omega
  obtain ⟨i, rfl⟩ := hadj
  change Fin 4 at i
  have hk : k ≤ 4 := hk4
  have hm : inCount y ≤ 2 := by unfold inCount; split_ifs <;> omega
  rw [iterate_rotIdx, in_iff hr hy', offs_add] at hout
  rw [in_iff hr hy'] at hw
  refine ⟨offs i (rotIdx y), hw.1, by omega, ?_⟩
  rw [iterate_rotIdx, add_offs]

/-- The sets `S_n = B(0, n - 1)` of the solution (line 5177), for `n ≥ 1`. -/
def S (n : ℕ) : Set (Fin 2 → ℤ) := diamond ((n : ℤ) - 1)

theorem S_finite (n : ℕ) : (S n).Finite := by
  refine (Set.finite_Icc (fun _ : Fin 2 => -(n : ℤ)) (fun _ => (n : ℤ))).subset fun x hx => ?_
  simp only [S, diamond, Set.mem_setOf_eq, nrm_eq] at hx
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

/-- `S_n ∪ ∂S_n ⊆ S_{n+1}` (here with equality). -/
theorem S_grow (n : ℕ) : S n ∪ squareClockwise.outerBoundary (S n) ⊆ S (n + 1) := by
  rintro x (hx | hx)
  · simp only [S, diamond, Set.mem_setOf_eq] at hx ⊢
    push_cast
    omega
  · have := nrm_of_mem_outerBoundary hx
    simp only [S, diamond, Set.mem_setOf_eq]
    push_cast
    omega

/-- The vertices of `S_{n+1}` are in `S_n ∪ ∂S_n`, so the forest of Step 1 on `S_{n+1} ∖ (S_n ∪ ∂S_n)` is empty. -/
theorem S_succ_sub (n : ℕ) (hn : 1 ≤ n) : S (n + 1) ⊆ S n ∪ squareClockwise.outerBoundary (S n) := by
  intro x hx
  simp only [S, diamond, Set.mem_setOf_eq] at hx
  push_cast at hx
  by_cases h : nrm x ≤ (n : ℤ) - 1
  · exact Or.inl h
  · exact Or.inr (mem_outerBoundary (by omega) (by omega))

open Classical in
/-- `chapter-solutions.tex` lines 5177-5180, with the proof of `p.circuitconverse` (`chapter-rotor-basic.tex`
lines 1133-1155, Step 2: the library's `cvConv_step`): for every `n ≥ 1`, the `n`th circuit of the walk from `0` with the
initial rotors `rho0` is complete and traverses each directed edge incident to `S_n = B(0, n - 1)` exactly once, and no
other edge. Step 1 is `reflecting` (reflecting boundaries) and `S_succ_sub` (the forests are trivial: `S_1 = {0}` and
`S_{n+1} = S_n ∪ ∂S_n`). -/
theorem circuit_edges : ∀ n, 1 ≤ n → squareClockwise.circuitTime rho0 0 n < ⊤ ∧
    ∀ p : (u : Fin 2 → ℤ) × Fin (squareClockwise.deg u),
      {r : ℕ | squareClockwise.circuitTime rho0 0 (n - 1) ≤ r ∧ (r : ℕ∞) < squareClockwise.circuitTime rho0 0 n ∧
        squareClockwise.rotorEdge rho0 0 r = p}.encard =
        if p.1 ∈ S n ∨ squareClockwise.head p.1 p.2 ∈ S n then 1 else 0 := by
  classical
  have hs := SquareTrap.sc_simple
  have hsym := SquareTrap.sc_symmetric
  have hc := SquareTrap.sc_stronglyConnected
  have hdeg : 1 ≤ squareClockwise.deg 0 := by show 1 ≤ 4; omega
  have hR : ∀ n, 1 ≤ n → squareClockwise.HasReflectingBoundary (S n) rho0 := fun n _ => reflecting _
  have hA2 : ∀ n, 1 ≤ n → ∀ x ∈ S (n + 1), ∃ k, (squareClockwise.rotorNext rho0)^[k] x ∈
      S n ∪ squareClockwise.outerBoundary (S n) ∧ ∀ j ≤ k, (squareClockwise.rotorNext rho0)^[j] x ∈ S (n + 1) :=
    fun n hn x hx => ⟨0, S_succ_sub n hn hx, fun j hj => by rw [Nat.le_zero.1 hj]; exact hx⟩
  have hInv0 : squareClockwise.cvConv_Inv rho0 0 S 0 0 := by
    unfold cvConv_Inv
    refine ⟨fun r hr => ?_, fun x hx => ⟨0, ?_, fun j hj => by rw [Nat.le_zero.1 hj]; exact hx⟩, fun z _ => rfl⟩
    · rw [Nat.le_zero.1 hr]
      show nrm 0 ≤ ((0 + 1 : ℕ) : ℤ) - 1
      simp [nrm]
    · simp only [S, diamond, Set.mem_setOf_eq, nrm_eq] at hx
      push_cast at hx
      funext i
      fin_cases i <;> simp <;> omega
  have key : ∀ m, ∃ t : ℕ, squareClockwise.circuitTime rho0 0 m = t ∧ squareClockwise.cvConv_Inv rho0 0 S m t := by
    intro m
    induction m with
    | zero => exact ⟨0, by rw [circuitTime_zero, Nat.cast_zero], hInv0⟩
    | succ m ih =>
      obtain ⟨t, ht, hInv⟩ := ih
      obtain ⟨-, t', ht', hInv'⟩ := squareClockwise.cvConv_step hs hsym hc S (fun n _ => S_finite n)
        (fun n _ => S_grow n) 0 hdeg rho0 hR hA2 m t ht hInv
      exact ⟨t', ht', hInv'⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, hInv⟩ := key m
  obtain ⟨hE, -⟩ := squareClockwise.cvConv_step hs hsym hc S (fun n _ => S_finite n) (fun n _ => S_grow n) 0 hdeg
    rho0 hR hA2 m t ht hInv
  refine ⟨?_, fun p => ?_⟩
  · obtain ⟨t'', h'', -⟩ := key (m + 1)
    rw [h'']
    exact ENat.coe_lt_top _
  · simp only [Nat.add_sub_cancel]
    exact hE p

end LaplacianGrowth.ExercisesRangeSharp
