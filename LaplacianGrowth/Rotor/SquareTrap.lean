import LaplacianGrowth.Rotor.SquareLattice
import LaplacianGrowth.Rotor.LivePathRecurrence
import LaplacianGrowth.Rotor.CycleLemma
import LaplacianGrowth.Percolation.AnnulusCycle

/-!
# A clockwise cycle of position-1/4 edges traps live paths (`t.square-recurrence`, Step 2)

`chapter-rotor-basic.tex` at 65beea4, lines 2050-2067 and Figure `fig:rotor-retained-cycle`.

The cycle is a `LatCycle` of `Percolation/HalfDualMap.lean`: a simple cycle of `ℤ²` whose vertex `(a, w)` stands at the point `(a - 1/2, w)` of
the `(u, v)`-plane (the origin of the book's half-dual lattice is the point `(1/2, 0)` of the rotor lattice). Its inside is read from the colouring
of the unit squares of `Percolation/AnnulusCycle.lean` (`LatCycle.inn`, the parity of the steps of the cycle above a square), which is the parity of
the crossings of the upward ray; the colouring changes exactly across the edges of the cycle (`inn_succ`, `inn_adj`).

At a vertex `x` of the cycle with predecessor `v` and successor `w`, number the four directions clockwise and let `f d` be the colour of the square
clockwise after the direction `d`. A clockwise cycle has an inside square on the right of each step, `f dw = 1`, and `f` changes exactly at `dw` and
`dv`: the clockwise order is `w`, the inside directions (colour `1`), `v`, the outside directions (colour `0`) (`flip_at`). Since `dw` is in position
`1` or `4`, a live path that arrives with an inside square on its right, that is, from inside or from `v`, leaves toward the inside or toward `w`
(`local_step`, checked on all configurations). By induction the square on the right of every step of a live path from strictly inside is inside
(`inv_succ`), so the path stays among the vertices that touch an inside square, a finite set (`finite_region`, from the bound `inn_bound` on the
inside squares). Cycles that trap every finite set leave no infinite live path (`no_infinite_live_path`), and `p.live-path-recurrence` gives
recurrence (`recurrent_of_trapped`).
-/

open LaplacianGrowth.Percolation

namespace LaplacianGrowth.SquareTrap

/-! ### The local fact at a vertex of the cycle -/

/-- The position `r_c` of the out-edge `d` of `c` for the rotor `r` (`Digraph.rotorPos` with `deg = 4`). -/
def posOf (r d : Fin 4) : ℕ := (d.val + 4 - r.val - 1) % 4 + 1

/-- Step 2 of the book proof, at one vertex of the cycle, on the four colours `a b c d` of the squares clockwise after the directions `0, 1, 2, 3`. -/
theorem local_step_aux : ∀ (a b c d : ZMod 2) (dw dv bb g r : Fin 4), (dw ≠ dv ∧
    (∀ t : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 2) (t - 1) + (![a, b, c, d] : Fin 4 → ZMod 2) t = if t = dw ∨ t = dv then 1 else 0) ∧
    (![a, b, c, d] : Fin 4 → ZMod 2) dw = 1 ∧
    (posOf r dw = 1 ∨ posOf r dw = 4) ∧ (![a, b, c, d] : Fin 4 → ZMod 2) (bb - 1) = 1 ∧ posOf r g < posOf r bb) →
    (![a, b, c, d] : Fin 4 → ZMod 2) g = 1 := by
  decide +kernel

theorem local_off_aux : ∀ (a b c d : ZMod 2) (bb g : Fin 4),
    (∀ t : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 2) (t - 1) + (![a, b, c, d] : Fin 4 → ZMod 2) t = 0) →
    (![a, b, c, d] : Fin 4 → ZMod 2) (bb - 1) = 1 → (![a, b, c, d] : Fin 4 → ZMod 2) g = 1 := by
  decide +kernel

theorem local_const_aux : ∀ (a b c d : ZMod 2) (t : Fin 4),
    (∀ t : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 2) (t - 1) + (![a, b, c, d] : Fin 4 → ZMod 2) t = 0) →
    (![a, b, c, d] : Fin 4 → ZMod 2) t = a := by
  decide +kernel

theorem local_next_aux : ∀ (a b c d : ZMod 2) (dw dv : Fin 4), dw ≠ dv →
    (∀ t : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 2) (t - 1) + (![a, b, c, d] : Fin 4 → ZMod 2) t = if t = dw ∨ t = dv then 1 else 0) →
    (![a, b, c, d] : Fin 4 → ZMod 2) (dv - 1) = 1 → (![a, b, c, d] : Fin 4 → ZMod 2) dw = 1 := by
  decide +kernel

theorem eq_vec (f : Fin 4 → ZMod 2) : f = ![f 0, f 1, f 2, f 3] := by
  funext i; fin_cases i <;> rfl

theorem local_step (f : Fin 4 → ZMod 2) (dw dv b g r : Fin 4) (h1 : dw ≠ dv)
    (h2 : ∀ d : Fin 4, f (d - 1) + f d = if d = dw ∨ d = dv then 1 else 0) (h3 : f dw = 1)
    (h4 : posOf r dw = 1 ∨ posOf r dw = 4) (h5 : f (b - 1) = 1) (h6 : posOf r g < posOf r b) : f g = 1 := by
  rw [eq_vec f] at h2 h3 h5 ⊢
  exact local_step_aux _ _ _ _ dw dv b g r ⟨h1, h2, h3, h4, h5, h6⟩

/-- Away from the cycle the colour does not change around the vertex. -/
theorem local_off (f : Fin 4 → ZMod 2) (b g : Fin 4) (h2 : ∀ d : Fin 4, f (d - 1) + f d = 0) (h5 : f (b - 1) = 1) : f g = 1 := by
  rw [eq_vec f] at h2 h5 ⊢
  exact local_off_aux _ _ _ _ b g h2 h5

theorem local_const (f : Fin 4 → ZMod 2) (d : Fin 4) (h2 : ∀ d : Fin 4, f (d - 1) + f d = 0) : f d = f 0 := by
  have h := local_const_aux (f 0) (f 1) (f 2) (f 3) d (by rw [← eq_vec f]; exact h2)
  rw [← eq_vec f] at h
  exact h

/-- Going around the cycle, the square on the right of the next step has the colour of the square on the right of the previous step. -/
theorem local_next (f : Fin 4 → ZMod 2) (dw dv : Fin 4) (h1 : dw ≠ dv)
    (h2 : ∀ d : Fin 4, f (d - 1) + f d = if d = dw ∨ d = dv then 1 else 0) (h5 : f (dv - 1) = 1) : f dw = 1 := by
  rw [eq_vec f] at h2 h5 ⊢
  exact local_next_aux _ _ _ _ dw dv h1 h2 h5

/-! ### Directions and squares -/

/-- The vertex `(a, w)` of `Percolation.Vtx` as a vertex of the lattice of `squareClockwise`. -/
def ofV (p : Vtx) : Fin 2 → ℤ := ![p.1, p.2]

/-- The vertex of the lattice of `squareClockwise` as a vertex of `Percolation.Vtx`. -/
def toV (x : Fin 2 → ℤ) : Vtx := (x 0, x 1)

@[simp] theorem toV_ofV (p : Vtx) : toV (ofV p) = p := rfl

theorem ofV_toV (x : Fin 2 → ℤ) : ofV (toV x) = x := by
  funext i; fin_cases i <;> rfl

theorem ofV_inj {p q : Vtx} (h : ofV p = ofV q) : p = q := by
  have := congrArg toV h
  simpa using this

/-- The unit vector of the out-edge `d` of `squareClockwise`: north, east, south, west. -/
def dir (d : Fin 4) : Fin 2 → ℤ := (![![0, 1], ![1, 0], ![0, -1], ![-1, 0]] : Fin 4 → Fin 2 → ℤ) d

theorem head_eq (x : Fin 2 → ℤ) (d : Fin 4) : squareClockwise.head x d = x + dir d := rfl

theorem dir_inj {d d' : Fin 4} (h : dir d = dir d') : d = d' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases d <;> fin_cases d' <;> simp [dir] at h0 h1 ⊢

theorem dir_add_two (e : Fin 4) : dir (e + 2) = - dir e := by
  funext i
  fin_cases e <;> fin_cases i <;> simp [dir]

theorem head_back {x y : Fin 2 → ℤ} {e : Fin 4} (h : squareClockwise.head x e = y) : squareClockwise.head y ((e + 2 : Fin 4)) = x := by
  rw [head_eq] at h ⊢
  rw [dir_add_two, ← h]
  abel

theorem vadj_dir (x : Fin 2 → ℤ) (d : Fin 4) : VAdj (toV x) (toV (x + dir d)) := by
  fin_cases d <;> simp [VAdj, toV, dir]

/-- The colour of the unit square clockwise after the direction `d` at the vertex `x`: the squares north-east, south-east, south-west, north-west of `x`.

DIFFERENCE OF FORM (E-066): inside the cycle at 2051-2058, read as the ray parity colour of the squares. -/
def sqc (C : LatCycle) (x : Fin 2 → ℤ) (d : Fin 4) : ZMod 2 :=
  ![C.inn (x 0) (x 1), C.inn (x 0) (x 1 - 1), C.inn (x 0 - 1) (x 1 - 1), C.inn (x 0 - 1) (x 1)] d

/-- The same unit square seen from the two ends of an edge: the square on the right of the step `x → x + dir e` is the square clockwise before the
direction back, which is clockwise after `e + 1` at the new vertex. -/
theorem sqc_shift (C : LatCycle) (x : Fin 2 → ℤ) (e : Fin 4) : sqc C (x + dir e) (e + 1) = sqc C x e := by
  fin_cases e <;> simp [sqc, dir] <;> rfl

/-- The colour changes around a vertex exactly across the cycle edges. -/
theorem sqc_flip (C : LatCycle) (x : Fin 2 → ℤ) (d : Fin 4) :
    sqc C x (d - 1) + sqc C x d = C.mcnt (edgeOf (toV x) (toV (x + dir d))) := by
  fin_cases d
  · have h := C.inn_adj (x 0 - 1) (x 1)
    rw [sub_add_cancel] at h
    simpa [sqc, dir, edgeOf, toV] using h
  · have h := C.inn_succ (x 0) (x 1 - 1)
    rw [sub_add_cancel] at h
    simp [sqc, dir, edgeOf, toV]
    rw [h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h := C.inn_adj (x 0 - 1) (x 1 - 1)
    rw [sub_add_cancel] at h
    simp [sqc, dir, edgeOf, toV]
    rw [← sub_eq_add_neg, add_comm]
    exact h
  · have h := C.inn_succ (x 0 - 1) (x 1 - 1)
    rw [sub_add_cancel] at h
    simp [sqc, dir, edgeOf, toV]
    rw [← sub_eq_add_neg, h, add_right_comm, CharTwo.add_self_eq_zero, zero_add]


/-! ### The cycle and its edges -/

section CycleEdges

variable (C : LatCycle)

theorem rot_rot_ne (j : Fin C.len) : finRotate C.len (finRotate C.len j) ≠ j := by
  obtain ⟨n, hn⟩ : ∃ n, C.len = n + 1 := ⟨C.len - 1, by have := C.three_le; omega⟩
  have h3 := C.three_le
  intro h
  have h1 := congrArg Fin.val h
  generalize C.len = m at *
  subst hn
  simp only [coe_finRotate, Fin.ext_iff, Fin.val_last] at h1
  split_ifs at h1 <;> omega

theorem se_inj {i j : Fin C.len} (h : C.se i = C.se j) : i = j := by
  have hi := edgeOf_ends (C.adj i)
  have hj := edgeOf_ends (C.adj j)
  have he : (C.se i).ends = (C.se j).ends := congrArg Edge.ends h
  have hi' : (C.se i).ends = (C.vtx i, C.vtx (finRotate C.len i)) ∨ (C.se i).ends = (C.vtx (finRotate C.len i), C.vtx i) := hi
  have hj' : (C.se j).ends = (C.vtx j, C.vtx (finRotate C.len j)) ∨ (C.se j).ends = (C.vtx (finRotate C.len j), C.vtx j) := hj
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
  · have := hi'.symm.trans (he.trans hj')
    simp only [Prod.mk.injEq] at this
    exact C.injective this.1
  · have := hi'.symm.trans (he.trans hj')
    simp only [Prod.mk.injEq] at this
    exact absurd (by rw [← C.injective this.1]; exact C.injective this.2) (rot_rot_ne C j)
  · have := hi'.symm.trans (he.trans hj')
    simp only [Prod.mk.injEq] at this
    exact absurd (by rw [← C.injective this.2]; exact C.injective this.1) (rot_rot_ne C j)
  · have := hi'.symm.trans (he.trans hj')
    simp only [Prod.mk.injEq] at this
    exact C.injective this.2

theorem mcnt_se (i : Fin C.len) : C.mcnt (C.se i) = 1 := by
  unfold LatCycle.mcnt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (se_inj C h)
  · simp

theorem mcnt_eq_zero_of_not_se {e : Edge} (h : ∀ i, C.se i ≠ e) : C.mcnt e = 0 := by
  unfold LatCycle.mcnt
  exact Finset.sum_eq_zero fun i _ => if_neg (h i)

/-- A step of the cycle along the edge between two adjacent vertices `p` and `q`, in either direction. -/
theorem se_eq {k : Fin C.len} {p q : Vtx} (hpq : VAdj p q) (h : C.se k = edgeOf p q) :
    (C.vtx k = p ∧ C.vtx (finRotate C.len k) = q) ∨ (C.vtx k = q ∧ C.vtx (finRotate C.len k) = p) := by
  have h1 : (C.se k).ends = (C.vtx k, C.vtx (finRotate C.len k)) ∨ (C.se k).ends = (C.vtx (finRotate C.len k), C.vtx k) :=
    edgeOf_ends (C.adj k)
  rw [h] at h1
  rcases edgeOf_ends hpq with h2 | h2 <;> rw [h2] at h1 <;> rcases h1 with h1 | h1 <;> simp only [Prod.mk.injEq] at h1
  · exact Or.inl ⟨h1.1.symm, h1.2.symm⟩
  · exact Or.inr ⟨h1.2.symm, h1.1.symm⟩
  · exact Or.inr ⟨h1.1.symm, h1.2.symm⟩
  · exact Or.inl ⟨h1.2.symm, h1.1.symm⟩

end CycleEdges


/-! ### The colours around a vertex of the cycle -/

section Trap

variable (C : LatCycle)

/-- At the vertex `x` of the cycle with predecessor `v` (direction `dv`) and successor `w` (direction `dw`), the colour of the squares changes around `x`
exactly across the two edges `dw` and `dv` (book lines 2053-2058: the order `w`, inside, `v`, outside). -/
theorem flip_at (i : Fin C.len) (dv dw : Fin 4)
    (hv : ofV (C.vtx i) = ofV (C.vtx (finRotate C.len i)) + dir dv)
    (hw : ofV (C.vtx (finRotate C.len (finRotate C.len i))) = ofV (C.vtx (finRotate C.len i)) + dir dw) (d : Fin 4) :
    sqc C (ofV (C.vtx (finRotate C.len i))) (d - 1) + sqc C (ofV (C.vtx (finRotate C.len i))) d =
      if d = dw ∨ d = dv then 1 else 0 := by
  generalize hi1 : finRotate C.len i = i1 at hv hw
  rw [sqc_flip]
  have hadj := vadj_dir (ofV (C.vtx i1)) d
  by_cases hd : d = dw ∨ d = dv
  · rw [if_pos hd]
    rcases hd with h | h
    · have : ofV (C.vtx i1) + dir d = ofV (C.vtx (finRotate C.len i1)) := by rw [h]; exact hw.symm
      rw [this, toV_ofV, toV_ofV]
      exact mcnt_se C i1
    · have : ofV (C.vtx i1) + dir d = ofV (C.vtx i) := by rw [h]; exact hv.symm
      rw [this, toV_ofV, toV_ofV, ← Percolation.edgeOf_comm (hi1 ▸ C.adj i)]
      have h' := mcnt_se C i
      simp only [LatCycle.se, hi1] at h'
      exact h'
  · rw [if_neg hd]
    refine mcnt_eq_zero_of_not_se C fun k hk => ?_
    rcases se_eq C hadj hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [toV_ofV] at h1
      have hk : k = i1 := C.injective h1
      subst hk
      apply hd; left
      apply dir_inj
      have h3 : ofV (C.vtx (finRotate C.len k)) = ofV (C.vtx k) + dir d := by
        rw [← ofV_toV (ofV (C.vtx k) + dir d), ← h2]
      exact add_left_cancel (h3.symm.trans hw)
    · rw [toV_ofV] at h2
      have hk : finRotate C.len k = i1 := C.injective h2
      rw [← hi1] at hk
      have hk' : k = i := (finRotate C.len).injective hk
      subst hk'
      apply hd; right
      apply dir_inj
      have h3 : ofV (C.vtx k) = ofV (C.vtx i1) + dir d := by
        rw [← ofV_toV (ofV (C.vtx i1) + dir d), ← h1]
      exact add_left_cancel (h3.symm.trans hv)

/-- Off the cycle the colour does not change around the vertex. -/
theorem flip_off (x : Fin 2 → ℤ) (hx : ∀ k, ofV (C.vtx k) ≠ x) (d : Fin 4) : sqc C x (d - 1) + sqc C x d = 0 := by
  rw [sqc_flip]
  refine mcnt_eq_zero_of_not_se C fun k hk => ?_
  rcases se_eq C (vadj_dir x d) hk with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hx k (by rw [h1, ofV_toV])
  · exact hx _ (by rw [h2, ofV_toV])

end Trap

/-! ### The cycles that trap live paths -/

variable (ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ)))

/-- `C` is a clockwise cycle of position-1/4 edges for the rotors `ρ` (book lines 2001-2003, 2044-2046 and 2050-2058): every step of the cycle goes along an out-edge of the
clockwise rotor mechanism of position `1` or `4` at its vertex, and the cycle is clockwise: the square on the right of one step is inside. -/
structure IsTrap (C : LatCycle) : Prop where
  edge : ∀ i : Fin C.len, ∃ d : Fin 4, squareClockwise.head (ofV (C.vtx i)) d = ofV (C.vtx (finRotate C.len i)) ∧
    (squareClockwise.rotorPos ρ (ofV (C.vtx i)) d = 1 ∨ squareClockwise.rotorPos ρ (ofV (C.vtx i)) d = 4)
  cw : ∃ i : Fin C.len, ∃ d : Fin 4, squareClockwise.head (ofV (C.vtx i)) d = ofV (C.vtx (finRotate C.len i)) ∧
    sqc C (ofV (C.vtx i)) d = 1

/-- The vertex `p` is strictly inside the cycle: not on it, and the squares around it are inside.

DIFFERENCE OF FORM (E-066): inside the cycle at 2051-2058, read as the ray parity colour of the squares. -/
def Inside (C : LatCycle) (p : Fin 2 → ℤ) : Prop := (∀ k, ofV (C.vtx k) ≠ p) ∧ sqc C p 0 = 1

/-- The square on the right of the `i`th step of the cycle is inside. -/
def RightIn (C : LatCycle) (i : Fin C.len) : Prop :=
  ∀ d : Fin 4, squareClockwise.head (ofV (C.vtx i)) d = ofV (C.vtx (finRotate C.len i)) → sqc C (ofV (C.vtx i)) d = 1

theorem head_unique {x y : Fin 2 → ℤ} {d d' : Fin 4} (h : squareClockwise.head x d = y) (h' : squareClockwise.head x d' = y) :
    d = d' := by
  rw [head_eq] at h h'
  exact dir_inj (add_left_cancel (h.trans h'.symm))

variable {ρ} {C : LatCycle}

theorem dw_ne_dv (i : Fin C.len) (dv dw : Fin 4)
    (hv : ofV (C.vtx i) = ofV (C.vtx (finRotate C.len i)) + dir dv)
    (hw : ofV (C.vtx (finRotate C.len (finRotate C.len i))) = ofV (C.vtx (finRotate C.len i)) + dir dw) : dw ≠ dv := by
  rintro rfl
  have h1 : ofV (C.vtx (finRotate C.len (finRotate C.len i))) = ofV (C.vtx i) := hw.trans hv.symm
  exact rot_rot_ne C i (C.injective (ofV_inj h1))

/-- The data at the vertex `vtx (finRotate i)`: the directions `dv` back to the predecessor and `dw` on to the successor. -/
theorem vertex_data (hC : IsTrap ρ C) (i : Fin C.len) :
    ∃ e dw : Fin 4, squareClockwise.head (ofV (C.vtx i)) e = ofV (C.vtx (finRotate C.len i)) ∧
      squareClockwise.head (ofV (C.vtx (finRotate C.len i))) dw = ofV (C.vtx (finRotate C.len (finRotate C.len i))) ∧
      (squareClockwise.rotorPos ρ (ofV (C.vtx (finRotate C.len i))) dw = 1 ∨
        squareClockwise.rotorPos ρ (ofV (C.vtx (finRotate C.len i))) dw = 4) := by
  obtain ⟨e, he, -⟩ := hC.edge i
  obtain ⟨dw, hdw, hp⟩ := hC.edge (finRotate C.len i)
  exact ⟨e, dw, he, hdw, hp⟩

theorem fin4_aux (e : Fin 4) : (e + 2 : Fin 4) - 1 = e + 1 := by revert e; decide

theorem cw_next (hC : IsTrap ρ C) (i : Fin C.len) (h : RightIn C i) : RightIn C (finRotate C.len i) := by
  obtain ⟨e, dw, he, hdw, -⟩ := vertex_data hC i
  intro d hd
  obtain rfl : d = dw := head_unique hd hdw
  have hv : ofV (C.vtx i) = ofV (C.vtx (finRotate C.len i)) + dir (e + 2) := by
    have := head_back he
    rw [head_eq] at this
    exact this.symm
  have hw : ofV (C.vtx (finRotate C.len (finRotate C.len i))) = ofV (C.vtx (finRotate C.len i)) + dir d := by
    rw [head_eq] at hdw; exact hdw.symm
  have h1 : sqc C (ofV (C.vtx (finRotate C.len i))) (e + 1) = 1 := by
    have hy : ofV (C.vtx (finRotate C.len i)) = ofV (C.vtx i) + dir e := by rw [head_eq] at he; exact he.symm
    rw [hy, sqc_shift]
    exact h e he
  have h2 : (e + 2 : Fin 4) - 1 = e + 1 := fin4_aux e
  refine local_next _ d (e + 2) (dw_ne_dv i _ _ hv hw) (flip_at C i _ _ hv hw) ?_
  rw [h2]; exact h1

open Fin.NatCast in
theorem cw_all (hC : IsTrap ρ C) (i : Fin C.len) : RightIn C i := by
  haveI : NeZero C.len := ⟨by have := C.three_le; omega⟩
  obtain ⟨i0, d0, hd0, hs0⟩ := hC.cw
  have P0 : RightIn C i0 := fun d hd => by
    obtain rfl : d = d0 := head_unique hd hd0
    exact hs0
  have iter : ∀ m : ℕ, RightIn C ((finRotate C.len)^[m] i0) := by
    intro m
    induction m with
    | zero => exact P0
    | succ m ih => rw [Function.iterate_succ_apply']; exact cw_next hC _ ih
  have := iter (i - i0).val
  rwa [Digraph.finRotate_iterate_eq, Fin.cast_val_eq_self, add_sub_cancel] at this

/-- The local fact at a vertex of the cycle (book lines 2051-2061): arriving with an inside square on the right, a live path leaves with an inside
square on the right.

DIFFERENCE OF FORM (E-066): inside the cycle at 2051-2058, read as the ray parity colour of the squares. -/
theorem step_on (hC : IsTrap ρ C) (i : Fin C.len) (y : Fin 2 → ℤ) (hy : y = ofV (C.vtx (finRotate C.len i))) (hy0 : y ∉ (∅ : Set (Fin 2 → ℤ)))
    (b g : Fin 4) (hb : sqc C y (b - 1) = 1) (hpos : posOf (ρ ⟨y, hy0⟩) g < posOf (ρ ⟨y, hy0⟩) b) : sqc C y g = 1 := by
  subst hy
  obtain ⟨e, dw, he, hdw, hp⟩ := vertex_data hC i
  have hv : ofV (C.vtx i) = ofV (C.vtx (finRotate C.len i)) + dir (e + 2) := by
    have := head_back he
    rw [head_eq] at this
    exact this.symm
  have hw : ofV (C.vtx (finRotate C.len (finRotate C.len i))) = ofV (C.vtx (finRotate C.len i)) + dir dw := by
    rw [head_eq] at hdw; exact hdw.symm
  exact local_step _ dw (e + 2) b g _ (dw_ne_dv i _ _ hv hw) (flip_at C i _ _ hv hw) (cw_all hC _ dw hdw) hp hb hpos


/-! ### A live path from strictly inside stays among the vertices that touch an inside square -/

/-- The square on the right of the step `x k → x (k + 1)` is inside. -/
def Inv (C : LatCycle) (x : ℕ → Fin 2 → ℤ) (k : ℕ) : Prop :=
  ∀ e : Fin 4, squareClockwise.head (x k) e = x (k + 1) → sqc C (x k) e = 1

theorem inv_zero {x : ℕ → Fin 2 → ℤ} (h0 : Inside C (x 0)) : Inv C x 0 := fun e _ => by
  rw [local_const _ e (flip_off C (x 0) h0.1), h0.2]

/-- Book lines 2061-2064, by induction along the path: a live path whose step arrives with an inside square on its right leaves in the same way
(`step_on` at a vertex of the cycle, the constancy of the colour elsewhere). -/
theorem inv_succ (hC : IsTrap ρ C) {x : ℕ → Fin 2 → ℤ} (hx : squareClockwise.IsInfiniteLivePath ρ x) (k : ℕ)
    (h : Inv C x k) : Inv C x (k + 1) := by
  intro g hg
  obtain ⟨e, he⟩ : ∃ e : Fin 4, squareClockwise.head (x k) e = x (k + 1) := hx.2.1 k
  have hb : squareClockwise.head (x (k + 1)) ((e + 2 : Fin 4)) = x k := head_back he
  have hlive : posOf (ρ ⟨x (k + 1), by simp⟩) g < posOf (ρ ⟨x (k + 1), by simp⟩) (e + 2) := hx.2.2 k g ((e + 2 : Fin 4)) hg hb
  have h1 : sqc C (x (k + 1)) (e + 1) = 1 := by
    have hy : x (k + 1) = x k + dir e := by rw [← he]; rfl
    rw [hy, sqc_shift]
    exact h e he
  have h1' : sqc C (x (k + 1)) ((e + 2 : Fin 4) - 1) = 1 := by rw [fin4_aux]; exact h1
  by_cases hcyc : ∃ j, ofV (C.vtx j) = x (k + 1)
  · obtain ⟨j, hj⟩ := hcyc
    obtain ⟨i, rfl⟩ := (finRotate C.len).surjective j
    exact step_on hC i (x (k + 1)) hj.symm (by simp) (e + 2) g h1' hlive
  · exact local_off _ (e + 2) g (flip_off C (x (k + 1)) fun j hj => hcyc ⟨j, hj⟩) h1'

/-- The vertices that touch an inside square: a finite set (the inside squares lie in a box, `inn_bound`). -/
theorem finite_region (C : LatCycle) : {p : Fin 2 → ℤ | ∃ d, sqc C p d = 1}.Finite := by
  obtain ⟨B, hB⟩ := C.inn_bound
  refine (Set.finite_Icc (fun _ : Fin 2 => -B) (fun _ => B + 1)).subset ?_
  rintro p ⟨d, hd⟩
  have hne : ∀ a w, C.inn a w = 1 → -B ≤ a ∧ a ≤ B ∧ -B ≤ w ∧ w < B := fun a w h => hB a w (by rw [h]; decide)
  have key : -B ≤ p 0 ∧ p 0 ≤ B + 1 ∧ -B ≤ p 1 ∧ p 1 ≤ B + 1 := by
    fin_cases d <;> simp [sqc] at hd <;> (have := hne _ _ hd; omega)
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

/-- No live path starts strictly inside a clockwise cycle of position-1/4 edges: it would stay in a finite set. -/
theorem not_live_of_inside (hC : IsTrap ρ C) {x : ℕ → Fin 2 → ℤ} (hx : squareClockwise.IsInfiniteLivePath ρ x)
    (h0 : Inside C (x 0)) : False := by
  have hInv : ∀ k, Inv C x k := by
    intro k
    induction k with
    | zero => exact inv_zero h0
    | succ k ih => exact inv_succ hC hx k ih
  have hmem : ∀ k, x k ∈ {p : Fin 2 → ℤ | ∃ d, sqc C p d = 1} := by
    intro k
    cases k with
    | zero => exact ⟨0, h0.2⟩
    | succ k =>
      obtain ⟨e, he⟩ : ∃ e : Fin 4, squareClockwise.head (x k) e = x (k + 1) := hx.2.1 k
      refine ⟨e + 1, ?_⟩
      have hy : x (k + 1) = x k + dir e := by rw [← he]; rfl
      rw [hy, sqc_shift]
      exact hInv k e he
  exact Set.infinite_of_injective_forall_mem hx.1 hmem (finite_region C)

/-! ### Cycles that trap every finite set -/

/-- Clockwise cycles of position-1/4 edges trap every finite set of vertices (book line 2066: "such cycles surround every finite set"). -/
def Trapped (ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ))) : Prop :=
  ∀ S : Finset (Fin 2 → ℤ), ∃ C : LatCycle, IsTrap ρ C ∧ ∀ p ∈ S, Inside C p

/-- Book line 2066: "since such cycles surround every finite set, there is no infinite live path". -/
theorem no_infinite_live_path (h : Trapped ρ) : ¬ ∃ x : ℕ → Fin 2 → ℤ, squareClockwise.IsInfiniteLivePath ρ x := by
  rintro ⟨x, hx⟩
  obtain ⟨C, hC, hin⟩ := h {x 0}
  exact not_live_of_inside hC hx (hin _ (Finset.mem_singleton_self _))

/-! ### The lattice `squareClockwise` -/

theorem sc_simple : squareClockwise.IsSimple := by
  refine ⟨?_, ?_⟩
  · intro v i h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp [squareClockwise] at h0 h1
  · intro v i j hij
    fin_cases i <;> fin_cases j <;> simp [squareClockwise, funext_iff, Fin.forall_fin_two] at hij ⊢

theorem sc_symmetric : squareClockwise.IsSymmetric := by
  have key : ∀ v w : Fin 2 → ℤ, squareClockwise.Adj v w → squareClockwise.Adj w v := by
    intro v w h
    obtain ⟨e, he⟩ : ∃ e : Fin 4, squareClockwise.head v e = w := h
    exact ⟨((e + 2 : Fin 4)), head_back he⟩
  exact fun v w => ⟨key v w, key w v⟩

theorem sc_reaches (v : Fin 2 → ℤ) (d : Fin 4) : squareClockwise.Reaches v (v + dir d) :=
  Relation.ReflTransGen.single ⟨d, rfl⟩

theorem sc_stronglyConnected : squareClockwise.IsStronglyConnected :=
  DirectedLattice.isStronglyConnected_of_units squareClockwise (fun v => sc_reaches v 1) (fun v => sc_reaches v 3)
    (fun v => sc_reaches v 0) (fun v => sc_reaches v 2)

/-- Book line 2067: `p.live-path-recurrence` gives recurrence from the absence of an infinite live path. -/
theorem recurrent_of_trapped (h : Trapped ρ) (o : Fin 2 → ℤ) : squareClockwise.IsRecurrentWalk ρ o :=
  (squareClockwise.isRecurrentWalk_and_circuitTime_lt_top_of_no_livePath sc_simple sc_symmetric sc_stronglyConnected ρ
    (no_infinite_live_path h) o).1

open MeasureTheory in
/-- `t.square-recurrence`, given that almost surely clockwise cycles of position-1/4 edges trap every finite set (Step 1). -/
theorem square_recurrence_of_trapped (h : ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, Trapped ρ) :
    ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, (¬ ∃ x : ℕ → Fin 2 → ℤ, squareClockwise.IsInfiniteLivePath ρ x) ∧
      ∀ o, squareClockwise.IsRecurrentWalk ρ o :=
  h.mono fun _ hρ => ⟨no_infinite_live_path hρ, recurrent_of_trapped hρ⟩


/-! ### From cycles in the annuli to inside vertices -/

/-- The vertex `p` is inside a cycle of the annulus: a cycle with odd ray parity at the origin (`inn 0 0 = 1`, the step of `LatCycle.surrounds_of_odd`) whose curve
stays outside the diamond `|u| + |v| ≤ ℓ` has every vertex of the diamond strictly inside. The colour of the squares is locally constant off the curve
(`col_locally_const`), the segment from the origin to the vertex is connected and misses the curve, and the colour at the origin is `1`. -/
theorem inside_of_segment (C : LatCycle) (h0 : C.inn 0 0 = 1) (p : Fin 2 → ℤ) (ℓ : ℝ)
    (hℓ : |(p 0 : ℝ) - 1 / 2| + |(p 1 : ℝ)| < ℓ) (hc : ∀ z ∈ C.curve, ℓ < |z.1| + |z.2|) : Inside C p := by
  set q : ℝ × ℝ := LatCycle.pt (toV p) with hq
  have hq1 : q.1 = (p 0 : ℝ) - 1 / 2 := rfl
  have hq2 : q.2 = (p 1 : ℝ) := rfl
  set K : Set (ℝ × ℝ) := segment ℝ (0 : ℝ × ℝ) q with hK
  have hKcurve : ∀ z ∈ K, z ∉ C.curve := by
    intro z hz hzc
    have hlt := hc z hzc
    rw [hK, segment_eq_image'] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero] at hlt
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0] at hlt
    rw [hq1, hq2] at hlt
    nlinarith [abs_nonneg ((p 0 : ℝ) - 1 / 2), abs_nonneg (p 1 : ℝ)]
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ K := left_mem_segment ℝ _ _
  have hqK : q ∈ K := right_mem_segment ℝ _ _
  have hKc : IsPreconnected K := (convex_segment _ _).isPreconnected
  have hcol0 : C.col ((0 : ℝ), (0 : ℝ)) = 1 := by
    unfold LatCycle.col
    simp only [zero_add, Int.floor_zero]
    have : ⌊(1 / 2 : ℝ)⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [this]; exact h0
  have hcov : K ⊆ {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 1} ∪ {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 0} := by
    intro z hz
    have hz' := hKcurve z hz
    have : C.col z = 1 ∨ C.col z = 0 := by
      generalize C.col z = x; revert x; decide
    rcases this with h | h
    · exact Or.inl ⟨hz', h⟩
    · exact Or.inr ⟨hz', h⟩
  have hdis : Disjoint {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 1} {p : ℝ × ℝ | p ∉ C.curve ∧ C.col p = 0} := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hsub := hKc.subset_left_of_subset_union (C.isOpen_col 1) (C.isOpen_col 0) hdis hcov
    ⟨_, h00, hKcurve _ h00, hcol0⟩
  have hqcol : C.col q = 1 := (hsub hqK).2
  refine ⟨fun k hk => ?_, ?_⟩
  · apply hKcurve q hqK
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    have : C.vtx k = toV p := by rw [← hk]; rfl
    rw [this]
    exact left_mem_segment ℝ _ _
  · have : C.col q = C.inn (p 0) (p 1) := by
      unfold LatCycle.col
      rw [hq1, hq2]
      simp
    rw [this] at hqcol
    exact hqcol

/-- The shape of the output of Step 1: for arbitrarily large `ℓ`, a clockwise cycle of position-1/4 edges with odd ray parity at the origin and
all its points outside the diamond `|u| + |v| ≤ ℓ`. -/
def AnnulusCycles (ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ))) : Prop :=
  ∀ N : ℕ, ∃ ℓ : ℕ, N ≤ ℓ ∧ ∃ C : LatCycle, IsTrap ρ C ∧ C.inn 0 0 = 1 ∧ ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2|

/-- The inner diamonds exhaust the plane, so the cycles of the annuli trap every finite set (`chapter-rotor-basic.tex` at 65beea4, line 2018: "their inner diamonds exhaust the plane"). -/
theorem trapped_of_annulusCycles (h : AnnulusCycles ρ) : Trapped ρ := by
  intro S
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = S.sup fun p : Fin 2 → ℤ => (|p 0| + |p 1|).toNat := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓN, C, hC, h0, hcurve⟩ := h (N0 + 1)
  refine ⟨C, hC, fun p hp => inside_of_segment C h0 p ℓ ?_ hcurve⟩
  have h1 : (|p 0| + |p 1|).toNat ≤ N0 := by
    rw [hN0]; exact Finset.le_sup (f := fun p : Fin 2 → ℤ => (|p 0| + |p 1|).toNat) hp
  have h2 : |p 0| + |p 1| ≤ (N0 : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast h1)
  have h3 : |(p 0 : ℝ)| + |(p 1 : ℝ)| ≤ (N0 : ℝ) := by exact_mod_cast h2
  have h4 : (N0 : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓN
  have h5 : |(p 0 : ℝ) - 1 / 2| ≤ |(p 0 : ℝ)| + 1 / 2 := by
    have := abs_sub (p 0 : ℝ) (1 / 2)
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  linarith

open MeasureTheory in
/-- `t.square-recurrence`, given Step 1: almost surely, for arbitrarily large `ℓ` there is a clockwise cycle of position-1/4 edges in the annulus of
`ℓ` with odd ray parity at the origin. -/
theorem square_recurrence_of_annulusCycles (h : ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, AnnulusCycles ρ) :
    ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, (¬ ∃ x : ℕ → Fin 2 → ℤ, squareClockwise.IsInfiniteLivePath ρ x) ∧
      ∀ o, squareClockwise.IsRecurrentWalk ρ o :=
  square_recurrence_of_trapped (h.mono fun _ hρ => trapped_of_annulusCycles hρ)

end LaplacianGrowth.SquareTrap
