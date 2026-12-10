import LaplacianGrowth.Rotor.ExercisesFLattice

/-!
# Uniform rotor walk on the `F`-lattice before its first return: a walk among independent mirrors

Exercise `x.f-lattice-no-return`, `chapter-rotor-basic.tex` lines 2505-2518; solution `chapter-solutions.tex` (book `65beea4`), lines
5279-5290 ("S"), the first paragraph of the solution:

* `prob_noReturn_eq_mirror` (S 5279-5280): by `l.mirror-rotor-coupling` (library `mirror_rotor_coupling`,
  `measure_preimage_eq_of_cyl`) we may work with the first-glance mirror walk.
* `rotorEdge_ne` (S 5280-5282): before its first return to `0` the walk leaves `0` only once, so by `l.first-repeated-edge`
  (library `rotorEdge_fst_eq_of_first_repeat`) it traverses no directed edge twice.
* `walk_pred_ne` (S 5282-5283): at a second visit to `v ≠ 0` it arrives along the other incoming edge.
* `walk_succ_ne`, `follows` (S 5283-5285): the rotor at `v` alternates, so it leaves along the other outgoing edge, as it would
  by reflection in the mirror at `v`.
* `mirror_eq_plane`, `mirror_avoid_iff`, `percHalf_map_mirrorOf` (S 5285-5286): until its first return the walk follows
  mirrors (`mirrorOf`) that are independent, with both diagonal orientations equally likely.
* `planePath_reflY`, `percHalf_map_mirrorRefl`, `prob_noReturn_eq_north` (S 5286-5290): by reflection symmetry the first
  step may be taken north, and `ℙ{u_t(0) = 1}` is the probability that the walk in the plane among such mirrors, leaving
  `0` northward, avoids `0` at the times `1, …, t - 1`.

The walk among mirrors: `m v = true` is a mirror at `v` along `(1, 1)`, `m v = false` one along `(1, -1)` (`reflectAlong`).
-/

namespace LaplacianGrowth.ExercisesFLattice

open MeasureTheory Digraph

/-! ### The walk in the plane among mirrors -/

/-- One step of the walk among the mirrors `m`: the state is the position `p` and the direction `δ` of the next step; the
walker moves to `p + δ`, and the mirror at `p + δ` reflects the direction. -/
def planeStep (m : (Fin 2 → ℤ) → Bool) (s : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  (s.1 + s.2, reflectAlong (m (s.1 + s.2)) s.2)

/-- The position at time `t` of the walk among the mirrors `m` that leaves `0` in the direction `δ`. -/
def planePath (m : (Fin 2 → ℤ) → Bool) (δ : Fin 2 → ℤ) (t : ℕ) : Fin 2 → ℤ := ((planeStep m)^[t] (0, δ)).1

/-- The mirrors avoid `0` at the times `1, …, t - 1` for the walk leaving `0` in the direction `δ`. -/
def avoidSet (δ : Fin 2 → ℤ) (t : ℕ) : Set ((Fin 2 → ℤ) → Bool) :=
  {m | ∀ r, 1 ≤ r → r < t → planePath m δ r ≠ 0}

theorem planePath_one (m : (Fin 2 → ℤ) → Bool) (δ : Fin 2 → ℤ) : planePath m δ 1 = δ := zero_add δ

theorem planePath_succ_succ (m : (Fin 2 → ℤ) → Bool) (δ : Fin 2 → ℤ) (t : ℕ) :
    planePath m δ (t + 2) = planePath m δ (t + 1) +
      reflectAlong (m (planePath m δ (t + 1))) (planePath m δ (t + 1) - planePath m δ t) := by
  have key : ∀ k, (planeStep m)^[k + 1] (0, δ) = planeStep m ((planeStep m)^[k] (0, δ)) :=
    fun k => Function.iterate_succ_apply' _ _ _
  have e1 : planePath m δ (t + 1) = planePath m δ t + ((planeStep m)^[t] (0, δ)).2 := by
    unfold planePath
    rw [key]
    rfl
  have e2 : ((planeStep m)^[t + 1] (0, δ)).2 =
      reflectAlong (m (planePath m δ (t + 1))) ((planeStep m)^[t] (0, δ)).2 := by
    rw [e1, key]
    rfl
  have e3 : planePath m δ (t + 2) = planePath m δ (t + 1) + ((planeStep m)^[t + 1] (0, δ)).2 := by
    show ((planeStep m)^[t + 1 + 1] (0, δ)).1 = _
    rw [key (t + 1)]
    rfl
  rw [e3, e2, e1, add_sub_cancel_left]

/-- The orientation of the mirror of the first-glance mirror walk of the `F`-lattice at `v`: parallel to `e_v` (direction
`(1, 1)` iff `eDiag v`) if `e_v` is closed, perpendicular to it if `e_v` is open (`chapter-rotor-basic.tex` lines
1361-1380, library `DirectedLattice.exitDir`). -/
def mirrorOf (ω : (Fin 2 → ℤ) → Bool) (v : Fin 2 → ℤ) : Bool := if ω v then eDiag v else !eDiag v

theorem exitDir_eq (ω : (Fin 2 → ℤ) → Bool) (v δ : Fin 2 → ℤ) :
    DirectedLattice.fLattice.exitDir ω v δ = reflectAlong (mirrorOf ω v) δ := by
  show (if ω v then reflectAlong (eDiag v) δ else reflectAlong (!eDiag v) δ) = _
  unfold mirrorOf
  split_ifs <;> rfl

/-! ### Out-edges of the `F`-lattice -/

theorem fHead_inj (v : Fin 2 → ℤ) {i j : Fin (DirectedLattice.fLattice.digraph.deg v)} (h : DirectedLattice.fLattice.digraph.head v i = DirectedLattice.fLattice.digraph.head v j) :
    i = j := by
  have h01 := DirectedLattice.head_zero_ne_one DirectedLattice.fLattice v
  have hi : (i : ℕ) < 2 := i.isLt
  have hj : (j : ℕ) < 2 := j.isLt
  by_contra hne
  have hv : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
  rcases (show ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ei : i = (0 : Fin 2) := Fin.ext h1
    have ej : j = (1 : Fin 2) := Fin.ext h2
    rw [ei, ej] at h
    exact h01 h
  · have ei : i = (1 : Fin 2) := Fin.ext h1
    have ej : j = (0 : Fin 2) := Fin.ext h2
    rw [ei, ej] at h
    exact h01 h.symm

theorem head_finRotate_ne (v : Fin 2 → ℤ) (x : Fin (DirectedLattice.fLattice.digraph.deg v)) :
    DirectedLattice.fLattice.digraph.head v (finRotate _ x) ≠ DirectedLattice.fLattice.digraph.head v x := by
  intro h
  have key : ∀ y : Fin 2, finRotate 2 y ≠ y := by decide
  exact key x (fHead_inj v h)

/-- Three out-neighbours `x, y, z` of `v` with `x ≠ z` and `y ≠ z`: `x = y` (every vertex has two out-edges). -/
theorem eq_of_ne_of_ne {v x y z : Fin 2 → ℤ} (hx : ∃ i, DirectedLattice.fLattice.digraph.head v i = x) (hy : ∃ i, DirectedLattice.fLattice.digraph.head v i = y)
    (hz : ∃ i, DirectedLattice.fLattice.digraph.head v i = z) (hxz : x ≠ z) (hyz : y ≠ z) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  by_contra hxy
  have hi : (i : ℕ) < 2 := i.isLt
  have hj : (j : ℕ) < 2 := j.isLt
  have hk : (k : ℕ) < 2 := k.isLt
  have h1 : (i : ℕ) ≠ j := fun e => hxy (by rw [Fin.ext e])
  have h2 : (i : ℕ) ≠ k := fun e => hxz (by rw [Fin.ext e])
  have h3 : (j : ℕ) ≠ k := fun e => hyz (by rw [Fin.ext e])
  omega

/-! ### The rotor walk before its first return -/

/-- The rotor at `v` does not move while the walk is away from `v`. -/
theorem rotorAt_eq_of_not_visited (ρ : FConfig) (v : Fin 2 → ℤ) (m : ℕ) :
    ∀ k, (∀ s, m ≤ s → s < m + k → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 s ≠ v) →
      DirectedLattice.fLattice.digraph.rotorAt ρ 0 (m + k) ⟨v, by simp⟩ = DirectedLattice.fLattice.digraph.rotorAt ρ 0 m ⟨v, by simp⟩
  | 0, _ => rfl
  | k + 1, h => by
    show DirectedLattice.fLattice.digraph.rotorAt ρ 0 (m + k + 1) ⟨v, by simp⟩ = _
    rw [(DirectedLattice.fLattice.digraph.mc_rot_step ρ 0 _ (m + k) rfl).2.1 v (by simp) (Ne.symm (h (m + k) (by omega) (by omega)))]
    exact rotorAt_eq_of_not_visited ρ v m k fun s h1 h2 => h s h1 (by omega)

/-- S 5283-5284 ("since the rotor at `v` alternates, it leaves along the other outgoing edge"): two successive visits to `v`,
at the times `m < n`, leave `v` along different edges. -/
theorem walk_succ_ne (ρ : FConfig) (v : Fin 2 → ℤ) {m n : ℕ} (hmn : m < n) (hm : DirectedLattice.fLattice.digraph.rotorWalk ρ 0 m = v)
    (hn : DirectedLattice.fLattice.digraph.rotorWalk ρ 0 n = v) (hb : ∀ s, m < s → s < n → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 s ≠ v) :
    DirectedLattice.fLattice.digraph.rotorWalk ρ 0 (n + 1) ≠ DirectedLattice.fLattice.digraph.rotorWalk ρ 0 (m + 1) := by
  have A := DirectedLattice.fLattice.digraph.mc_rot_step ρ 0 v m hm
  have B := DirectedLattice.fLattice.digraph.mc_rot_step ρ 0 v n hn
  have C : DirectedLattice.fLattice.digraph.rotorAt ρ 0 n ⟨v, by simp⟩ = DirectedLattice.fLattice.digraph.rotorAt ρ 0 (m + 1) ⟨v, by simp⟩ := by
    have h := rotorAt_eq_of_not_visited ρ v (m + 1) (n - (m + 1)) fun s h1 h2 => hb s (by omega) (by omega)
    rwa [show m + 1 + (n - (m + 1)) = n by omega] at h
  rw [B.2.2, A.2.2, B.1, C]
  exact head_finRotate_ne v _

/-- S 5280-5282: before its first return to `0` the walk leaves `0` only once, so by `l.first-repeated-edge` (library
`rotorEdge_fst_eq_of_first_repeat`, the `F`-lattice is Eulerian: `DirectedLattice.isEulerianLF`) it traverses no directed
edge twice: if the walk is not at `0` at the times `1, …, n`, the edges of the steps `k < k' ≤ n` differ. -/
theorem rotorEdge_ne (ρ : FConfig) {n : ℕ} (hav : ∀ r, 1 ≤ r → r ≤ n → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 r ≠ 0) {k k' : ℕ}
    (hk : k < k') (hk' : k' ≤ n) : DirectedLattice.fLattice.digraph.rotorEdge ρ 0 k ≠ DirectedLattice.fLattice.digraph.rotorEdge ρ 0 k' := by
  classical
  intro heq
  have hex : ∃ N, ∃ j < N, DirectedLattice.fLattice.digraph.rotorEdge ρ 0 j = DirectedLattice.fLattice.digraph.rotorEdge ρ 0 N := ⟨k', k, hk, heq⟩
  obtain ⟨j, hj, hjeq⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ k' := Nat.find_min' hex ⟨k, hk, heq⟩
  have hfirst : ∀ n' < Nat.find hex, ∀ m' < n', DirectedLattice.fLattice.digraph.rotorEdge ρ 0 m' ≠ DirectedLattice.fLattice.digraph.rotorEdge ρ 0 n' :=
    fun n' hn' m' hm' he => Nat.find_min hex hn' ⟨m', hm', he⟩
  have h0 := Digraph.rotorEdge_fst_eq_of_first_repeat DirectedLattice.fLattice.digraph (DirectedLattice.isEulerianLF DirectedLattice.fLattice) ρ 0 j
    (Nat.find hex) hj hjeq hfirst
  exact hav (Nat.find hex) (by omega) (by omega) h0

/-- S 5282-5283: at a second visit to `v`, at the time `k + 1`, after a visit at the time `j + 1`, the walk arrives along
the other incoming edge: its tails `X_j ≠ X_k` (no directed edge is traversed twice, `rotorEdge_ne`). -/
theorem walk_pred_ne (ρ : FConfig) {n : ℕ} (hav : ∀ r, 1 ≤ r → r ≤ n → DirectedLattice.fLattice.digraph.rotorWalk ρ 0 r ≠ 0) {j k : ℕ}
    (hjk : j < k) (hk : k + 1 ≤ n) (heq : DirectedLattice.fLattice.digraph.rotorWalk ρ 0 (j + 1) = DirectedLattice.fLattice.digraph.rotorWalk ρ 0 (k + 1)) :
    DirectedLattice.fLattice.digraph.rotorWalk ρ 0 j ≠ DirectedLattice.fLattice.digraph.rotorWalk ρ 0 k := by
  intro htail
  have key : ∀ e e' : (u : Fin 2 → ℤ) × Fin (DirectedLattice.fLattice.digraph.deg u), e.1 = e'.1 →
      DirectedLattice.fLattice.digraph.head e.1 e.2 = DirectedLattice.fLattice.digraph.head e'.1 e'.2 → e = e' := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ h1 h2
    dsimp only at h1 h2
    subst h1
    rw [fHead_inj u h2]
  refine rotorEdge_ne ρ hav hjk (by omega) (key _ _ htail ?_)
  rw [DirectedLattice.fLattice.digraph.head_rotorEdge ρ 0 j, DirectedLattice.fLattice.digraph.head_rotorEdge ρ 0 k]
  exact heq

/-! ### The first-glance mirror walk follows the mirrors until its first return -/

theorem mirror_real (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (n : ℕ) :
    McReal DirectedLattice.fLattice n (mirrorPath DirectedLattice.fLattice ω a) ∧ McConstr DirectedLattice.fLattice n (mirrorPath DirectedLattice.fLattice ω a) a ω :=
  (mc_mirror_event DirectedLattice.fLattice n _ a ω).1 fun _ _ => rfl

/-- The path of the first-glance mirror walk is the path of the rotor walk from the rotors `mcRotor` read off it. -/
theorem walk_mcRotor (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (t : ℕ) :
    DirectedLattice.fLattice.digraph.rotorWalk (mcRotor DirectedLattice.fLattice (mirrorPath DirectedLattice.fLattice ω a)) 0 t = mirrorPath DirectedLattice.fLattice ω a t :=
  (mirror_real ω a t).1 t le_rfl

theorem mirror_adj (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (t : ℕ) :
    ∃ i, DirectedLattice.fLattice.digraph.head (mirrorPath DirectedLattice.fLattice ω a t) i = mirrorPath DirectedLattice.fLattice ω a (t + 1) := by
  have h := DirectedLattice.fLattice.digraph.adj_rotorWalk (mcRotor DirectedLattice.fLattice (mirrorPath DirectedLattice.fLattice ω a)) 0 t
  rw [walk_mcRotor, walk_mcRotor] at h
  exact h

theorem mirror_one (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) : mirrorPath DirectedLattice.fLattice ω a 1 = DirectedLattice.fLattice.digraph.head 0 a := by
  show (mirrorStep DirectedLattice.fLattice ω a ⟨0, 0, fun _ => none⟩).pos = _
  rw [mirrorStep_eq]
  show DirectedLattice.fLattice.digraph.head (0 : Fin 2 → ℤ) (mirrorIdx DirectedLattice.fLattice ω a ⟨0, 0, fun _ => none⟩) = _
  rw [mirrorIdx_none DirectedLattice.fLattice ω a _ rfl, if_pos rfl]

/-- The exit of the mirror at `v`, entered from `u`, is an out-neighbour of `v`. -/
theorem mirror_isHead (ω : (Fin 2 → ℤ) → Bool) {u v : Fin 2 → ℤ} (i : Fin 2) (hi : DirectedLattice.fLattice.digraph.head u i = v) :
    ∃ j, DirectedLattice.fLattice.digraph.head v j = v + reflectAlong (mirrorOf ω v) (v - u) := by
  obtain ⟨j, hj⟩ := DirectedLattice.fLattice.exit_isHead u v i hi (ω v)
  exact ⟨j, by rw [hj, ← DirectedLattice.exitDir_const, exitDir_eq]⟩

/-- At its first visit to `v ≠ 0`, at the time `k + 1`, the first-glance mirror walk leaves `v` by reflection in the mirror
at `v` (library `McConstr`: the state of `e_v` is the one selected by the path). -/
theorem first_follows (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) {k : ℕ} (hv0 : mirrorPath DirectedLattice.fLattice ω a (k + 1) ≠ 0)
    (hnew : ∀ s ≤ k, mirrorPath DirectedLattice.fLattice ω a s ≠ mirrorPath DirectedLattice.fLattice ω a (k + 1)) :
    mirrorPath DirectedLattice.fLattice ω a (k + 2) = mirrorPath DirectedLattice.fLattice ω a (k + 1) +
      DirectedLattice.fLattice.exitDir ω (mirrorPath DirectedLattice.fLattice ω a (k + 1)) (mirrorPath DirectedLattice.fLattice ω a (k + 1) - mirrorPath DirectedLattice.fLattice ω a k) := by
  obtain ⟨-, hC⟩ := mirror_real ω a (k + 2)
  have hω := hC.2 (mirrorPath DirectedLattice.fLattice ω a (k + 1)) (mem_mcD.2 ⟨k + 1, by omega, rfl⟩) hv0
  have hτ : mcFirstTime (mirrorPath DirectedLattice.fLattice ω a) (mirrorPath DirectedLattice.fLattice ω a (k + 1)) = k + 1 :=
    mcFirstTime_eq rfl fun s hs => hnew s (by omega)
  simp only [mcBsel, hτ, Nat.add_sub_cancel] at hω
  obtain ⟨i0, hi0⟩ := mirror_adj ω a k
  have key := (DirectedLattice.fLattice.exit_iff (mirrorPath DirectedLattice.fLattice ω a k) (mirrorPath DirectedLattice.fLattice ω a (k + 1)) i0 hi0 (mirrorPath DirectedLattice.fLattice ω a (k + 1 + 1))
    (mirror_adj ω a (k + 1)) (ω (mirrorPath DirectedLattice.fLattice ω a (k + 1)))).2 hω
  rw [DirectedLattice.exitDir_const]
  exact key.symm

/-- S 5282-5285: if the first-glance mirror walk is not at `0` at the times `1, …, n`, then every departure at a time
`k + 1 ≤ n` is by reflection in the mirror at the current vertex: at a first visit by the definition of the walk
(`first_follows`); at a later visit the walk arrives along the other incoming edge (`walk_pred_ne`) and leaves along the
other outgoing edge (`walk_succ_ne`), which is the reflection of the other incoming direction (induction on `k`). -/
theorem follows (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) {n : ℕ}
    (hav : ∀ r, 1 ≤ r → r ≤ n → mirrorPath DirectedLattice.fLattice ω a r ≠ 0) : ∀ k, k + 1 ≤ n →
      mirrorPath DirectedLattice.fLattice ω a (k + 2) = mirrorPath DirectedLattice.fLattice ω a (k + 1) +
        reflectAlong (mirrorOf ω (mirrorPath DirectedLattice.fLattice ω a (k + 1))) (mirrorPath DirectedLattice.fLattice ω a (k + 1) - mirrorPath DirectedLattice.fLattice ω a k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hv0 : mirrorPath DirectedLattice.fLattice ω a (k + 1) ≠ 0 := hav (k + 1) (by omega) hk
  by_cases hnew : ∀ s ≤ k, mirrorPath DirectedLattice.fLattice ω a s ≠ mirrorPath DirectedLattice.fLattice ω a (k + 1)
  · rw [first_follows ω a hv0 hnew, exitDir_eq]
  push Not at hnew
  classical
  -- the last earlier visit `m` to `v = X_{k+1}`
  have hS : ((Finset.range (k + 1)).filter fun s => mirrorPath DirectedLattice.fLattice ω a s = mirrorPath DirectedLattice.fLattice ω a (k + 1)).Nonempty := by
    obtain ⟨s, hs, he⟩ := hnew
    exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = ((Finset.range (k + 1)).filter
      fun s => mirrorPath DirectedLattice.fLattice ω a s = mirrorPath DirectedLattice.fLattice ω a (k + 1)).max' hS := ⟨_, rfl⟩
  have hmS := Finset.max'_mem _ hS
  rw [← hmdef, Finset.mem_filter, Finset.mem_range] at hmS
  obtain ⟨hmk, hwm⟩ := hmS
  have hmax : ∀ s, m < s → s ≤ k → mirrorPath DirectedLattice.fLattice ω a s ≠ mirrorPath DirectedLattice.fLattice ω a (k + 1) := by
    intro s h1 h2 he
    have hmem : s ∈ (Finset.range (k + 1)).filter
        fun s => mirrorPath DirectedLattice.fLattice ω a s = mirrorPath DirectedLattice.fLattice ω a (k + 1) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩
    have := Finset.le_max' _ s hmem
    rw [← hmdef] at this
    omega
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hv0 hwm.symm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj := ih j (by omega) (by omega)
  rw [hwm] at hj
  -- the rotor at `v` alternates
  have hW := walk_mcRotor ω a
  have halt : mirrorPath DirectedLattice.fLattice ω a (k + 2) ≠ mirrorPath DirectedLattice.fLattice ω a (j + 2) := by
    have h := walk_succ_ne (mcRotor DirectedLattice.fLattice (mirrorPath DirectedLattice.fLattice ω a)) (mirrorPath DirectedLattice.fLattice ω a (k + 1)) (m := j + 1) (n := k + 1)
      (by omega) (by rw [hW]; exact hwm) (by rw [hW]) (fun s h1 h2 => by rw [hW]; exact hmax s h1 (by omega))
    rwa [hW, hW] at h
  -- it arrives along the other incoming edge
  have hin : mirrorPath DirectedLattice.fLattice ω a j ≠ mirrorPath DirectedLattice.fLattice ω a k := by
    have hav' : ∀ r, 1 ≤ r → r ≤ n → DirectedLattice.fLattice.digraph.rotorWalk (mcRotor DirectedLattice.fLattice (mirrorPath DirectedLattice.fLattice ω a)) 0 r ≠ 0 :=
      fun r h1 h2 => by rw [hW]; exact hav r h1 h2
    have h := walk_pred_ne (mcRotor DirectedLattice.fLattice (mirrorPath DirectedLattice.fLattice ω a)) hav' (j := j) (k := k) (by omega) hk
      (by rw [hW, hW]; exact hwm)
    rwa [hW, hW] at h
  -- the two out-edges of `v`
  obtain ⟨ij, hij⟩ := mirror_adj ω a j
  rw [hwm] at hij
  obtain ⟨ik, hik⟩ := mirror_adj ω a k
  have hx1 := mirror_isHead ω ij hij
  have hx2 := mirror_isHead ω ik hik
  have hne : mirrorPath DirectedLattice.fLattice ω a (k + 1) + reflectAlong (mirrorOf ω (mirrorPath DirectedLattice.fLattice ω a (k + 1)))
        (mirrorPath DirectedLattice.fLattice ω a (k + 1) - mirrorPath DirectedLattice.fLattice ω a k) ≠
      mirrorPath DirectedLattice.fLattice ω a (k + 1) + reflectAlong (mirrorOf ω (mirrorPath DirectedLattice.fLattice ω a (k + 1)))
        (mirrorPath DirectedLattice.fLattice ω a (k + 1) - mirrorPath DirectedLattice.fLattice ω a j) := by
    intro h
    have h1 := congrArg (reflectAlong (mirrorOf ω (mirrorPath DirectedLattice.fLattice ω a (k + 1)))) (add_left_cancel h)
    rw [reflectAlong_reflectAlong, reflectAlong_reflectAlong] at h1
    exact hin (sub_right_injective h1).symm
  refine eq_of_ne_of_ne (mirror_adj ω a (k + 1)) hx2 hx1 ?_ hne
  rw [← hj]
  exact halt

/-- S 5285-5286: until its first return the first-glance mirror walk is the walk among the mirrors `mirrorOf ω`: if it is
not at `0` at the times `1, …, n`, both agree up to the time `n + 1`. -/
theorem mirror_eq_plane (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) {n : ℕ}
    (hav : ∀ r, 1 ≤ r → r ≤ n → mirrorPath DirectedLattice.fLattice ω a r ≠ 0) :
    ∀ r ≤ n + 1, mirrorPath DirectedLattice.fLattice ω a r = planePath (mirrorOf ω) (DirectedLattice.fLattice.digraph.head 0 a) r := by
  have two : ∀ r, r ≤ n → mirrorPath DirectedLattice.fLattice ω a r = planePath (mirrorOf ω) (DirectedLattice.fLattice.digraph.head 0 a) r ∧
      mirrorPath DirectedLattice.fLattice ω a (r + 1) = planePath (mirrorOf ω) (DirectedLattice.fLattice.digraph.head 0 a) (r + 1) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨rfl, by rw [planePath_one]; exact mirror_one ω a⟩
    | succ r ih =>
      intro hr
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      show mirrorPath DirectedLattice.fLattice ω a (r + 2) = planePath (mirrorOf ω) (DirectedLattice.fLattice.digraph.head 0 a) (r + 2)
      rw [follows ω a hav r (by omega), planePath_succ_succ, h1, h2]
  intro r hr
  rcases r with _ | r
  · rfl
  · exact (two r (by omega)).2

/-- S 5285-5290: the first-glance mirror walk avoids `0` at the times `1, …, t - 1` if and only if the walk among the
mirrors `mirrorOf ω`, leaving `0` along the first edge `a`, does. -/
theorem mirror_avoid_iff (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (t : ℕ) :
    (∀ r, 1 ≤ r → r < t → mirrorPath DirectedLattice.fLattice ω a r ≠ 0) ↔ mirrorOf ω ∈ avoidSet (DirectedLattice.fLattice.digraph.head 0 a) t := by
  constructor
  · intro h r h1 h2
    rw [← mirror_eq_plane ω a (n := t - 1) (fun r' h1' h2' => h r' h1' (by omega)) r (by omega)]
    exact h r h1 h2
  · intro h
    by_contra hcon
    push Not at hcon
    classical
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hcon
    have hav : ∀ r, 1 ≤ r → r ≤ Nat.find hcon - 1 → mirrorPath DirectedLattice.fLattice ω a r ≠ 0 :=
      fun r hr1 hr2 hr0 => Nat.find_min hcon (by omega) ⟨hr1, by omega, hr0⟩
    have heq := mirror_eq_plane ω a hav (Nat.find hcon) (by omega)
    exact h _ h1 h2 (by rw [← heq]; exact h3)

/-! ### The coupling -/

/-- FILL: `u_t(0) = 1` for a path started at `0` means that the path is not at `0` at the times `1, …, t - 1`. -/
theorem count_eq_one_iff {x : ℕ → Fin 2 → ℤ} (h0 : x 0 = 0) {t : ℕ} (ht : 1 ≤ t) :
    Nat.count (fun r => x r = 0) t = 1 ↔ ∀ r, 1 ≤ r → r < t → x r ≠ 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
  constructor
  · rintro ⟨b, hb⟩ r h1 h2 hr
    have h0m : 0 ∈ (Finset.range t).filter (fun r => x r = 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0⟩
    have hrm : r ∈ (Finset.range t).filter (fun r => x r = 0) := Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, hr⟩
    rw [hb, Finset.mem_singleton] at h0m hrm
    omega
  · intro h
    refine ⟨0, Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h r (by omega) h1 h2
    · rintro rfl
      exact ⟨by omega, h0⟩

/-- S 5279-5280: by `l.mirror-rotor-coupling` (library `mirror_rotor_coupling`, transported to events of the path by
`measure_preimage_eq_of_cyl`), `ℙ{u_t(0) = 1}` is the probability that the first-glance mirror walk avoids `0` at the
times `1, …, t - 1`. -/
theorem prob_noReturn_eq_mirror {t : ℕ} (ht : 1 ≤ t) :
    DirectedLattice.fLattice.digraph.uniformRotorLaw (noReturn t) =
      ((uniformLaw 2).prod percHalf) {x | ∀ r, 1 ≤ r → r < t → mirrorPath DirectedLattice.fLattice x.2 x.1 r ≠ 0} := by
  haveI := isProb_uniformRotorLaw DirectedLattice.fLattice
  haveI : IsProbabilityMeasure (uniformLaw 2) := uniformLaw_isProb 2 (by norm_num)
  have key := measure_preimage_eq_of_cyl DirectedLattice.fLattice.digraph.uniformRotorLaw ((uniformLaw 2).prod percHalf)
    (measurable_rotorPath DirectedLattice.fLattice) (measurable_mirrorPath DirectedLattice.fLattice) (fun n w => mirror_rotor_coupling DirectedLattice.fLattice n w)
    (B := {x : ℕ → Fin 2 → ℤ | Nat.count (fun r => x r = 0) t = 1})
    ((measurable_count 0 t) (measurableSet_singleton 1))
  have e1 : noReturn t = (fun ρ : FConfig => fun n => DirectedLattice.fLattice.digraph.rotorWalk ρ 0 n) ⁻¹'
      {x : ℕ → Fin 2 → ℤ | Nat.count (fun r => x r = 0) t = 1} := rfl
  rw [e1, key]
  congr 1
  ext x
  exact count_eq_one_iff rfl ht

/-- S 5279-5290 (first part): `ℙ{u_t(0) = 1}` is the probability that the walk among the mirrors `mirrorOf ω`, leaving `0`
along the uniform first edge `a`, avoids `0` at the times `1, …, t - 1`. -/
theorem prob_noReturn_eq_plane_edge {t : ℕ} (ht : 1 ≤ t) :
    DirectedLattice.fLattice.digraph.uniformRotorLaw (noReturn t) =
      ((uniformLaw 2).prod percHalf) {x | x.2 ∈ mirrorOf ⁻¹' avoidSet (DirectedLattice.fLattice.digraph.head 0 x.1) t} := by
  rw [prob_noReturn_eq_mirror ht]
  congr 1
  ext x
  exact mirror_avoid_iff x.2 x.1 t

/-! ### Independent mirrors with both orientations equally likely -/

/-- FILL: a bijection of `Bool` preserves the law `bernoulliLaw (1/2)`. -/
theorem bern_preimage {f : Bool → Bool} (hf : Function.Injective f) (A : Set Bool) :
    bernoulliLaw (1 / 2) (f ⁻¹' A) = bernoulliLaw (1 / 2) A := by
  have hmap : (bernoulliLaw (1 / 2)).map f = bernoulliLaw (1 / 2) := by
    refine Measure.ext_of_singleton fun b => ?_
    obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 hf) b
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have : f ⁻¹' {f c} = {c} := by
      ext d
      simp [hf.eq_iff]
    rw [this, bernoulliLaw_half_singleton, bernoulliLaw_half_singleton]
  rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]

/-- FILL: permuting the sites by an involution `e` and applying a bijection of `Bool` at every site preserves the law of the
independent fair coins `percHalf`. -/
theorem percHalf_map {e : (Fin 2 → ℤ) → (Fin 2 → ℤ)} (he : Function.Involutive e)
    {g : (Fin 2 → ℤ) → Bool → Bool} (hg : ∀ u, Function.Injective (g u)) :
    percHalf.map (fun (ω : (Fin 2 → ℤ) → Bool) u => g u (ω (e u))) = percHalf := by
  have hee : ∀ x, e (e x) = x := he
  have hmeas : Measurable fun (ω : (Fin 2 → ℤ) → Bool) u => g u (ω (e u)) :=
    measurable_pi_lambda _ fun u => (Measurable.of_discrete (f := g u)).comp (measurable_pi_apply (e u))
  refine Measure.eq_infinitePi (fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2)) fun s T hT => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => hT i)]
  have hset : (fun (ω : (Fin 2 → ℤ) → Bool) u => g u (ω (e u))) ⁻¹' Set.pi ↑s T =
      Set.pi ↑(s.image e) (fun j => g (e j) ⁻¹' T (e j)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.mem_image, Finset.mem_coe, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, hee]
  rw [hset, Measure.infinitePi_pi _ (fun j _ => MeasurableSet.of_discrete),
    Finset.prod_image (fun x _ y _ h => he.injective h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hee, bern_preimage (hg i)]

/-- S 5285-5286: the mirrors `mirrorOf ω` are independent, with both diagonal orientations equally likely: the law of
`mirrorOf ω` is again `percHalf`. -/
theorem percHalf_map_mirrorOf : percHalf.map mirrorOf = percHalf :=
  percHalf_map (e := id) (fun _ => rfl) (g := fun u b => if b then eDiag u else !eDiag u) fun u b1 b2 h => by
    cases hd : eDiag u <;> cases b1 <;> cases b2 <;> simp_all

theorem measurable_mirrorOf : Measurable mirrorOf :=
  measurable_pi_lambda _ fun u =>
    (Measurable.of_discrete (f := fun b : Bool => if b then eDiag u else !eDiag u)).comp (measurable_pi_apply u)

theorem measurable_planeState (δ : Fin 2 → ℤ) :
    ∀ t, Measurable fun m : (Fin 2 → ℤ) → Bool => (planeStep m)^[t] (0, δ)
  | 0 => measurable_const
  | t + 1 => by
    have hf : Measurable fun q : ((Fin 2 → ℤ) → Bool) × ((Fin 2 → ℤ) × (Fin 2 → ℤ)) => planeStep q.1 q.2 := by
      refine measurable_from_prod_countable_left fun s => ?_
      show Measurable fun m : (Fin 2 → ℤ) → Bool => (s.1 + s.2, reflectAlong (m (s.1 + s.2)) s.2)
      exact measurable_const.prodMk
        ((Measurable.of_discrete (f := fun b : Bool => reflectAlong b s.2)).comp (measurable_pi_apply (s.1 + s.2)))
    have h : (fun m : (Fin 2 → ℤ) → Bool => (planeStep m)^[t + 1] (0, δ)) =
        fun m => planeStep m ((planeStep m)^[t] (0, δ)) := funext fun m => Function.iterate_succ_apply' _ _ _
    rw [h]
    exact hf.comp (measurable_id.prodMk (measurable_planeState δ t))

theorem measurableSet_avoidSet (δ : Fin 2 → ℤ) (t : ℕ) : MeasurableSet (avoidSet δ t) := by
  have h : avoidSet δ t = ⋂ r : ℕ, ⋂ (_ : 1 ≤ r), ⋂ (_ : r < t),
      (fun m : (Fin 2 → ℤ) → Bool => ((planeStep m)^[r] (0, δ)).1) ⁻¹' {0}ᶜ := by
    ext m
    simp [avoidSet, planePath]
  rw [h]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurable_fst.comp (measurable_planeState δ r)) (measurableSet_singleton 0).compl

/-! ### Reflection symmetry -/

/-- The reflection `(x, y) ↦ (x, -y)`. -/
def reflY (v : Fin 2 → ℤ) : Fin 2 → ℤ := ![v 0, -v 1]

theorem reflY_reflY (v : Fin 2 → ℤ) : reflY (reflY v) = v := by
  funext i
  fin_cases i <;> simp [reflY]

theorem reflY_zero : reflY 0 = 0 := by
  funext i
  fin_cases i <;> simp [reflY]

theorem reflY_add (v d : Fin 2 → ℤ) : reflY (v + d) = reflY v + reflY d := by
  funext i
  fin_cases i
  · rfl
  · show -(v 1 + d 1) = -v 1 + -d 1
    ring

theorem reflY_eq_zero {v : Fin 2 → ℤ} : reflY v = 0 ↔ v = 0 :=
  ⟨fun h => by rw [← reflY_reflY v, h, reflY_zero], fun h => by rw [h, reflY_zero]⟩

/-- The reflection exchanges the two diagonal orientations of a mirror. -/
theorem reflY_reflectAlong (b : Bool) (δ : Fin 2 → ℤ) : reflY (reflectAlong b δ) = reflectAlong (!b) (reflY δ) := by
  cases b <;> funext i <;> fin_cases i <;> simp [reflY, reflectAlong]

/-- The mirrors reflected by `(x, y) ↦ (x, -y)`, with the orientations exchanged. -/
def mirrorRefl (m : (Fin 2 → ℤ) → Bool) (u : Fin 2 → ℤ) : Bool := !m (reflY u)

theorem planeState_reflY (m : (Fin 2 → ℤ) → Bool) (δ : Fin 2 → ℤ) : ∀ t,
    (planeStep (mirrorRefl m))^[t] (0, reflY δ) =
      (reflY ((planeStep m)^[t] (0, δ)).1, reflY ((planeStep m)^[t] (0, δ)).2)
  | 0 => by
    show ((0 : Fin 2 → ℤ), reflY δ) = (reflY 0, reflY δ)
    rw [reflY_zero]
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', planeState_reflY m δ t]
    simp only [planeStep, mirrorRefl, ← reflY_add, reflY_reflY, reflY_reflectAlong]

/-- S 5286-5287: the walk among the reflected mirrors, leaving `0` in the reflected direction, is the reflected walk. -/
theorem planePath_reflY (m : (Fin 2 → ℤ) → Bool) (δ : Fin 2 → ℤ) (t : ℕ) :
    planePath (mirrorRefl m) (reflY δ) t = reflY (planePath m δ t) :=
  congrArg Prod.fst (planeState_reflY m δ t)

theorem avoidSet_reflY (δ : Fin 2 → ℤ) (t : ℕ) : mirrorRefl ⁻¹' avoidSet (reflY δ) t = avoidSet δ t := by
  ext m
  simp only [Set.mem_preimage, avoidSet, Set.mem_setOf_eq, planePath_reflY, Ne, reflY_eq_zero]

/-- S 5286-5287: the reflected mirrors have the same law. -/
theorem percHalf_map_mirrorRefl : percHalf.map mirrorRefl = percHalf :=
  percHalf_map (e := reflY) reflY_reflY (g := fun _ b => !b) fun _ b1 b2 h => by simpa using h

theorem measurable_mirrorRefl : Measurable mirrorRefl :=
  measurable_pi_lambda _ fun u =>
    (Measurable.of_discrete (f := fun b : Bool => !b)).comp (measurable_pi_apply (reflY u))

theorem head_zero_zero : DirectedLattice.fLattice.digraph.head 0 (0 : Fin 2) = north := by decide

theorem head_zero_one : DirectedLattice.fLattice.digraph.head 0 (1 : Fin 2) = reflY north := by decide

/-- S 5279-5290: `ℙ{u_t(0) = 1}` is the probability that the walk in the plane among independent mirrors with both diagonal
orientations equally likely (`percHalf`), leaving `0` northward, avoids `0` at the times `1, …, t - 1`. By reflection
symmetry (`avoidSet_reflY`, `percHalf_map_mirrorRefl`) the walk leaving south has the same probability. -/
theorem prob_noReturn_eq_north {t : ℕ} (ht : 1 ≤ t) :
    DirectedLattice.fLattice.digraph.uniformRotorLaw (noReturn t) = percHalf (avoidSet north t) := by
  rw [prob_noReturn_eq_plane_edge ht]
  have hpt : ∀ (a : Fin 2) (m : (Fin 2 → ℤ) → Bool), m ∈ mirrorOf ⁻¹' avoidSet (DirectedLattice.fLattice.digraph.head 0 a) t ↔
      (a = 0 ∧ m ∈ mirrorOf ⁻¹' avoidSet north t) ∨ (a = 1 ∧ m ∈ mirrorOf ⁻¹' avoidSet (reflY north) t) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun m => ?_, fun m => ?_⟩
    · rw [head_zero_zero]
      simp
    · rw [head_zero_one]
      simp
  have hsplit : {x : Fin 2 × ((Fin 2 → ℤ) → Bool) | x.2 ∈ mirrorOf ⁻¹' avoidSet (DirectedLattice.fLattice.digraph.head 0 x.1) t} =
      ({0} ×ˢ (mirrorOf ⁻¹' avoidSet north t)) ∪ ({1} ×ˢ (mirrorOf ⁻¹' avoidSet (reflY north) t)) := by
    ext ⟨a, m⟩
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    exact hpt a m
  have hdisj : Disjoint ({(0 : Fin 2)} ×ˢ (mirrorOf ⁻¹' avoidSet north t))
      ({(1 : Fin 2)} ×ˢ (mirrorOf ⁻¹' avoidSet (reflY north) t)) := by
    refine Set.disjoint_left.2 fun x h1 h2 => ?_
    simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)
  have hS : percHalf (avoidSet (reflY north) t) = percHalf (avoidSet north t) := by
    rw [← avoidSet_reflY north t, ← Measure.map_apply measurable_mirrorRefl (measurableSet_avoidSet _ _),
      percHalf_map_mirrorRefl]
  rw [hsplit, measure_union hdisj ((measurableSet_singleton _).prod
      (measurable_mirrorOf (measurableSet_avoidSet _ _))), Measure.prod_prod, Measure.prod_prod,
    uniformLaw_singleton, uniformLaw_singleton,
    ← Measure.map_apply measurable_mirrorOf (measurableSet_avoidSet _ _),
    ← Measure.map_apply measurable_mirrorOf (measurableSet_avoidSet _ _), percHalf_map_mirrorOf, hS,
    Nat.cast_ofNat, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

end LaplacianGrowth.ExercisesFLattice
