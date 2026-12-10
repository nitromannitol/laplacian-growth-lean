import LaplacianGrowth.Rotor.CycleLemmaHalfCycle

/-!
# Cycles of closed edges are reflecting (`l.cycle`)

Book `chapter-rotor-basic.tex` at `65beea4`, lines 1433-1468. The planar facts that the book uses tacitly are proved here with
components of `ℝ² ∖ Λ.curve` read as in the statement: the "side" of a step of the walk is the component of `ℝ² ∖ Λ.curve`
that contains the open unit segment of the step.
-/

namespace LaplacianGrowth
set_option linter.unusedSimpArgs false

/-! ### The first repeated edge after a restart -/

namespace Digraph

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The edge traversed by the walk restarted at a time `a` where it is at `x`. -/
theorem rotorEdge_shift (ρ : G.RotorConfig (∅ : Set V)) (x : V) (a : ℕ) (hxa : G.rotorWalk ρ x a = x) (k : ℕ) :
    G.rotorEdge (G.rotorAt ρ x a) x k = G.rotorEdge ρ x (a + k) := by
  have hP : G.walkStep^[a] (ρ, x) = (G.rotorAt ρ x a, x) := Prod.ext rfl hxa
  have hit : ∀ j, G.walkStep^[j] (G.rotorAt ρ x a, x) = G.walkStep^[a + j] (ρ, x) := by
    intro j
    rw [← hP, ← Function.iterate_add_apply, Nat.add_comm]
  have key : ∀ (P Q P' Q' : G.RotorConfig (∅ : Set V) × V), P = Q → P' = Q' →
      (⟨P.2, P'.1 ⟨P.2, by simp⟩⟩ : (u : V) × Fin (G.deg u)) = ⟨Q.2, Q'.1 ⟨Q.2, by simp⟩⟩ := by
    rintro P Q P' Q' rfl rfl
    rfl
  exact key _ _ _ _ (hit k) (hit (k + 1))

/-- If an edge is traversed twice, at times `m < n`, the walk has left its tail at least `deg` times before `n`
(the rotor turned a multiple of `deg` steps; this is the first half of the proof of `l.first-repeated-edge`). -/
theorem deg_le_count_of_edge_eq (ρ : G.RotorConfig (∅ : Set V)) (x : V) (m n : ℕ) (hmn : m < n)
    (h : G.rotorEdge ρ x m = G.rotorEdge ρ x n) :
    G.deg (G.rotorWalk ρ x n) ≤ Nat.count (fun j => G.rotorWalk ρ x j = G.rotorWalk ρ x n) n := by
  obtain ⟨v, hv⟩ : ∃ v, G.rotorWalk ρ x n = v := ⟨_, rfl⟩
  rw [hv]
  have hv' : v ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg v) := ⟨(Fin.pos (ρ ⟨v, hv'⟩)).ne'⟩
  have hWm : G.rotorWalk ρ x m = v := (congrArg Sigma.fst h).trans hv
  have hidx : ((G.rotorEdge ρ x m).2 : ℕ) = ((G.rotorEdge ρ x n).2 : ℕ) :=
    congrArg (fun p : (u : V) × Fin (G.deg u) => (p.2 : ℕ)) h
  rw [rotorEdge_snd_val G ρ x m v hWm hv', rotorEdge_snd_val G ρ x n v hv hv', finRotate_iterate_eq,
    finRotate_iterate_eq] at hidx
  have h2 : ((Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1 : ℕ) : Fin (G.deg v)) =
      ((Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1 : ℕ) : Fin (G.deg v)) :=
    add_left_cancel (Fin.ext hidx)
  have h3 : (Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1) % G.deg v =
      (Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1) % G.deg v := by
    have := congrArg Fin.val h2
    rwa [Fin.val_natCast, Fin.val_natCast] at this
  have hmod : Nat.ModEq (G.deg v) (Nat.count (fun j => G.rotorWalk ρ x j = v) m)
      (Nat.count (fun j => G.rotorWalk ρ x j = v) n) :=
    Nat.ModEq.add_right_cancel' 1 h3
  have hcm : Nat.count (fun j => G.rotorWalk ρ x j = v) (m + 1) =
      Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1 := by
    rw [Nat.count_succ]
    simp [hWm]
  have hle : Nat.count (fun j => G.rotorWalk ρ x j = v) (m + 1) ≤
      Nat.count (fun j => G.rotorWalk ρ x j = v) n :=
    Nat.count_monotone (p := fun j => G.rotorWalk ρ x j = v) (by omega : m + 1 ≤ n)
  have hdvd : G.deg v ∣ Nat.count (fun j => G.rotorWalk ρ x j = v) n -
      Nat.count (fun j => G.rotorWalk ρ x j = v) m :=
    (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have hd_le : G.deg v ≤ Nat.count (fun j => G.rotorWalk ρ x j = v) n -
      Nat.count (fun j => G.rotorWalk ρ x j = v) m :=
    Nat.le_of_dvd (by omega) hdvd
  omega

/-- `l.first-repeated-edge` after a restart (`chapter-rotor-basic.tex` lines 1450-1467): if the walk is at `x` at the time `a` and
an edge is traversed twice at times `a ≤ m < n`, then the walk is back at `x` at a time `τ ∈ (a, n]` after at least `deg x` more
departures from `x`: a circuit has been completed. -/
theorem circuit_of_repeat (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (a m n : ℕ)
    (hxa : G.rotorWalk ρ x a = x) (ham : a ≤ m) (hmn : m < n) (h : G.rotorEdge ρ x m = G.rotorEdge ρ x n) :
    ∃ τ, a < τ ∧ τ ≤ n ∧ G.rotorWalk ρ x τ = x ∧
      G.rotorOdometer ρ x a x + G.deg x ≤ G.rotorOdometer ρ x τ x := by
  classical
  have hex : ∃ n', ∃ m' < n', G.rotorEdge (G.rotorAt ρ x a) x m' = G.rotorEdge (G.rotorAt ρ x a) x n' :=
    ⟨n - a, m - a, by omega, by rw [rotorEdge_shift G ρ x a hxa, rotorEdge_shift G ρ x a hxa,
      show a + (m - a) = m by omega, show a + (n - a) = n by omega]; exact h⟩
  obtain ⟨m1, hm1, hrep⟩ := Nat.find_spec hex
  have hn1 : Nat.find hex ≤ n - a := Nat.find_min' hex ⟨m - a, by omega, by
    rw [rotorEdge_shift G ρ x a hxa, rotorEdge_shift G ρ x a hxa,
      show a + (m - a) = m by omega, show a + (n - a) = n by omega]; exact h⟩
  have hfirst : ∀ n' < Nat.find hex, ∀ m' < n', G.rotorEdge (G.rotorAt ρ x a) x m' ≠ G.rotorEdge (G.rotorAt ρ x a) x n' := by
    intro n' hn' m' hm' hc
    exact Nat.find_min hex hn' ⟨m', hm', hc⟩
  have hfst := G.rotorEdge_fst_eq_of_first_repeat hE (G.rotorAt ρ x a) x m1 _ hm1 hrep hfirst
  have hwalk : G.rotorWalk (G.rotorAt ρ x a) x (Nat.find hex) = x := hfst
  have hcount := G.deg_le_count_of_edge_eq (G.rotorAt ρ x a) x m1 _ hm1 hrep
  rw [hwalk] at hcount
  refine ⟨a + Nat.find hex, by omega, by omega, ?_, ?_⟩
  · rw [circBasic_walk_shift G ρ x a hxa]
    exact hwalk
  · rw [rotorOdometer_add, hxa]
    have : G.rotorOdometer (G.rotorAt ρ x a) x (Nat.find hex) x = Nat.count (fun j => G.rotorWalk (G.rotorAt ρ x a) x j = x) (Nat.find hex) := rfl
    omega

end Digraph

/-! ### The first change of component of the walk (`chapter-rotor-basic.tex` lines 1443-1457) -/

theorem ptR_zero : ptR (0 : Fin 2 → ℤ) = ((0 : ℝ), (0 : ℝ)) := by simp [ptR]

theorem ptR_inj {x y : Fin 2 → ℤ} (h : ptR x = ptR y) : x = y := by
  rw [DirectedLattice.ext2]
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [ptR] at h0 h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

namespace DirectedLattice

theorem head_idx_inj (L : DirectedLattice) {u : Fin 2 → ℤ} {i j : Fin 2} (h : L.digraph.head u i = L.digraph.head u j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (L.head_zero_ne_one u) | exact absurd h.symm (L.head_zero_ne_one u)

/-- Two edges with the same tail and the same head are equal. -/
theorem edge_ext (L : DirectedLattice) {p q : (u : Fin 2 → ℤ) × Fin (L.digraph.deg u)} (h1 : p.1 = q.1)
    (h2 : L.digraph.head p.1 p.2 = L.digraph.head q.1 q.2) : p = q := by
  obtain ⟨u, i⟩ := p
  obtain ⟨u', j⟩ := q
  dsimp only at h1 h2
  subst h1
  have : i = j := L.head_idx_inj (i := (i : Fin 2)) (j := (j : Fin 2)) h2
  subst this
  rfl

end DirectedLattice

section MirrorCycle

variable (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (e : Fin 2)

local notation "W" => mirrorPath L ω e

theorem mp_facts (n : ℕ) : McReal L n W ∧ McConstr L n W e ω :=
  (mc_mirror_event L n W e ω).1 (fun _ _ => rfl)

theorem mp_zero : W 0 = 0 := (mp_facts L ω e 0).1.zero_eq

theorem mp_adj (n : ℕ) : ∃ j, L.digraph.head (W n) j = W (n + 1) := (mp_facts L ω e (n + 1)).1.adj

theorem mp_adjZ (n : ℕ) : AdjZ (W n) (W (n + 1)) := by
  obtain ⟨j, hj⟩ := mp_adj L ω e n
  rw [← hj]
  exact L.head_adjZ _ _

theorem mp_rotorWalk (n : ℕ) : L.digraph.rotorWalk (mcRotor L W) 0 n = W n := (mp_facts L ω e n).1 n le_rfl

/-- At the first visit to a vertex `v ≠ 0` with `e_v` closed, the walker leaves along the mirror (`chapter-rotor-basic.tex` lines
1369-1378, with the closed state of `e_v`). -/
theorem mp_first_visit {v : Fin 2 → ℤ} (hv : ω v = true) {s : ℕ} (hws : W s = v) (hv0 : v ≠ 0)
    (hfirst : ∀ r < s, W r ≠ v) : W (s + 1) = v + reflectAlong (eDiag v) (v - W (s - 1)) := by
  have hC := (mp_facts L ω e (s + 1)).2
  have hmem : W s ∈ mcD (s + 1) W := mem_mcD.2 ⟨s, by omega, rfl⟩
  have h := hC.2 (W s) hmem (hws ▸ hv0)
  rw [hws] at h
  have hτ : mcFirstTime W v = s := mcFirstTime_eq hws hfirst
  unfold mcBsel at h
  rw [hτ, hv] at h
  have h' := (decide_eq_true_iff).1 h.symm
  rw [← h']
  congr 1
  cases L <;> simp [DirectedLattice.exitDir]

/-- The first step whose component differs from that of the origin starts at a vertex `W s` of the curve, and `s ≥ 1`, `s < t`. -/
theorem first_change (Λ : HalfCycle) (hsur : Λ.Surrounds) {t : ℕ} (hU : Λ.InUnboundedComponent (ptR (W t))) :
    ∃ s, 1 ≤ s ∧ s < t ∧ Λ.stepComp (W s) (W (s + 1)) ≠ connectedComponentIn Λ.curveᶜ (ptR 0) ∧
      (∀ k < s, Λ.stepComp (W k) (W (k + 1)) = connectedComponentIn Λ.curveᶜ (ptR 0)) ∧ ptR (W s) ∈ Λ.curve := by
  have hBb : Bornology.IsBounded (connectedComponentIn Λ.curveᶜ (ptR (0 : Fin 2 → ℤ))) := by
    rw [ptR_zero]; exact hsur.2
  have h0 : ptR (0 : Fin 2 → ℤ) ∉ Λ.curve := by rw [ptR_zero]; exact hsur.1
  have hw0 : W 0 = 0 := mp_zero L ω e
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · rw [hw0] at hU; exact absurd hBb hU.2
    · exact ⟨t - 1, by omega⟩
  have hP : Λ.stepComp (W t') (W (t' + 1)) ≠ connectedComponentIn Λ.curveᶜ (ptR 0) := by
    intro hEq
    have hnb := hU.2
    rw [Λ.comp_end (mp_adjZ L ω e t') hU.1, hEq] at hnb
    exact hnb hBb
  have K0 : Λ.stepComp (W 0) (W 1) = connectedComponentIn Λ.curveᶜ (ptR 0) := by
    rw [← Λ.comp_start (mp_adjZ L ω e 0) (by rw [hw0]; exact h0), hw0]
  classical
  have hex : ∃ k, Λ.stepComp (W k) (W (k + 1)) ≠ connectedComponentIn Λ.curveᶜ (ptR 0) := ⟨t', hP⟩
  obtain ⟨s, hsP, hmin⟩ : ∃ s, Λ.stepComp (W s) (W (s + 1)) ≠ connectedComponentIn Λ.curveᶜ (ptR 0) ∧
      ∀ k < s, ¬ Λ.stepComp (W k) (W (k + 1)) ≠ connectedComponentIn Λ.curveᶜ (ptR 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmin' : ∀ k < s, Λ.stepComp (W k) (W (k + 1)) = connectedComponentIn Λ.curveᶜ (ptR 0) :=
    fun k hk => not_not.1 (hmin k hk)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hsP K0
  have hst : s ≤ t' := by
    by_contra hlt
    exact hmin t' (by omega) hP
  obtain ⟨s1, rfl⟩ : ∃ s1, s = s1 + 1 := ⟨s - 1, by omega⟩
  refine ⟨s1 + 1, by omega, by omega, hsP, hmin', ?_⟩
  by_contra hnot
  apply hsP
  rw [← Λ.comp_start (mp_adjZ L ω e (s1 + 1)) hnot, Λ.comp_end (mp_adjZ L ω e s1) hnot]
  exact hmin' s1 (by omega)

/-- Step 1 (`chapter-rotor-basic.tex` lines 1443-1457), for the walk restarted at a time `a` where it is at `0` and has not
visited the curve of `Λ` before: if the walk reaches the unbounded side at time `t`, it completes a circuit in `(a, t)`. -/
theorem cycle_step (Λ : HalfCycle) (hcl : Λ.IsClosedFor ω) (hsur : Λ.Surrounds) {t a : ℕ}
    (hwa : W a = 0) (hH : ∀ r < a, ptR (W r) ∉ Λ.curve) (hU : Λ.InUnboundedComponent (ptR (W t))) :
    ∃ τ, a < τ ∧ τ < t ∧ W τ = 0 ∧
      Nat.count (fun r => W r = 0) a + 2 ≤ Nat.count (fun r => W r = 0) τ := by
  obtain ⟨s, hs1, hst, hsP, hmin, hsC⟩ := first_change L ω e Λ hsur hU
  obtain ⟨s1, rfl⟩ : ∃ s1, s = s1 + 1 := ⟨s - 1, by omega⟩
  have h0 : ptR (0 : Fin 2 → ℤ) ∉ Λ.curve := by rw [ptR_zero]; exact hsur.1
  have hv0 : W (s1 + 1) ≠ 0 := by
    intro h; rw [h] at hsC; exact h0 hsC
  have hωv : ω (W (s1 + 1)) = true := by
    obtain ⟨i, hi⟩ := Λ.eq_cen_of_int hsC (Or.inl ⟨W (s1 + 1) 0, rfl⟩)
    rw [ptR_inj hi]; exact hcl i
  have hu : AdjZ (W s1) (W (s1 + 1)) := mp_adjZ L ω e s1
  have hw : AdjZ (W (s1 + 1)) (W (s1 + 1 + 1)) := mp_adjZ L ω e (s1 + 1)
  have hK1 := hmin s1 (by omega)
  -- the exit is on the other side of the line of `e_v` than the entrance
  have hsw : sideZ (W (s1 + 1)) (W (s1 + 1 + 1) - W (s1 + 1)) ≠ sideZ (W (s1 + 1)) (W s1 - W (s1 + 1)) := by
    intro h
    have := Λ.stepComp_germ hu.symm hw h.symm
    apply hsP
    rw [← this, Λ.stepComp_comm]
    exact hK1
  -- so `W (s1 + 1)` was visited before (the first visit stays on the side of the entrance)
  obtain ⟨r, hr, hrv⟩ : ∃ r < s1 + 1, W r = W (s1 + 1) := by
    by_contra hno
    push Not at hno
    have hfv := mp_first_visit L ω e hωv rfl hv0 hno
    rw [Nat.add_sub_cancel] at hfv
    apply hsw
    have e1 : W (s1 + 1 + 1) - W (s1 + 1) = reflectAlong (eDiag (W (s1 + 1))) (W (s1 + 1) - W s1) := by
      rw [hfv]; simp
    have e2 : W s1 - W (s1 + 1) = -(W (s1 + 1) - W s1) := by abel
    rw [e1, e2]
    exact (DirectedLattice.sideZ_reflect _ _).symm
  have har : a < r := by
    rcases lt_trichotomy r a with h | h | h
    · exact absurd hsC (by rw [← hrv]; exact hH r h)
    · exfalso; rw [h, hwa] at hrv; exact hv0 hrv.symm
    · exact h
  obtain ⟨r1, rfl⟩ : ∃ r1, r = r1 + 1 := ⟨r - 1, by omega⟩
  -- the earlier arrival came along the same edge
  have hyu : W r1 = W s1 := by
    by_contra hne
    obtain ⟨j, hj⟩ := mp_adj L ω e r1
    obtain ⟨i, hi⟩ := mp_adj L ω e s1
    rw [hrv] at hj
    have hsy := L.in_side_ne hj hi hne
    have hadjy : AdjZ (W (s1 + 1)) (W r1) := by
      have := mp_adjZ L ω e r1
      rw [hrv] at this
      exact this.symm
    have heq : sideZ (W (s1 + 1)) (W r1 - W (s1 + 1)) = sideZ (W (s1 + 1)) (W (s1 + 1 + 1) - W (s1 + 1)) := by
      rcases sideZ_unit hadjy with h1 | h1 <;> rcases sideZ_unit hu.symm with h2 | h2 <;>
        rcases sideZ_unit hw with h3 | h3 <;> omega
    have g := Λ.stepComp_germ hadjy hw heq
    apply hsP
    rw [← g, Λ.stepComp_comm]
    have := hmin r1 (by omega)
    rw [hrv] at this
    exact this
  have hE := L.isEulerianLF
  have hxa : L.digraph.rotorWalk (mcRotor L W) 0 a = 0 := by rw [mp_rotorWalk]; exact hwa
  have hed : L.digraph.rotorEdge (mcRotor L W) 0 r1 = L.digraph.rotorEdge (mcRotor L W) 0 s1 := by
    apply L.edge_ext
    · show L.digraph.rotorWalk _ 0 r1 = L.digraph.rotorWalk _ 0 s1
      rw [mp_rotorWalk, mp_rotorWalk]; exact hyu
    · rw [L.digraph.head_rotorEdge, L.digraph.head_rotorEdge, mp_rotorWalk, mp_rotorWalk]; exact hrv
  obtain ⟨τ, h1, h2, h3, h4⟩ := L.digraph.circuit_of_repeat hE (mcRotor L W) 0 a r1 s1 hxa (by omega) (by omega) hed
  have hodo : ∀ n, L.digraph.rotorOdometer (mcRotor L W) 0 n 0 = Nat.count (fun r => W r = 0) n := by
    intro n; unfold Digraph.rotorOdometer; simp only [mp_rotorWalk]
  refine ⟨τ, h1, by omega, by rw [← mp_rotorWalk L ω e τ]; exact h3, ?_⟩
  rw [hodo, hodo, DirectedLattice.digraph_deg] at h4
  omega

end MirrorCycle

/-! ### Nested cycles: the outer cycle lies in the unbounded component of the inner one (Step 2, lines 1465-1466) -/

open Fin.NatCast in
theorem finRotate_orbit (n : ℕ) (hn : 0 < n) (i : Fin n) : ∃ k : ℕ, (finRotate n)^[k] ⟨0, hn⟩ = i := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨i.val, ?_⟩
    have : ∀ k : ℕ, (finRotate (m + 1))^[k] ⟨0, hn⟩ = (k : Fin (m + 1)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, finRotate_apply]; push_cast; rfl
    rw [this]
    exact Fin.cast_val_eq_self i

namespace HalfCycle

theorem curve_nonempty (Λ : HalfCycle) : Λ.curve.Nonempty :=
  ⟨halfPt (Λ.vtx ⟨0, by have := Λ.three_le; omega⟩), Set.mem_iUnion.2
    ⟨⟨0, by have := Λ.three_le; omega⟩, left_mem_segment ℝ _ _⟩⟩

theorem isCompact_curve (Λ : HalfCycle) : IsCompact Λ.curve := by
  refine isCompact_iUnion fun i => ?_
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- The curve of a cycle is connected: consecutive edges share a vertex. -/
theorem isPreconnected_curve (Λ : HalfCycle) : IsPreconnected Λ.curve := by
  have hpos : 0 < Λ.len := by have := Λ.three_le; omega
  let i0 : Fin Λ.len := ⟨0, hpos⟩
  let v : ℕ → Fin Λ.len := fun k => (finRotate Λ.len)^[k] i0
  have hv : ∀ k, v (k + 1) = finRotate Λ.len (v k) := fun k => Function.iterate_succ_apply' _ _ _
  let seg : ℕ → Set (ℝ × ℝ) := fun k => segment ℝ (halfPt (Λ.vtx (v k))) (halfPt (Λ.vtx (v (k + 1))))
  have hU : Λ.curve = ⋃ k, seg k := by
    ext z
    simp only [curve, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := finRotate_orbit Λ.len hpos i
      refine ⟨k, ?_⟩
      show z ∈ segment ℝ (halfPt (Λ.vtx (v k))) (halfPt (Λ.vtx (v (k + 1))))
      rw [hv]
      have : v k = i := hk
      rw [this]; exact hi
    · rintro ⟨k, hk⟩
      refine ⟨v k, ?_⟩
      have : z ∈ segment ℝ (halfPt (Λ.vtx (v k))) (halfPt (Λ.vtx (v (k + 1)))) := hk
      rwa [hv] at this
  rw [hU]
  refine IsPreconnected.iUnion_of_chain (fun k => (convex_segment _ _).isPreconnected) fun k => ?_
  exact ⟨halfPt (Λ.vtx (v (k + 1))), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-- If `Λ'` is enclosed by `Λ` and the curves are disjoint, then `Λ` lies in an unbounded component of `ℝ² ∖ Λ'`: otherwise the
rightmost point `c` of `Λ'` would have a ray to the right in an unbounded component of the complement of `Λ'` that misses `Λ`,
hence lies in an unbounded component of the complement of `Λ`, which is impossible because the component of `c` is bounded and
open (`chapter-rotor-basic.tex` lines 1465-1466: "`Λ_j` lies outside `Λ_{j-1}`"). -/
theorem inUnbounded_of_enclosedBy (Λi Λo : HalfCycle) (hE : Λi.EnclosedBy Λo) (hD : Disjoint Λi.curve Λo.curve)
    {z : ℝ × ℝ} (hz : z ∈ Λo.curve) : Λi.InUnboundedComponent z := by
  refine ⟨Set.disjoint_right.1 hD hz, ?_⟩
  intro hKb
  have hsub : Λo.curve ⊆ connectedComponentIn Λi.curveᶜ z :=
    Λo.isPreconnected_curve.subset_connectedComponentIn hz fun x hx => Set.disjoint_right.1 hD hx
  obtain ⟨c, hcC, hcmax⟩ := Λi.isCompact_curve.exists_isMaxOn Λi.curve_nonempty continuous_fst.continuousOn
  rw [isMaxOn_iff] at hcmax
  obtain ⟨hcn, hcb⟩ := hE c hcC
  have hopen : IsOpen (connectedComponentIn Λo.curveᶜ c) :=
    Λo.isCompact_curve.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c (mem_connectedComponentIn hcn)
  have hq : ((c.1 + ε / 2, c.2) : ℝ × ℝ) ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by linarith)]
    exact max_lt (by linarith) hε
  have hqC : ((c.1 + ε / 2, c.2) : ℝ × ℝ) ∉ Λi.curve := fun h => by
    have := hcmax _ h
    simp only at this
    linarith
  let R : Set (ℝ × ℝ) := (fun s : ℝ => ((c.1 + s, c.2) : ℝ × ℝ)) '' Set.Ioi 0
  have hRC : R ⊆ Λi.curveᶜ := by
    rintro _ ⟨s, hs, rfl⟩ h
    have := hcmax _ h
    simp only at this
    have : (0 : ℝ) < s := hs
    linarith
  have hqR : ((c.1 + ε / 2, c.2) : ℝ × ℝ) ∈ R := ⟨ε / 2, by simpa using hε, rfl⟩
  have hRpre : IsPreconnected R := isPreconnected_Ioi.image _ (by fun_prop)
  have hRsub := hRpre.subset_connectedComponentIn hqR hRC
  have hRunb : ¬ Bornology.IsBounded R := by
    intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
    have h1 : ((c.1 + 1, c.2) : ℝ × ℝ) ∈ R := ⟨1, by simp, rfl⟩
    have h2 : ((c.1 + (|C| + 2), c.2) : ℝ × ℝ) ∈ R := ⟨|C| + 2, by simp; positivity, rfl⟩
    have := hC h2 h1
    rw [Prod.dist_eq] at this
    simp only [Real.dist_eq, sub_self, abs_zero] at this
    have h3 : |c.1 + (|C| + 2) - (c.1 + 1)| = |C| + 1 := by
      rw [show c.1 + (|C| + 2) - (c.1 + 1) = |C| + 1 by ring, abs_of_pos (by positivity)]
    rw [h3] at this
    have := le_trans (le_max_left _ _) this
    have := le_abs_self C
    linarith
  have hQunb : ¬ Bornology.IsBounded (connectedComponentIn Λi.curveᶜ ((c.1 + ε / 2, c.2) : ℝ × ℝ)) :=
    fun h => hRunb (h.subset hRsub)
  have hdis : Disjoint (connectedComponentIn Λi.curveᶜ ((c.1 + ε / 2, c.2) : ℝ × ℝ)) Λo.curve := by
    rw [Set.disjoint_right]
    intro x hx hxq
    have h1 := connectedComponentIn_eq (hsub hx)
    have h2 := connectedComponentIn_eq hxq
    exact hQunb (by rw [h2, ← h1]; exact hKb)
  have hsub2 : connectedComponentIn Λi.curveᶜ ((c.1 + ε / 2, c.2) : ℝ × ℝ) ⊆
      connectedComponentIn Λo.curveᶜ ((c.1 + ε / 2, c.2) : ℝ × ℝ) :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hqC)
      fun x hx hxo => Set.disjoint_left.1 hdis hx hxo
  have hOunb : ¬ Bornology.IsBounded (connectedComponentIn Λo.curveᶜ ((c.1 + ε / 2, c.2) : ℝ × ℝ)) :=
    fun h => hQunb (h.subset hsub2)
  have hcq := connectedComponentIn_eq (hball hq)
  exact hOunb (hcq ▸ hcb)

end HalfCycle

/-! ### Step 2: induction on the nested cycles (`chapter-rotor-basic.tex` lines 1459-1467) -/

section Induction

variable (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (e : Fin 2)

local notation "W" => mirrorPath L ω e

/-- `T(j) < t_j`: if the walk is in the unbounded component of `ℝ² ∖ Λ_j` at time `t`, it has completed `j` circuits before `t`
(there is a time `τ < t` at which the walk is at `0` after at least `2 j` departures from `0`). -/
theorem cycle_induction (m : ℕ) (Λ : ℕ → HalfCycle)
    (hc : ∀ j, 1 ≤ j → j ≤ m → (Λ j).IsClosedFor ω ∧ (Λ j).Surrounds)
    (hd : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → Disjoint (Λ i).curve (Λ j).curve)
    (hn : ∀ j, 1 ≤ j → j < m → (Λ j).EnclosedBy (Λ (j + 1))) :
    ∀ j, 1 ≤ j → j ≤ m → ∀ t, (Λ j).InUnboundedComponent (ptR (W t)) →
      ∃ τ < t, W τ = 0 ∧ 2 * j ≤ Nat.count (fun r => W r = 0) τ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hm1 t ht
    obtain ⟨τ, -, hτ, hw, hcnt⟩ := cycle_step L ω e (Λ 1) (hc 1 le_rfl hm1).1 (hc 1 le_rfl hm1).2 (t := t) (a := 0)
      (mp_zero L ω e) (fun r hr => absurd hr (Nat.not_lt_zero r)) ht
    exact ⟨τ, hτ, hw, by rw [Nat.count_zero] at hcnt; omega⟩
  | succ j hj ih =>
    intro hjm t ht
    have ih' := ih (by omega)
    have hcj := hc (j + 1) (by omega) hjm
    obtain ⟨s, -, hst, -, -, hsC⟩ := first_change L ω e (Λ (j + 1)) hcj.2 ht
    have hU : ∀ r, ptR (W r) ∈ (Λ (j + 1)).curve → (Λ j).InUnboundedComponent (ptR (W r)) := fun r hr =>
      HalfCycle.inUnbounded_of_enclosedBy (Λ j) (Λ (j + 1)) (hn j hj (by omega))
        (hd j (j + 1) hj (by omega) (by omega) hjm (by omega)) hr
    have hex : ∃ τ, W τ = 0 ∧ 2 * j ≤ Nat.count (fun r => W r = 0) τ := by
      obtain ⟨τ, -, h1, h2⟩ := ih' s (hU s hsC)
      exact ⟨τ, h1, h2⟩
    classical
    obtain ⟨a, ⟨hwa, hca⟩, hmin⟩ : ∃ a, (W a = 0 ∧ 2 * j ≤ Nat.count (fun r => W r = 0) a) ∧
        ∀ a' < a, ¬ (W a' = 0 ∧ 2 * j ≤ Nat.count (fun r => W r = 0) a') :=
      ⟨Nat.find hex, Nat.find_spec hex, fun a' h => Nat.find_min hex h⟩
    have hH : ∀ r < a, ptR (W r) ∉ (Λ (j + 1)).curve := by
      intro r hr hrC
      obtain ⟨τ1, hτ1, h1, h2⟩ := ih' r (hU r hrC)
      exact hmin τ1 (by omega) ⟨h1, h2⟩
    obtain ⟨τ, -, hτ, hw, hcnt⟩ := cycle_step L ω e (Λ (j + 1)) hcj.1 hcj.2 hwa hH ht
    exact ⟨τ, hτ, hw, by omega⟩

/-- `l.cycle` (`chapter-rotor-basic.tex` line 1433). -/
theorem l_cycle_lib (m : ℕ) (Λ : ℕ → HalfCycle) (hm : 1 ≤ m)
    (hc : ∀ j, 1 ≤ j → j ≤ m → (Λ j).IsClosedFor ω ∧ (Λ j).Surrounds)
    (hd : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → Disjoint (Λ i).curve (Λ j).curve)
    (hn : ∀ j, 1 ≤ j → j < m → (Λ j).EnclosedBy (Λ (j + 1))) (t : ℕ)
    (ht : (Λ m).InUnboundedComponent (ptR (W t))) : pathCircuitTime 2 W 0 m < t := by
  obtain ⟨τ, hτ, hw, hcnt⟩ := cycle_induction L ω e m Λ hc hd hn m hm le_rfl t ht
  have hex : ∃ t', W t' = 0 ∧ m * 2 ≤ Nat.count (fun r => W r = 0) t' := ⟨τ, hw, by omega⟩
  unfold pathCircuitTime
  rw [dif_pos hex]
  have := Nat.find_min' hex (⟨hw, by omega⟩ : W τ = 0 ∧ m * 2 ≤ Nat.count (fun r => W r = 0) τ)
  exact_mod_cast lt_of_le_of_lt this hτ

end Induction

end LaplacianGrowth
