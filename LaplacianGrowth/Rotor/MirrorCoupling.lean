import LaplacianGrowth.Rotor.MirrorWalk
import LaplacianGrowth.Rotor.HalfDual
import LaplacianGrowth.Rotor.StartIndependentTools

/-!
# The first-glance mirror walk is a uniform rotor walk (`l.mirror-rotor-coupling`)

`chapter-rotor-basic.tex` at `65beea4`, lines 1408-1426. Book proof: the mirror placements make the walk follow lattice edges; at the
first visit to `v ≠ 0` the exit edge is uniform and independent of the past (the edge `e_v` has not been inspected, and its two states
give the two exits), and applying the inverse rotor mechanism gives a uniform initial rotor; the first departure from `0` is the same, and
later departures follow the rotor mechanism. Formalized on the cylinders `{X_t = w_t, t ≤ n}`: both cylinders are cylinders over the same
finitely many binary coordinates (the first-departure rotors, respectively `a` and the states of `e_v`, `v` first visited before time `n`),
so both have probability `2^{-#(visited vertices)}`, or both are empty.
-/

open MeasureTheory

namespace LaplacianGrowth

namespace DirectedLattice

theorem digraph_deg (L : DirectedLattice) (v : Fin 2 → ℤ) : L.digraph.deg v = 2 := rfl

theorem head_zero_ne_one (L : DirectedLattice) (v : Fin 2 → ℤ) :
    L.digraph.head v (0 : Fin 2) ≠ L.digraph.head v (1 : Fin 2) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases L <;> simp [digraph] at h0 h1 <;> split_ifs at h0 h1 <;> simp_all

theorem edgeIndex_head (L : DirectedLattice) (v : Fin 2 → ℤ) (i : Fin 2) : L.edgeIndex v (L.digraph.head v i) = i := by
  unfold edgeIndex
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [if_neg (L.head_zero_ne_one v)]

theorem head_edgeIndex (L : DirectedLattice) (v w : Fin 2 → ℤ) (h : ∃ i, L.digraph.head v i = w) :
    L.digraph.head v (L.edgeIndex v w) = w := by
  obtain ⟨i, rfl⟩ := h
  rw [L.edgeIndex_head]

theorem ext2 (x y : Fin 2 → ℤ) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j <;> assumption

theorem exit_isHead (L : DirectedLattice) (u v : Fin 2 → ℤ) (i : Fin 2) (hi : L.digraph.head u i = v) (c : Bool) :
    ∃ j, L.digraph.head v j = v + L.exitDir (fun _ => c) v (v - u) := by
  by_contra hne
  push Not at hne
  have h0 := hne (0 : Fin 2)
  have h1 := hne (1 : Fin 2)
  subst hi
  rw [Ne, ext2] at h0 h1
  cases L <;> fin_cases i <;> cases c <;>
    simp [digraph, exitDir, reflectAlong, eDiag, Matrix.vecHead, Matrix.vecTail] at h0 h1 <;>
    split_ifs at h0 h1 <;> simp at h0 h1 <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *) <;> omega

theorem exit_ne (L : DirectedLattice) (u v : Fin 2 → ℤ) (i : Fin 2) (hi : L.digraph.head u i = v) :
    v + L.exitDir (fun _ => true) v (v - u) ≠ v + L.exitDir (fun _ => false) v (v - u) := by
  intro h
  subst hi
  rw [ext2] at h
  cases L <;> fin_cases i <;>
    simp [digraph, exitDir, reflectAlong, eDiag, Matrix.vecHead, Matrix.vecTail] at h <;>
    split_ifs at h <;> simp at h <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *) <;> omega

theorem finRotate_two_involutive (x : Fin 2) : finRotate 2 (finRotate 2 x) = x := by
  fin_cases x <;> decide

theorem exitDir_const (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (v δ : Fin 2 → ℤ) :
    L.exitDir ω v δ = L.exitDir (fun _ => ω v) v δ := by
  cases L <;> rfl

/-- At a vertex `v` entered along an edge of the lattice, the two states of `e_v` give the two out-edges of `v`: the exit of the
mirror, for the state `b`, is the target `w'` iff `b` is the unique state selected by `w'` (`chapter-rotor-basic.tex` lines 1416-1421). -/
theorem exit_iff (L : DirectedLattice) (u v : Fin 2 → ℤ) (i : Fin 2) (hi : L.digraph.head u i = v)
    (w' : Fin 2 → ℤ) (hw' : ∃ j, L.digraph.head v j = w') (b : Bool) :
    v + L.exitDir (fun _ => b) v (v - u) = w' ↔ b = decide (v + L.exitDir (fun _ => true) v (v - u) = w') := by
  obtain ⟨jt, hjt⟩ := L.exit_isHead u v i hi true
  obtain ⟨jf, hjf⟩ := L.exit_isHead u v i hi false
  obtain ⟨j, hj⟩ := hw'
  have hne := L.exit_ne u v i hi
  have inj : ∀ a b : Fin 2, L.digraph.head v a = L.digraph.head v b ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h01 := L.head_zero_ne_one v
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h h01 | exact absurd h.symm h01
  have hjj : jt ≠ jf := fun h => hne (by rw [← hjt, ← hjf, h])
  cases b
  · simp only [Bool.false_eq, decide_eq_false_iff_not]
    rw [← hjt, ← hjf, ← hj]
    simp only [inj]
    have fin2 : ∀ a b c : Fin 2, a ≠ b → (b = c ↔ ¬ a = c) := by decide
    exact fin2 _ _ _ hjj
  · simp

end DirectedLattice

/-! ### Two facts on rotor walks -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Two rotor walks from `o` whose rotors agree at the positions of the first walk before time `n` agree up to time `n`. -/
theorem mc_walk_agree (o : V) (n : ℕ) (ρ1 ρ2 : G.RotorConfig (∅ : Set V))
    (h : ∀ s < n, ρ1 ⟨G.rotorWalk ρ1 o s, by simp⟩ = ρ2 ⟨G.rotorWalk ρ1 o s, by simp⟩) :
    ∀ t ≤ n, ∀ r ≤ t, G.rotorWalk ρ1 o r = G.rotorWalk ρ2 o r := by
  intro t
  induction t with
  | zero =>
    intro _ r hr
    obtain rfl : r = 0 := by omega
    rfl
  | succ t ih =>
    intro ht r hr
    rcases Nat.lt_or_ge r (t + 1) with h' | h'
    · exact ih (by omega) r (by omega)
    · obtain rfl : r = t + 1 := by omega
      have ih' := ih (by omega)
      rw [G.rotorWalk_succ_of_eq ρ1 o _ t rfl, G.rotorWalk_succ_of_eq ρ2 o _ t (ih' t le_rfl).symm]
      have hf : (Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ1 o r = G.rotorWalk ρ1 o t) =
          (Finset.range (t + 1)).filter (fun r => G.rotorWalk ρ2 o r = G.rotorWalk ρ1 o t) := by
        apply Finset.filter_congr
        intro r hr
        have := Finset.mem_range.1 hr
        rw [ih' r (by omega)]
      rw [hf, h t (by omega)]

/-- One step of the walk at time `m`, standing at `v`: the rotor at `v` advances, the others stay, and the walker leaves along the new rotor. -/
theorem mc_rot_step (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (m : ℕ) (hw : G.rotorWalk ρ o m = v) :
    G.rotorAt ρ o (m + 1) ⟨v, by simp⟩ = finRotate _ (G.rotorAt ρ o m ⟨v, by simp⟩) ∧
    (∀ u (hu : u ∉ (∅ : Set V)), u ≠ v → G.rotorAt ρ o (m + 1) ⟨u, hu⟩ = G.rotorAt ρ o m ⟨u, hu⟩) ∧
    G.rotorWalk ρ o (m + 1) = G.head v (G.rotorAt ρ o (m + 1) ⟨v, by simp⟩) := by
  have e1 : G.rotorAt ρ o (m + 1) = (G.walkStep (G.rotorAt ρ o m, v)).1 := by
    show (G.walkStep^[m + 1] (ρ, o)).1 = _
    rw [Function.iterate_succ_apply']
    show (G.walkStep (G.rotorAt ρ o m, G.rotorWalk ρ o m)).1 = _
    rw [hw]
  have e2 : G.rotorWalk ρ o (m + 1) = (G.walkStep (G.rotorAt ρ o m, v)).2 := by
    show (G.walkStep^[m + 1] (ρ, o)).2 = _
    rw [Function.iterate_succ_apply']
    show (G.walkStep (G.rotorAt ρ o m, G.rotorWalk ρ o m)).2 = _
    rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact G.walkStep_rotor_visit (G.rotorAt ρ o m, v) (Set.notMem_empty v) v (Set.notMem_empty v) rfl
  · intro u hu hne
    rw [e1]
    exact G.walkStep_rotor_other (G.rotorAt ρ o m, v) (Set.notMem_empty v) u hu (Ne.symm hne)
  · rw [e2, e1]
    exact G.walkStep_head (G.rotorAt ρ o m, v) (Set.notMem_empty v)

/-- A vertex that the walk has not left before time `n` has its initial rotor at time `n`. -/
theorem mc_rotorAt_unvisited (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (n : ℕ) (h : ∀ s < n, G.rotorWalk ρ o s ≠ v) :
    G.rotorAt ρ o n ⟨v, by simp⟩ = ρ ⟨v, by simp⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(G.mc_rot_step ρ o _ n rfl).2.1 v (by simp) (Ne.symm (h n (by omega)))]
    exact ih fun s hs => h s (by omega)

end Digraph

/-! ### The path `w`, its first-departure rotors, the visited set -/

variable (L : DirectedLattice)

open Classical in
/-- The first time `t` with `w t = v`, `0` if there is none. -/
noncomputable def mcFirstTime (w : ℕ → Fin 2 → ℤ) (v : Fin 2 → ℤ) : ℕ :=
  if h : ∃ t, w t = v then Nat.find h else 0

/-- The initial rotors read off the path: at `v` the rotor whose first advance is the edge by which `w` first leaves `v`
(`chapter-rotor-basic.tex` lines 1421-1423: "applying the inverse of the rotor mechanism to this edge gives the initial rotor"). -/
noncomputable def mcRotor (w : ℕ → Fin 2 → ℤ) : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) :=
  fun v => finRotate 2 (L.edgeIndex v.1 (w (mcFirstTime w v.1 + 1)))

/-- The vertices left before time `n`. -/
def mcD (n : ℕ) (w : ℕ → Fin 2 → ℤ) : Finset (Fin 2 → ℤ) := (Finset.range n).image w

/-- `w` is the path of the rotor walk from the rotors `mcRotor L w`, up to time `n`. -/
def McReal (n : ℕ) (w : ℕ → Fin 2 → ℤ) : Prop := ∀ t ≤ n, L.digraph.rotorWalk (mcRotor L w) 0 t = w t

theorem mem_mcD {n : ℕ} {w : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℤ} : v ∈ mcD n w ↔ ∃ s < n, w s = v := by
  simp [mcD]

theorem mcFirstTime_spec {w : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℤ} (h : ∃ t, w t = v) :
    w (mcFirstTime w v) = v ∧ ∀ s < mcFirstTime w v, w s ≠ v := by
  classical
  unfold mcFirstTime
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun s hs => Nat.find_min h hs⟩

theorem mcFirstTime_eq {w : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℤ} {τ : ℕ} (h1 : w τ = v) (h2 : ∀ s < τ, w s ≠ v) :
    mcFirstTime w v = τ := by
  classical
  have hex : ∃ t, w t = v := ⟨τ, h1⟩
  unfold mcFirstTime
  rw [dif_pos hex]
  exact le_antisymm (Nat.find_min' hex h1) (not_lt.1 fun hlt => h2 _ hlt (Nat.find_spec hex))

theorem mcFirstTime_le {w : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℤ} {s : ℕ} (h : w s = v) : mcFirstTime w v ≤ s := by
  classical
  have hex : ∃ t, w t = v := ⟨s, h⟩
  unfold mcFirstTime
  rw [dif_pos hex]
  exact Nat.find_min' hex h

/-- The cylinder of the rotor walk (`chapter-rotor-basic.tex` lines 1421-1425): the walk follows `w` up to time `n` iff `w` is a
rotor-walk path for the rotors `mcRotor L w` and the rotors at the vertices left before time `n` are those. -/
theorem mc_rotor_event (n : ℕ) (w : ℕ → Fin 2 → ℤ) (ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ))) :
    (∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t) ↔
      McReal L n w ∧ ∀ v, v ∈ mcD n w → ρ ⟨v, by simp⟩ = mcRotor L w ⟨v, by simp⟩ := by
  constructor
  · intro hρ
    have hagree : ∀ v, v ∈ mcD n w → ρ ⟨v, by simp⟩ = mcRotor L w ⟨v, by simp⟩ := by
      intro v hv
      obtain ⟨s, hs, hsv⟩ := mem_mcD.1 hv
      obtain ⟨hτ, hmin⟩ := mcFirstTime_spec ⟨s, hsv⟩
      set τ := mcFirstTime w v with hτdef
      have hτn : τ < n := lt_of_le_of_lt (mcFirstTime_le hsv) hs
      have hwτ : L.digraph.rotorWalk ρ 0 τ = v := by rw [hρ τ hτn.le, hτ]
      have hcard : ((Finset.range (τ + 1)).filter (fun r => L.digraph.rotorWalk ρ 0 r = v)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨τ, ?_⟩
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hrv⟩
          by_contra hne
          have hlt : r < τ := by omega
          rw [hρ r (by omega)] at hrv
          exact hmin r hlt hrv
        · rintro rfl
          exact ⟨by omega, hwτ⟩
      have hstep := L.digraph.rotorWalk_succ_of_eq ρ 0 v τ hwτ
      rw [hcard, hρ (τ + 1) (by omega)] at hstep
      have hidx : L.edgeIndex v (w (τ + 1)) = finRotate 2 (ρ ⟨v, by simp⟩) := by
        rw [hstep]
        exact L.edgeIndex_head v _
      show ρ ⟨v, by simp⟩ = finRotate 2 (L.edgeIndex v (w (mcFirstTime w v + 1)))
      rw [← hτdef, hidx]
      exact (DirectedLattice.finRotate_two_involutive _).symm
    refine ⟨?_, hagree⟩
    intro t ht
    have := L.digraph.mc_walk_agree 0 n ρ (mcRotor L w)
      (fun s hs => by
        have hmem : L.digraph.rotorWalk ρ 0 s ∈ mcD n w := mem_mcD.2 ⟨s, hs, (hρ s hs.le).symm⟩
        exact hagree _ hmem) n le_rfl t ht
    rw [← this, hρ t ht]
  · rintro ⟨hreal, hagree⟩
    intro t ht
    have := L.digraph.mc_walk_agree 0 n (mcRotor L w) ρ
      (fun s hs => by
        have hmem : L.digraph.rotorWalk (mcRotor L w) 0 s ∈ mcD n w := mem_mcD.2 ⟨s, hs, (hreal s hs.le).symm⟩
        exact (hagree _ hmem).symm) n le_rfl t ht
    rw [← this, hreal t ht]

/-! ### The mirror walk along the path `w` -/

theorem mcD_succ (n : ℕ) (w : ℕ → Fin 2 → ℤ) : mcD (n + 1) w = insert (w n) (mcD n w) := by
  simp [mcD, Finset.range_add_one, Finset.image_insert]

theorem mcD_mono {m n : ℕ} (h : m ≤ n) (w : ℕ → Fin 2 → ℤ) : mcD m w ⊆ mcD n w := by
  intro v hv
  obtain ⟨s, hs, hsv⟩ := mem_mcD.1 hv
  exact mem_mcD.2 ⟨s, by omega, hsv⟩

/-- The state of the mirror walk after `n` steps along the path `w`, in terms of the rotors `mcRotor L w`. -/
noncomputable def mcState (w : ℕ → Fin 2 → ℤ) (n : ℕ) : MirrorState :=
  ⟨w n, if n = 0 then 0 else w n - w (n - 1),
    fun v => if v ∈ mcD n w then some (L.digraph.rotorAt (mcRotor L w) 0 n ⟨v, by simp⟩) else none⟩

/-- The state `e_v` selected by the path: the value of `ω v` for which the mirror at `v`, entered as `w` first enters `v`, sends the
walker along `w`. -/
noncomputable def mcBsel (w : ℕ → Fin 2 → ℤ) (v : Fin 2 → ℤ) : Bool :=
  decide (v + L.exitDir (fun _ => true) v (v - w (mcFirstTime w v - 1)) = w (mcFirstTime w v + 1))

/-- The first out-edge `a` and the states of the edges `e_v`, for the vertices `v ≠ 0` left before time `n`, are those selected by `w`. -/
def McConstr (n : ℕ) (w : ℕ → Fin 2 → ℤ) (a : Fin 2) (ω : (Fin 2 → ℤ) → Bool) : Prop :=
  (1 ≤ n → a = L.edgeIndex 0 (w 1)) ∧ ∀ v ∈ mcD n w, v ≠ 0 → ω v = mcBsel L w v

/-- The out-edge used by one step of the mirror walk. -/
def mirrorIdx (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (s : MirrorState) : Fin 2 :=
  match s.rot s.pos with
  | some r => finRotate 2 r
  | none => if s.pos = 0 then a else L.edgeIndex s.pos (s.pos + L.exitDir ω s.pos s.dir)

theorem mirrorStep_eq (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (s : MirrorState) :
    mirrorStep L ω a s = ⟨L.digraph.head s.pos (mirrorIdx L ω a s), L.digraph.head s.pos (mirrorIdx L ω a s) - s.pos,
      Function.update s.rot s.pos (some (mirrorIdx L ω a s))⟩ := rfl

theorem McReal.mono {m n : ℕ} {w : ℕ → Fin 2 → ℤ} (h : m ≤ n) (hn : McReal L n w) : McReal L m w :=
  fun t ht => hn t (le_trans ht h)

theorem McConstr.mono {m n : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool} (h : m ≤ n)
    (hn : McConstr L n w a ω) : McConstr L m w a ω :=
  ⟨fun hm => hn.1 (le_trans hm h), fun v hv hv0 => hn.2 v (mcD_mono h w hv) hv0⟩

theorem McReal.zero_eq {n : ℕ} {w : ℕ → Fin 2 → ℤ} (h : McReal L n w) : w 0 = 0 := (h 0 (Nat.zero_le _)).symm

theorem McReal.adj {n : ℕ} {w : ℕ → Fin 2 → ℤ} (h : McReal L (n + 1) w) : ∃ j, L.digraph.head (w n) j = w (n + 1) := by
  have := L.digraph.adj_rotorWalk (mcRotor L w) 0 n
  rw [h n (by omega), h (n + 1) le_rfl] at this
  exact this

/-- The new vertex `w n` (not left before time `n`): the first departure from it. Either `n = 0` and `a` is the edge to `w 1`, or
`w n ≠ 0` and the state of `e_{w n}` is the one selected by `w`. -/
def McNew (n : ℕ) (w : ℕ → Fin 2 → ℤ) (a : Fin 2) (ω : (Fin 2 → ℤ) → Bool) : Prop :=
  if w n = 0 then a = L.edgeIndex 0 (w 1) else ω (w n) = mcBsel L w (w n)

theorem mcState_rot_self {n : ℕ} {w : ℕ → Fin 2 → ℤ} (h : w n ∈ mcD n w) :
    (mcState L w n).rot (w n) = some (L.digraph.rotorAt (mcRotor L w) 0 n ⟨w n, by simp⟩) := by
  simp [mcState, h]
  rfl

theorem mcState_rot_none {n : ℕ} {w : ℕ → Fin 2 → ℤ} (h : w n ∉ mcD n w) : (mcState L w n).rot (w n) = none := by
  simp [mcState, h]

/-- The out-edge used by the mirror walk, at a vertex left before: the rotor mechanism. -/
theorem mirrorIdx_old {n : ℕ} {w : ℕ → Fin 2 → ℤ} (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (hR : McReal L n w)
    (h : w n ∈ mcD n w) :
    mirrorIdx L ω a (mcState L w n) = L.digraph.rotorAt (mcRotor L w) 0 (n + 1) ⟨w n, by simp⟩ := by
  have hs := mcState_rot_self L h
  have : mirrorIdx L ω a (mcState L w n) = finRotate 2 (L.digraph.rotorAt (mcRotor L w) 0 n ⟨w n, by simp⟩) := by
    unfold mirrorIdx
    have hp : (mcState L w n).pos = w n := rfl
    rw [hp, hs]
  rw [this, (L.digraph.mc_rot_step (mcRotor L w) 0 (w n) n (hR n le_rfl)).1]
  rfl

/-- At a new vertex the rotor after the first departure is the edge by which `w` first leaves it. -/
theorem rotorAt_new {n : ℕ} {w : ℕ → Fin 2 → ℤ} (hR : McReal L n w) (h : w n ∉ mcD n w) :
    L.digraph.rotorAt (mcRotor L w) 0 (n + 1) ⟨w n, by simp⟩ = L.edgeIndex (w n) (w (n + 1)) := by
  have hun : L.digraph.rotorAt (mcRotor L w) 0 n ⟨w n, by simp⟩ = mcRotor L w ⟨w n, by simp⟩ :=
    L.digraph.mc_rotorAt_unvisited (mcRotor L w) 0 (w n) n (fun s hs hsv => h (mem_mcD.2 ⟨s, hs, by rw [← hR s hs.le]; exact hsv⟩))
  have hτ : mcFirstTime w (w n) = n :=
    mcFirstTime_eq rfl (fun s hs hsv => h (mem_mcD.2 ⟨s, hs, hsv⟩))
  rw [(L.digraph.mc_rot_step (mcRotor L w) 0 (w n) n (hR n le_rfl)).1, hun]
  show finRotate 2 (finRotate 2 (L.edgeIndex (w n) (w (mcFirstTime w (w n) + 1)))) = _
  rw [hτ, DirectedLattice.finRotate_two_involutive]

theorem mirrorIdx_none (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (S : MirrorState) (hnone : S.rot S.pos = none) :
    mirrorIdx L ω a S = if S.pos = 0 then a else L.edgeIndex S.pos (S.pos + L.exitDir ω S.pos S.dir) := by
  simp only [mirrorIdx, hnone]

/-- A new vertex is either the origin at time `0`, or entered at a time `m + 1` along the lattice edge `w m → w (m + 1)`. -/
theorem new_cases {n : ℕ} {w : ℕ → Fin 2 → ℤ} (hR : McReal L n w) (h : w n ∉ mcD n w) :
    (w n = 0 ∧ n = 0) ∨ (w n ≠ 0 ∧ ∃ m, n = m + 1) := by
  by_cases hv0 : w n = 0
  · left
    refine ⟨hv0, ?_⟩
    by_contra hne
    exact h (mem_mcD.2 ⟨0, by omega, by rw [hR.zero_eq, hv0]⟩)
  · right
    refine ⟨hv0, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd hR.zero_eq hv0
    · exact ⟨n - 1, by omega⟩

/-- At a new vertex, the exit chosen by the mirror walk is the first edge of `w`, if `w` selects `a` or the state of `e_{w n}`. -/
theorem mirrorIdx_new {n : ℕ} {w : ℕ → Fin 2 → ℤ} (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (hR : McReal L n w)
    (h : w n ∉ mcD n w) (hadj : ∃ j, L.digraph.head (w n) j = w (n + 1)) (hN : McNew L n w a ω) :
    mirrorIdx L ω a (mcState L w n) = L.edgeIndex (w n) (w (n + 1)) := by
  rw [mirrorIdx_none L ω a _ (mcState_rot_none L h)]
  rcases new_cases L hR h with ⟨hv0, rfl⟩ | ⟨hv0, m, rfl⟩
  · simp only [McNew, if_pos hv0] at hN
    show (if w 0 = 0 then a else _) = _
    rw [if_pos hv0, hN, hv0]
  · have hR' : McReal L (m + 1) w := hR
    obtain ⟨i0, hi0⟩ := hR'.adj (n := m)
    have hτ : mcFirstTime w (w (m + 1)) = m + 1 :=
      mcFirstTime_eq rfl (fun s hs hsv => h (mem_mcD.2 ⟨s, hs, hsv⟩))
    simp only [McNew, if_neg hv0, mcBsel, hτ, Nat.add_sub_cancel] at hN
    have hpos : (mcState L w (m + 1)).pos = w (m + 1) := rfl
    have hdir : (mcState L w (m + 1)).dir = w (m + 1) - w m := by simp [mcState]
    rw [hpos, hdir, if_neg hv0, DirectedLattice.exitDir_const, hN]
    have key := (L.exit_iff (w m) (w (m + 1)) i0 hi0 (w (m + 1 + 1)) hadj
      (decide (w (m + 1) + L.exitDir (fun _ => true) (w (m + 1)) (w (m + 1) - w (m + 1 - 1)) = w (m + 1 + 1)))).2
    simp only [Nat.add_sub_cancel] at key
    rw [key trivial]

theorem McConstr.new {n : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool} (h : McConstr L (n + 1) w a ω) :
    McNew L n w a ω := by
  unfold McNew
  split_ifs with h0
  · exact h.1 (by omega)
  · exact h.2 (w n) (mem_mcD.2 ⟨n, by omega, rfl⟩) h0

/-- One step of the mirror walk along `w` is the passage from `mcState n` to `mcState (n + 1)` (`chapter-rotor-basic.tex` lines
1416-1425: the walk follows the rotor mechanism at visited vertices, and the mirror at a new one, which gives the same edge). -/
theorem mirrorStep_mcState {n : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool}
    (hR : McReal L (n + 1) w) (hC : McConstr L (n + 1) w a ω) :
    mirrorStep L ω a (mcState L w n) = mcState L w (n + 1) := by
  have hRn : McReal L n w := hR.mono L (Nat.le_succ n)
  have hstep := L.digraph.mc_rot_step (mcRotor L w) 0 (w n) n (hR n (Nat.le_succ n))
  have hadj := hR.adj
  have hidx : mirrorIdx L ω a (mcState L w n) = L.digraph.rotorAt (mcRotor L w) 0 (n + 1) ⟨w n, by simp⟩ := by
    by_cases hmem : w n ∈ mcD n w
    · exact mirrorIdx_old L ω a hRn hmem
    · rw [mirrorIdx_new L ω a hRn hmem hadj hC.new, rotorAt_new L hRn hmem]
  have gen : ∀ r : Fin 2, mirrorIdx L ω a (mcState L w n) = r →
      L.digraph.head (w n) r = w (n + 1) → (∀ v, v ≠ w n → L.digraph.rotorAt (mcRotor L w) 0 (n + 1) ⟨v, by simp⟩ = 
        L.digraph.rotorAt (mcRotor L w) 0 n ⟨v, by simp⟩) →
      r = L.digraph.rotorAt (mcRotor L w) 0 (n + 1) ⟨w n, by simp⟩ →
      mirrorStep L ω a (mcState L w n) = mcState L w (n + 1) := by
    intro r hr hpos hother hrr
    rw [mirrorStep_eq, hr]
    have hp : (mcState L w n).pos = w n := rfl
    unfold mcState
    simp only [hpos]
    congr 1
    funext v
    by_cases hv : v = w n
    · subst hv
      simp [mcD_succ, hrr]
    · have hmem : v ∈ mcD (n + 1) w ↔ v ∈ mcD n w := by simp [mcD_succ, hv]
      simp only [Function.update_of_ne hv, hmem]
      by_cases hv' : v ∈ mcD n w
      · simp only [hv', if_true]
        rw [hother v hv]
      · simp [hv']
  refine gen _ hidx ?_ (fun v hv => hstep.2.1 v (by simp) hv) rfl
  rw [← hstep.2.2]
  exact hR (n + 1) le_rfl

theorem mirrorIter_eq {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool} :
    ∀ n, McReal L n w → McConstr L n w a ω → (mirrorStep L ω a)^[n] ⟨0, 0, fun _ => none⟩ = mcState L w n := by
  intro n
  induction n with
  | zero =>
    intro hR _
    have h0 := hR.zero_eq
    simp [mcState, mcD, h0]
  | succ n ih =>
    intro hR hC
    rw [Function.iterate_succ_apply', ih (hR.mono L (Nat.le_succ n)) (hC.mono L (Nat.le_succ n)),
      mirrorStep_mcState L hR hC]

theorem McConstr.succ_old {t : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool}
    (hC : McConstr L t w a ω) (hmem : w t ∈ mcD t w) : McConstr L (t + 1) w a ω := by
  have hD : mcD (t + 1) w = mcD t w := by rw [mcD_succ, Finset.insert_eq_of_mem hmem]
  refine ⟨fun _ => hC.1 ?_, fun v hv hv0 => hC.2 v (hD ▸ hv) hv0⟩
  rcases Nat.eq_zero_or_pos t with rfl | h
  · obtain ⟨s, hs, _⟩ := mem_mcD.1 hmem
    omega
  · exact h

theorem McConstr.succ_new {t : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool}
    (hC : McConstr L t w a ω) (hN : McNew L t w a ω) (h0 : t = 0 → w 0 = 0) : McConstr L (t + 1) w a ω := by
  refine ⟨fun _ => ?_, fun v hv hv0 => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · simpa [McNew, h0 rfl] using hN
    · exact hC.1 h
  · rw [mcD_succ, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · simpa [McNew, hv0] using hN
    · exact hC.2 v hv hv0

/-- The forward step (`chapter-rotor-basic.tex` lines 1416-1425): if the mirror walk along `w` is in the state `mcState t` and moves to
`w (t + 1)`, then `w` is a rotor-walk path for `mcRotor L w` up to time `t + 1` and the states of the new edge are those selected. -/
theorem mc_step_forward {t : ℕ} {w : ℕ → Fin 2 → ℤ} {a : Fin 2} {ω : (Fin 2 → ℤ) → Bool}
    (hR : McReal L t w) (hC : McConstr L t w a ω)
    (hnext : L.digraph.head (w t) (mirrorIdx L ω a (mcState L w t)) = w (t + 1)) :
    McReal L (t + 1) w ∧ McConstr L (t + 1) w a ω := by
  have hstep := L.digraph.mc_rot_step (mcRotor L w) 0 (w t) t (hR t le_rfl)
  have hreal : ∀ r : Fin 2, mirrorIdx L ω a (mcState L w t) = r →
      r = L.digraph.rotorAt (mcRotor L w) 0 (t + 1) ⟨w t, by simp⟩ → McReal L (t + 1) w := by
    intro r hr hrr s hs
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact hR s (by omega)
    · obtain rfl : s = t + 1 := by omega
      rw [hstep.2.2, ← hnext, ← hrr, hr]
  by_cases hmem : w t ∈ mcD t w
  · exact ⟨hreal _ rfl (mirrorIdx_old L ω a hR hmem), hC.succ_old L hmem⟩
  · have hN : McNew L t w a ω := by
      rcases new_cases L hR hmem with ⟨hv0, rfl⟩ | ⟨hv0, m, rfl⟩
      · rw [mirrorIdx_none L ω a _ (mcState_rot_none L hmem)] at hnext
        have hp : (mcState L w 0).pos = 0 := hv0
        simp only [hp, if_true] at hnext
        simp only [McNew, if_pos hv0]
        rw [hv0] at hnext
        rw [← hnext, L.edgeIndex_head]
      · rw [mirrorIdx_none L ω a _ (mcState_rot_none L hmem)] at hnext
        have hR' : McReal L (m + 1) w := hR
        obtain ⟨i0, hi0⟩ := hR'.adj (n := m)
        have hpos : (mcState L w (m + 1)).pos = w (m + 1) := rfl
        have hdir : (mcState L w (m + 1)).dir = w (m + 1) - w m := by simp [mcState]
        simp only [hpos, hdir, if_neg hv0] at hnext
        rw [DirectedLattice.exitDir_const] at hnext
        obtain ⟨jj, hjj⟩ := L.exit_isHead (w m) (w (m + 1)) i0 hi0 (ω (w (m + 1)))
        have hx : w (m + 1) + L.exitDir (fun _ => ω (w (m + 1))) (w (m + 1)) (w (m + 1) - w m) = w (m + 1 + 1) := by
          rw [← hnext]
          exact (L.head_edgeIndex _ _ ⟨jj, hjj⟩).symm
        have hadj : ∃ j, L.digraph.head (w (m + 1)) j = w (m + 1 + 1) := ⟨_, hnext⟩
        have hτ : mcFirstTime w (w (m + 1)) = m + 1 :=
          mcFirstTime_eq rfl (fun s hs hsv => hmem (mem_mcD.2 ⟨s, hs, hsv⟩))
        simp only [McNew, if_neg hv0, mcBsel, hτ, Nat.add_sub_cancel]
        exact (L.exit_iff (w m) (w (m + 1)) i0 hi0 _ hadj _).1 hx
    refine ⟨hreal _ rfl ?_, hC.succ_new L hN ?_⟩
    · rw [mirrorIdx_new L ω a hR hmem ⟨_, hnext⟩ hN, rotorAt_new L hR hmem]
    · intro h0
      subst h0
      exact hR.zero_eq

/-- The cylinder of the mirror walk (`chapter-rotor-basic.tex` lines 1416-1425): the mirror walk follows `w` up to time `n` iff `w` is a
rotor-walk path for `mcRotor L w` and `a`, `ω` have the selected values at the vertices left before time `n`. -/
theorem mc_mirror_event (n : ℕ) (w : ℕ → Fin 2 → ℤ) (a : Fin 2) (ω : (Fin 2 → ℤ) → Bool) :
    (∀ t ≤ n, mirrorPath L ω a t = w t) ↔ McReal L n w ∧ McConstr L n w a ω := by
  constructor
  · induction n with
    | zero =>
      intro h
      have h0 : w 0 = 0 := (h 0 le_rfl).symm
      refine ⟨fun t ht => ?_, fun h1 => absurd h1 (by omega), fun v hv => ?_⟩
      · obtain rfl : t = 0 := by omega
        exact h0.symm ▸ rfl
      · simp [mem_mcD] at hv
    | succ n ih =>
      intro h
      obtain ⟨hR, hC⟩ := ih fun t ht => h t (by omega)
      apply mc_step_forward L hR hC
      have := h (n + 1) le_rfl
      unfold mirrorPath at this
      rw [Function.iterate_succ_apply', mirrorIter_eq L n hR hC] at this
      exact this
  · rintro ⟨hR, hC⟩ t ht
    unfold mirrorPath
    rw [mirrorIter_eq L t (hR.mono L ht) (hC.mono L ht)]
    rfl

/-! ### The probabilities of the two cylinders -/

theorem uniformLaw_singleton (k : ℕ) (x : Fin k) : uniformLaw k {x} = (k : ENNReal)⁻¹ := by
  simp [uniformLaw]

theorem bernoulliLaw_half_singleton (b : Bool) : bernoulliLaw (1 / 2) {b} = 2⁻¹ := by
  have h1 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 1 / 2) = 2⁻¹ := by
    rw [← h1]; norm_num
  have h3 : ENNReal.ofReal (1 - 2⁻¹) = 2⁻¹ := by
    rw [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, h1]
  have h4 : ENNReal.ofReal 2⁻¹ = 2⁻¹ := by
    rw [← one_div, h1]
  cases b <;> simp [bernoulliLaw, h3, h4]

instance bernoulliLaw_half_isProb : IsProbabilityMeasure (bernoulliLaw (1 / 2)) :=
  ⟨by
    have : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    rw [this, measure_union (by simp) (measurableSet_singleton _), bernoulliLaw_half_singleton,
      bernoulliLaw_half_singleton, ENNReal.inv_two_add_inv_two]⟩

/-- Both cylinders have probability `2^{-#(vertices left before time n)}` (`chapter-rotor-basic.tex` lines 1417-1425), or both are empty. -/
theorem mirror_rotor_coupling (n : ℕ) (w : ℕ → Fin 2 → ℤ) :
    L.digraph.uniformRotorLaw {ρ | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} =
      ((uniformLaw 2).prod percHalf)
        {x | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} := by
  by_cases hR : McReal L n w
  · haveI : ∀ v : {v : Fin 2 → ℤ // v ∉ (∅ : Set (Fin 2 → ℤ))}, IsProbabilityMeasure (uniformLaw (L.digraph.deg v.1)) :=
      fun _ => uniformLaw_isProb _ (by simp [DirectedLattice.digraph_deg])
    haveI : IsProbabilityMeasure (uniformLaw 2) := uniformLaw_isProb 2 (by norm_num)
    have hw0 : w 0 = 0 := hR.zero_eq
    set D := mcD n w with hD
    -- left: a cylinder over the vertices left before time `n`
    have e1 : {ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} =
        Set.pi (↑(D.subtype (fun v => v ∉ (∅ : Set (Fin 2 → ℤ))))) (fun i => {mcRotor L w i}) := by
      ext ρ
      simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_subtype, Set.mem_singleton_iff]
      rw [mc_rotor_event]
      exact ⟨fun h i hi => h.2 i.1 hi, fun h => ⟨hR, fun v hv => h ⟨v, by simp⟩ hv⟩⟩
    have hcardS : (D.subtype (fun v => v ∉ (∅ : Set (Fin 2 → ℤ)))).card = D.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun v _ => by simp)]
    have lhs : L.digraph.uniformRotorLaw {ρ | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} = (2⁻¹ : ENNReal) ^ D.card := by
      rw [e1, Digraph.uniformRotorLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      rw [Finset.prod_congr rfl (fun i _ => uniformLaw_singleton (L.digraph.deg i.1) (mcRotor L w i))]
      simp only [DirectedLattice.digraph_deg, Nat.cast_ofNat, Finset.prod_const, hcardS]
    -- right: first edge times a cylinder over the vertices `≠ 0` left before time `n`
    have e2 : {x : Fin 2 × ((Fin 2 → ℤ) → Bool) | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} =
        {a : Fin 2 | 1 ≤ n → a = L.edgeIndex 0 (w 1)} ×ˢ
          Set.pi (↑(D.erase 0)) (fun v => {mcBsel L w v}) := by
      ext ⟨a, ω⟩
      simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff]
      rw [mc_mirror_event]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, fun v hv => h2 v hv.2 hv.1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hR, h1, fun v hv hv0 => h2 v ⟨hv0, hv⟩⟩
    have rhs : ((uniformLaw 2).prod percHalf)
        {x | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} =
        uniformLaw 2 {a : Fin 2 | 1 ≤ n → a = L.edgeIndex 0 (w 1)} * (2⁻¹ : ENNReal) ^ (D.erase 0).card := by
      rw [e2, Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
      simp only [bernoulliLaw_half_singleton, Finset.prod_const]
    rw [lhs, rhs]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : D = ∅ := by simp [hD, mcD]
      simp [this]
    · have h0D : (0 : Fin 2 → ℤ) ∈ D := mem_mcD.2 ⟨0, hn, hw0⟩
      have hset : {a : Fin 2 | 1 ≤ n → a = L.edgeIndex 0 (w 1)} = {L.edgeIndex 0 (w 1)} := by
        ext a; simp [Nat.one_le_iff_ne_zero.2 hn.ne']
      rw [hset, uniformLaw_singleton, Finset.card_erase_of_mem h0D]
      have hpos : 0 < D.card := Finset.card_pos.2 ⟨0, h0D⟩
      obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ, mul_comm]
      norm_num
  · have h1 : {ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} = ∅ := by
      ext ρ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hR ((mc_rotor_event L n w ρ).1 h).1
    have h2 : {x : Fin 2 × ((Fin 2 → ℤ) → Bool) | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hR ((mc_mirror_event L n w x.1 x.2).1 h).1
    rw [h1, h2]
    simp

end LaplacianGrowth
