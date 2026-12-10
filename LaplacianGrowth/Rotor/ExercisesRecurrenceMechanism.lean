import LaplacianGrowth.Rotor.StartIndependent
import LaplacianGrowth.Rotor.FirstRepeatedEdge

/-!
# Recurrence under a change of the mechanism at one vertex (`x.fin.rotormechanism.differ`)

`chapter-solutions.tex`, lines 5101-5125. A rotor mechanism is the numbering of the out-edges of a digraph, so the
mechanisms `π` and `π̃` are two digraphs `G` and `G'` with the same edges. At a vertex `v` where the mechanisms differ,
split `v` into a source and an absorbing copy (`Digraph.splitAt`), make the vertices next to the visited set absorbing,
place `deg v` particles at the source, actuate the source `deg v` times, and compare the two experiments.

FILL: the printed "identical particle-and-rotor states" across the two digraphs `G.splitAt v`, `G'.splitAt v` is the
correspondence `PRCorr` (equal particle counts, rotors pointing to the same neighbour), and "their mechanisms agree at
every vertex that can still actuate, so their stable states are equal" is the simulation lemma `prCorr_actuateList`
(an actuation at a vertex where the mechanisms agree keeps the states corresponding).
-/

namespace LaplacianGrowth.ExercisesRecurrence

open LaplacianGrowth Digraph

section Simulation

variable {W : Type*} [DecidableEq W]

/-- The mechanisms of `H` and `H'` agree at `u`: the same cyclic order of the out-edges of `u`, in terms of heads. -/
def MechAgree (H H' : Digraph W) (u : W) : Prop :=
  ∀ (i : Fin (H.deg u)) (j : Fin (H'.deg u)), H.head u i = H'.head u j →
    H.head u (finRotate _ i) = H'.head u (finRotate _ j)

/-- FILL: the printed "identical particle-and-rotor states" (line 5117) for two digraphs on the same vertices: equal
particle counts, and at every vertex the two rotors point to the same neighbour. -/
def PRCorr (H H' : Digraph W) {Z : Set W} (s : H.PRState Z) (s' : H'.PRState Z) : Prop :=
  s.σ = s'.σ ∧ ∀ u, H.head u.1 (s.ρ u) = H'.head u.1 (s'.ρ u)

/-- FILL (simulation, one step): actuating a vertex where the mechanisms agree keeps the states corresponding. -/
theorem prCorr_actuate {H H' : Digraph W} {Z : Set W} {s : H.PRState Z} {s' : H'.PRState Z} (h : PRCorr H H' s s')
    (u : {u : W // u ∉ Z}) (hu : MechAgree H H' u.1) : PRCorr H H' (H.actuate s u) (H'.actuate s' u) := by
  obtain ⟨hσ, hρ⟩ := h
  have hhead : H.head u.1 (H.advance s.ρ u u) = H'.head u.1 (H'.advance s'.ρ u u) := by
    rw [H.advance_self, H'.advance_self]
    exact hu _ _ (hρ u)
  refine ⟨?_, ?_⟩
  · show s.σ - Pi.single u.1 1 + Pi.single (H.head u.1 (H.advance s.ρ u u)) 1 =
      s'.σ - Pi.single u.1 1 + Pi.single (H'.head u.1 (H'.advance s'.ρ u u)) 1
    rw [hσ, hhead]
  · intro w
    show H.head w.1 (H.advance s.ρ u w) = H'.head w.1 (H'.advance s'.ρ u w)
    by_cases hw : w = u
    · subst hw
      exact hhead
    · unfold advance
      rw [if_neg hw, if_neg hw]
      exact hρ w

/-- FILL (simulation lemma, lines 5117-5119 "their mechanisms agree at every vertex that can still actuate, so their
stable states are equal"): from corresponding states, an actuation list at vertices where the mechanisms agree is legal
for one digraph iff for the other, and ends at corresponding states. -/
theorem prCorr_actuateList {H H' : Digraph W} {Z : Set W} (l : List {u : W // u ∉ Z})
    (hl : ∀ u ∈ l, MechAgree H H' u.1) :
    ∀ (s : H.PRState Z) (s' : H'.PRState Z), PRCorr H H' s s' →
      (H.IsLegalAct s l ↔ H'.IsLegalAct s' l) ∧ PRCorr H H' (H.actuateList s l) (H'.actuateList s' l) := by
  induction l with
  | nil => exact fun s s' h => ⟨Iff.rfl, h⟩
  | cons u l ih =>
    intro s s' h
    obtain ⟨hleg, hc⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem u hw)) _ _
      (prCorr_actuate h u (hl u List.mem_cons_self))
    refine ⟨?_, hc⟩
    show (1 ≤ s.σ u.1 ∧ H.IsLegalAct (H.actuate s u) l) ↔ (1 ≤ s'.σ u.1 ∧ H'.IsLegalAct (H'.actuate s' u) l)
    rw [h.1, hleg]

/-- A vertex `z` that no edge enters and that holds no particle is never actuated by a legal list, and stays empty. -/
theorem not_mem_of_sigma_zero (H : Digraph W) {Z : Set W} (z : {u : W // u ∉ Z}) (hin : ∀ u i, H.head u i ≠ z.1) :
    ∀ (l : List {u : W // u ∉ Z}) (s : H.PRState Z), s.σ z.1 = 0 → H.IsLegalAct s l →
      z ∉ l ∧ (H.actuateList s l).σ z.1 = 0 := by
  intro l
  induction l with
  | nil => exact fun s hs _ => ⟨List.not_mem_nil, hs⟩
  | cons u l ih =>
    intro s hs hleg
    obtain ⟨h1, hl⟩ := hleg
    have hne : u ≠ z := by
      rintro rfl
      omega
    have hne' : z.1 ≠ u.1 := fun h => hne (Subtype.ext h).symm
    have hz : (H.actuate s u).σ z.1 = 0 := by
      show ((s.σ - Pi.single u.1 1 + Pi.single (H.head u.1 (H.advance s.ρ u u)) 1 : W → ℕ)) z.1 = 0
      rw [Pi.add_apply, Pi.sub_apply, hs, Pi.single_eq_of_ne hne', Pi.single_eq_of_ne (hin _ _).symm]
      rfl
    obtain ⟨hnl, hfin⟩ := ih _ hz hl
    refine ⟨?_, hfin⟩
    rw [List.mem_cons, not_or]
    exact ⟨hne.symm, hnl⟩

/-- An injective numbering has at most one edge to `u`: one if `u` is an out-neighbour. -/
theorem adj_eq_one (H : Digraph W) (z u : W) (hi : Function.Injective (H.head z)) (h : H.Adj z u) :
    H.adj z u = 1 := by
  obtain ⟨i, hi'⟩ := h
  unfold adj
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hj => hi (hj.trans hi'.symm), fun hj => hj ▸ hi'⟩

/-- Two injective numberings with the same out-neighbours have the same edge counts. -/
theorem adj_eq_of_adj_iff (H H' : Digraph W) (z u : W) (hi : Function.Injective (H.head z))
    (hi' : Function.Injective (H'.head z)) (h : H.Adj z u ↔ H'.Adj z u) : H.adj z u = H'.adj z u := by
  by_cases ha : H.Adj z u
  · rw [adj_eq_one H z u hi ha, adj_eq_one H' z u hi' (h.1 ha)]
  · rw [Digraph.divSupp_adj_eq_zero H z u ha, Digraph.divSupp_adj_eq_zero H' z u (mt h.2 ha)]

end Simulation

variable {V : Type*} [DecidableEq V]

/-- Two simple digraphs with the same edges have the same out-degrees. -/
theorem deg_eq_of_adj_iff (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple)
    (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (v : V) : G'.deg v = G.deg v := by
  have h1 : (Finset.univ.image (G.head v)).card = G.deg v := by
    rw [Finset.card_image_of_injective _ (hs.2 v), Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.image (G'.head v)).card = G'.deg v := by
    rw [Finset.card_image_of_injective _ (hs'.2 v), Finset.card_univ, Fintype.card_fin]
  have h3 : Finset.univ.image (G.head v) = Finset.univ.image (G'.head v) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact hadj v w
  rw [← h1, ← h2, h3]

omit [DecidableEq V] in
/-- Strong connectivity depends only on the edges. -/
theorem isStronglyConnected_of_adj_iff (G G' : Digraph V) (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b)
    (hc : G.IsStronglyConnected) : G'.IsStronglyConnected := by
  intro a b
  have h : G.Reaches a b := hc a b
  unfold Reaches at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail ((hadj _ _).1 hab)

/-- The edges out of the source of a split simple digraph are those of `v`. -/
theorem splitAt_head_source (G : Digraph V) (hs : G.IsSimple) (v : V) (i : Fin (G.deg v)) :
    (G.splitAt v).head (some v) i = some (G.head v i) := by
  show (if G.head v i = v then none else some (G.head v i)) = _
  rw [if_neg (hs.1 v i)]

/-- No edge of the split digraph enters the source. -/
theorem splitAt_head_ne_source (G : Digraph V) (v : V) (u : Option V) (i : Fin ((G.splitAt v).deg u)) :
    (G.splitAt v).head u i ≠ some v := by
  cases u with
  | none => exact i.elim0
  | some w =>
    show (if G.head w i = v then none else some (G.head w i)) ≠ some v
    split_ifs with h
    · simp
    · exact fun h' => h (Option.some.inj h')

/-- The edge from the source of `G.splitAt v` to `u` is counted as in `G'.splitAt v` (book line 5115, "send one particle
along each outgoing edge" for both mechanisms). -/
theorem splitAt_adj_source (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple)
    (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (v : V) (u : Option V) :
    (G.splitAt v).adj (some v) u = (G'.splitAt v).adj (some v) u := by
  have hinj : ∀ (H : Digraph V), H.IsSimple → Function.Injective ((H.splitAt v).head (some v)) :=
    fun H hH i j h => hH.2 v (Option.some.inj (by rwa [splitAt_head_source H hH, splitAt_head_source H hH] at h))
  refine adj_eq_of_adj_iff _ _ _ _ (hinj G hs) (hinj G' hs') ?_
  have key : ∀ (H : Digraph V), H.IsSimple → ((H.splitAt v).Adj (some v) u ↔ ∃ w, u = some w ∧ H.Adj v w) := by
    intro H hH
    constructor
    · rintro ⟨i, hi⟩
      rw [splitAt_head_source H hH] at hi
      exact ⟨_, hi.symm, i, rfl⟩
    · rintro ⟨w, rfl, i, hi⟩
      exact ⟨i, by rw [splitAt_head_source H hH, hi]⟩
  rw [key G hs, key G' hs']
  exact exists_congr fun w => and_congr_right fun _ => hadj v w

/-- The two values of a head in the split digraph determine the head in `G`. -/
theorem eq_of_split_eq (v a b : V) (hab : (if a = v then none else some a : Option V) = if b = v then none else some b) :
    a = b := by
  by_cases ha : a = v
  · by_cases hb : b = v
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd hab (by simp)
  · by_cases hb : b = v
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd hab (by simp)
    · rw [if_neg ha, if_neg hb] at hab
      exact Option.some.inj hab

/-- Where the mechanisms of `G` and `G'` agree, so do those of the split digraphs. -/
theorem mechAgree_splitAt (G G' : Digraph V) (v w : V) (h : MechAgree G G' w) :
    MechAgree (G.splitAt v) (G'.splitAt v) (some w) := by
  intro i j hij
  change (if G.head w i = v then none else some (G.head w i)) =
    (if G'.head w j = v then none else some (G'.head w j)) at hij
  show (if G.head w (finRotate _ i) = v then none else some (G.head w (finRotate _ i))) =
    (if G'.head w (finRotate _ j) = v then none else some (G'.head w (finRotate _ j)))
  rw [h i j (eq_of_split_eq v _ _ hij)]

/-- Lifted rotors pointing to the same neighbours correspond on the split digraphs. -/
theorem lift_corr (G G' : Digraph V) (v : V) {Z : Set (Option V)} (hZ : none ∈ Z) (ρ : G.RotorConfig (∅ : Set V))
    (ρ' : G'.RotorConfig (∅ : Set V)) (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u))
    (u : {u : Option V // u ∉ Z}) :
    (G.splitAt v).head u.1 (G.liftRotor v hZ ρ u) = (G'.splitAt v).head u.1 (G'.liftRotor v hZ ρ' u) := by
  obtain ⟨u, hu⟩ := u
  cases u with
  | none => exact absurd hZ hu
  | some w =>
    change (if G.head w (ρ ⟨w, by simp⟩) = v then none else some (G.head w (ρ ⟨w, by simp⟩))) =
      (if G'.head w (ρ' ⟨w, by simp⟩) = v then none else some (G'.head w (ρ' ⟨w, by simp⟩)))
    rw [hρ ⟨w, by simp⟩]

/-- One particle at the vertex `some w` of the split digraph is routed until it is absorbed (book lines 5109-5111, "Routing
the particles one at a time"): given a legal list from `s₀` that ends with all `N` particles at `none`, the route is
legal, ends at `none` (abelian property), and follows the walk in `G` from `w` up to its first visit to `x`, at a time
`n ≥ 1`, through non-absorbing vertices. The library's `startIndep_route`, for any absorbing set containing `none`. -/
theorem route_of_stable (G : Digraph V) (x : V) {Z : Set (Option V)} (hZ : none ∈ Z)
    (s₀ : (G.splitAt x).PRState Z) (lA ys : List {u : Option V // u ∉ Z}) (N : ℕ)
    (hlA : (G.splitAt x).IsLegalAct s₀ lA) (hA : ((G.splitAt x).actuateList s₀ lA).σ = Pi.single none N)
    (hys : (G.splitAt x).IsLegalAct s₀ ys) (ρ' : G.RotorConfig (∅ : Set V))
    (hρ : ((G.splitAt x).actuateList s₀ ys).ρ = G.liftRotor x hZ ρ') (w : V)
    (hw : 1 ≤ ((G.splitAt x).actuateList s₀ ys).σ (some w)) :
    ∃ n l, 1 ≤ n ∧ G.rotorWalk ρ' w n = x ∧ (∀ k < n, some (G.rotorWalk ρ' w k) ∉ Z) ∧
      (G.splitAt x).IsLegalAct s₀ (ys ++ l) ∧
      (G.splitAt x).actuateList s₀ (ys ++ l) =
        ⟨((G.splitAt x).actuateList s₀ ys).σ - Pi.single (some w) 1 + Pi.single none 1,
          G.liftRotor x hZ (G.walkStep^[n] (ρ', w)).1⟩ := by
  classical
  have hst : ((G.splitAt x).actuateList s₀ lA).IsStable := by
    intro u hu
    rw [hA, Pi.single_apply]
    split_ifs with h
    · subst h
      exact absurd hZ hu
    · rfl
  have hex : ∃ n, ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some w)).2 ∈ Z :=
    (G.splitAt x).exists_walkStep_mem_of_isStable s₀ lA ys hlA hst hys (some w) hw
  obtain ⟨n, hPn, hmin⟩ : ∃ n, ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some w)).2 ∈ Z ∧
      ∀ k < n, ((G.splitAt x).walkStep^[k] (((G.splitAt x).actuateList s₀ ys).ρ, some w)).2 ∉ Z :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨l, -, hl, hlst⟩ :=
    (G.splitAt x).exists_isLegalAct_walk_length ((G.splitAt x).actuateList s₀ ys) (some w) hw n hmin
  have hleg : (G.splitAt x).IsLegalAct s₀ (ys ++ l) := ((G.splitAt x).isLegalAct_append s₀ ys l).2 ⟨hys, hl⟩
  have hfull : (G.splitAt x).actuateList s₀ (ys ++ l) =
      (G.splitAt x).actuateList ((G.splitAt x).actuateList s₀ ys) l := (G.splitAt x).actuateList_append s₀ ys l
  have hzle : 1 ≤ ((G.splitAt x).actuateList s₀ (ys ++ l)).σ
      ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some w)).2 := by
    rw [hfull, hlst]
    dsimp only
    rw [Pi.add_apply, Pi.single_eq_same]
    omega
  have hzn : ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some w)).2 = none := by
    have h1 := (G.splitAt x).one_le_sigma_of_isLegalAct_of_isStable s₀ lA (ys ++ l) hlA hst hleg hPn hzle
    rw [hA] at h1
    by_contra hne
    rw [Pi.single_apply, if_neg hne] at h1
    omega
  have hρ' : ∀ k < n, ((G.splitAt x).walkStep^[k] (G.liftRotor x hZ ρ', some w)).2 ∉ Z := by
    intro k hk
    have h := hmin k hk
    rw [hρ] at h
    exact h
  have hnone : ((G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ', some w)).2 = none := by
    rw [← hρ]
    exact hzn
  obtain ⟨h1n, hwx, hfirst, hstate⟩ := G.walkStep_splitAt_first_absorb x hZ ρ' w n hρ' hnone
  have hB : ((G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ', some w)).1 =
      G.liftRotor x hZ (G.walkStep^[n] (ρ', w)).1 := congrArg Prod.fst hstate
  -- the walk in `G` before time `n` stays at non-absorbing vertices
  have hnot : ∀ k < n, some (G.rotorWalk ρ' w k) ∉ Z := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk
      have he := G.walkStep_splitAt x hZ ρ' w k (fun j h1 h2 => hfirst j h1 (by omega))
        (fun j hj => ihk j hj (by omega))
      have h := hρ' k hk
      rw [he] at h
      exact h
  refine ⟨n, l, h1n, hwx, hnot, hleg, ?_⟩
  rw [hfull, hlst, hzn, hρ, hB]

/-- The `N` particles at the source, routed one at a time (book lines 5109-5111): after `k ≤ N` routes the walk in `G`
from `x` is back at `x` at a time `t ≥ k`, has stayed at non-absorbing vertices, and the state has the rotors of the
walk at time `t`, `N - k` particles at the source and `k` at `none`. -/
theorem routes_claim (G : Digraph V) (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (hxZ : some x ∉ Z)
    (ρ : G.RotorConfig (∅ : Set V)) (N : ℕ) (lB : List {u : Option V // u ∉ Z})
    (hlB : (G.splitAt x).IsLegalAct ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ lB)
    (hB : ((G.splitAt x).actuateList ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ lB).σ = Pi.single none N) :
    ∀ k ≤ N, ∃ ys t, (G.splitAt x).IsLegalAct ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ ys ∧
      G.rotorWalk ρ x t = x ∧ k ≤ t ∧ (∀ j ≤ t, some (G.rotorWalk ρ x j) ∉ Z) ∧
      ((G.splitAt x).actuateList ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ ys).ρ =
        G.liftRotor x hZ (G.walkStep^[t] (ρ, x)).1 ∧
      ((G.splitAt x).actuateList ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ ys).σ =
        Pi.single (some x) (N - k) + Pi.single none k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], 0, trivial, rfl, le_rfl, fun j hj => ?_, rfl, ?_⟩
    · rw [Nat.le_zero.1 hj]
      exact hxZ
    · show (Pi.single (some x) N : Option V → ℕ) = _
      simp
  | succ k ih =>
    intro hk
    obtain ⟨ys, t, hys, hwt, hkt, hnt, hρt, hσt⟩ := ih (by omega)
    have hsrc : 1 ≤ ((G.splitAt x).actuateList ⟨Pi.single (some x) N, G.liftRotor x hZ ρ⟩ ys).σ (some x) := by
      rw [hσt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Option.some_ne_none x)]
      omega
    obtain ⟨n, l, hn1, hwx, hnot, hleg, hst⟩ :=
      route_of_stable G x hZ _ lB ys N hlB hB hys (G.walkStep^[t] (ρ, x)).1 hρt x hsrc
    have hshift : ∀ j, G.rotorWalk ρ x (t + j) = G.rotorWalk (G.walkStep^[t] (ρ, x)).1 x j := by
      intro j
      rw [G.rotorWalk_add ρ x t j, hwt]
    refine ⟨ys ++ l, t + n, hleg, by rw [hshift]; exact hwx, by omega, fun j hj => ?_, ?_, ?_⟩
    · by_cases hjt : j ≤ t
      · exact hnt j hjt
      · by_cases hjn : j = t + n
        · rw [hjn, hshift, hwx]
          exact hxZ
        · have h := hnot (j - t) (by omega)
          rwa [← hshift, show t + (j - t) = j by omega] at h
    · rw [hst]
      exact congrArg (G.liftRotor x hZ) (G.orderA_iterate_eq ρ x t n hwt).symm
    · rw [hst]
      dsimp only
      rw [hσt]
      funext u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      rcases u with _ | u
      · simp
      · by_cases hu : u = x
        · subst hu
          simp only [if_true, reduceCtorEq, if_false]
          omega
        · simp [hu]

/-- A vertex not visited by the walk before time `t` keeps its initial rotor. -/
theorem rotor_of_not_visited (G : Digraph V) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (t : ℕ)
    (w : {w : V // w ∉ (∅ : Set V)}) (hw : ∀ j < t, G.rotorWalk ρ x j ≠ w.1) : (G.walkStep^[t] (ρ, x)).1 w = ρ w := by
  obtain ⟨w, hw0⟩ := w
  rw [G.rotor_formula ρ x t w hw0]
  have h0 : Nat.count (fun j => G.rotorWalk ρ x j = w) t = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj => hw j (Finset.mem_range.1 hj)
  rw [h0]
  rfl

/-- A state of the split digraph whose particles are all at `none` is stable. -/
theorem isStable_of_sigma (G : Digraph V) (x : V) {Z : Set (Option V)} (hZ : none ∈ Z) (N : ℕ)
    (s : (G.splitAt x).PRState Z) (hs : s.σ = Pi.single (some x) (N - N) + Pi.single none N) : s.IsStable := by
  intro u hu
  have hne : u ≠ none := fun h => hu (h ▸ hZ)
  rw [hs]
  simp [hne]

/-- FILL (`chapter-solutions.tex` lines 5114-5117: "Under either mechanism
these $\deg(v)$ actuations send one particle along each outgoing edge and return the rotor of the source to its initial
position. After these actuations, the two experiments have identical particle-and-rotor states"; part of
`block_core`): after the source `some v` of the split digraphs is actuated `deg(v)` times in both experiments, one
particle has gone along each edge out of `v` and the rotor of the source is back, so the two states correspond
(`PRCorr`). -/
theorem prCorr_after_source_turns (G G' : Digraph V) (hs : G.IsSimple)
    (hs' : G'.IsSimple) (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (v : V) {Z : Set (Option V)} (hZ : none ∈ Z)
    (hvZ : some v ∉ Z) (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V))
    (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u)) (s₀ : (G.splitAt v).PRState Z)
    (hs₀ : s₀ = ⟨Pi.single (some v) (G.deg v), G.liftRotor v hZ ρ⟩) (s₀' : (G'.splitAt v).PRState Z)
    (hs₀' : s₀' = ⟨Pi.single (some v) (G.deg v), G'.liftRotor v hZ ρ'⟩) :
    PRCorr (G.splitAt v) (G'.splitAt v)
      ((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) (⟨some v, hvZ⟩ : {u : Option V // u ∉ Z})))
      ((G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) (⟨some v, hvZ⟩ : {u : Option V // u ∉ Z}))) := by
  have hdeg : G'.deg v = G.deg v := deg_eq_of_adj_iff G G' hs hs' hadj v
  set src : {u : Option V // u ∉ Z} := ⟨some v, hvZ⟩ with hsrc
  have hσ0 : s₀.σ (some v) = G.deg v := by rw [hs₀]; simp
  have hσ0' : s₀'.σ (some v) = G.deg v := by rw [hs₀']; simp
  refine ⟨funext fun u => ?_, fun u => ?_⟩
  · have hG := (G.splitAt v).actuateList_replicate_deg_σ s₀ src hσ0.ge u
    have hG' := (G'.splitAt v).actuateList_replicate_deg_σ s₀' src
      (by show G'.deg v ≤ s₀'.σ (some v); rw [hσ0', hdeg]) u
    have h0 : s₀.σ u = s₀'.σ u := by rw [hs₀, hs₀']
    have ha := splitAt_adj_source G G' hs hs' hadj v u
    have hG2 : (((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src)).σ u : ℤ) =
        s₀.σ u - (if u = some v then (G.deg v : ℤ) else 0) + ((G.splitAt v).adj (some v) u : ℤ) := hG
    have hG2' : (((G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) src)).σ u : ℤ) =
        s₀'.σ u - (if u = some v then (G'.deg v : ℤ) else 0) + ((G'.splitAt v).adj (some v) u : ℤ) := hG'
    have hdegZ : (G'.deg v : ℤ) = G.deg v := by rw [hdeg]
    split_ifs at hG2 hG2' <;> omega
  · have hR : ((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src)).ρ = s₀.ρ :=
      (G.splitAt v).actuateList_replicate_deg_ρ s₀ src
    have hR' : ((G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) src)).ρ = s₀'.ρ :=
      (G'.splitAt v).actuateList_replicate_deg_ρ s₀' src
    rw [hR, hR', hs₀, hs₀']
    exact lift_corr G G' v hZ ρ ρ' hρ u

/-- The comparison of the two experiments (book lines 5103-5121), given a legal list `lA` of the experiment under `π`
that ends with the `deg v` particles at `none` (lines 5109-5111). Under `π̃` the walk from `v` also returns to `v`, and the
rotors of the two walks at these return times point to the same neighbours (line 5120, "both mechanisms leave the same
rotor configuration").

DIFFERENCE OF FORM (E-009): l.abelian-rotor applied in its library form,
which needs no finite vertex set; the book's implicit restriction to a finite digraph is not made. -/
theorem block_core (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple) (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b)
    (v : V) (hag : ∀ w, w ≠ v → MechAgree G G' w) {Z : Set (Option V)} (hZ : none ∈ Z) (hvZ : some v ∉ Z)
    (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V)) (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u))
    (lA : List {u : Option V // u ∉ Z})
    (hlA : (G.splitAt v).IsLegalAct ⟨Pi.single (some v) (G.deg v), G.liftRotor v hZ ρ⟩ lA)
    (hA : ((G.splitAt v).actuateList ⟨Pi.single (some v) (G.deg v), G.liftRotor v hZ ρ⟩ lA).σ =
      Pi.single none (G.deg v)) :
    ∃ T T', G.rotorWalk ρ v T = v ∧ G'.rotorWalk ρ' v T' = v ∧ 1 ≤ T' ∧
      ∀ u, G.head u.1 ((G.walkStep^[T] (ρ, v)).1 u) = G'.head u.1 ((G'.walkStep^[T'] (ρ', v)).1 u) := by
  have hN : 1 ≤ G.deg v := Fin.pos (ρ ⟨v, by simp⟩)
  have hdeg : G'.deg v = G.deg v := deg_eq_of_adj_iff G G' hs hs' hadj v
  let src : {u : Option V // u ∉ Z} := ⟨some v, hvZ⟩
  -- the experiment under `π`: `lA`, and the `deg v` routes one at a time
  obtain ⟨ysG, tG, hysG, hwG, -, hnG, hρG, hσG⟩ := routes_claim G v hZ hvZ ρ (G.deg v) lA hlA hA (G.deg v) le_rfl
  obtain ⟨s₀, hs₀⟩ : ∃ s : (G.splitAt v).PRState Z, s = ⟨Pi.single (some v) (G.deg v), G.liftRotor v hZ ρ⟩ :=
    ⟨_, rfl⟩
  obtain ⟨s₀', hs₀'⟩ : ∃ s : (G'.splitAt v).PRState Z, s = ⟨Pi.single (some v) (G.deg v), G'.liftRotor v hZ ρ'⟩ :=
    ⟨_, rfl⟩
  rw [← hs₀] at hlA hA hysG hρG hσG
  have hstA : ((G.splitAt v).actuateList s₀ lA).IsStable :=
    isStable_of_sigma G v hZ (G.deg v) _ (by rw [hA, Nat.sub_self, Pi.single_zero, zero_add])
  -- line 5113: "we may actuate the source `deg(v)` times before routing the particles"
  have hσ0 : s₀.σ (some v) = G.deg v := by rw [hs₀]; simp
  have hl₁ : (G.splitAt v).IsLegalAct s₀ (List.replicate (G.deg v) src) :=
    (G.splitAt v).isLegalAct_replicate_of_le s₀ src (G.deg v) hσ0.ge
  obtain ⟨l₂, hleg12, hst12⟩ := (G.splitAt v).exists_isLegalAct_append_isStable s₀ lA _ hlA hstA hl₁
  have hl₂ := (((G.splitAt v).isLegalAct_append s₀ _ l₂).1 hleg12).2
  have hAB : (G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src ++ l₂) = (G.splitAt v).actuateList s₀ lA :=
    (G.splitAt v).actuateList_eq_of_isStable s₀ _ lA hleg12 hlA hst12 hstA
  -- lines 5114-5116: after the full turn the source is empty, one particle went along each edge
  have hσ₁ : ((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src)).σ (some v) = 0 := by
    have h := (G.splitAt v).actuateList_replicate_deg_σ s₀ src hσ0.ge (some v)
    rw [if_pos rfl, G.startIndep_adj_self v] at h
    have h' : (((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src)).σ (some v) : ℤ) =
        (s₀.σ (some v) : ℤ) - (G.deg v : ℤ) + ((0 : ℕ) : ℤ) := h
    omega
  have hσ0' : s₀'.σ (some v) = G.deg v := by rw [hs₀']; simp
  have hl₁' : (G'.splitAt v).IsLegalAct s₀' (List.replicate (G'.deg v) src) :=
    (G'.splitAt v).isLegalAct_replicate_of_le s₀' src (G'.deg v) (by show G'.deg v ≤ s₀'.σ (some v); rw [hσ0', hdeg])
  -- FILL: after the full turns the two states correspond (line 5117, "identical particle-and-rotor states")
  have hcorr₁ : PRCorr (G.splitAt v) (G'.splitAt v) ((G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src))
      ((G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) src)) :=
    prCorr_after_source_turns G G' hs hs' hadj v hZ hvZ ρ ρ' hρ s₀ hs₀ s₀' hs₀'
  -- line 5118: the vertices that can still actuate are those where the mechanisms agree
  have hsrc : src ∉ l₂ := (not_mem_of_sigma_zero (G.splitAt v) src (fun u i => splitAt_head_ne_source G v u i) l₂ _
    hσ₁ hl₂).1
  have hagl : ∀ u ∈ l₂, MechAgree (G.splitAt v) (G'.splitAt v) u.1 := by
    intro u hu
    obtain ⟨u, huZ⟩ := u
    cases u with
    | none => exact absurd hZ huZ
    | some w =>
      have hw : w ≠ v := by
        rintro rfl
        exact hsrc hu
      exact mechAgree_splitAt G G' v w (hag w hw)
  -- FILL (simulation lemma): the experiment under `π̃` follows the same actuations
  obtain ⟨hlegiff, hcorrEnd⟩ := prCorr_actuateList l₂ hagl _ _ hcorr₁
  have hlB : (G'.splitAt v).IsLegalAct s₀' (List.replicate (G'.deg v) src ++ l₂) :=
    ((G'.splitAt v).isLegalAct_append s₀' _ l₂).2 ⟨hl₁', hlegiff.1 hl₂⟩
  have hB : ((G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) src ++ l₂)).σ = Pi.single none (G.deg v) := by
    rw [(G'.splitAt v).actuateList_append, ← hcorrEnd.1, ← (G.splitAt v).actuateList_append, hAB, hA]
  -- line 5119: all `deg(v)` particles return under `π̃`; route them one at a time
  rw [hs₀'] at hlB hB
  obtain ⟨ysG', tG', hysG', hwG', hkG', hnG', hρG', hσG'⟩ :=
    routes_claim G' v hZ hvZ ρ' (G.deg v) _ hlB hB (G.deg v) le_rfl
  rw [← hs₀'] at hlB hB hysG' hρG' hσG'
  have eG : (G.splitAt v).actuateList s₀ ysG = (G.splitAt v).actuateList s₀ (List.replicate (G.deg v) src ++ l₂) :=
    (G.splitAt v).actuateList_eq_of_isStable s₀ _ _ hysG hleg12 (isStable_of_sigma G v hZ _ _ hσG) hst12
  have eG' : (G'.splitAt v).actuateList s₀' ysG' =
      (G'.splitAt v).actuateList s₀' (List.replicate (G'.deg v) src ++ l₂) :=
    (G'.splitAt v).actuateList_eq_of_isStable s₀' _ _ hysG' hlB (isStable_of_sigma G' v hZ _ _ hσG')
      (isStable_of_sigma G' v hZ (G.deg v) _ (by rw [hB, Nat.sub_self, Pi.single_zero, zero_add]))
  have hfinal : ∀ u, (G.splitAt v).head u.1 (G.liftRotor v hZ (G.walkStep^[tG] (ρ, v)).1 u) =
      (G'.splitAt v).head u.1 (G'.liftRotor v hZ (G'.walkStep^[tG'] (ρ', v)).1 u) := by
    rw [← hρG, ← hρG', eG, eG', (G.splitAt v).actuateList_append, (G'.splitAt v).actuateList_append]
    exact hcorrEnd.2
  -- line 5120: the same rotor configuration: at absorbing vertices nothing moved, elsewhere `hfinal`
  refine ⟨tG, tG', hwG, hwG', by omega, fun w => ?_⟩
  obtain ⟨w, hw0⟩ := w
  by_cases hwZ : some w ∈ Z
  · have hnv : ∀ (H : Digraph V) (r : H.RotorConfig (∅ : Set V)) (t : ℕ), (∀ j ≤ t, some (H.rotorWalk r v j) ∉ Z) →
        ∀ j < t, H.rotorWalk r v j ≠ w := fun H r t hn j hj he => hn j hj.le (he ▸ hwZ)
    rw [rotor_of_not_visited G ρ v tG ⟨w, hw0⟩ (hnv G ρ tG hnG),
      rotor_of_not_visited G' ρ' v tG' ⟨w, hw0⟩ (hnv G' ρ' tG' hnG')]
    exact hρ ⟨w, hw0⟩
  · have h := hfinal ⟨some w, hwZ⟩
    change (if G.head w ((G.walkStep^[tG] (ρ, v)).1 ⟨w, hw0⟩) = v then none
        else some (G.head w ((G.walkStep^[tG] (ρ, v)).1 ⟨w, hw0⟩))) =
      (if G'.head w ((G'.walkStep^[tG'] (ρ', v)).1 ⟨w, hw0⟩) = v then none
        else some (G'.head w ((G'.walkStep^[tG'] (ρ', v)).1 ⟨w, hw0⟩))) at h
    exact eq_of_split_eq v _ _ h

/-- Book lines 5102-5121 for one vertex `v` where the mechanisms differ: from a recurrent walk of `π` from `v`, the
experiments with `deg v` particles at the source of the split digraphs (`S` = the vertices visited by the first
`deg v` returns, `splitAbsorbing S`; `exists_orderA` for lines 5103-5111) give one block of returns of `π̃`. -/
theorem block (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple) (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b)
    (hc : G.IsStronglyConnected) (v : V) (hag : ∀ w, w ≠ v → MechAgree G G' w) (ρ : G.RotorConfig (∅ : Set V))
    (ρ' : G'.RotorConfig (∅ : Set V)) (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u))
    (hrec : G.IsRecurrentWalk ρ v) :
    ∃ T T', G.rotorWalk ρ v T = v ∧ G'.rotorWalk ρ' v T' = v ∧ 1 ≤ T' ∧
      ∀ u, G.head u.1 ((G.walkStep^[T] (ρ, v)).1 u) = G'.head u.1 ((G'.walkStep^[T'] (ρ', v)).1 u) := by
  have hN : 1 ≤ G.deg v := Fin.pos (ρ ⟨v, by simp⟩)
  obtain ⟨T₀, hT, hTx⟩ := G.exists_time_of_returns hc ρ v hrec (G.deg v) hN
  obtain ⟨lA, hlA, hA⟩ := G.exists_orderA ρ v (G.deg v) T₀ hT hTx hN
  have hvS : v ∈ G.rotorRange ρ v T₀ := ⟨0, Nat.zero_le _, rfl⟩
  exact block_core G G' hs hs' hadj v hag (G.none_mem_splitAbsorbing _)
    (G.orderA_some_not_mem _ v hvS) ρ ρ' hρ lA hlA hA

/-- The walk after a return to its start is recurrent if the walk is. -/
theorem isRecurrentWalk_shift (G : Digraph V) (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (v : V)
    (hrec : G.IsRecurrentWalk ρ v) (T : ℕ) (hw : G.rotorWalk ρ v T = v) :
    G.IsRecurrentWalk (G.walkStep^[T] (ρ, v)).1 v := by
  unfold IsRecurrentWalk
  refine ⟨v, fun hfin => G.infinite_visits_of_isRecurrentWalk hc ρ v hrec v ?_⟩
  refine ((Set.finite_Iio T).union (hfin.image (T + ·))).subset ?_
  intro n hn
  by_cases hnT : n < T
  · exact Or.inl hnT
  · have h1 : n - T ∈ {k | G.rotorWalk (G.walkStep^[T] (ρ, v)).1 v k = v} := by
      show G.rotorWalk (G.walkStep^[T] (ρ, v)).1 v (n - T) = v
      rw [G.orderA_shift ρ v T (n - T) hw, show T + (n - T) = n by omega]
      exact hn
    exact Or.inr ((Set.mem_image _ _ _).2 ⟨n - T, h1, show T + (n - T) = n by omega⟩)

/-- Book lines 5121-5122: repeating the comparison in blocks of `deg(v)` returns, the walk of `π̃` from `v` returns to `v`
at least `m` times, for every `m`. -/
theorem returns_unbounded (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple)
    (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (hc : G.IsStronglyConnected) (v : V) (hag : ∀ w, w ≠ v → MechAgree G G' w)
    (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V)) (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u))
    (hrec : G.IsRecurrentWalk ρ v) :
    ∀ m, ∃ T T', G.rotorWalk ρ v T = v ∧ G'.rotorWalk ρ' v T' = v ∧
      m ≤ Nat.count (fun t => G'.rotorWalk ρ' v t = v) T' ∧
      ∀ u, G.head u.1 ((G.walkStep^[T] (ρ, v)).1 u) = G'.head u.1 ((G'.walkStep^[T'] (ρ', v)).1 u) := by
  intro m
  induction m with
  | zero => exact ⟨0, 0, rfl, rfl, Nat.zero_le _, hρ⟩
  | succ m ih =>
    obtain ⟨T, T', hw, hw', hcnt, hcorr⟩ := ih
    obtain ⟨t, t', hwt, hwt', ht1, hcorr2⟩ := block G G' hs hs' hadj hc v hag _ _ hcorr
      (isRecurrentWalk_shift G hc ρ v hrec T hw)
    refine ⟨T + t, T' + t', ?_, ?_, ?_, ?_⟩
    · rw [G.rotorWalk_add ρ v T t, hw]
      exact hwt
    · rw [G'.rotorWalk_add ρ' v T' t', hw']
      exact hwt'
    · have hmono := Nat.count_monotone (fun s => G'.rotorWalk ρ' v s = v) (show T' + 1 ≤ T' + t' by omega)
      have hsucc := (Nat.count_succ_eq_succ_count_iff (p := fun s => G'.rotorWalk ρ' v s = v)).2 hw'
      omega
    · intro u
      rw [G.orderA_iterate_eq ρ v T t hw, G'.orderA_iterate_eq ρ' v T' t' hw']
      exact hcorr2 u

/-- `x.fin.rotormechanism.differ` for mechanisms that differ only at `v` (book lines 5102-5124). FILL: recurrence from
`x` gives recurrence from `v` under `π` (`l.rotor-recurrence-start-independent`, used without citation at line 5105,
"finite by recurrence"); the last step from `v` back to `x` is the printed use of the same lemma (line 5123). -/
theorem isRecurrentWalk_of_mechAgree_off (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple)
    (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (hc : G.IsStronglyConnected) (v : V) (hag : ∀ w, w ≠ v → MechAgree G G' w)
    (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V)) (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u))
    (x : V) (hx : G.IsRecurrentWalk ρ x) : G'.IsRecurrentWalk ρ' x := by
  have hv := G.isRecurrentWalk_of_isStronglyConnected hc ρ x v hx
  have hv' : G'.IsRecurrentWalk ρ' v := by
    unfold IsRecurrentWalk
    refine ⟨v, fun hfin => ?_⟩
    obtain ⟨T, T', -, -, hcnt, -⟩ := returns_unbounded G G' hs hs' hadj hc v hag ρ ρ' hρ hv (hfin.toFinset.card + 1)
    have hle := Nat.count_le_card hfin T'
    omega
  exact G'.isRecurrentWalk_of_isStronglyConnected (isStronglyConnected_of_adj_iff G G' hadj hc) ρ' v x hv'

end LaplacianGrowth.ExercisesRecurrence
