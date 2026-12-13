import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.SymmetricEulerian

/-!
# Reflecting boundaries (`l.reflecting-boundary-return`, `p.reflecting-boundary-one-step`)

`chapter-rotor-basic.tex`, lines 742-784.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The walk restarted at time `t` is the rotor walk from the configuration at time `t`. -/
theorem rotorWalk_add (ρ : G.RotorConfig (∅ : Set V)) (x : V) (t k : ℕ) :
    G.rotorWalk ρ x (t + k) = G.rotorWalk (G.walkStep^[t] (ρ, x)).1 (G.rotorWalk ρ x t) k := by
  show (G.walkStep^[t + k] (ρ, x)).2 = (G.walkStep^[k] (G.walkStep^[t] (ρ, x))).2
  rw [Nat.add_comm t k, Function.iterate_add_apply]

/-- Consecutive positions of the walk are adjacent. -/
theorem adj_rotorWalk (ρ : G.RotorConfig (∅ : Set V)) (x : V) (k : ℕ) :
    G.Adj (G.rotorWalk ρ x k) (G.rotorWalk ρ x (k + 1)) :=
  ⟨(G.rotorEdge ρ x k).2, G.head_rotorEdge ρ x k⟩

omit [DecidableEq V] in
/-- In a simple digraph, two out-edges with the same tail and the same head are equal. -/
theorem sigma_eq_of_head (hs : G.IsSimple) (p q : (u : V) × Fin (G.deg u))
    (hfst : p.1 = q.1) (hhead : G.head p.1 p.2 = G.head q.1 q.2) : p = q := by
  obtain ⟨u, i⟩ := p
  obtain ⟨v, j⟩ := q
  dsimp only at hfst hhead
  subst hfst
  rw [hs.2 u hhead]

/-- Two steps of the walk from the same vertex to the same vertex use the same directed edge. -/
theorem rotorEdge_eq_of_walk (hs : G.IsSimple) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (k k' : ℕ)
    (h1 : G.rotorWalk ρ x k = G.rotorWalk ρ x k') (h2 : G.rotorWalk ρ x (k + 1) = G.rotorWalk ρ x (k' + 1)) :
    G.rotorEdge ρ x k = G.rotorEdge ρ x k' :=
  G.sigma_eq_of_head hs (G.rotorEdge ρ x k) (G.rotorEdge ρ x k') h1
    ((G.head_rotorEdge ρ x k).trans (h2.trans (G.head_rotorEdge ρ x k').symm))

/-- A repeated directed edge gives a return to `x` no later than the repeat. -/
theorem exists_return_of_repeat (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (m n : ℕ)
    (hmn : m < n) (h : G.rotorEdge ρ x m = G.rotorEdge ρ x n) :
    ∃ n0, 1 ≤ n0 ∧ n0 ≤ n ∧ G.rotorWalk ρ x n0 = x := by
  classical
  have hex : ∃ k, ∃ m' < k, G.rotorEdge ρ x m' = G.rotorEdge ρ x k := ⟨n, m, hmn, h⟩
  obtain ⟨m0, hm0, h0⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ n := Nat.find_min' hex ⟨m, hmn, h⟩
  have hfirst : ∀ n' < Nat.find hex, ∀ m' < n', G.rotorEdge ρ x m' ≠ G.rotorEdge ρ x n' := by
    intro n' hn' m' hm' heq
    exact Nat.find_min hex hn' ⟨m', hm', heq⟩
  exact ⟨Nat.find hex, by omega, hle,
    G.rotorEdge_fst_eq_of_first_repeat hE ρ x m0 (Nat.find hex) hm0 h0 hfirst⟩

/-- Counting visits: a predicate that fails before `n` has count `0` up to `n`. -/
theorem count_eq_zero_of_forall (p : ℕ → Prop) [DecidablePred p] :
    ∀ n, (∀ j < n, ¬ p j) → Nat.count p n = 0 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Nat.count_succ, ih (fun j hj => h j (by omega)), if_neg (h n (by omega))]

/-- Before the first step from `∂S` to `V ∖ S`, the walk stays in `S ∪ ∂S`. -/
theorem walk_mem_of_no_bad (S : Set V) (x : V) (hx : x ∈ S) (ρ : G.RotorConfig (∅ : Set V)) (N : ℕ)
    (h : ∀ m < N, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S)) :
    ∀ m ≤ N, G.rotorWalk ρ x m ∈ S ∨ G.rotorWalk ρ x m ∈ G.outerBoundary S := by
  intro m
  induction m with
  | zero =>
    intro _
    exact Or.inl hx
  | succ m ih =>
    intro hm
    have hnb := h m (by omega)
    rcases ih (by omega) with hS | hB
    · by_cases hz : G.rotorWalk ρ x (m + 1) ∈ S
      · exact Or.inl hz
      · exact Or.inr ⟨hz, G.rotorWalk ρ x m, hS, G.adj_rotorWalk ρ x m⟩
    · left
      by_contra hz
      exact hnb ⟨hB, hz⟩

open Classical in
/-- A reflecting boundary forces at least as many visits as neighbours in `S`: the departures of the first `M`
visits reach all of them, unless the rotor has already gone around, in which case the degree bounds it. -/
theorem card_nbrs_le (S : Set V) (hS : S.Finite) (ρ : G.RotorConfig (∅ : Set V))
    (hR : G.HasReflectingBoundary S ρ) (y : V) (hy : y ∈ G.outerBoundary S) (M : ℕ)
    (hout : G.head y ((finRotate (G.deg y))^[M + 1] (ρ ⟨y, by simp⟩)) ∉ S) :
    (hS.toFinset.filter (fun w => G.Adj y w)).card ≤ M := by
  classical
  by_cases hk : M + 1 ≤ G.deg y
  · have hsub : hS.toFinset.filter (fun w => G.Adj y w) ⊆
        (Finset.Icc 1 M).image (fun j => G.head y ((finRotate (G.deg y))^[j] (ρ ⟨y, by simp⟩))) := by
      intro w hw
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      obtain ⟨j, hj1, hjk, hjw⟩ := hR y hy (M + 1) (by omega) hk hout w hw.1 hw.2
      exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, by omega⟩, hjw⟩
    calc (hS.toFinset.filter (fun w => G.Adj y w)).card
        ≤ ((Finset.Icc 1 M).image (fun j => G.head y ((finRotate (G.deg y))^[j] (ρ ⟨y, by simp⟩)))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 M).card := Finset.card_image_le
      _ ≤ M := by rw [Nat.card_Icc]; omega
  · have hsub : hS.toFinset.filter (fun w => G.Adj y w) ⊆
        Finset.univ.image (fun i : Fin (G.deg y) => G.head y i) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨i, hi⟩ := hw.2
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    calc (hS.toFinset.filter (fun w => G.Adj y w)).card
        ≤ (Finset.univ.image (fun i : Fin (G.deg y) => G.head y i)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (G.deg y))).card := Finset.card_image_le
      _ ≤ M := by rw [Finset.card_univ, Fintype.card_fin]; omega

omit [DecidableEq V] in
/-- A reflecting boundary for the rotors `ρ` is one for any rotors `ρ'` agreeing with `ρ` on `∂S`. -/
theorem hasReflectingBoundary_of_eq (S : Set V) (ρ ρ' : G.RotorConfig (∅ : Set V))
    (h : ∀ y ∈ G.outerBoundary S, ρ' ⟨y, by simp⟩ = ρ ⟨y, by simp⟩) (hR : G.HasReflectingBoundary S ρ) :
    G.HasReflectingBoundary S ρ' := by
  intro y hy k hk1 hkd hout w hw hadj
  rw [h y hy] at hout ⊢
  exact hR y hy k hk1 hkd hout w hw hadj

omit [DecidableEq V] in
/-- The outer boundary of a finite set is finite. -/
theorem outerBoundary_finite (S : Set V) (hS : S.Finite) : (G.outerBoundary S).Finite := by
  refine (hS.biUnion fun x _ => Set.finite_range (G.head x)).subset ?_
  rintro y ⟨-, x, hx, i, hi⟩
  exact Set.mem_biUnion hx ⟨i, hi⟩

/-- `l.reflecting-boundary-return`, library form (65beea4 statement lines 742-750, proof lines 753-762). Proof as printed.
The first step from `∂S` to `V ∖ S`, from `y` at time `t`, is taken with `Nat.find` (lines 753-754). Since `S` has a
reflecting boundary, the departures of `y` before this one reached every neighbour of `y` in `S` (lines 754-755), so
there are at most `M` such neighbours, where `M + 1` is the number of departures of `y` up to time `t` (`card_nbrs_le`).
By minimality of `t` the walk stayed in `S ∪ ∂S` (`walk_mem_of_no_bad`), so `y ∉ S` received the particle only from
neighbours in `S`, `M + 1` times, and did not start the walk (lines 756-758). Pigeonhole gives a neighbour that sent the
particle twice, and `l.first-repeated-edge` (`exists_return_of_repeat`) gives a return to `x` before time `t` (lines
758-760). If no such step occurs, the walk stays in the finite set `S ∪ ∂S`, so it repeats a directed edge, and
`l.first-repeated-edge` again gives a return (lines 760-762). FILL (`exists_return_of_repeat`): `l.first-repeated-edge`
concerns the first repeated edge, which `Nat.find` selects from the repeated edge that the printed proof provides. -/
theorem exists_return_of_hasReflectingBoundary (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (ρ : G.RotorConfig (∅ : Set V)) (S : Set V) (hS : S.Finite) (hR : G.HasReflectingBoundary S ρ) (x : V)
    (hx : x ∈ S) (_hdeg : 1 ≤ G.deg x) :
    ∃ n, 1 ≤ n ∧ G.rotorWalk ρ x n = x ∧
      ∀ m < n, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S) := by
  classical
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  by_cases hbad : ∃ t, G.rotorWalk ρ x t ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (t + 1) ∉ S
  · obtain ⟨t, ht, hmin⟩ : ∃ t, (G.rotorWalk ρ x t ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (t + 1) ∉ S) ∧
        ∀ m < t, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S) :=
      ⟨Nat.find hbad, Nat.find_spec hbad, fun m hm => Nat.find_min hbad hm⟩
    obtain ⟨hyB, hzS⟩ := ht
    have hnb := G.walk_mem_of_no_bad S x hx ρ t hmin
    set y := G.rotorWalk ρ x t with hy
    have hyS' : y ∉ S := hyB.1
    have hy0 : y ∉ (∅ : Set V) := by simp
    obtain ⟨M, hM⟩ : ∃ M, Nat.count (fun j => G.rotorWalk ρ x j = y) t = M := ⟨_, rfl⟩
    have hcount1 : Nat.count (fun j => G.rotorWalk ρ x j = y) (t + 1) = M + 1 := by
      rw [Nat.count_succ, hM]
      simp [hy]
    have hp0 : G.rotorWalk ρ x 0 ≠ y := by
      intro h0
      apply hyS'
      rw [← h0]
      exact hx
    have hsucc : Nat.count (fun k => G.rotorWalk ρ x (k + 1) = y) t = M + 1 := by
      rw [← hcount1, Nat.count_succ']
      simp [hp0]
    -- the departure at time `t` is the `(M+1)`-st departure from `y`
    have hz : G.head y ((G.walkStep^[t + 1] (ρ, x)).1 ⟨y, hy0⟩) = G.rotorWalk ρ x (t + 1) :=
      G.head_rotorEdge ρ x t
    rw [G.rotor_formula ρ x (t + 1) y hy0, hcount1] at hz
    have hout : G.head y ((finRotate (G.deg y))^[M + 1] (ρ ⟨y, hy0⟩)) ∉ S := by
      rw [hz]
      exact hzS
    obtain ⟨Nb, hNb⟩ : ∃ Nb : Finset V, Nb = hS.toFinset.filter (fun w => G.Adj y w) := ⟨_, rfl⟩
    have hNb_card : Nb.card ≤ M := by
      rw [hNb]
      exact G.card_nbrs_le S hS ρ hR y hyB M hout
    obtain ⟨P, hP⟩ : ∃ P : Finset ℕ,
        P = Finset.filter (fun k => G.rotorWalk ρ x (k + 1) = y) (Finset.range t) := ⟨_, rfl⟩
    have hPcard : P.card = M + 1 := by
      rw [hP]
      rw [Nat.count_eq_card_filter_range] at hsucc
      exact hsucc
    have hlt : Nb.card < P.card := by
      rw [hPcard]
      omega
    have hmaps : Set.MapsTo (fun a => G.rotorWalk ρ x a) (P : Set ℕ) (Nb : Set V) := by
      intro a ha
      simp only [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_range] at ha
      simp only [Finset.mem_coe, hNb, Finset.mem_filter, Set.Finite.mem_toFinset]
      obtain ⟨hat, hay⟩ := ha
      have hwS' : G.rotorWalk ρ x a ∈ S := by
        rcases hnb a hat.le with h | h
        · exact h
        · exact (hmin a hat ⟨h, by rw [hay]; exact hyS'⟩).elim
      refine ⟨hwS', ?_⟩
      have hadj := G.adj_rotorWalk ρ x a
      rw [hay] at hadj
      exact (hsym _ _).1 hadj
    obtain ⟨k, hk, k', hk', hne, hkk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    simp only [hP, Finset.mem_filter, Finset.mem_range] at hk hk'
    obtain ⟨hkt, hk2⟩ := hk
    obtain ⟨hk't, hk2'⟩ := hk'
    have hedge := G.rotorEdge_eq_of_walk hs ρ x k k' hkk (hk2.trans hk2'.symm)
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hlt'
    · obtain ⟨n0, h1, h2, h3⟩ := G.exists_return_of_repeat hE ρ x k k' hlt' hedge
      exact ⟨n0, h1, h3, fun m hm => hmin m (by omega)⟩
    · obtain ⟨n0, h1, h2, h3⟩ := G.exists_return_of_repeat hE ρ x k' k hlt' hedge.symm
      exact ⟨n0, h1, h3, fun m hm => hmin m (by omega)⟩
  · have hnb' : ∀ m, ¬ (G.rotorWalk ρ x m ∈ G.outerBoundary S ∧ G.rotorWalk ρ x (m + 1) ∉ S) :=
      fun m h => hbad ⟨m, h⟩
    have hmem : ∀ m, G.rotorWalk ρ x m ∈ S ∪ G.outerBoundary S := by
      intro m
      rcases G.walk_mem_of_no_bad S x hx ρ m (fun j _ => hnb' j) m le_rfl with h | h
      · exact Set.mem_union_left _ h
      · exact Set.mem_union_right _ h
    have hWfin : (S ∪ G.outerBoundary S).Finite := hS.union (G.outerBoundary_finite S hS)
    obtain ⟨k, -, k', -, hne, hkk⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo (f := fun k => (G.rotorWalk ρ x k, G.rotorWalk ρ x (k + 1)))
        (t := (S ∪ G.outerBoundary S) ×ˢ (S ∪ G.outerBoundary S)) Set.infinite_univ
        (fun k _ => ⟨hmem k, hmem (k + 1)⟩) (hWfin.prod hWfin)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hkk
    have hedge := G.rotorEdge_eq_of_walk hs ρ x k k' h1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨n0, h1', -, h3⟩ := G.exists_return_of_repeat hE ρ x k k' hlt hedge
      exact ⟨n0, h1', h3, fun m _ => hnb' m⟩
    · obtain ⟨n0, h1', -, h3⟩ := G.exists_return_of_repeat hE ρ x k' k hlt hedge.symm
      exact ⟨n0, h1', h3, fun m _ => hnb' m⟩

/-- `p.reflecting-boundary-one-step`, library form. -/
theorem isRecurrentWalk_of_reflecting [Infinite V] (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V))
    (hR : ∀ F : Set V, F.Finite → ∃ S, F ⊆ S ∧ S.Finite ∧ G.HasReflectingBoundary S ρ) (x : V) :
    G.IsRecurrentWalk ρ x := by
  classical
  refine ⟨x, ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ id hfin ⟨0, rfl⟩
  have hxt : G.rotorWalk ρ x t = x := ht
  have hlast : ∀ n, G.rotorWalk ρ x n = x → n ≤ t := fun n hn => hmax n hn
  have hFfin : ((fun n => G.rotorWalk ρ x n) '' Set.Iic t).Finite := (Set.finite_Iic t).image _
  obtain ⟨S, hFS, hSfin, hSR⟩ := hR _ hFfin
  have hxS : x ∈ S := hFS ⟨0, Set.mem_Iic.2 (Nat.zero_le t), rfl⟩
  have hdeg : 1 ≤ G.deg x := by
    obtain ⟨w, hw⟩ := exists_ne x
    rcases Relation.ReflTransGen.cases_head (hc x w) with h | ⟨c, ⟨i, -⟩, -⟩
    · exact absurd h.symm hw
    · exact i.pos
  -- the rotors on `∂S` have not moved by time `t`
  have hagree : ∀ y ∈ G.outerBoundary S,
      (G.walkStep^[t] (ρ, x)).1 ⟨y, by simp⟩ = ρ ⟨y, by simp⟩ := by
    intro y hy
    have hyS : y ∉ S := hy.1
    have hcount : Nat.count (fun j => G.rotorWalk ρ x j = y) t = 0 := by
      apply count_eq_zero_of_forall
      intro j hj hjy
      have hjy' : G.rotorWalk ρ x j = y := hjy
      have hjS : G.rotorWalk ρ x j ∈ S := hFS ⟨j, Set.mem_Iic.2 hj.le, rfl⟩
      rw [hjy'] at hjS
      exact hyS hjS
    rw [G.rotor_formula ρ x t y (by simp), hcount]
    simp
  have hR' : G.HasReflectingBoundary S (G.walkStep^[t] (ρ, x)).1 :=
    G.hasReflectingBoundary_of_eq S ρ (G.walkStep^[t] (ρ, x)).1 hagree hSR
  obtain ⟨n, hn1, hnx, -⟩ :=
    G.exists_return_of_hasReflectingBoundary hs hsym hc (G.walkStep^[t] (ρ, x)).1 S hSfin hR' x hxS hdeg
  have hcomb : G.rotorWalk ρ x (t + n) = x := by
    rw [G.rotorWalk_add ρ x t n, hxt]
    exact hnx
  have := hlast (t + n) hcomb
  omega

end LaplacianGrowth.Digraph
