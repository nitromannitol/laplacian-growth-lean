import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Sandpile.LeastAction

/-!
# A sandpile with `|E|` grains that never stabilizes (`l.lemma:stabilize-finite-graph-no-sink` (b))

Book: order the vertices `v₁, …, vₙ` and put `#{j > i : v_j ~ v_i}` grains at `v_i`.
-/

open LaplacianGrowth

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

omit [DecidableEq V] in
/-- FILL (`l.lemma:stabilize-finite-graph-no-sink` (b), the statement's `|E|` grains, not said in the proof, lines
492-503): each edge is counted once, at its endpoint of smaller rank: the forward degrees sum to `|E|`. -/
theorem sum_forward_card_eq (rk : V → ℕ) (hrk : Function.Injective rk) :
    ∑ v : V, (Finset.univ.filter fun w => H.Adj v w ∧ rk v < rk w).card = H.edgeFinset.card := by
  have hdeg : ∀ v : V, H.degree v = ∑ w : V, (if H.Adj v w then 1 else 0) := by
    intro v
    rw [← H.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  have hpt : ∀ v w : V, (if H.Adj v w then 1 else 0 : ℕ) =
      (if H.Adj v w ∧ rk v < rk w then 1 else 0) + (if H.Adj w v ∧ rk w < rk v then 1 else 0) := by
    intro v w
    by_cases h : H.Adj v w
    · have hne : rk v ≠ rk w := fun e => H.ne_of_adj h (hrk e)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h' : ¬ rk w < rk v := by omega
        have hs : ¬ (H.Adj w v ∧ rk w < rk v) := fun q => h' q.2
        simp [h, hlt, hs]
      · have h' : ¬ rk v < rk w := by omega
        have hs : H.Adj w v := h.symm
        simp [h, hgt, hs, h']
    · have hs : ¬ H.Adj w v := fun q => h q.symm
      simp [h, hs]
  have hcard : ∀ v : V, (Finset.univ.filter fun w => H.Adj v w ∧ rk v < rk w).card
      = ∑ w : V, (if H.Adj v w ∧ rk v < rk w then 1 else 0) := fun v => Finset.card_filter _ _
  simp only [hcard]
  have h2 : ∑ v : V, H.degree v = ∑ v : V, ∑ w : V, (if H.Adj v w ∧ rk v < rk w then 1 else 0)
      + ∑ v : V, ∑ w : V, (if H.Adj w v ∧ rk w < rk v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hdeg v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => hpt v w
  rw [Finset.sum_comm (f := fun v w => (if H.Adj w v ∧ rk w < rk v then 1 else 0))] at h2
  have h3 : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  omega


section Chain

variable (ρ : V ≃ Fin (Fintype.card V))

/-- The initial sandpile: `σ₀ v` is the number of neighbours of `v` of larger rank. -/
def nsSigma : H.toDigraph.Sandpile :=
  fun v => ((Finset.univ.filter fun w => H.Adj v.1 w ∧ (ρ v.1 : ℕ) < (ρ w : ℕ)).card : ℤ)

/-- The first `k` vertices in the order `ρ`, as a toppling list. -/
def nsChain (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) (k : ℕ) : List H.toDigraph.NonSink :=
  ((List.finRange (Fintype.card V)).take k).map fun i => ⟨ρ.symm i, hall _⟩

omit [DecidableEq V] in
theorem degree_eq_sum_adj (w : V) : (H.degree w : ℤ) = ∑ x : V, (if H.Adj x w then (1 : ℤ) else 0) := by
  rw [← H.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr (H.adj_comm w x) rfl rfl

omit [DecidableEq V] in
theorem nsChain_succ (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) (k : ℕ) (hk : k < Fintype.card V) :
    nsChain H ρ hall (k + 1) = nsChain H ρ hall k ++ [⟨ρ.symm ⟨k, hk⟩, hall _⟩] := by
  unfold nsChain
  simp [List.take_add_one, List.getElem?_eq_getElem (show k < (List.finRange (Fintype.card V)).length by simpa using hk)]

theorem nsChain_count (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) (k : ℕ) (hk : k ≤ Fintype.card V)
    (x : H.toDigraph.NonSink) :
    (nsChain H ρ hall k).count x = if (ρ x.1 : ℕ) < k then 1 else 0 := by
  induction k with
  | zero => simp [nsChain]
  | succ k ih =>
    have hk' : k < Fintype.card V := by omega
    rw [nsChain_succ H ρ hall k hk', List.count_append, ih (by omega)]
    have hwx : (⟨ρ.symm ⟨k, hk'⟩, hall _⟩ : H.toDigraph.NonSink) = x ↔ (ρ x.1 : ℕ) = k := by
      constructor
      · rintro rfl
        simp
      · intro h
        apply Subtype.ext
        apply ρ.injective
        apply Fin.ext
        simp [h]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, hwx]
    split_ifs <;> omega

theorem nsChain_apply (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) (k : ℕ) (hk : k ≤ Fintype.card V)
    (w : H.toDigraph.NonSink) :
    H.toDigraph.toppleList (nsSigma H ρ) (nsChain H ρ hall k) w = nsSigma H ρ w
      + ∑ x : V, (if (ρ x : ℕ) < k then (1 : ℤ) else 0) * (if H.Adj x w.1 then 1 else 0)
      - (if (ρ w.1 : ℕ) < k then (1 : ℤ) else 0) * (H.degree w.1 : ℤ) := by
  rw [H.toDigraph.toppleList_apply _ _ Finset.univ (fun x _ => Finset.mem_univ _) w]
  have htr : ∀ g : V → ℤ, ∑ x : H.toDigraph.NonSink, g x.1 = ∑ x : V, g x :=
    fun g => Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ (fun _ => rfl)
  have hterm : ∀ x : H.toDigraph.NonSink, ((nsChain H ρ hall k).count x : ℤ) * (H.toDigraph.adj x.1 w.1 : ℤ)
      = (if (ρ x.1 : ℕ) < k then (1 : ℤ) else 0) * (if H.Adj x.1 w.1 then 1 else 0) := by
    intro x
    rw [nsChain_count H ρ hall k hk x, H.toDigraph_adj]
    split_ifs <;> norm_num
  simp only [hterm]
  rw [htr (fun x => (if (ρ x : ℕ) < k then (1 : ℤ) else 0) * (if H.Adj x w.1 then 1 else 0)),
    nsChain_count H ρ hall k hk w, H.toDigraph_deg]
  by_cases hw : (ρ w.1 : ℕ) < k <;> simp [hw]

omit [DecidableEq V] in
theorem nsChain_height_eq_deg (k : ℕ) (w : H.toDigraph.NonSink) (hw : (ρ w.1 : ℕ) = k) :
    nsSigma H ρ w + ∑ x : V, (if (ρ x : ℕ) < k then (1 : ℤ) else 0) * (if H.Adj x w.1 then 1 else 0)
      - (if (ρ w.1 : ℕ) < k then (1 : ℤ) else 0) * (H.degree w.1 : ℤ) = (H.degree w.1 : ℤ) := by
  have hσ : nsSigma H ρ w = ∑ x : V, (if H.Adj x w.1 ∧ k < (ρ x : ℕ) then (1 : ℤ) else 0) := by
    unfold nsSigma
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hw]
    exact if_congr (and_congr (H.adj_comm w.1 x) Iff.rfl) rfl rfl
  rw [hw]
  simp only [lt_irrefl, if_false, zero_mul, sub_zero]
  rw [hσ, ← Finset.sum_add_distrib, degree_eq_sum_adj H w.1]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hadj : H.Adj x w.1
  · have hne : (ρ x : ℕ) ≠ k := by
      intro e
      have hval : (ρ x : ℕ) = (ρ w.1 : ℕ) := e.trans hw.symm
      exact H.ne_of_adj hadj (ρ.injective (Fin.ext hval))
    simp only [hadj, true_and, ↓reduceIte, mul_one]
    split_ifs <;> omega
  · simp [hadj]

theorem nsChain_final (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) :
    H.toDigraph.toppleList (nsSigma H ρ) (nsChain H ρ hall (Fintype.card V)) = nsSigma H ρ := by
  funext w
  rw [nsChain_apply H ρ hall _ le_rfl w]
  have hlt : ∀ x : V, (ρ x : ℕ) < Fintype.card V := fun x => (ρ x).isLt
  simp only [hlt, ↓reduceIte, one_mul]
  rw [← degree_eq_sum_adj H w.1]
  ring

theorem nsChain_legal (hall : ∀ x : V, H.toDigraph.deg x ≠ 0) :
    ∀ k : ℕ, k ≤ Fintype.card V → H.toDigraph.IsLegal (nsSigma H ρ) (nsChain H ρ hall k) := by
  intro k
  induction k with
  | zero => intro _; simp [nsChain]
  | succ k ih =>
    intro hk
    have hk' : k < Fintype.card V := by omega
    rw [nsChain_succ H ρ hall k hk', LaplacianGrowth.Digraph.isLegal_append]
    refine ⟨ih (by omega), ?_⟩
    rw [LaplacianGrowth.Digraph.isLegal_cons]
    refine ⟨?_, H.toDigraph.isLegal_nil _⟩
    unfold LaplacianGrowth.Digraph.IsUnstable
    have hw : (ρ (ρ.symm ⟨k, hk'⟩) : ℕ) = k := by simp
    rw [nsChain_apply H ρ hall k (by omega), H.toDigraph_deg]
    exact le_of_eq (nsChain_height_eq_deg H ρ k ⟨ρ.symm ⟨k, hk'⟩, hall _⟩ hw).symm

end Chain

/-- A sandpile with `|E|` grains that never stabilizes: `l.lemma:stabilize-finite-graph-no-sink` (b), book (pin
`65beea4`) lines 492-503. Order the vertices (`ρ`) and put `σ₀(v_i) = #{j > i : v_j ∼ v_i}` grains at `v_i` (`nsSigma`,
lines 492-499); the vertices may be toppled in this order (`nsChain_legal`, `nsChain_height_eq_deg`, line 500), after
which the sandpile is `σ₀` again (`nsChain_final`, lines 500-502); these topplings can be repeated forever, so by
`l.toppling-sequence-comparison`(a) (`count_le_of_isStable_of_isLegal`) `σ₀` does not stabilize (lines 502-503). -/
theorem exists_not_stabilizes (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∃ σ₀ : H.toDigraph.Sandpile, 0 ≤ σ₀ ∧ ∑ v, σ₀ v = H.edgeFinset.card ∧ ¬ H.toDigraph.Stabilizes σ₀ := by
  have hall : ∀ x : V, H.toDigraph.deg x ≠ 0 := fun x => H.toDigraph_deg_ne_zero hc h2 x
  obtain ⟨ρ⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  have hinj : Function.Injective (fun x : V => (ρ x : ℕ)) := fun a b h => ρ.injective (Fin.ext h)
  have hsum : ∑ v : H.toDigraph.NonSink, nsSigma H ρ v = (H.edgeFinset.card : ℤ) := by
    have hT : ∑ v : H.toDigraph.NonSink, nsSigma H ρ v
        = ∑ x : V, ((Finset.univ.filter fun w => H.Adj x w ∧ (ρ x : ℕ) < (ρ w : ℕ)).card : ℤ) :=
      Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ (fun _ => rfl)
    rw [hT, ← Nat.cast_sum, sum_forward_card_eq H (fun x => (ρ x : ℕ)) hinj]
  refine ⟨nsSigma H ρ, ?_, hsum, ?_⟩
  · intro v
    simp [nsSigma]
  · rintro ⟨xs, hxs, hst⟩
    have hLleg := nsChain_legal H ρ hall (Fintype.card V) le_rfl
    have hLfin := nsChain_final H ρ hall
    have hLcount : ∀ x : H.toDigraph.NonSink,
        (nsChain H ρ hall (Fintype.card V)).count x = 1 := by
      intro x
      rw [nsChain_count H ρ hall (Fintype.card V) le_rfl x]
      simp [(ρ x.1).isLt]
    obtain ⟨v⟩ : Nonempty H.toDigraph.NonSink := ⟨⟨ρ.symm ⟨0, by omega⟩, hall _⟩⟩
    have hpow : ∀ m : ℕ, H.toDigraph.IsLegal (nsSigma H ρ)
        (List.flatten (List.replicate m (nsChain H ρ hall (Fintype.card V)))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons, LaplacianGrowth.Digraph.isLegal_append, hLfin]
        exact ⟨hLleg, ih⟩
    have hcnt : ∀ m : ℕ,
        (List.flatten (List.replicate m (nsChain H ρ hall (Fintype.card V)))).count v = m := by
      intro m
      simp [List.count_flatten, List.map_replicate, List.sum_replicate, hLcount]
    have hle := H.toDigraph.count_le_of_isStable_of_isLegal (nsSigma H ρ) xs _ hst
      (hpow (xs.count v + 1)) v
    rw [hcnt] at hle
    omega

end SimpleGraph
