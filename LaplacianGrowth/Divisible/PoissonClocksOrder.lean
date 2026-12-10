import LaplacianGrowth.Divisible.PoissonClocksAlmostSure
import LaplacianGrowth.Divisible.PoissonClocksStep

/-!
# Poisson clocks (`E.poisson2`): the rings a ring depends on

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 491-498, for clocks as in `IsGoodClocks` (which holds almost
surely, `ae_isGoodClocks`): "each ring has only finitely many earlier rings at its vertex and its neighbors" (each
clock rings only finitely often in a bounded interval, `IsGoodClocks.isRingTimes`), and there is no infinite backward
chain (`IsGoodClocks.not_descending`), so that the relation "an earlier ring at the vertex or at a neighbor" is well
founded (`IsGoodClocks.wellFounded_ringBefore`). Each ring has only finitely many earlier rings at its vertex and its
neighbors (`IsGoodClocks.finite_ringBefore`, lines 493-494), hence "only finitely many rings are needed"
(`IsGoodClocks.finite_ringsNeeded`, lines 496-497), "and the masses are defined recursively from the earliest ones"
(line 497: the recursion is along the well-founded relation).
-/

namespace LaplacianGrowth.PoissonClocks

open Set
open scoped NNReal

universe u

variable {V : Type u} {G : Digraph V} {ω : V × ℕ → ℝ}

lemma ringTime_pos (hpos : ∀ v j, 0 < ω (v, j)) (v : V) {k : ℕ} (hk : 1 ≤ k) : 0 < ringTime ω v k :=
  Finset.sum_pos (fun j _ => hpos v j) (Finset.nonempty_range_iff.2 (by omega))

lemma ringTime_strictMono (hpos : ∀ v j, 0 < ω (v, j)) (v : V) : StrictMono (ringTime ω v) :=
  strictMono_nat_of_lt_succ fun k => by
    show ∑ j ∈ Finset.range k, ω (v, j) < ∑ j ∈ Finset.range (k + 1), ω (v, j)
    rw [Finset.sum_range_succ]
    linarith [hpos v k]

/-- Rings at decreasing times through neighbours or repeats, the first before `t₀`, are a chain of the event
`A_N(w_0, t₀)` (`E.poisson2`, 65beea4 lines 479-482). -/
lemma mem_backwardChain_of_rings (hpos : ∀ v j, 0 < ω (v, j)) (w : ℕ → V) (k : ℕ → ℕ) (N : ℕ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hk : ∀ i < N, 1 ≤ k i) (htop : ringTime ω (w 0) (k 0) < t₀)
    (hdec : ∀ i, i + 1 < N → ringTime ω (w (i + 1)) (k (i + 1)) < ringTime ω (w i) (k i))
    (hstep : ∀ i, i + 1 < N → (w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1)))) :
    ω ∈ backwardChain G (w 0) t₀ N := by
  refine ⟨Fin.cons (w 0) fun j : Fin N => w j, Fin.cons t₀ fun j : Fin N => ringTime ω (w j) (k j), rfl, rfl,
    ?_, ?_, ?_⟩
  · rw [Fin.strictAnti_iff_succ_lt]
    intro i
    rw [Fin.cons_succ]
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero =>
      have e : Fin.castSucc (⟨0, hi⟩ : Fin N) = 0 := Fin.ext rfl
      rw [e, Fin.cons_zero]
      exact htop
    | succ i =>
      have e : Fin.castSucc (⟨i + 1, hi⟩ : Fin N) = (⟨i, by omega⟩ : Fin N).succ := Fin.ext rfl
      rw [e, Fin.cons_succ]
      exact hdec i hi
  · cases N with
    | zero => exact ht₀
    | succ M =>
      rw [← Fin.succ_last, Fin.cons_succ]
      exact ringTime_pos hpos _ (hk M (Nat.lt_succ_self M))
  · intro j
    rw [Fin.cons_succ, Fin.cons_succ]
    refine ⟨⟨k j, hk j j.2, rfl⟩, ?_⟩
    obtain ⟨j, hj⟩ := j
    cases j with
    | zero =>
      have e : Fin.castSucc (⟨0, hj⟩ : Fin N) = 0 := Fin.ext rfl
      rw [e, Fin.cons_zero]
      exact Or.inl rfl
    | succ j =>
      have e : Fin.castSucc (⟨j + 1, hj⟩ : Fin N) = (⟨j, by omega⟩ : Fin N).succ := Fin.ext rfl
      rw [e, Fin.cons_succ]
      exact hstep j hj

/-- `E.poisson2`, 65beea4 line 498: "Each clock rings only finitely often in a bounded interval" (`N` rings of the clock at `v`
before a time `t` are a chain of `A_N(v, t)`). -/
theorem IsGoodClocks.unbounded (h : IsGoodClocks G ω) (v : V) (t : ℝ) : ∃ K, t < ringTime ω v K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt t
  obtain ⟨N, hN⟩ := h.2 v n
  refine hN (mem_backwardChain_of_rings h.1 (fun _ => v) (fun i => N - i) N (by positivity)
    (fun i hi => by omega) ?_ (fun i hi => ?_) (fun i _ => Or.inl rfl))
  · show ringTime ω v (N - 0) < (n : ℝ) + 1
    have := hcon (N - 0)
    linarith
  · exact ringTime_strictMono h.1 v (by omega)

/-- The ring times `t_1^v < t_2^v < ⋯` of the clock at `v` (`E.poisson`, 65beea4 lines 164-166 and 497). -/
theorem IsGoodClocks.isRingTimes (h : IsGoodClocks G ω) (v : V) : IsRingTimes fun j => ringTime ω v (j + 1) where
  strictMono := (ringTime_strictMono h.1 v).comp fun _ _ hab => Nat.succ_lt_succ hab
  pos j := ringTime_pos h.1 v (Nat.succ_le_succ (Nat.zero_le j))
  unbounded t := by
    obtain ⟨K, hK⟩ := h.unbounded v t
    exact ⟨K, hK.trans_le ((ringTime_strictMono h.1 v).monotone (Nat.le_succ K))⟩

/-- `E.poisson2`, 65beea4 lines 494-496: there is no infinite backward chain of rings (it would give a chain of `A_N` for
every `N`). -/
theorem IsGoodClocks.not_descending (h : IsGoodClocks G ω) (w : ℕ → V) (k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hdec : ∀ i, ringTime ω (w (i + 1)) (k (i + 1)) < ringTime ω (w i) (k i))
    (hstep : ∀ i, w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1))) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (ringTime ω (w 0) (k 0))
  obtain ⟨N, hN⟩ := h.2 (w 0) n
  exact hN (mem_backwardChain_of_rings h.1 w k N (by positivity) (fun i _ => hk i) (by linarith)
    (fun i _ => hdec i) (fun i _ => hstep i))

variable (G) in
/-- The ring `r' = (x, j)` (the `(j+1)`-th ring of the clock at `x`) is an earlier ring at the vertex of `r` or at a
neighbor (`E.poisson2`, 65beea4 lines 491-494: the rings a ring depends on). -/
def ringBefore (ω : V × ℕ → ℝ) (r' r : V × ℕ) : Prop :=
  ringTime ω r'.1 (r'.2 + 1) < ringTime ω r.1 (r.2 + 1) ∧ (r'.1 = r.1 ∨ G.Adj r.1 r'.1)

/-- `E.poisson2`, 65beea4 lines 494-496: there is no infinite backward chain of rings a ring depends on, so the
relation is well founded (the recursion of lines 496-497 is along it). -/
theorem IsGoodClocks.wellFounded_ringBefore (h : IsGoodClocks G ω) : WellFounded (ringBefore G ω) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  exact h.not_descending (fun i => (f i).1) (fun i => (f i).2 + 1) (fun i => Nat.succ_le_succ (Nat.zero_le _))
    (fun i => (hf i).1) (fun i => (hf i).2)

/-- `E.poisson2`, 65beea4 lines 493-494: "each ring has only finitely many earlier rings at its vertex and its
neighbors" (finitely many vertices, and each clock rings only finitely often before the time of the ring). -/
theorem IsGoodClocks.finite_ringBefore (h : IsGoodClocks G ω) (r : V × ℕ) : {r' | ringBefore G ω r' r}.Finite := by
  classical
  have hn : ∀ x : V, ∃ n, ∀ j, ringTime ω x (j + 1) < ringTime ω r.1 (r.2 + 1) ↔ j < n := fun x =>
    (h.isRingTimes x).exists_lt_iff _
  choose n hn using hn
  refine ((closedNbhd G r.1).finite_toSet.biUnion fun x _ =>
    ((Finset.range (n x)).finite_toSet.image fun j => (x, j))).subset ?_
  rintro ⟨x, j⟩ ⟨hlt, hadj⟩
  refine Set.mem_biUnion (Finset.mem_coe.2 ((mem_closedNbhd G).2 hadj)) ⟨j, ?_, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_range.2 ((hn x j).1 hlt))

/-- `E.poisson2`, 65beea4 lines 494-497: "if infinitely many rings were needed, then repeatedly choosing an earlier
ring with infinitely many predecessors would give an infinite backward chain. Thus only finitely many rings are
needed": the rings needed for `r` are its earlier rings at its vertex and its neighbors and the rings needed for
these, a finite union of finite sets (induction along the rings, no infinite backward chain). -/
theorem IsGoodClocks.finite_ringsNeeded (h : IsGoodClocks G ω) (r : V × ℕ) :
    {r' | Relation.TransGen (ringBefore G ω) r' r}.Finite := by
  refine h.wellFounded_ringBefore.induction
    (C := fun r => {r' | Relation.TransGen (ringBefore G ω) r' r}.Finite) r ?_
  intro r ih
  refine ((h.finite_ringBefore r).union ((h.finite_ringBefore r).biUnion fun r'' hr'' => ih r'' hr'')).subset ?_
  intro r' hr'
  obtain ⟨c, hc, hcr⟩ := Relation.TransGen.tail'_iff.1 hr'
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hc with rfl | hc
  · exact Or.inl hcr
  · exact Or.inr (Set.mem_biUnion (show c ∈ {r' | ringBefore G ω r' r} from hcr) hc)

end LaplacianGrowth.PoissonClocks
