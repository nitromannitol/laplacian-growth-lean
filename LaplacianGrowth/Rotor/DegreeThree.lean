import LaplacianGrowth.Rotor.DegreeThreeQueue
import LaplacianGrowth.Rotor.LivePathRecurrence

/-!
# `c.degree-three-recurrence`: the exploration stops almost surely, and live paths use only explored edges

`chapter-rotor-basic.tex` at `65beea4`, lines 1909-1962. The queue is `Rotor/DegreeThreeQueue.lean`, the coupling with i.i.d. uniform
variables is `Rotor/AdaptiveSampling.lean`, the walk is `Rotor/DegreeThreeWalk.lean`; the end of Step 1, Step 2, the union over the
(countably many) edges and the conclusion by `p.live-path-recurrence` are here.
-/

open MeasureTheory

namespace LaplacianGrowth
namespace Digraph
open Expl

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-! ### The states along the exploration -/

section States

variable (hG : Ok G) (a : V)

theorem st_add (j c i : ℕ) (s : {s : St G // Inv s ∧ Settled s}) (θ : ℕ ⊕ V → ℝ) :
    (system hG a).st (j + c) i s θ = (system hG a).st c (i + j) ((system hG a).st j i s θ) θ := by
  induction j generalizing i s with
  | zero => simp [RevealSystem.st]
  | succ j ih =>
    rw [show j + 1 + c = (j + c) + 1 by omega]
    simp only [RevealSystem.st]
    rw [ih (i + 1) _]
    congr 1
    omega

theorem st_succ_eq (j i : ℕ) (s : {s : St G // Inv s ∧ Settled s}) (θ : ℕ ⊕ V → ℝ) :
    (system hG a).st (j + 1) i s θ =
      (system hG a).upd ((system hG a).st j i s θ) ((system hG a).xval (i + j) ((system hG a).st j i s θ) θ) := by
  rw [st_add hG a j 1 i s θ]
  rfl

theorem procs_st (θ : ℕ ⊕ V → ℝ) : ∀ (j i : ℕ) (s : {s : St G // Inv s ∧ Settled s}) (x : V),
    x ∈ ((system hG a).st j i s θ).1.procs → x ∈ s.1.procs ∨ ∃ k < j, x = (system hG a).nxt ((system hG a).st k i s θ) := by
  intro j
  induction j with
  | zero => intro i s x hx; exact Or.inl hx
  | succ j ih =>
    intro i s x hx
    rcases ih (i + 1) _ x hx with h | ⟨k, hk, rfl⟩
    · rcases mem_procs_updSt a s.1 _ x h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, h⟩
    · exact Or.inr ⟨k + 1, by omega, rfl⟩

omit hG in
theorem nxtV_mem_procs_updSt (a : V) (s : St G) (hq : s.q ≠ []) (r : Fin (G.deg (nxtV a s))) :
    nxtV a s ∈ (updSt a s r).procs := by
  rw [updSt_of_ne a s r hq]
  exact (mono_settleF _ _).procs _ (Multiset.mem_cons_self _ _)

/-- FILL (not printed): the rotor recorded for the vertex of the `k`th first processing is the one sampled from `U_{i+k}` (the end of the exploration
keeps it: `mono_st`). -/
theorem rot_st_nxt (θ : ℕ ⊕ V → ℝ) (s : {s : St G // Inv s ∧ Settled s}) (J k : ℕ) (hk : k < J)
    (hpos : 0 < (system hG a).pos ((system hG a).st k 0 s θ)) :
    ((system hG a).st J 0 s θ).1.rot ((system hG a).nxt ((system hG a).st k 0 s θ)) =
      (system hG a).xval (0 + k) ((system hG a).st k 0 s θ) θ := by
  have hq : ((system hG a).st k 0 s θ).1.q ≠ [] := List.length_pos_iff.1 (by
    have h : (0 : ℤ) < (((system hG a).st k 0 s θ).1.q.length : ℤ) := hpos
    exact_mod_cast h)
  have hJ : J = (k + 1) + (J - k - 1) := by omega
  have h1 : (system hG a).st J 0 s θ = (system hG a).st (J - k - 1) (0 + (k + 1)) ((system hG a).st (k + 1) 0 s θ) θ := by
    conv_lhs => rw [hJ]
    exact st_add hG a (k + 1) (J - k - 1) 0 s θ
  rw [h1]
  have h2 := st_succ_eq hG a k 0 s θ
  have hmem : (system hG a).nxt ((system hG a).st k 0 s θ) ∈ ((system hG a).st (k + 1) 0 s θ).1.procs := by
    rw [h2]
    exact nxtV_mem_procs_updSt a _ hq _
  rw [(mono_st hG a θ _ _ _).rot _ hmem, h2]
  exact rot_updSt a _ hq _

/-- FILL (not printed): the recorded rotors of the processed vertices are those of the configuration `Phi m 0 s θ` (book: "use `U_i` to sample the rotor at `v`"). -/
theorem rot_consistent (θ : ℕ ⊕ V → ℝ) (s : {s : St G // Inv s ∧ Settled s}) (hs0 : s.1.procs = 0) (J m : ℕ) (hJm : J ≤ m)
    (hpos : ∀ k < J, 0 < (system hG a).pos ((system hG a).st k 0 s θ)) (x : V)
    (hx : 0 < ((system hG a).st J 0 s θ).1.procs.count x) :
    ((system hG a).st J 0 s θ).1.rot x = rt G ((system hG a).Phi m 0 s θ) x := by
  rcases procs_st hG a θ J 0 s x (Multiset.count_pos.1 hx) with h | ⟨k, hk, rfl⟩
  · rw [hs0] at h; simp at h
  · rw [rot_st_nxt hG a θ s J k hk (hpos k hk)]
    exact ((system hG a).phi_rotAt_nxt θ k m 0 s (fun k' hk' => hpos k' (by omega)) (by omega)).symm

include hG

/-! ### Step 2: a finite path with its first edge explored uses only explored edges -/

/-- The first `n` steps of a path of distinct vertices starting with the edge `(a, b)`. -/
def SegStatic (G : Digraph V) (a b : V) (n : ℕ) (x : ℕ → V) : Prop :=
  x 0 = a ∧ x 1 = b ∧ (∀ k ≤ n, ∀ l ≤ n, x k = x l → k = l) ∧ ∀ k < n, G.Adj (x k) (x (k + 1))

/-- The path is live at its internal vertices `x 1, …, x (n-1)` (the book's `r_{x_i}(x_{i+1}) < r_{x_i}(x_{i-1})`). -/
def SegLive (G : Digraph V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (x : ℕ → V) : Prop :=
  ∀ k, k + 2 ≤ n → ∀ v u w : V, v = x (k + 1) → u = x (k + 2) → w = x k → ∀ (i j : Fin (G.deg v)),
    G.head v i = u → G.head v j = w → G.rotorPos ρ v i < G.rotorPos ρ v j

/-- Book lines 1955-1958: if `{x_{i-1}, x_i}` is explored then so is `{x_i, x_{i+1}}`, because `r_{x_i}(x_{i+1}) < r_{x_i}(x_{i-1})` and the
explored edges at `x_i` form an initial segment; by induction on `i`. -/
theorem seg_explored (b : V) (s : St G) (hs : Inv s) (hq : s.q = []) (ρ : G.RotorConfig (∅ : Set V))
    (hcons : ∀ v, 0 < s.procs.count v → s.rot v = rt G ρ v) (hab : s(a, b) ∈ s.E) (n : ℕ) (x : ℕ → V)
    (hst : SegStatic G a b n x) (hl : SegLive G ρ n x) : ∀ k < n, s(x k, x (k + 1)) ∈ s.E := by
  intro k
  induction k with
  | zero => intro _; rw [hst.1, hst.2.1]; exact hab
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    obtain ⟨j, hj⟩ := (hG.symm _ _).1 (hst.2.2.2 k (by omega))
    obtain ⟨i, hi⟩ := hst.2.2.2 (k + 1) hk
    have hmem : s(x (k + 1), G.head (x (k + 1)) j) ∈ s.E := by rw [hj, Sym2.eq_swap]; exact hprev
    obtain ⟨hp, hseg⟩ := final_seg s hs hq (x (k + 1)) j hmem
    have hlive := hl k (by omega) (x (k + 1)) (x (k + 2)) (x k) rfl rfl rfl i j hi hj
    rw [rotorPos_eq, rotorPos_eq, ← hcons _ hp] at hlive
    have := hseg i hlive
    rw [hi] at this
    exact this

theorem no_long_seg (b : V) (s : St G) (hs : Inv s) (hq : s.q = []) (ρ : G.RotorConfig (∅ : Set V))
    (hcons : ∀ v, 0 < s.procs.count v → s.rot v = rt G ρ v) (hab : s(a, b) ∈ s.E) (n : ℕ) (x : ℕ → V)
    (hst : SegStatic G a b n x) (hl : SegLive G ρ n x) (hn : s.E.card < n) : False := by
  have hexp := seg_explored hG a b s hs hq ρ hcons hab n x hst hl
  have : (Finset.range n).card ≤ s.E.card := by
    refine Finset.card_le_card_of_injOn (fun k => s(x k, x (k + 1))) (fun k hk => hexp k (Finset.mem_range.1 hk)) ?_
    intro k hk l hl he
    have hk' := Finset.mem_range.1 hk
    have hl' := Finset.mem_range.1 hl
    rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hst.2.2.1 k (by omega) l (by omega) h1
    · have e1 := hst.2.2.1 k (by omega) (l + 1) (by omega) h1
      have e2 := hst.2.2.1 (k + 1) (by omega) l (by omega) h2
      omega
  simp at this
  omega

omit hG [DecidableEq V] in
theorem segLive_congr {ρ : G.RotorConfig (∅ : Set V)} {n : ℕ} {x x' : ℕ → V} (hxx : ∀ k ≤ n, x' k = x k)
    (h : SegLive G ρ n x) : SegLive G ρ n x' := by
  intro k hk v u w hv hu hw
  rw [hxx (k + 1) (by omega)] at hv
  rw [hxx (k + 2) (by omega)] at hu
  rw [hxx k (by omega)] at hw
  exact h k hk v u w hv hu hw

omit hG [DecidableEq V] in
theorem segStatic_congr {a b : V} {n : ℕ} {x x' : ℕ → V} (hxx : ∀ k ≤ n, x' k = x k) (hn : 1 ≤ n)
    (h : SegStatic G a b n x) : SegStatic G a b n x' := by
  refine ⟨by rw [hxx 0 (by omega)]; exact h.1, by rw [hxx 1 hn]; exact h.2.1, fun k hk l hl he => ?_, fun k hk => ?_⟩
  · rw [hxx k hk, hxx l hl] at he
    exact h.2.2.1 k hk l hl he
  · rw [hxx k (by omega), hxx (k + 1) (by omega)]
    exact h.2.2.2 k hk

end States

section Main

variable [Countable V]

/-- The extension of `y : Fin (n+1) → V` to `ℕ`, constant after `n`. -/
def extSeq (n : ℕ) (y : Fin (n + 1) → V) : ℕ → V := fun k => y ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

omit [DecidableEq V] [Countable V] in
theorem extSeq_of_le {n : ℕ} (y : Fin (n + 1) → V) {k : ℕ} (hk : k ≤ n) : extSeq n y k = y ⟨k, by omega⟩ := by
  simp [extSeq, Nat.min_eq_left hk]

/-- FILL (measurability, not printed): the configurations with a path of `n` edges, the first one being `(a, b)`, live at its
internal vertices; a measurable set that contains every configuration with an infinite live path from `(a, b)`. -/
def segSet (G : Digraph V) (a b : V) (n : ℕ) : Set (G.RotorConfig (∅ : Set V)) :=
  ⋃ y : Fin (n + 1) → V, ⋃ (_ : SegStatic G a b n (extSeq n y)), {ρ | SegLive G ρ n (extSeq n y)}

omit [DecidableEq V] in
theorem measurableSet_segLive (n : ℕ) (x : ℕ → V) : MeasurableSet {ρ : G.RotorConfig (∅ : Set V) | SegLive G ρ n x} := by
  have : {ρ : G.RotorConfig (∅ : Set V) | SegLive G ρ n x} =
      ⋂ k : ℕ, ⋂ (_ : k + 2 ≤ n), ⋂ v : V, ⋂ u : V, ⋂ w : V, ⋂ (_ : v = x (k + 1)), ⋂ (_ : u = x (k + 2)), ⋂ (_ : w = x k),
        (fun ρ : G.RotorConfig (∅ : Set V) => ρ ⟨v, Set.notMem_empty v⟩) ⁻¹'
          {r : Fin (G.deg v) | ∀ i j : Fin (G.deg v), G.head v i = u → G.head v j = w → posOf G v r i < posOf G v r j} := by
    ext ρ
    simp only [SegLive, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun v => MeasurableSet.iInter fun u =>
    MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (measurable_pi_apply (⟨v, Set.notMem_empty v⟩ : {v : V // v ∉ (∅ : Set V)})) (MeasurableSet.of_discrete)

omit [DecidableEq V] in
theorem measurableSet_segSet (a b : V) (n : ℕ) : MeasurableSet (segSet G a b n) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_segLive n _

omit [DecidableEq V] [Countable V] in
theorem live_subset_segSet (a b : V) (n : ℕ) (hn : 1 ≤ n) :
    {ρ : G.RotorConfig (∅ : Set V) | ∃ x, G.IsInfiniteLivePath ρ x ∧ x 0 = a ∧ x 1 = b} ⊆ segSet G a b n := by
  rintro ρ ⟨x, ⟨hinj, hadj, hlive⟩, h0, h1⟩
  refine Set.mem_iUnion.2 ⟨fun k => x k.val, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
  · apply segStatic_congr (x := x) (fun k hk => by rw [extSeq_of_le _ hk]) hn
    exact ⟨h0, h1, fun k _ l _ h => hinj h, fun k _ => hadj k⟩
  · apply segLive_congr (x := x) (fun k hk => by rw [extSeq_of_le _ hk])
    intro k _ v u w hv hu hw i j hi hj
    subst hv hu hw
    exact hlive k i j hi hj

variable (hG : Ok G) (a b : V) (hab : G.Adj a b)

omit [Countable V] in
/-- Step 2 on the event that the queue becomes empty (book lines 1950-1959). Let `J` be the first number of first processings
after which the queue is empty. The rotors recorded by the exploration are those of the coupling (`rot_consistent`,
`coupling_eq`), the explored edges at every vertex form an initial segment (`final_seg`), so a live segment whose first edge is the
fixed edge uses only explored edges (`seg_explored`), and it has at most as many edges as there are explored edges
(`no_long_seg`): "the path uses only explored edges, so it is finite". -/
theorem coupling_not_mem (θ : ℕ ⊕ V → ℝ)
    (hθ : ∃ j, ¬ 0 < (system hG a).pos ((system hG a).st j 0 (initS hG a b hab) θ))
    (h : ∀ n, (system hG a).coupling (initS hG a b hab) θ ∈ segSet G a b (n + 1)) : False := by
  classical
  let J := Nat.find hθ
  have hJ : ¬ 0 < (system hG a).pos ((system hG a).st J 0 (initS hG a b hab) θ) := Nat.find_spec hθ
  have hpos : ∀ k < J, 0 < (system hG a).pos ((system hG a).st k 0 (initS hG a b hab) θ) := fun k hk =>
    not_not.1 (Nat.find_min hθ hk)
  have hq : ((system hG a).st J 0 (initS hG a b hab) θ).1.q = [] := by
    apply List.length_eq_zero_iff.1
    have : ¬ (0 : ℤ) < (((system hG a).st J 0 (initS hG a b hab) θ).1.q.length : ℤ) := hJ
    omega
  set n := ((system hG a).st J 0 (initS hG a b hab) θ).1.E.card with hn
  obtain ⟨y, hst, hl⟩ : ∃ y, SegStatic G a b (n + 1) (extSeq (n + 1) y) ∧
      SegLive G ((system hG a).coupling (initS hG a b hab) θ) (n + 1) (extSeq (n + 1) y) := by
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (h n)
    obtain ⟨hst, hl⟩ := Set.mem_iUnion.1 hy
    exact ⟨y, hst, hl⟩
  refine no_long_seg hG a b _ ((system hG a).st J 0 (initS hG a b hab) θ).2.1 hq _ ?_ ?_ _ _ hst hl (Nat.lt_succ_self n)
  · intro v hv
    obtain ⟨M, hM⟩ := (system hG a).coupling_eq (initS hG a b hab) θ v
    rw [hM (max J M) (le_max_right _ _)]
    exact rot_consistent hG a θ (initS hG a b hab) rfl J (max J M) (le_max_left _ _) hpos v hv
  · exact (mono_st hG a θ J 0 (initS hG a b hab)).E (by simp [initS, init])

include hG hab in
/-- Book lines 1947-1948 and 1961-1962: almost surely there is no infinite live path whose first edge is the fixed edge
`(a, b)`. The coupling has the law `uniformRotorLaw` (`coupling_map`); the queue becomes empty almost surely
(`theta_never_stop`, the end of Step 1), and on that event the coupling has no long live segment from the fixed edge
(`coupling_not_mem`, Step 2). FILL (measurability, not printed): the infinite live paths from `(a, b)` lie in the measurable sets
`segSet` of live segments from `(a, b)`. -/
theorem null_edge : G.uniformRotorLaw {ρ | ∃ x, G.IsInfiniteLivePath ρ x ∧ x 0 = a ∧ x 1 = b} = 0 := by
  have hmeas : MeasurableSet (⋂ n : ℕ, segSet G a b (n + 1)) :=
    MeasurableSet.iInter fun n => measurableSet_segSet a b _
  refine measure_mono_null (Set.subset_iInter fun n => live_subset_segSet a b (n + 1) (by omega)) ?_
  rw [← (system hG a).coupling_map (initS hG a b hab), Measure.map_apply ((system hG a).measurable_coupling _) hmeas]
  refine measure_mono_null (fun θ hθ => ?_) ((system hG a).theta_never_stop (initS hG a b hab))
  by_contra hne
  exact coupling_not_mem hG a b hab θ (not_forall.1 hne) (Set.mem_iInter.1 hθ)

end Main

/-- **`c.degree-three-recurrence`** (book line 1909): for a connected simple undirected graph with at least two vertices and maximum degree
at most three, almost surely there is no infinite live path, and the rotor walk from every vertex is recurrent. The infinite live paths
are covered by the countably many events "a live path with first edge `(a, b)`", each null by the exploration (`null_edge`: the end of
Step 1 and Step 2); recurrence is `p.live-path-recurrence`. -/
theorem degree_three_recurrence (G : Digraph V) [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (h3 : ∀ v, G.deg v ≤ 3) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, (¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) ∧ ∀ o, G.IsRecurrentWalk ρ o := by
  have hG : Ok G := ⟨hs, hsym, fun v => G.one_le_deg_of_isStronglyConnected hc v, h3⟩
  haveI : Countable V := G.countable_of_isStronglyConnected hc
  have hnull : G.uniformRotorLaw {ρ | ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x} = 0 := by
    refine measure_mono_null (t := ⋃ p : V × V, {ρ | ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x ∧ x 0 = p.1 ∧ x 1 = p.2}) ?_
      (measure_iUnion_null fun p => ?_)
    · rintro ρ ⟨x, hx⟩
      exact Set.mem_iUnion.2 ⟨(x 0, x 1), x, hx, rfl, rfl⟩
    · by_cases hab : G.Adj p.1 p.2
      · exact null_edge hG p.1 p.2 hab
      · have : {ρ : G.RotorConfig (∅ : Set V) | ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x ∧ x 0 = p.1 ∧ x 1 = p.2} = ∅ := by
          ext ρ
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨x, ⟨-, hadj, -⟩, h0, h1⟩
          exact hab (h0 ▸ h1 ▸ hadj 0)
        rw [this, measure_empty]
  have hae : ∀ᵐ ρ ∂G.uniformRotorLaw, ρ ∉ {ρ : G.RotorConfig (∅ : Set V) | ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x} :=
    measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hae] with ρ hρ
  exact ⟨hρ, fun o => (G.isRecurrentWalk_and_circuitTime_lt_top_of_no_livePath hs hsym hc ρ hρ o).1⟩

end Digraph
end LaplacianGrowth
