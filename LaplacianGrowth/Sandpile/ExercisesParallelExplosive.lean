import LaplacianGrowth.Sandpile.ParallelLemmas
import LaplacianGrowth.Sandpile.TopplingInfOften
import LaplacianGrowth.Rotor.SymmetricEulerian
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Pi.Interval

/-!
# Exercise `x.explosive-background`: three grains per site and one more at the origin on `ℤ²`

Book `chapter-sandpile.tex` at `65beea4`, lines 2582-2590; solution `chapter-solutions.tex` lines 4365-4406 (the first
two paragraphs, lines 4365-4395; the last paragraph is an alternative proof and is not used). The sandpile is
`σ = 3 + δ_0` on `ℤ²`.

The solution's steps, in order:

1. For a site `x`, choose a finite self-avoiding nearest-neighbour path `0 = v_0, …, v_k = x` (`zd_exists_path`),
   lines 4369-4374.
2. Toppling `v_0, …, v_k` once in that order is legal: the origin starts with four grains, and `v_i` starts with three
   grains and receives one grain from `v_{i-1}` before its turn (`zd_isLegal_path`), lines 4375-4379.
3. By `l.parallel-dominates` (a) (library `zd_dominates_a`), `x` eventually topples under parallel toppling
   (`explosive_eventually_topples`), lines 4379-4381.
4. By `l.lemma:toppling-inf-often-criteria` (b) (library `forall_exists_odometer_gt`; `ℤ²` is Eulerian), every site
   topples infinitely often (`explosive_topples_inf_often`), lines 4382-4384.
5. After `t` rounds of parallel toppling every toppled site lies within graph distance `t` of the origin
   (`zd_far_odometer_zero`), so the first `t` rounds contain finitely many topplings (`zd_finite_unstable`), lines
   4387-4389.
6. Ordering the topplings within each round gives a finite legal toppling sequence whose odometer is `u_t`
   (`zd_parallel_legal_of_finite`), lines 4390-4392.
7. By the least action principle `l.lemma:lap` (library `subperm_of_isStable_of_isLegal`) `u_t ≤ u` for the odometer `u`
   of a stabilizing sequence, but `u_t(0)` is unbounded (step 4): the sandpile does not stabilize
   (`explosive_not_stabilizes`), lines 4386-4395.
-/

namespace LaplacianGrowth.ExercisesParallel

open LaplacianGrowth Digraph

/-- The sandpile `σ = 3 + δ_0` on `ℤ²`: four grains at the origin and three grains at every other site
(`chapter-sandpile.tex` lines 2584-2585). -/
def explosiveSandpile : (Fin 2 → ℤ) → ℤ := (fun _ => 3) + Pi.single 0 1

theorem explosiveSandpile_apply (y : Fin 2 → ℤ) : explosiveSandpile y = 3 + if y = 0 then 1 else 0 := by
  simp [explosiveSandpile, Pi.single_apply]

/-- Sanity: `σ(0) = 4` and `σ(𝐞_0) = 3`. -/
example : explosiveSandpile 0 = 4 ∧ explosiveSandpile (Pi.single 0 1) = 3 := by
  decide

/-- A site of `ℤ^d`, `d ≥ 1`, as a non-sink vertex of `zd d` (its out-degree is `2d ≠ 0`). -/
def zdNS {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℤ) : (zd d).NonSink := ⟨v, by show 2 * d ≠ 0; omega⟩

theorem zdCnt_map_zdNS {d : ℕ} (hd : 1 ≤ d) (p : List (Fin d → ℤ)) (y : Fin d → ℤ) :
    zdCnt (p.map (zdNS hd)) y = p.count y := by
  unfold zdCnt
  rw [List.map_map]
  have h : (Subtype.val ∘ zdNS hd : (Fin d → ℤ) → (Fin d → ℤ)) = id := rfl
  rw [h, List.map_id]

/-! ### Every site topples infinitely often -/

/-- Step 1 (solution lines 4369-4374): for every site `x` of `ℤ^d` there is a finite self-avoiding nearest-neighbour path
`0 = v_0, v_1, …, v_k = x`: a list starting at `0`, containing `x`, without repetition, with consecutive entries adjacent.
FILL: the book chooses the path without comment; it is a path of the simple graph of `ℤ^d`, which is connected
(`zd_isStronglyConnected`), obtained by removing the loops of a walk (`SimpleGraph.Walk.bypass`). -/
theorem zd_exists_path (d : ℕ) (x : Fin d → ℤ) :
    ∃ p : List (Fin d → ℤ), p.head? = some 0 ∧ x ∈ p ∧ p.Nodup ∧ p.IsChain (zd d).Adj := by
  classical
  have hne : ∀ a b : Fin d → ℤ, (zd d).Adj a b → a ≠ b := by
    intro a b h hab
    subst hab
    rw [zd_adj_iff] at h
    simp at h
  have hr : (SimpleGraph.fromRel (zd d).Adj).Reachable 0 x := by
    have h : Relation.ReflTransGen (zd d).Adj 0 x := zd_isStronglyConnected d 0 x
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hab ih =>
      exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ a b).2 ⟨hne a b hab, Or.inl hab⟩))
  obtain ⟨w⟩ := hr
  refine ⟨w.bypass.support, ?_, w.bypass.end_mem_support, (SimpleGraph.Walk.bypass_isPath w).support_nodup, ?_⟩
  · rw [← SimpleGraph.Walk.cons_tail_support]
    rfl
  · refine (SimpleGraph.Walk.isChain_adj_support _).imp fun a b hab => ?_
    rcases ((SimpleGraph.fromRel_adj _ a b).1 hab).2 with h | h
    · exact h
    · exact (zd_isSymmetric d b a).1 h

/-- Step 2 (solution lines 4375-4379): toppling the vertices of a self-avoiding nearest-neighbour path once each, in
order, is legal when its first vertex holds at least `2d` grains and every vertex of the path at least `2d - 1`: each
later vertex has not toppled before its turn and has received a grain from the vertex before it. -/
theorem zd_isLegal_path {d : ℕ} (hd : 1 ≤ d) :
    ∀ (τ : (zd d).Sandpile) (p : List (Fin d → ℤ)), p.Nodup → p.IsChain (zd d).Adj →
      (∀ a ∈ p.head?, (2 * d : ℤ) ≤ τ (zdNS hd a)) → (∀ a ∈ p, (2 * d : ℤ) - 1 ≤ τ (zdNS hd a)) →
        (zd d).IsLegal τ (p.map (zdNS hd))
  | _, [], _, _, _, _ => trivial
  | τ, a :: q, hnd, hch, h0, h1 => by
    rw [List.map_cons, Digraph.isLegal_cons]
    have hdeg : (((zd d).deg a : ℕ) : ℤ) = 2 * d := by rw [zd_deg]; push_cast; ring
    have haq : a ∉ q := (List.nodup_cons.1 hnd).1
    have hgain : ∀ b ∈ q, τ (zdNS hd b) ≤ (zd d).topple τ (zdNS hd a) (zdNS hd b) := by
      intro b hb
      have hba : zdNS hd b ≠ zdNS hd a := fun h => haq (by
        have : b = a := congrArg Subtype.val h
        exact this ▸ hb)
      rw [Digraph.topple_apply, if_neg hba]
      have : (0 : ℤ) ≤ (zd d).adj (zdNS hd a) (zdNS hd b) := Int.natCast_nonneg _
      linarith
    refine ⟨?_, zd_isLegal_path hd _ q (List.nodup_cons.1 hnd).2 hch.tail ?_ ?_⟩
    · show (((zd d).deg a : ℕ) : ℤ) ≤ τ (zdNS hd a)
      rw [hdeg]
      exact h0 a rfl
    · intro b hb
      have hab : (zd d).Adj a b := (List.isChain_cons.1 hch).1 b hb
      have hbq : b ∈ q := List.mem_of_mem_head? hb
      have hba : zdNS hd b ≠ zdNS hd a := fun h => haq (by
        have : b = a := congrArg Subtype.val h
        exact this ▸ hbq)
      rw [Digraph.topple_apply, if_neg hba]
      have hadj : (zd d).adj a b = 1 := by
        rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), if_pos hab]
      have hadj' : ((zd d).adj (zdNS hd a) (zdNS hd b) : ℤ) = 1 := by
        show (((zd d).adj a b : ℕ) : ℤ) = 1
        simp [hadj]
      have := h1 b (List.mem_cons_of_mem a hbq)
      linarith
    · intro b hb
      have := h1 b (List.mem_cons_of_mem a hb)
      have := hgain b hb
      linarith

/-- Step 3 (solution lines 4370-4382): every site `x` eventually topples under parallel toppling from `3 + δ_0`: the
path of step 1 is a legal toppling sequence (step 2) that topples `x`, and by `l.parallel-dominates` (a) (library
`zd_dominates_a`) some `u_t` dominates its odometer. -/
theorem explosive_eventually_topples (x : Fin 2 → ℤ) :
    ∃ t : ℕ, 0 < (zd 2).parallelToppleOdometer explosiveSandpile t x := by
  have hd : 1 ≤ 2 := by norm_num
  obtain ⟨p, hp0, hxp, hnd, hch⟩ := zd_exists_path 2 x
  have hleg : (zd 2).IsLegal (zdSandpile explosiveSandpile) (p.map (zdNS hd)) := by
    refine zd_isLegal_path hd _ p hnd hch ?_ ?_
    · intro a ha
      rw [hp0] at ha
      have ha0 : a = 0 := (Option.mem_some_iff.1 ha).symm
      subst ha0
      show (2 * ((2 : ℕ) : ℤ) : ℤ) ≤ explosiveSandpile 0
      rw [explosiveSandpile_apply, if_pos rfl]
      norm_num
    · intro a _
      show (2 * ((2 : ℕ) : ℤ) : ℤ) - 1 ≤ explosiveSandpile a
      rw [explosiveSandpile_apply]
      split_ifs <;> norm_num
  obtain ⟨t, ht⟩ := zd_dominates_a hd explosiveSandpile _ hleg
  refine ⟨t, ?_⟩
  have h1 := ht x
  rw [zdCnt_map_zdNS] at h1
  have h2 : 0 < p.count x := List.count_pos_iff.2 hxp
  omega

/-- `ℤ²` is a locally finite Eulerian digraph (simple, symmetric, strongly connected), the setting of
`l.lemma:toppling-inf-often-criteria`. -/
theorem zd_isEulerianLF (d : ℕ) : (zd d).IsEulerianLF :=
  (zd d).isEulerianLF_of_isSymmetric (zd_isSimple d) (zd_isSymmetric d) (zd_isStronglyConnected d)

/-- Step 4 (solution lines 4382-4384): every site topples infinitely often, by `l.lemma:toppling-inf-often-criteria` (b)
(library `forall_exists_odometer_gt`) applied to step 3. -/
theorem explosive_topples_inf_often (x : Fin 2 → ℤ) (k : ℕ) :
    ∃ t : ℕ, k < (zd 2).parallelToppleOdometer explosiveSandpile t x :=
  (zd 2).forall_exists_odometer_gt (zd_isEulerianLF 2) explosiveSandpile explosive_eventually_topples x k

/-! ### The sandpile does not stabilize -/

/-- Adjacent sites of `ℤ^d` have `ℓ¹` norms (graph distances from the origin) differing by at most one. -/
theorem zd_norm_le_nbr {d : ℕ} (y z : Fin d → ℤ) (h : (zd d).Adj y z) : ∑ k, |y k| ≤ ∑ k, |z k| + 1 := by
  rw [zd_adj_iff] at h
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have := abs_sub_abs_le_abs_sub (y k) (z k)
  linarith

/-- Step 5, the unstable sites (solution lines 4387-4388): if `u_t` vanishes at graph distance at least `t` from the
origin, and `σ₀` is stable off the origin, then every site unstable for `σ_t` lies within graph distance `t`: farther
out, `u_t` vanishes at the site and its neighbours, so `σ_t = σ₀ + Δu_t = σ₀` there. -/
theorem zd_unstable_near {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (hσ : ∀ y, y ≠ 0 → σ₀ y < 2 * d) (t : ℕ)
    (hA : ∀ y, (t : ℤ) ≤ ∑ k, |y k| → (zd d).parallelToppleOdometer σ₀ t y = 0) (y : Fin d → ℤ)
    (hy : (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y) : ∑ k, |y k| ≤ t := by
  by_contra hc
  push Not at hc
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hc
    omega
  have hlap : (zd d).laplacianZ (fun z => (((zd d).parallelToppleOdometer σ₀ t z : ℕ) : ℤ)) y = 0 := by
    simp only [Digraph.laplacianZ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := zd_norm_le_nbr y ((zd d).head y i) ⟨i, rfl⟩
    simp [hA y (by omega), hA ((zd d).head y i) (by omega)]
  have h2 := zd_parallelSandpile_eq hd σ₀ t y
  rw [hlap, add_zero] at h2
  have h3 := hσ y hy0
  omega

/-- Step 5 (solution lines 4387-4388): from a sandpile `σ₀` that is stable off the origin, after `t` rounds of parallel
toppling every toppled site lies within graph distance `t` of the origin (`u_t = 0` at distance `≥ t`), and every
unstable site of `σ_t` within distance `t`. Induction on `t`, with `zd_unstable_near`. -/
theorem zd_far_odometer_zero {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (hσ : ∀ y, y ≠ 0 → σ₀ y < 2 * d) :
    ∀ t : ℕ, (∀ y, (t : ℤ) ≤ ∑ k, |y k| → (zd d).parallelToppleOdometer σ₀ t y = 0) ∧
      ∀ y, (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y → ∑ k, |y k| ≤ t := by
  intro t
  induction t with
  | zero =>
    have hA : ∀ y, ((0 : ℕ) : ℤ) ≤ ∑ k, |y k| → (zd d).parallelToppleOdometer σ₀ 0 y = 0 := fun _ _ => rfl
    exact ⟨hA, zd_unstable_near hd σ₀ hσ 0 hA⟩
  | succ t ih =>
    obtain ⟨hA, hB⟩ := ih
    have hA' : ∀ y, ((t + 1 : ℕ) : ℤ) ≤ ∑ k, |y k| → (zd d).parallelToppleOdometer σ₀ (t + 1) y = 0 := by
      intro y hy
      push_cast at hy
      rw [zd_odometer_succ hd, hA y (by omega), if_neg]
      intro h
      have := hB y h
      omega
    exact ⟨hA', zd_unstable_near hd σ₀ hσ (t + 1) hA'⟩

/-- Step 5 (solution lines 4388-4389): the first `t` rounds contain finitely many topplings: the unstable sites of `σ_s`
lie in the box `[-s, s]^d`. -/
theorem zd_finite_unstable {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (hσ : ∀ y, y ≠ 0 → σ₀ y < 2 * d) (s : ℕ) :
    {y | (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ s y}.Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -(s : ℤ)) (fun _ => (s : ℤ))).subset fun y hy => ?_
  have h := (zd_far_odometer_zero hd σ₀ hσ s).2 y hy
  have hk : ∀ k, |y k| ≤ s := fun k =>
    le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ k)) h
  exact ⟨fun k => (abs_le.1 (hk k)).1, fun k => (abs_le.1 (hk k)).2⟩

/-- Step 6 (solution lines 4390-4392): if the first `t` rounds of parallel toppling contain finitely many topplings
(finitely many unstable sites in each round `s < t`), then ordering the topplings within each round gives a finite legal
toppling sequence whose odometer is `u_t`: toppling distinct unstable sites one after the other is legal
(`isLegal_of_nodup_unstable`). -/
theorem zd_parallel_legal_of_finite {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (t : ℕ)
    (hfin : ∀ s < t, {y | (2 * d : ℤ) ≤ (zd d).parallelSandpile σ s y}.Finite) :
    ∃ L : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) L ∧
      ∀ y, zdCnt L y = (zd d).parallelToppleOdometer σ t y := by
  have hne : ∀ y : Fin d → ℤ, (zd d).deg y ≠ 0 := fun y => by show 2 * d ≠ 0; omega
  have hdeg : ∀ y : Fin d → ℤ, (((zd d).deg y : ℕ) : ℤ) = 2 * d := fun y => by rw [zd_deg]; push_cast; ring
  induction t with
  | zero => exact ⟨[], (zd d).isLegal_nil _, fun y => by simp [zdCnt, Digraph.parallelToppleOdometer,
      Digraph.parallelToppling]⟩
  | succ t ih =>
    obtain ⟨L, hL, hLc⟩ := ih fun s hs => hfin s (by omega)
    have hheight : ∀ w : (zd d).NonSink,
        (zd d).toppleList (zdSandpile σ) L w = (zd d).parallelSandpile σ t w.1 := by
      intro w
      rw [zd_toppleList_apply, zd_parallelSandpile_eq hd σ t]
      have hf : (fun y => (zdCnt L y : ℤ)) = fun y => (((zd d).parallelToppleOdometer σ t y : ℕ) : ℤ) := by
        funext y
        rw [hLc y]
      rw [hf]
      rfl
    have hunst : ∀ w : (zd d).NonSink, (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1 →
        (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) L) w := by
      intro w hw
      unfold Digraph.IsUnstable
      rw [hheight, hdeg]
      exact hw
    classical
    let M : List (zd d).NonSink :=
      ((hfin t (by omega)).toFinset.preimage Subtype.val Subtype.val_injective.injOn).toList
    have hMmem : ∀ w, w ∈ M ↔ (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1 := by
      intro w
      simp [M]
    refine ⟨L ++ M, (Digraph.isLegal_append _ _ _ _).2 ⟨hL, ?_⟩, fun y => ?_⟩
    · exact (zd d).isLegal_of_nodup_unstable _ _ (Finset.nodup_toList _) fun w hw => hunst w ((hMmem w).1 hw)
    · rw [zdCnt_append, hLc y, zd_odometer_succ hd]
      congr 1
      rw [show y = (⟨y, hne y⟩ : (zd d).NonSink).1 from rfl, zdCnt_eq_count]
      by_cases hy : (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t y
      · rw [if_pos hy]
        exact List.count_eq_one_of_mem (Finset.nodup_toList _) ((hMmem _).2 hy)
      · rw [if_neg hy]
        exact List.count_eq_zero.2 fun hmem => hy ((hMmem _).1 hmem)

/-- Step 7 (solution lines 4386-4395): `3 + δ_0` does not stabilize. If a finite legal sequence `xs` ended stable, then
for every `t` the finite legal sequence of step 6 (with step 5) has odometer `u_t`, and by the least action principle
`l.lemma:lap` (library `subperm_of_isStable_of_isLegal`) `u_t(0)` is at most the number `u(0)` of topplings of the origin
in `xs`; but `u_t(0)` is unbounded by step 4. -/
theorem explosive_not_stabilizes : ¬ (zd 2).Stabilizes (zdSandpile explosiveSandpile) := by
  have hd : 1 ≤ 2 := by norm_num
  rintro ⟨xs, -, hst⟩
  have hσ : ∀ y, y ≠ 0 → explosiveSandpile y < 2 * ((2 : ℕ) : ℤ) := by
    intro y hy
    rw [explosiveSandpile_apply, if_neg hy]
    norm_num
  obtain ⟨t, ht⟩ := explosive_topples_inf_often 0 (xs.count (zdNS hd 0))
  obtain ⟨L, hL, hLc⟩ :=
    zd_parallel_legal_of_finite hd explosiveSandpile t fun s _ => zd_finite_unstable hd explosiveSandpile hσ s
  have h1 := ((zd 2).subperm_of_isStable_of_isLegal (zdSandpile explosiveSandpile) xs L hst hL).count_le (zdNS hd 0)
  have h2 : zdCnt L 0 = L.count (zdNS hd 0) := zdCnt_eq_count L (zdNS hd 0)
  have h3 := hLc 0
  omega

end LaplacianGrowth.ExercisesParallel
