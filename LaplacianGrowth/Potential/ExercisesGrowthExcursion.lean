import LaplacianGrowth.Walk.FirstStepIntegral
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Walk.FirstStep

/-!
# `x.vanishing-sum-recurrent` (b): excursions of simple random walk and their reversal

`chapter-discrete-potential-theory.tex` (65beea4), line 3265; solution `chapter-solutions.tex`, lines 2652-2663. This file has the excursions from `K` to
`K`, their probabilities and the reversal of an excursion.

Solution-line map.
* lines 2652-2653 (an excursion `w = v_0, v_1, …, v_m = x` from `K` to `K`): the interior `v_1, …, v_{m-1}` is a list `l` in `paths G (m - 1) w` with
  all entries outside `K`; the event that the walk makes an excursion with `m - 1` interior vertices that ends at `x` is `IsExc K (m - 1) x`.
* lines 2653-2656 (the excursion has probability `(1/deg w) ∏_{i=1}^{m-1} 1/deg(v_i)`): `pathW G w (l ++ [x])`, the product of the step probabilities
  along `w, l, x` (`driverLaw_follows`: the probability of one excursion, by the first step of the walk); `excW` is this product for the lists
  with all entries outside `K` and zero for the other lists.
* line 2659 (summing over excursions): `isExc_iff_follows` (the excursions are disjoint events) and `driverLaw_isExc` (additivity over the
  excursions with a given number of interior vertices).
* lines 2658-2659 (multiplying by `deg w` leaves a product that is unchanged when the path is reversed): `pathW_append_pair`,
  `deg_mul_pathW_reverse`, `deg_mul_excW_reverse`.
* line 2659 (summing over excursions), for the excursions with a given number of interior vertices: `deg_mul_sum_excW`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth

variable {V : Type*}

/-! ### The probability of a path (solution lines 2653-2656) -/

open Classical in
/-- The probability `1/deg a` of the step from `a` to a neighbour `b` on a simple graph (zero when `b` is not a neighbour). -/
noncomputable def stepW (G : Digraph V) (a b : V) : ℝ≥0∞ := if G.Adj a b then (G.deg a : ℝ≥0∞)⁻¹ else 0

theorem stepW_of_adj (G : Digraph V) {a b : V} (h : G.Adj a b) : stepW G a b = (G.deg a : ℝ≥0∞)⁻¹ := by
  unfold stepW
  exact if_pos h

theorem stepW_of_not_adj (G : Digraph V) {a b : V} (h : ¬ G.Adj a b) : stepW G a b = 0 := by
  unfold stepW
  exact if_neg h

/-- The product of the step probabilities along the path `a, l`: for `l = v_1, …, v_n` and `a = v_0` it is `∏_{i=0}^{n-1} 1/deg(v_i)` when the
consecutive vertices are neighbours. -/
noncomputable def pathW (G : Digraph V) : V → List V → ℝ≥0∞
  | _, [] => 1
  | a, b :: l => stepW G a b * pathW G b l

@[simp] theorem pathW_nil (G : Digraph V) (a : V) : pathW G a [] = 1 := rfl

@[simp] theorem pathW_cons (G : Digraph V) (a b : V) (l : List V) : pathW G a (b :: l) = stepW G a b * pathW G b l := rfl

/-- One more step at the end of a path multiplies its probability by the probability of that step. -/
theorem pathW_append_pair (G : Digraph V) (c : V) (t : List V) (b a : V) :
    pathW G c (t ++ [b, a]) = pathW G c (t ++ [b]) * stepW G b a := by
  induction t generalizing c with
  | nil =>
    simp only [List.nil_append, pathW_cons, pathW_nil, mul_one]
  | cons d t ih =>
    rw [List.cons_append, List.cons_append, pathW_cons, pathW_cons, ih, mul_assoc]

/-- Solution lines 2658-2659: for a path `a, l, c` on a symmetric graph, `deg a` times its probability is unchanged when the path is reversed. -/
theorem deg_mul_pathW_reverse (G : Digraph V) (hsym : G.IsSymmetric) (hdeg : ∀ v, 0 < G.deg v) (l : List V) (a c : V) :
    (G.deg a : ℝ≥0∞) * pathW G a (l ++ [c]) = (G.deg c : ℝ≥0∞) * pathW G c (l.reverse ++ [a]) := by
  have hcancel : ∀ v : V, (G.deg v : ℝ≥0∞) * (G.deg v : ℝ≥0∞)⁻¹ = 1 := fun v =>
    ENNReal.mul_inv_cancel (by exact_mod_cast (hdeg v).ne') (ENNReal.natCast_ne_top _)
  induction l generalizing a with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, pathW_cons, pathW_nil, mul_one]
    by_cases h : G.Adj a c
    · rw [stepW_of_adj G h, stepW_of_adj G ((hsym a c).1 h), hcancel a, hcancel c]
    · rw [stepW_of_not_adj G h, stepW_of_not_adj G (fun h' => h ((hsym a c).2 h')), mul_zero, mul_zero]
  | cons b l ih =>
    have hlist : (b :: l).reverse ++ [a] = l.reverse ++ [b, a] := by
      rw [List.reverse_cons, List.append_assoc]
      rfl
    rw [hlist, pathW_append_pair, List.cons_append, pathW_cons, ← mul_assoc, ← mul_assoc, ← ih b]
    by_cases h : G.Adj a b
    · rw [stepW_of_adj G h, stepW_of_adj G ((hsym a b).1 h), hcancel a, one_mul, mul_right_comm, hcancel b, one_mul]
    · rw [stepW_of_not_adj G h, stepW_of_not_adj G (fun h' => h ((hsym a b).2 h')), mul_zero, zero_mul, mul_zero]

/-! ### The paths of a given length (solution lines 2652-2653) -/

/-- The paths with `m` steps from `a`, as the lists `v_1, …, v_m` of the vertices after `a`. -/
def paths [DecidableEq V] (G : Digraph V) : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | m + 1, a => Finset.univ.biUnion fun i : Fin (G.deg a) => (paths G m (G.head a i)).image (List.cons (G.head a i))

theorem mem_paths_zero [DecidableEq V] (G : Digraph V) (a : V) (l : List V) : l ∈ paths G 0 a ↔ l = [] := by
  show l ∈ ({[]} : Finset (List V)) ↔ l = []
  exact Finset.mem_singleton

theorem mem_paths_succ [DecidableEq V] (G : Digraph V) (m : ℕ) (a : V) (l : List V) :
    l ∈ paths G (m + 1) a ↔ ∃ i : Fin (G.deg a), ∃ t ∈ paths G m (G.head a i), G.head a i :: t = l := by
  show l ∈ Finset.univ.biUnion (fun i : Fin (G.deg a) => (paths G m (G.head a i)).image (List.cons (G.head a i))) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

theorem length_of_mem_paths [DecidableEq V] (G : Digraph V) (m : ℕ) (a : V) (l : List V) (h : l ∈ paths G m a) : l.length = m := by
  induction m generalizing a l with
  | zero =>
    rw [(mem_paths_zero G a l).1 h]
    rfl
  | succ m ih =>
    obtain ⟨i, t, ht, rfl⟩ := (mem_paths_succ G m a l).1 h
    rw [List.length_cons, ih _ t ht]

/-- A list along which the product of the step probabilities is not zero is a path. -/
theorem mem_paths_of_pathW_ne_zero [DecidableEq V] (G : Digraph V) (c : V) (t : List V) (a : V) (h : pathW G a (t ++ [c]) ≠ 0) :
    t ∈ paths G t.length a := by
  induction t generalizing a with
  | nil => exact (mem_paths_zero G a []).2 rfl
  | cons b t ih =>
    rw [List.cons_append, pathW_cons] at h
    have hadj : G.Adj a b := by
      by_contra hn
      exact h (by rw [stepW_of_not_adj G hn, zero_mul])
    obtain ⟨i, hi⟩ := hadj
    have ht : pathW G b (t ++ [c]) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
    refine (mem_paths_succ G t.length a (b :: t)).2 ⟨i, t, ?_, by rw [hi]⟩
    rw [hi]
    exact ih b ht

/-! ### Excursions (solution lines 2652-2659) -/

open Classical in
/-- The probability of the excursion `a, l, c` from `K` to `K` with interior `l`: the product of the step probabilities when all the entries of `l`
are outside `K`, and zero for the other lists. -/
noncomputable def excW (G : Digraph V) (K : Finset V) (a c : V) (l : List V) : ℝ≥0∞ :=
  if ∀ v ∈ l, v ∉ K then pathW G a (l ++ [c]) else 0

theorem excW_eq_zero [DecidableEq V] (G : Digraph V) (K : Finset V) (a c : V) (l : List V) (h : l ∉ paths G l.length a) :
    excW G K a c l = 0 := by
  unfold excW
  split_ifs with hK
  · by_contra h0
    exact h (mem_paths_of_pathW_ne_zero G c l a h0)
  · rfl

/-- Solution lines 2658-2659: `deg a` times the probability of an excursion from `a` to `c` is `deg c` times the probability of the reversed
excursion from `c` to `a`. -/
theorem deg_mul_excW_reverse (G : Digraph V) (hsym : G.IsSymmetric) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V) (l : List V)
    (a c : V) : (G.deg a : ℝ≥0∞) * excW G K a c l = (G.deg c : ℝ≥0∞) * excW G K c a l.reverse := by
  have hiff : (∀ v ∈ l.reverse, v ∉ K) ↔ ∀ v ∈ l, v ∉ K := by simp only [List.mem_reverse]
  unfold excW
  by_cases hK : ∀ v ∈ l, v ∉ K
  · rw [if_pos hK, if_pos (hiff.2 hK)]
    exact deg_mul_pathW_reverse G hsym hdeg l a c
  · rw [if_neg hK, if_neg (fun h => hK (hiff.1 h)), mul_zero, mul_zero]

/-- Solution line 2659 (summing over excursions), for the excursions with `m` interior vertices: `deg w` times the sum of the probabilities of the
excursions from `w` to `x` is `deg x` times the sum of the probabilities of the excursions from `x` to `w`. The reversal of lists exchanges the two sums. -/
theorem deg_mul_sum_excW [DecidableEq V] (G : Digraph V) (hsym : G.IsSymmetric) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V) (m : ℕ) (w x : V) :
    (G.deg w : ℝ≥0∞) * ∑ l ∈ paths G m w, excW G K w x l = (G.deg x : ℝ≥0∞) * ∑ l ∈ paths G m x, excW G K x w l := by
  set S : Finset (List V) := paths G m w ∪ (paths G m x).image List.reverse
  have hlen : ∀ l ∈ S, l.length = m := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact length_of_mem_paths G m w l h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      rw [List.length_reverse]
      exact length_of_mem_paths G m x t ht
  have h1 : ∑ l ∈ paths G m w, excW G K w x l = ∑ l ∈ S, excW G K w x l :=
    Finset.sum_subset Finset.subset_union_left fun l hl hnot => excW_eq_zero G K w x l (by rw [hlen l hl]; exact hnot)
  have hsub : paths G m x ⊆ S.image List.reverse := by
    intro l hl
    exact Finset.mem_image.2 ⟨l.reverse, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl), List.reverse_reverse l⟩
  have h2 : ∑ l ∈ paths G m x, excW G K x w l = ∑ l ∈ S.image List.reverse, excW G K x w l :=
    Finset.sum_subset hsub fun l hl hnot => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hl
      exact excW_eq_zero G K x w t.reverse (by rw [List.length_reverse, hlen t ht]; exact hnot)
  rw [h1, h2, Finset.sum_image (fun a _ b _ h => List.reverse_injective h), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => deg_mul_excW_reverse G hsym hdeg K l w x

/-! ### The probability of the excursions with a given number of interior vertices (solution lines 2653-2656) -/

/-- The path makes an excursion that ends at `x` and has `m` interior vertices: `p (m + 1) = x` and `p j ∉ K` for `1 ≤ j ≤ m`. For `x ∈ K` this is the
event `τ_K^+ = m + 1`, `X_{τ_K^+} = x`. -/
def IsExc (K : Finset V) (m : ℕ) (x : V) (p : ℕ → V) : Prop := p (m + 1) = x ∧ ∀ j, 1 ≤ j → j ≤ m → p j ∉ K

/-- Two excursions of the same path that end at `x ∈ K` have the same number of interior vertices. -/
theorem isExc_unique (K : Finset V) (x : V) (hx : x ∈ K) (p : ℕ → V) {m n : ℕ} (h1 : IsExc K m x p) (h2 : IsExc K n x p) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact h2.2 (m + 1) (by omega) (by omega) (by rw [h1.1]; exact hx)
  · exact h1.2 (n + 1) (by omega) (by omega) (by rw [h2.1]; exact hx)

theorem measurableSet_isExc [MeasurableSpace V] (hV : ∀ s : Set V, MeasurableSet s) (K : Finset V) (m : ℕ) (x : V) :
    MeasurableSet {p : ℕ → V | IsExc K m x p} := by
  have hset : {p : ℕ → V | IsExc K m x p} =
      (fun p : ℕ → V => p (m + 1)) ⁻¹' {x} ∩ ⋂ j : ℕ, {p | 1 ≤ j → j ≤ m → p j ∉ K} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact Iff.rfl
  rw [hset]
  refine (measurable_pi_apply (m + 1) (hV _)).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : 1 ≤ j ∧ j ≤ m
  · have hpre : {p : ℕ → V | 1 ≤ j → j ≤ m → p j ∉ K} = (fun p : ℕ → V => p j) ⁻¹' {v | v ∉ K} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      exact ⟨fun h => h hj.1 hj.2, fun h _ _ => h⟩
    rw [hpre]
    exact measurable_pi_apply j (hV _)
  · have huniv : {p : ℕ → V | 1 ≤ j → j ≤ m → p j ∉ K} = Set.univ :=
      Set.eq_univ_of_forall fun p h1 h2 => absurd ⟨h1, h2⟩ hj
    rw [huniv]
    exact MeasurableSet.univ

/-! ### The probability of one excursion (solution lines 2652-2656) -/

/-- The path `p` follows the list `v_1, …, v_m`: `p j = v_j` for `1 ≤ j ≤ m`. -/
def Follows : List V → (ℕ → V) → Prop
  | [], _ => True
  | b :: l, p => p 1 = b ∧ Follows l fun k => p (k + 1)

theorem measurableSet_follows [MeasurableSpace V] (hV : ∀ s : Set V, MeasurableSet s) (l : List V) :
    MeasurableSet {p : ℕ → V | Follows l p} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons b l ih =>
    have hs : Measurable fun p : ℕ → V => fun k => p (k + 1) := measurable_pi_lambda _ fun k => measurable_pi_apply (k + 1)
    exact (measurable_pi_apply 1 (hV {b})).inter (hs ih)

/-- Solution lines 2652-2656: the walk from `a` follows `v_1, …, v_m` with probability `∏_{i=0}^{m-1} 1/deg(v_i)` (`v_0 = a`), the product
`pathW`. For the excursion `w = v_0, v_1, …, v_m = x` this is `(1/deg w) ∏_{i=1}^{m-1} 1/deg(v_i)`. By induction on `m`, with the first step
of the walk (`Digraph.driverLaw_walkPath_firstStep`).
FILL: the induction on `m` is not printed; the solution states the product. -/
theorem driverLaw_follows (G : Digraph V) (hsimp : G.IsSimple) (hdeg : ∀ v, 0 < G.deg v) (l : List V) (a : V) :
    driverLaw {ω | Follows l (G.walkPath a ω)} = pathW G a l := by
  letI : MeasurableSpace V := ⊤
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  induction l generalizing a with
  | nil =>
    show driverLaw Set.univ = 1
    exact measure_univ
  | cons b l ih =>
    have hmeas : ∀ y : V, MeasurableSet {ω : ℕ → ℝ | Follows (b :: l) (seqCons a (G.walkPath y ω))} := fun y =>
      ((Digraph.measurable_seqCons_path a).comp (G.measurable_walkPath y)) (measurableSet_follows hV (b :: l))
    have hset : ∀ y : V, {ω : ℕ → ℝ | Follows (b :: l) (seqCons a (G.walkPath y ω))} =
        {ω : ℕ → ℝ | y = b ∧ Follows l (G.walkPath y ω)} := fun y => rfl
    rw [G.driverLaw_walkPath_firstStep a (hdeg a) (Follows (b :: l)) hmeas, pathW_cons]
    simp only [hset]
    by_cases hadj : G.Adj a b
    · obtain ⟨i0, hi0⟩ := hadj
      rw [stepW_of_adj G ⟨i0, hi0⟩, Finset.sum_eq_single i0]
      · have hs : {ω : ℕ → ℝ | G.head a i0 = b ∧ Follows l (G.walkPath (G.head a i0) ω)} = {ω | Follows l (G.walkPath b ω)} := by
          rw [hi0]
          ext ω
          simp only [Set.mem_setOf_eq, true_and]
        rw [hs, ih b]
      · intro i _ hi
        have hempty : {ω : ℕ → ℝ | G.head a i = b ∧ Follows l (G.walkPath (G.head a i) ω)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hi (hsimp.2 a (h.1.trans hi0.symm))
        rw [hempty, measure_empty, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [stepW_of_not_adj G hadj, zero_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hempty : {ω : ℕ → ℝ | G.head a i = b ∧ Follows l (G.walkPath (G.head a i) ω)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hadj ⟨i, h.1⟩
      rw [hempty, measure_empty, mul_zero]

/-- The list `p 1, …, p m` of the positions after the start. -/
def afterStart : ℕ → (ℕ → V) → List V
  | 0, _ => []
  | m + 1, p => p 1 :: afterStart m fun k => p (k + 1)

theorem length_afterStart (m : ℕ) (p : ℕ → V) : (afterStart m p).length = m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ (ih _)

theorem mem_afterStart (m : ℕ) (p : ℕ → V) (v : V) : v ∈ afterStart m p ↔ ∃ j, 1 ≤ j ∧ j ≤ m ∧ p j = v := by
  induction m generalizing p with
  | zero =>
    simp only [afterStart, List.not_mem_nil, false_iff, not_exists, not_and]
    intro j h1 h2
    omega
  | succ m ih =>
    show v ∈ p 1 :: afterStart m (fun k => p (k + 1)) ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨1, le_rfl, by omega, h.symm⟩
      · exact ⟨j + 1, by omega, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j 2 with hj | hj
      · left
        rw [← h3, show j = 1 by omega]
      · right
        exact ⟨j - 1, by omega, by omega, by rw [show j - 1 + 1 = j by omega]; exact h3⟩

/-- Following `l, x` determines `l` as the list of the positions after the start. -/
theorem follows_append_iff (x : V) (l : List V) (p : ℕ → V) :
    Follows (l ++ [x]) p ↔ l = afterStart l.length p ∧ p (l.length + 1) = x := by
  induction l generalizing p with
  | nil =>
    show (p 1 = x ∧ True) ↔ _
    simp only [and_true, List.length_nil, zero_add]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | cons b l ih =>
    show (p 1 = b ∧ Follows (l ++ [x]) fun k => p (k + 1)) ↔ b :: l = p 1 :: afterStart l.length (fun k => p (k + 1)) ∧ p (l.length + 1 + 1) = x
    rw [ih, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.symm, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1.symm, h2, h3⟩

/-- The positions of the walk after the start form a path of the graph. -/
theorem afterStart_mem_paths [DecidableEq V] (G : Digraph V) (hdeg : ∀ v, 0 < G.deg v) (m : ℕ) (a : V) (ω : ℕ → ℝ) :
    afterStart m (G.walkPath a ω) ∈ paths G m a := by
  induction m generalizing a ω with
  | zero => exact (mem_paths_zero G a _).2 rfl
  | succ m ih =>
    rw [Digraph.walk1_walkPath_eq G a (hdeg a) ω]
    exact (mem_paths_succ G m a _).2 ⟨G.stepIndex a (hdeg a) (ω 0), _, ih _ _, rfl⟩

/-- Solution lines 2652-2653: the event that the walk from `a` makes an excursion with `m` interior vertices ending at `x` is the disjoint
union, over the excursions `a, v_1, …, v_m, x` (`v_i ∉ K`), of the events that the walk follows `v_1, …, v_m, x`. -/
theorem isExc_iff_follows [DecidableEq V] (G : Digraph V) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V) (x : V) (m : ℕ) (a : V) (ω : ℕ → ℝ) :
    IsExc K m x (G.walkPath a ω) ↔
      ∃ l ∈ (paths G m a).filter (fun l => ∀ v ∈ l, v ∉ K), Follows (l ++ [x]) (G.walkPath a ω) := by
  constructor
  · rintro ⟨hx, hK⟩
    refine ⟨afterStart m (G.walkPath a ω), Finset.mem_filter.2 ⟨afterStart_mem_paths G hdeg m a ω, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨j, h1, h2, rfl⟩ := (mem_afterStart m _ v).1 hv
      exact hK j h1 h2
    · rw [follows_append_iff, length_afterStart]
      exact ⟨rfl, hx⟩
  · rintro ⟨l, hl, hf⟩
    obtain ⟨hlp, hlK⟩ := Finset.mem_filter.1 hl
    have hlen := length_of_mem_paths G m a l hlp
    rw [follows_append_iff, hlen] at hf
    refine ⟨hf.2, fun j h1 h2 => hlK _ ?_⟩
    rw [hf.1]
    exact (mem_afterStart m _ _).2 ⟨j, h1, h2, rfl⟩

/-- Solution lines 2653-2656 and 2659: the probability that the walk from `a` makes an excursion with `m` interior vertices that ends at
`x` is the sum of the probabilities of these excursions (`driverLaw_follows`), by additivity over the disjoint events of
`isExc_iff_follows`. -/
theorem driverLaw_isExc [DecidableEq V] (G : Digraph V) (hsimp : G.IsSimple) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V) (x : V) (m : ℕ)
    (a : V) : driverLaw {ω | IsExc K m x (G.walkPath a ω)} = ∑ l ∈ paths G m a, excW G K a x l := by
  classical
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  set E := (paths G m a).filter (fun l => ∀ v ∈ l, v ∉ K) with hE
  have hU : {ω | IsExc K m x (G.walkPath a ω)} = ⋃ l ∈ E, {ω | Follows (l ++ [x]) (G.walkPath a ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    exact isExc_iff_follows G hdeg K x m a ω
  have hd : Set.PairwiseDisjoint (↑E : Set (List V)) fun l => {ω | Follows (l ++ [x]) (G.walkPath a ω)} := by
    intro l hl l' hl' hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    have e1 := (follows_append_iff x l _).1 h
    have e2 := (follows_append_iff x l' _).1 h'
    have hlen : l.length = l'.length := by
      rw [length_of_mem_paths G m a l (Finset.mem_filter.1 hl).1, length_of_mem_paths G m a l' (Finset.mem_filter.1 hl').1]
    rw [e1.1, e2.1, hlen]
  rw [hU, measure_biUnion_finset hd fun l _ => (G.measurable_walkPath a) (measurableSet_follows hV _), hE, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [driverLaw_follows G hsimp hdeg]
  unfold excW
  split_ifs <;> rfl

end LaplacianGrowth.ExercisesGrowth
