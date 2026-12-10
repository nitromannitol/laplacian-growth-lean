import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Walk.FirstStep
import LaplacianGrowth.Walk.HitTime
import Mathlib.Probability.ProductMeasure

/-!
# Paths of simple random walk in the plane as words in the four steps

The tool behind the solutions of `x.beurling-needs-connected` and `x.halfline-independence`
(`chapter-solutions.tex`, lines 3748-3807): an event of simple random walk on `ℤ²` that is decided by the first `n + 1`
sites of the path has probability `∑_t 4^{-n} 1{the path with steps t is in the event}`, the sum over the `4^n`
words `t` of `n` steps. A reflection of the lattice that maps steps to steps, and the reversal of a path, act on these
words by bijections, so they preserve such probabilities. These are the "probability-preserving bijections" and the
"symmetry" of the solutions, written out (FILL: the book uses them without proof).

The step of the walk with instruction `u` is the out-edge `idx u` (`BallExit.idx`); the path from `x` with steps
`s` is `pathOf x s`, and `walkPath x ω = pathOf x (idx ∘ ω)` (`walkPath_eq_pathOf`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

open Classical

namespace LaplacianGrowth.ExternalDLA.BeurlingPaths

open BallExit

/-- The displacement `δ_k` of the step `k` (the head of the out-edge `k` at the origin). -/
def step (k : Fin (2 * 2)) : Fin 2 → ℤ := (zd 2).head 0 k

/-- The out-edge `k` at `x` goes to `x + δ_k`. -/
theorem head_eq (x : Fin 2 → ℤ) (k : Fin (2 * 2)) : (zd 2).head x k = x + step k := by
  have h := KilledGreenFacts.head_add (d := 2) 0 x k
  rw [zero_add] at h
  rw [h, step, add_comm]

/-- The path from `x` whose `i`-th step is `s i`. -/
def pathOf (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) : ℕ → Fin 2 → ℤ
  | 0 => x
  | i + 1 => (zd 2).head (pathOf x s i) (s i)

theorem pathOf_zero (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) : pathOf x s 0 = x := rfl

theorem pathOf_succ (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) (i : ℕ) :
    pathOf x s (i + 1) = (zd 2).head (pathOf x s i) (s i) := rfl

/-- `pathOf x s i = x + ∑_{k<i} δ_{s k}`. -/
theorem pathOf_eq_sum (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) (i : ℕ) :
    pathOf x s i = x + ∑ k ∈ Finset.range i, step (s k) := by
  induction i with
  | zero => simp [pathOf_zero]
  | succ i ih => rw [pathOf_succ, head_eq, ih, Finset.sum_range_succ, add_assoc]

/-- The path up to time `n` depends only on the first `n` steps. -/
theorem pathOf_congr (x : Fin 2 → ℤ) {s s' : ℕ → Fin (2 * 2)} {n : ℕ} (h : ∀ k < n, s k = s' k) {i : ℕ}
    (hi : i ≤ n) : pathOf x s i = pathOf x s' i := by
  rw [pathOf_eq_sum, pathOf_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [h k (by have := Finset.mem_range.1 hk; omega)]

/-- Simple random walk from `x` is the path with steps `idx (ω k)`. -/
theorem walkPath_eq_pathOf (x : Fin 2 → ℤ) (ω : ℕ → ℝ) :
    ∀ i, (zd 2).walkPath x ω i = pathOf x (fun k => idx one_le_two (ω k)) i
  | 0 => rfl
  | i + 1 => by rw [walkPath_succ_zd one_le_two, walkPath_eq_pathOf x ω i]; rfl

/-- A word `t` of `n` steps, extended by the step `0` after time `n`. -/
def ext {n : ℕ} (t : Fin n → Fin (2 * 2)) (k : ℕ) : Fin (2 * 2) := if h : k < n then t ⟨k, h⟩ else 0

/-- An event of paths decided by the first `n + 1` sites. -/
def Decided (n : ℕ) (E : Set (ℕ → Fin 2 → ℤ)) : Prop :=
  ∀ p p' : ℕ → Fin 2 → ℤ, (∀ i ≤ n, p i = p' i) → p ∈ E → p' ∈ E

/-- The probability `1/4` of each step. -/
def q4 : ℝ≥0∞ := (2 * ((2 : ℕ) : ℝ≥0∞))⁻¹

/-- The instructions whose first `n` steps are the word `t`. -/
def cell (n : ℕ) (t : Fin n → Fin (2 * 2)) : Set (ℕ → ℝ) :=
  Set.pi (↑(Finset.range n)) fun k => {u : ℝ | idx one_le_two u = ext t k}

theorem measurableSet_idx (k : Fin (2 * 2)) : MeasurableSet {u : ℝ | idx one_le_two u = k} :=
  (Digraph.walk1_measurable_stepIndex (zd 2) 0 (by simp [zd])) (measurableSet_singleton k)

theorem measurableSet_cell (n : ℕ) (t : Fin n → Fin (2 * 2)) : MeasurableSet (cell n t) :=
  MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ => measurableSet_idx _

/-- Each word of `n` steps has probability `4^{-n}`. -/
theorem driverLaw_cell (n : ℕ) (t : Fin n → Fin (2 * 2)) : driverLaw (cell n t) = q4 ^ n := by
  unfold cell driverLaw
  rw [Measure.infinitePi_pi _ fun k _ => measurableSet_idx _]
  have h : ∀ k ∈ Finset.range n, stepLaw {u : ℝ | idx one_le_two u = ext t k} = q4 := fun k _ =>
    stepLaw_idx one_le_two _
  rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

/-- An event decided by the first `n + 1` sites is the union of the cells of the words that it contains. -/
theorem walkEvent_eq (x : Fin 2 → ℤ) (n : ℕ) (E : Set (ℕ → Fin 2 → ℤ)) (hE : Decided n E) :
    {ω | (zd 2).walkPath x ω ∈ E} =
      ⋃ t ∈ (Finset.univ.filter fun t : Fin n → Fin (2 * 2) => pathOf x (ext t) ∈ E), cell n t := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    cell, Set.mem_pi, Finset.mem_coe]
  constructor
  · intro hω
    refine ⟨fun k => idx one_le_two (ω k.1), ?_, fun k hk => ?_⟩
    · refine hE _ _ (fun i hi => ?_) hω
      rw [walkPath_eq_pathOf]
      exact pathOf_congr x (fun k hk => by simp [ext, hk]) hi
    · have hk' : k < n := Finset.mem_range.1 hk
      simp [ext, hk']
  · rintro ⟨t, ht, hω⟩
    refine hE _ _ (fun i hi => ?_) ht
    rw [walkPath_eq_pathOf]
    refine pathOf_congr x (fun k hk => ?_) hi
    exact (hω k (Finset.mem_range.2 hk)).symm

theorem cell_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (cell n)) := by
  intro t t' htt'
  refine Set.disjoint_left.2 fun ω h h' => htt' (funext fun k => ?_)
  simp only [cell, Set.mem_pi, Finset.mem_coe] at h h'
  have h1 := h k.1 (Finset.mem_range.2 k.2)
  have h2 := h' k.1 (Finset.mem_range.2 k.2)
  simp only [Set.mem_setOf_eq, ext, dif_pos k.2] at h1 h2
  exact h1.symm.trans h2

theorem measurableSet_walkEvent (x : Fin 2 → ℤ) (n : ℕ) (E : Set (ℕ → Fin 2 → ℤ)) (hE : Decided n E) :
    MeasurableSet {ω | (zd 2).walkPath x ω ∈ E} := by
  rw [walkEvent_eq x n E hE]
  exact Finset.measurableSet_biUnion _ fun t _ => measurableSet_cell n t

/-- The sum `∑_t 4^{-n} 1{pathOf x t ∈ E}` over the words of `n` steps. -/
def psum (x : Fin 2 → ℤ) (n : ℕ) (E : Set (ℕ → Fin 2 → ℤ)) : ℝ≥0∞ :=
  ∑ t : Fin n → Fin (2 * 2), if pathOf x (ext t) ∈ E then q4 ^ n else 0

/-- The probability of an event decided by the first `n + 1` sites is the sum over the words of `n` steps. -/
theorem driverLaw_walkEvent (x : Fin 2 → ℤ) (n : ℕ) (E : Set (ℕ → Fin 2 → ℤ)) (hE : Decided n E) :
    driverLaw {ω | (zd 2).walkPath x ω ∈ E} = psum x n E := by
  rw [walkEvent_eq x n E hE, measure_biUnion_finset (fun t _ t' _ h => cell_disjoint n h)
    (fun t _ => measurableSet_cell n t), Finset.sum_filter, psum]
  exact Finset.sum_congr rfl fun t _ => by rw [driverLaw_cell]

/-! ### Concatenation of words (the Markov property at a fixed time) -/

theorem ext_append_left {j t' : ℕ} (s1 : Fin j → Fin (2 * 2)) (s2 : Fin t' → Fin (2 * 2)) {k : ℕ} (hk : k < j) :
    ext (Fin.append s1 s2) k = ext s1 k := by
  rw [ext, dif_pos (show k < j + t' by omega), ext, dif_pos hk]
  exact Fin.append_left s1 s2 ⟨k, hk⟩

theorem ext_append_right {j t' : ℕ} (s1 : Fin j → Fin (2 * 2)) (s2 : Fin t' → Fin (2 * 2)) {m : ℕ}
    (hm : m < t') : ext (Fin.append s1 s2) (j + m) = ext s2 m := by
  rw [ext, dif_pos (show j + m < j + t' by omega), ext, dif_pos hm]
  exact Fin.append_right s1 s2 ⟨m, hm⟩

/-- The path after time `j`, seen from its site at time `j`: its `i`-th site is `p (j + i) - p j`. -/
def tailFrom (j : ℕ) (p : ℕ → Fin 2 → ℤ) : ℕ → Fin 2 → ℤ := fun i => p (j + i) - p j

theorem tailFrom_pathOf (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) (j i : ℕ) :
    tailFrom j (pathOf x s) i = pathOf 0 (fun m => s (j + m)) i := by
  show pathOf x s (j + i) - pathOf x s j = _
  rw [pathOf_eq_sum, pathOf_eq_sum, pathOf_eq_sum, Finset.sum_range_add, zero_add]
  abel

/-- The sum over the words of `j + t'` steps of an event "the first `j` steps are in `P` and the path after time
`j`, seen from its site at time `j`, is in `B`" is the product of the two sums: the walk after time `j` is a walk
from its site at time `j`, independent of the first `j` steps. -/
theorem psum_concat (x : Fin 2 → ℤ) (j t' : ℕ) (P B : Set (ℕ → Fin 2 → ℤ)) (hP : Decided j P)
    (hB : Decided t' B) :
    psum x (j + t') {p | p ∈ P ∧ tailFrom j p ∈ B} = psum x j P * psum 0 t' B := by
  unfold psum
  rw [← (Fin.appendEquiv j t').sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
  simp only [show (Fin.appendEquiv j t') (s1, s2) = Fin.append s1 s2 from rfl, Set.mem_setOf_eq]
  have h1 : pathOf x (ext (Fin.append s1 s2)) ∈ P ↔ pathOf x (ext s1) ∈ P := by
    have e : ∀ i ≤ j, pathOf x (ext (Fin.append s1 s2)) i = pathOf x (ext s1) i := fun i hi =>
      pathOf_congr x (fun k hk => ext_append_left s1 s2 hk) hi
    exact ⟨fun h => hP _ _ e h, fun h => hP _ _ (fun i hi => (e i hi).symm) h⟩
  have h2 : tailFrom j (pathOf x (ext (Fin.append s1 s2))) ∈ B ↔ pathOf 0 (ext s2) ∈ B := by
    have e : ∀ i ≤ t', tailFrom j (pathOf x (ext (Fin.append s1 s2))) i = pathOf 0 (ext s2) i := fun i hi => by
      rw [tailFrom_pathOf]
      exact pathOf_congr 0 (fun m hm => ext_append_right s1 s2 hm) hi
    exact ⟨fun h => hB _ _ e h, fun h => hB _ _ (fun i hi => (e i hi).symm) h⟩
  simp only [h1, h2, pow_add]
  by_cases ha : pathOf x (ext s1) ∈ P <;> by_cases hb : pathOf 0 (ext s2) ∈ B <;> simp [ha, hb]

/-! ### Reversal of a path -/

/-- The opposite step: `δ_{negK k} = -δ_k`. -/
def negK (k : Fin (2 * 2)) : Fin (2 * 2) := ⟨(k.val + 2) % 4, by have := k.isLt; omega⟩

theorem step_negK (k : Fin (2 * 2)) : step (negK k) = -step k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [step, negK, zd]

theorem negK_negK (k : Fin (2 * 2)) : negK (negK k) = k := by
  fin_cases k <;> rfl

/-- The reversed word: its `i`-th step is the opposite of the `(n - 1 - i)`-th step of `t`. -/
def revWord {n : ℕ} (t : Fin n → Fin (2 * 2)) : Fin n → Fin (2 * 2) := fun i => negK (t (Fin.rev i))

theorem revWord_revWord {n : ℕ} (t : Fin n → Fin (2 * 2)) : revWord (revWord t) = t := by
  funext i
  simp [revWord, negK_negK]

/-- The reversal of the path up to time `n`, translated to start at the origin: its `i`-th site is
`p (n - i) - p n`. -/
theorem pathOf_revWord {n : ℕ} (t : Fin n → Fin (2 * 2)) :
    ∀ i ≤ n, pathOf 0 (ext (revWord t)) i = pathOf 0 (ext t) (n - i) - pathOf 0 (ext t) n := by
  intro i
  induction i with
  | zero => intro _; simp [pathOf_zero]
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    rw [pathOf_succ, head_eq, ih hi'.le]
    have e : n - i = (n - (i + 1)) + 1 := by omega
    have e1 : ext (revWord t) i = negK (t ⟨n - (i + 1), by omega⟩) := by
      rw [ext, dif_pos hi']
      show negK (t (Fin.rev ⟨i, hi'⟩)) = _
      congr 2
    have e2 : ext t (n - (i + 1)) = t ⟨n - (i + 1), by omega⟩ := by
      rw [ext, dif_pos (show n - (i + 1) < n by omega)]
    rw [e, pathOf_succ, head_eq, e1, e2, step_negK]
    abel

/-- Reversal preserves the sums over words: if the reversed path of `p` is in `F` exactly when `p` is in `E`, the
two sums are equal. -/
theorem psum_rev (n : ℕ) (E F : Set (ℕ → Fin 2 → ℤ))
    (h : ∀ t : Fin n → Fin (2 * 2), pathOf 0 (ext t) ∈ E ↔ pathOf 0 (ext (revWord t)) ∈ F) :
    psum 0 n E = psum 0 n F := by
  unfold psum
  let e : (Fin n → Fin (2 * 2)) ≃ (Fin n → Fin (2 * 2)) :=
    ⟨revWord, revWord, revWord_revWord, revWord_revWord⟩
  refine (Finset.sum_congr rfl fun t _ => ?_).trans
    (e.sum_comp fun s => if pathOf 0 (ext s) ∈ F then q4 ^ n else 0)
  show _ = if pathOf 0 (ext (revWord t)) ∈ F then q4 ^ n else 0
  rw [h t]

/-! ### Reflection across a vertical line -/

/-- The reflection `x ↦ (c - x_1, x_2)` across the vertical line `{x_1 = c/2}`. -/
def refl (c : ℤ) (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![c - x 0, x 1]

/-- The step exchanged with `k` by the reflection: `0 ↔ 2` (the steps `±𝐞_1`), `1` and `3` fixed. -/
def swapK (k : Fin (2 * 2)) : Fin (2 * 2) := ⟨if k.val = 0 then 2 else if k.val = 2 then 0 else k.val, by
  have := k.isLt; split_ifs <;> omega⟩

theorem swapK_swapK (k : Fin (2 * 2)) : swapK (swapK k) = k := by
  fin_cases k <;> rfl

theorem refl_add_step (c : ℤ) (v : Fin 2 → ℤ) (k : Fin (2 * 2)) :
    refl c (v + step k) = refl c v + step (swapK k) := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [refl, step, swapK, zd] <;> ring

theorem refl_refl (c : ℤ) (x : Fin 2 → ℤ) : refl c (refl c x) = x := by
  ext i; fin_cases i <;> simp [refl]

theorem refl_injective (c : ℤ) : Function.Injective (refl c) :=
  Function.LeftInverse.injective (refl_refl c)

theorem pathOf_refl (c : ℤ) (x : Fin 2 → ℤ) (s : ℕ → Fin (2 * 2)) :
    ∀ i, pathOf (refl c x) (fun k => swapK (s k)) i = refl c (pathOf x s i)
  | 0 => rfl
  | i + 1 => by rw [pathOf_succ, pathOf_succ, head_eq, head_eq, pathOf_refl c x s i, refl_add_step]

/-- The reflection preserves the sums over words: if `refl c ∘ p ∈ E` exactly when `p ∈ F`, the sum for `E` from
`refl c x` equals the sum for `F` from `x`. -/
theorem psum_refl (c : ℤ) (x : Fin 2 → ℤ) (n : ℕ) (E F : Set (ℕ → Fin 2 → ℤ)) (hE : Decided n E)
    (h : ∀ p : ℕ → Fin 2 → ℤ, (fun i => refl c (p i)) ∈ E ↔ p ∈ F) :
    psum (refl c x) n E = psum x n F := by
  unfold psum
  let e : (Fin n → Fin (2 * 2)) ≃ (Fin n → Fin (2 * 2)) :=
    ⟨fun t i => swapK (t i), fun t i => swapK (t i), fun t => by simp [swapK_swapK],
      fun t => by simp [swapK_swapK]⟩
  refine (e.sum_comp fun s => if pathOf (refl c x) (ext s) ∈ E then q4 ^ n else 0).symm.trans
    (Finset.sum_congr rfl fun t _ => ?_)
  show (if pathOf (refl c x) (ext fun i => swapK (t i)) ∈ E then q4 ^ n else 0) = _
  have hp : ∀ i ≤ n, pathOf (refl c x) (ext fun i => swapK (t i)) i = refl c (pathOf x (ext t) i) :=
    fun i hi => by
      rw [← pathOf_refl c x (ext t) i]
      exact pathOf_congr _ (fun k hk => by simp [ext, hk]) hi
  have hiff : pathOf (refl c x) (ext fun i => swapK (t i)) ∈ E ↔ pathOf x (ext t) ∈ F := by
    rw [← h]
    exact ⟨fun hh => hE _ _ hp hh, fun hh => hE _ _ (fun i hi => (hp i hi).symm) hh⟩
  rw [hiff]

end LaplacianGrowth.ExternalDLA.BeurlingPaths
