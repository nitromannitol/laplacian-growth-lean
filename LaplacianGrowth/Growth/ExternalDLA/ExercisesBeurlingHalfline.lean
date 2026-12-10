import LaplacianGrowth.Growth.ExternalDLA.ExercisesBeurlingReflect
import Mathlib.Probability.Independence.Basic

/-!
# The two half-lines: the steps of the solution of `x.halfline-independence`

The solution (`chapter-solutions.tex`, lines 3770-3807), step by step. Indices: the book's `E_{n,j}` with `n, j ≥ 1`
is `eSet n j` here with the book's `n, j` equal to `n + 1, j + 1`.

* Lines 3771-3773: it is enough to show that `V_-^c` and `V_+` are independent (`compl_step`).
* Lines 3775-3777: `E_{n,j}`: `T ≥ j`, `X_j = -n𝐞_1`, and at times `1, …, j-1` no point `k𝐞_1` with `k > -n`
  (`eSet`, the condition on the path).
* Lines 3777-3785: the memoryless property of `T` and the Markov property at time `j` give
  `P(E_{n,j} and the translated path after time j avoids Λ_+) = P(E_{n,j}) P(V_+)` (`piece_prob`; memorylessness is
  `g_add`, the Markov property is `BeurlingPaths.psum_concat`).
* Lines 3786-3790: these events are disjoint and their union is `V_-^c ∩ V_+` (`decomp`, `piece_disjoint`): `-n𝐞_1` is
  the rightmost site of `Λ_-` visited and `j` is the last visit to it.
* Lines 3792-3795: reversing the path up to time `j` and translating by `n𝐞_1` is a probability-preserving bijection
  from `E_{n,j}` to "the walk first hits `Λ_+ \ {0}` at time `j`, at `n𝐞_1`" (`rev_iff`, `psum_eSet_eq`).
* Lines 3795-3800: by symmetry between the half-lines, `∑_{n,j} P(E_{n,j}) = P(V_-^c)` (`sum_E_eq`; the symmetry is the
  reflection `x_1 ↦ -x_1`, `psum_gSet_eq`).
* Lines 3800-3806: summing gives `P(V_-^c ∩ V_+) = P(V_+) P(V_-^c)` (`indep_compl`).

The walk `X = walkPath 0 (W ω)` and `T` live on a probability space `(Ω, μ)`; their joint law is the product
(`measure_joint`): every event here is `{X ∈ A_T}` for path events `A_k` decided by the first `k + 1` sites, and its
probability is `∑_k P{T = k} · P{X ∈ A_k}` (FILL: the solution uses this product structure without writing it).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace LaplacianGrowth.ExternalDLA.Halfline

open BeurlingPaths BeurlingReflect

/-! ### Sets of sites and of paths -/

/-- `Λ_+ = {k𝐞_1 : k ≥ 0}`. -/
def posAx : Set (Fin 2 → ℤ) := {x | x 1 = 0 ∧ 0 ≤ x 0}

/-- `Λ_- = {k𝐞_1 : k < 0}`. -/
def negAx : Set (Fin 2 → ℤ) := {x | x 1 = 0 ∧ x 0 < 0}

/-- `Λ_+ \ {0} = {k𝐞_1 : k > 0}`. -/
def posAx' : Set (Fin 2 → ℤ) := {x | x 1 = 0 ∧ 0 < x 0}

/-- `{k𝐞_1 : k > -n}`. -/
def rightOf (n : ℕ) : Set (Fin 2 → ℤ) := {x | x 1 = 0 ∧ -(n : ℤ) < x 0}

/-- The paths whose sites at times `1, …, k` avoid `A`. -/
def avoid (A : Set (Fin 2 → ℤ)) (k : ℕ) : Set (ℕ → Fin 2 → ℤ) := {p | ∀ i, 1 ≤ i → i ≤ k → p i ∉ A}

/-- The path condition of `E_{n+1,j+1}` (lines 3775-3777): `X_{j+1} = -(n+1)𝐞_1` and at times `1, …, j` no point
`k𝐞_1` with `k > -(n+1)`. -/
def eSet (n j : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
  {p | p (j + 1) = -eL (n + 1) ∧ ∀ i, 1 ≤ i → i < j + 1 → p i ∉ rightOf (n + 1)}

/-- `E_{n+1,j+1}` together with "the path after time `j+1`, translated by `(n+1)𝐞_1`, avoids `Λ_+` up to time `k`"
(lines 3779-3782). -/
def pieceSet (n j k : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
  {p | j + 1 ≤ k ∧ p ∈ eSet n j ∧ tailFrom (j + 1) p ∈ avoid posAx (k - (j + 1))}

/-- The walk first hits `Λ_+ \ {0}` at time `j + 1`, at `(n+1)𝐞_1` (line 3794). -/
def fSet (n j : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
  {q | q (j + 1) = eL (n + 1) ∧ ∀ i, 1 ≤ i → i < j + 1 → q i ∉ posAx'}

/-- The walk first hits `A` at time `j + 1`. -/
def firstHit (A : Set (Fin 2 → ℤ)) (j : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
  {q | q (j + 1) ∈ A ∧ ∀ i, 1 ≤ i → i < j + 1 → q i ∉ A}

/-! ### Decided events -/

theorem decided_mono {j k : ℕ} {P : Set (ℕ → Fin 2 → ℤ)} (hP : Decided j P) (hjk : j ≤ k) : Decided k P :=
  fun p p' h hp => hP p p' (fun i hi => h i (hi.trans hjk)) hp

theorem decided_avoid (A : Set (Fin 2 → ℤ)) (k : ℕ) : Decided k (avoid A k) :=
  fun p p' h hp i hi1 hik => by rw [← h i hik]; exact hp i hi1 hik

theorem decided_eSet (n j : ℕ) : Decided (j + 1) (eSet n j) := by
  intro p p' h ⟨h1, h2⟩
  refine ⟨by rw [← h _ le_rfl]; exact h1, fun i hi1 hij => ?_⟩
  rw [← h i hij.le]
  exact h2 i hi1 hij

theorem decided_fSet (n j : ℕ) : Decided (j + 1) (fSet n j) := by
  intro p p' h ⟨h1, h2⟩
  refine ⟨by rw [← h _ le_rfl]; exact h1, fun i hi1 hij => ?_⟩
  rw [← h i hij.le]
  exact h2 i hi1 hij

theorem decided_firstHit (A : Set (Fin 2 → ℤ)) (j : ℕ) : Decided (j + 1) (firstHit A j) := by
  intro p p' h ⟨h1, h2⟩
  refine ⟨by rw [← h _ le_rfl]; exact h1, fun i hi1 hij => ?_⟩
  rw [← h i hij.le]
  exact h2 i hi1 hij

theorem decided_pieceSet (n j k : ℕ) : Decided k (pieceSet n j k) := by
  intro p p' h ⟨hk, he, ht⟩
  refine ⟨hk, decided_eSet n j p p' (fun i hi => h i (hi.trans hk)) he, fun i hi1 hik => ?_⟩
  have e : tailFrom (j + 1) p' i = tailFrom (j + 1) p i := by
    simp only [tailFrom]
    rw [h (j + 1 + i) (by omega), h (j + 1) hk]
  rw [e]
  exact ht i hi1 hik

theorem psum_eq_of_decided (x : Fin 2 → ℤ) {j k : ℕ} {P : Set (ℕ → Fin 2 → ℤ)} (hP : Decided j P) (hjk : j ≤ k) :
    psum x k P = psum x j P := by
  rw [← driverLaw_walkEvent x k P (decided_mono hP hjk), ← driverLaw_walkEvent x j P hP]

theorem psum_empty (x : Fin 2 → ℤ) (k : ℕ) : psum x k ∅ = 0 := by
  simp [psum]

/-- A countable disjoint union of events decided by the first `j + 1` sites. -/
theorem psum_iUnion (x : Fin 2 → ℤ) (j : ℕ) (F : ℕ → Set (ℕ → Fin 2 → ℤ)) (hF : ∀ n, Decided j (F n))
    (hd : Pairwise (Function.onFun Disjoint F)) :
    psum x j (⋃ n, F n) = ∑' n, psum x j (F n) := by
  have hU : Decided j (⋃ n, F n) := fun p p' h hp => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨n, hF n p p' h hn⟩
  rw [← driverLaw_walkEvent x j _ hU]
  have e : {ω | (zd 2).walkPath x ω ∈ ⋃ n, F n} = ⋃ n, {ω | (zd 2).walkPath x ω ∈ F n} := by
    ext ω; simp
  rw [e, measure_iUnion (f := fun n => {ω | (zd 2).walkPath x ω ∈ F n}) (fun m n hmn => Set.disjoint_left.2 fun ω h h' =>
    Set.disjoint_left.1 (hd hmn) h h') fun n => measurableSet_walkEvent x j _ (hF n)]
  exact tsum_congr fun n => driverLaw_walkEvent x j _ (hF n)

/-! ### The joint law of the walk and `T` -/

section Joint

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ} {T : Ω → ℕ}

/-- The event `{X ∈ A_T}`. -/
def jointSet (W : Ω → ℕ → ℝ) (T : Ω → ℕ) (A : ℕ → Set (ℕ → Fin 2 → ℤ)) : Set Ω :=
  {ω | (zd 2).walkPath 0 (W ω) ∈ A (T ω)}

omit [MeasurableSpace Ω] in
theorem jointSet_eq (A : ℕ → Set (ℕ → Fin 2 → ℤ)) :
    jointSet W T A = ⋃ k, W ⁻¹' {ω' | (zd 2).walkPath 0 ω' ∈ A k} ∩ T ⁻¹' {k} := by
  ext ω
  simp only [jointSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun h => ⟨T ω, h, rfl⟩, fun ⟨k, h, hk⟩ => hk ▸ h⟩

theorem measurableSet_jointSet (hW : Measurable W) (hT : Measurable T) (A : ℕ → Set (ℕ → Fin 2 → ℤ))
    (hA : ∀ k, Decided k (A k)) : MeasurableSet (jointSet W T A) := by
  rw [jointSet_eq]
  exact MeasurableSet.iUnion fun k =>
    (hW (measurableSet_walkEvent 0 k _ (hA k))).inter (hT (measurableSet_singleton k))

omit [IsProbabilityMeasure μ] in
/-- `P{X ∈ A_T} = ∑_k P{T = k} · ∑_t 4^{-k} 1{t ∈ A_k}` for `T` independent of the walk. -/
theorem measure_joint (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw) (hind : IndepFun W T μ)
    (A : ℕ → Set (ℕ → Fin 2 → ℤ)) (hA : ∀ k, Decided k (A k)) :
    μ (jointSet W T A) = ∑' k, μ {ω | T ω = k} * psum 0 k (A k) := by
  rw [jointSet_eq, measure_iUnion]
  · refine tsum_congr fun k => ?_
    have hB := measurableSet_walkEvent 0 k _ (hA k)
    rw [hind.measure_inter_preimage_eq_mul _ _ hB (measurableSet_singleton k), ← Measure.map_apply hW hB, hlaw,
      driverLaw_walkEvent 0 k _ (hA k)]
    exact mul_comm _ _
  · intro m n hmn
    refine Set.disjoint_left.2 fun ω h h' => hmn ?_
    exact (show T ω = m from h.2).symm.trans h'.2
  · exact fun k => (hW (measurableSet_walkEvent 0 k _ (hA k))).inter (hT (measurableSet_singleton k))

/-- The law of `T` sums to `1`. -/
theorem tsum_law (hT : Measurable T) : ∑' k, μ {ω | T ω = k} = 1 := by
  have h := measure_iUnion (μ := μ) (f := fun k : ℕ => {ω | T ω = k}) (fun m n hmn => Set.disjoint_left.2
    fun ω h h' => hmn ((show T ω = m from h).symm.trans h')) fun k => hT (measurableSet_singleton k)
  have : (⋃ k, {ω | T ω = k}) = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨T ω, rfl⟩
  rw [this, measure_univ] at h
  exact h.symm

end Joint

/-! ### The geometric law: memorylessness -/

/-- `P{T = k} = λ(1-λ)^k`. -/
def g (lam : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (lam * (1 - lam) ^ k)

/-- The memoryless property: `P{T = j + m} = (1-λ)^j P{T = m}`. -/
theorem g_add {lam : ℝ} (hlam : lam < 1) (j m : ℕ) : g lam (j + m) = ENNReal.ofReal ((1 - lam) ^ j) * g lam m := by
  rw [g, g, ← ENNReal.ofReal_mul (pow_nonneg (show (0 : ℝ) ≤ 1 - lam by linarith) j)]
  congr 1
  ring

theorem tsum_shift (j : ℕ) (f : ℕ → ℝ≥0∞) : ∑' k, (if j ≤ k then f k else 0) = ∑' m, f (j + m) := by
  rw [← (add_right_injective j).tsum_eq]
  · exact tsum_congr fun m => by simp
  · intro k hk
    by_cases h : j ≤ k
    · exact ⟨k - j, show j + (k - j) = k by omega⟩
    · rw [Function.mem_support] at hk
      simp [h] at hk

section Killed

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ} {T : Ω → ℕ}
  {lam : ℝ}

/-- `P{T ≥ j, X ∈ P} = (1-λ)^j P{X ∈ P}` for an event decided by the first `j + 1` sites. -/
theorem killed_prob (hlam : lam < 1) (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw)
    (hind : IndepFun W T μ) (hTlaw : ∀ k, μ {ω | T ω = k} = g lam k) (j : ℕ) (P : Set (ℕ → Fin 2 → ℤ))
    (hP : Decided j P) :
    μ (jointSet W T fun k => if j ≤ k then P else ∅) = ENNReal.ofReal ((1 - lam) ^ j) * psum 0 j P := by
  have hA : ∀ k, Decided k (if j ≤ k then P else ∅) := fun k => by
    split_ifs with h
    · exact decided_mono hP h
    · exact fun _ _ _ h => h
  rw [measure_joint hW hT hlaw hind _ hA]
  have e : ∀ k, μ {ω | T ω = k} * psum 0 k (if j ≤ k then P else ∅) =
      if j ≤ k then g lam k * psum 0 j P else 0 := fun k => by
    split_ifs with h
    · rw [hTlaw, psum_eq_of_decided 0 hP h]
    · rw [psum_empty, mul_zero]
  rw [tsum_congr e, tsum_shift]
  have e2 : ∀ m, g lam (j + m) * psum 0 j P = ENNReal.ofReal ((1 - lam) ^ j) * psum 0 j P * g lam m := fun m => by
    rw [g_add hlam]; ring
  rw [tsum_congr e2, ENNReal.tsum_mul_left]
  have h1 : ∑' m, g lam m = 1 := by rw [← tsum_law (μ := μ) hT]; exact tsum_congr fun k => (hTlaw k).symm
  rw [h1, mul_one]

/-- Lines 3777-3785: `P(E_{n,j} and the translated path after time j avoids Λ_+) = P(E_{n,j}) P(V_+)`. -/
theorem piece_prob (hlam : lam < 1) (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw)
    (hind : IndepFun W T μ) (hTlaw : ∀ k, μ {ω | T ω = k} = g lam k) (n j : ℕ) :
    μ (jointSet W T (pieceSet n j)) =
      μ (jointSet W T fun k => if j + 1 ≤ k then eSet n j else ∅) * μ (jointSet W T (avoid posAx)) := by
  rw [killed_prob hlam hW hT hlaw hind hTlaw (j + 1) _ (decided_eSet n j),
    measure_joint hW hT hlaw hind _ (decided_pieceSet n j), measure_joint hW hT hlaw hind _ (decided_avoid posAx)]
  have e : ∀ k, μ {ω | T ω = k} * psum 0 k (pieceSet n j k) =
      if j + 1 ≤ k then g lam k * psum 0 k (pieceSet n j k) else 0 := fun k => by
    split_ifs with h
    · rw [hTlaw]
    · have : pieceSet n j k = ∅ := Set.eq_empty_of_forall_notMem fun p hp => h hp.1
      rw [this, psum_empty, mul_zero]
  rw [tsum_congr e, tsum_shift]
  have e2 : ∀ m, g lam (j + 1 + m) * psum 0 (j + 1 + m) (pieceSet n j (j + 1 + m)) =
      ENNReal.ofReal ((1 - lam) ^ (j + 1)) * psum 0 (j + 1) (eSet n j) *
        (μ {ω | T ω = m} * psum 0 m (avoid posAx m)) := fun m => by
    have hset : pieceSet n j (j + 1 + m) = {p | p ∈ eSet n j ∧ tailFrom (j + 1) p ∈ avoid posAx m} := by
      ext p
      simp only [pieceSet, Set.mem_setOf_eq, le_add_iff_nonneg_right, zero_le, true_and,
        Nat.add_sub_cancel_left]
    rw [hset, psum_concat 0 (j + 1) m _ _ (decided_eSet n j) (decided_avoid posAx m), g_add hlam, hTlaw]
    ring
  rw [tsum_congr e2, ENNReal.tsum_mul_left]

end Killed

/-! ### The decomposition of `V_+ ∩ V_-^c` (lines 3786-3790) -/

theorem mem_rightOf {n : ℕ} {x : Fin 2 → ℤ} : x ∈ rightOf n ↔ x 1 = 0 ∧ -(n : ℤ) < x 0 := Iff.rfl

theorem neg_eL_apply (n : ℕ) : (-eL n) 0 = -(n : ℤ) ∧ (-eL n) 1 = 0 := by
  simp [eL]

/-- The pieces are disjoint: the pair `(n, j)` is the rightmost visited site of `Λ_-` and the last visit to it. -/
theorem piece_disjoint (k : ℕ) : Pairwise (Function.onFun Disjoint fun nj : ℕ × ℕ => pieceSet nj.1 nj.2 k) := by
  rintro ⟨n, j⟩ ⟨n', j'⟩ hne
  refine Set.disjoint_left.2 fun p ⟨hk, ⟨he1, he2⟩, ht⟩ ⟨hk', ⟨he1', he2'⟩, ht'⟩ => hne ?_
  -- the sites at time `1, …, k` in `{m𝐞_1 : m ≥ -(n+1)}` are only `p (j+1)`
  have only : ∀ {n j : ℕ}, j + 1 ≤ k → p (j + 1) = -eL (n + 1) →
      (∀ i, 1 ≤ i → i < j + 1 → p i ∉ rightOf (n + 1)) →
      tailFrom (j + 1) p ∈ avoid posAx (k - (j + 1)) →
      ∀ i, 1 ≤ i → i ≤ k → p i 1 = 0 → -((n + 1 : ℕ) : ℤ) ≤ p i 0 → i = j + 1 ∨ (i < j + 1 ∧ p i = p (j + 1)) := by
    intro n j hk he1 he2 ht i hi1 hik hi1' hi0
    rcases lt_trichotomy i (j + 1) with h | h | h
    · right
      refine ⟨h, ?_⟩
      have hnot := he2 i hi1 h
      rw [mem_rightOf] at hnot
      have hx : p i 0 = -((n + 1 : ℕ) : ℤ) := by
        by_contra hc
        exact hnot ⟨hi1', lt_of_le_of_ne hi0 (Ne.symm hc)⟩
      rw [he1]
      ext a; fin_cases a
      · simp [eL, hx]
      · simp [eL, hi1']
    · exact Or.inl h
    · exfalso
      have hm := ht (i - (j + 1)) (by omega) (by omega)
      apply hm
      simp only [tailFrom, posAx, Set.mem_setOf_eq]
      rw [show j + 1 + (i - (j + 1)) = i by omega, he1]
      have := neg_eL_apply (n + 1)
      simp only [Pi.sub_apply] at *
      constructor
      · rw [hi1', this.2]; simp
      · rw [this.1]; omega
  have hp1 := neg_eL_apply (n + 1)
  have hp1' := neg_eL_apply (n' + 1)
  -- `n = n'`
  have hnn : n = n' := by
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · -- the site `p (j+1) = -(n+1)𝐞_1` is to the right of `-(n'+1)𝐞_1`
      have := only hk' he1' he2' ht' (j + 1) (by omega) hk (by rw [he1]; exact hp1.2)
        (by rw [he1, hp1.1]; push_cast; omega)
      rcases this with h2 | ⟨_, h2⟩
      · rw [h2, he1'] at he1
        have := congrFun he1 0
        simp [eL] at this
        omega
      · rw [he1, he1'] at h2
        have := congrFun h2 0
        simp [eL] at this
        omega
    · have := only hk he1 he2 ht (j' + 1) (by omega) hk' (by rw [he1']; exact hp1'.2)
        (by rw [he1', hp1'.1]; push_cast; omega)
      rcases this with h2 | ⟨_, h2⟩
      · rw [h2, he1] at he1'
        have := congrFun he1' 0
        simp [eL] at this
        omega
      · rw [he1, he1'] at h2
        have := congrFun h2 0
        simp [eL] at this
        omega
  subst hnn
  -- `j = j'`: both are the last visit to `-(n+1)𝐞_1`
  have hjj : j = j' := by
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · have := ht (j' - j) (by omega) (by omega)
      apply this
      simp only [tailFrom, posAx, Set.mem_setOf_eq, Pi.sub_apply]
      rw [show j + 1 + (j' - j) = j' + 1 by omega, he1', he1]
      simp
    · have := ht' (j - j') (by omega) (by omega)
      apply this
      simp only [tailFrom, posAx, Set.mem_setOf_eq, Pi.sub_apply]
      rw [show j' + 1 + (j - j') = j + 1 by omega, he1', he1]
      simp
  rw [hjj]

/-- `V_+ ∩ V_-^c` is the union of the pieces (the rightmost visited site of `Λ_-` and the last visit to it). -/
theorem decomp (k : ℕ) : avoid posAx k ∩ (avoid negAx k)ᶜ = ⋃ nj : ℕ × ℕ, pieceSet nj.1 nj.2 k := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨hpos, hneg⟩
    simp only [avoid, Set.mem_setOf_eq, not_forall, not_not] at hneg
    -- the rightmost visited site `-(n+1)𝐞_1` of `Λ_-`
    have hex : ∃ n : ℕ, ∃ i, 1 ≤ i ∧ i ≤ k ∧ p i = -eL (n + 1) := by
      obtain ⟨i, hi1, hik, hi⟩ := hneg
      refine ⟨(-(p i 0)).toNat - 1, i, hi1, hik, ?_⟩
      have h0 : p i 0 < 0 := hi.2
      ext a; fin_cases a
      · simp [eL]
        omega
      · simp [eL, hi.1]
    classical
    let n := Nat.find hex
    have hn : ∃ i, 1 ≤ i ∧ i ≤ k ∧ p i = -eL (n + 1) := Nat.find_spec hex
    -- the last visit to it
    have hexj : ∃ i, 1 ≤ i ∧ i ≤ k ∧ p i = -eL (n + 1) := hn
    let J := Nat.findGreatest (fun i => 1 ≤ i ∧ p i = -eL (n + 1)) k
    obtain ⟨i0, hi01, hi0k, hi0⟩ := hexj
    obtain ⟨hJ1', hJ2⟩ : 1 ≤ J ∧ p J = -eL (n + 1) :=
      Nat.findGreatest_spec (P := fun i => 1 ≤ i ∧ p i = -eL (n + 1)) hi0k ⟨hi01, hi0⟩
    have hJk : J ≤ k := Nat.findGreatest_le k
    have hJmax : ∀ i, J < i → i ≤ k → ¬ (1 ≤ i ∧ p i = -eL (n + 1)) := fun i h1 h2 =>
      Nat.findGreatest_is_greatest h1 h2
    refine ⟨n, J - 1, ?_⟩
    have hJ1 : J - 1 + 1 = J := by omega
    refine ⟨by omega, ⟨by rw [hJ1]; exact hJ2, fun i hi1 hiJ => ?_⟩, fun i hi1 hik => ?_⟩
    · -- no site strictly right of `-(n+1)𝐞_1` on the axis
      rintro ⟨hx1, hx0⟩
      by_cases h0 : 0 ≤ p i 0
      · exact hpos i hi1 (by omega) ⟨hx1, h0⟩
      · have hlt : ((-(p i 0)).toNat - 1) < n := by push_cast at hx0; omega
        refine Nat.find_min hex hlt ⟨i, hi1, by omega, ?_⟩
        ext a; fin_cases a
        · simp [eL]
          omega
        · simp [eL, hx1]
    · rintro ⟨hx1, hx0⟩
      simp only [tailFrom, Pi.sub_apply] at hx1 hx0
      rw [hJ1, hJ2] at hx1 hx0
      have hp := neg_eL_apply (n + 1)
      rw [hp.2, sub_zero] at hx1
      rw [hp.1] at hx0
      have hi' : J + i ≤ k := by omega
      by_cases hc : p (J + i) 0 = -((n + 1 : ℕ) : ℤ)
      · refine hJmax (J + i) (by omega) hi' ⟨by omega, ?_⟩
        ext a; fin_cases a
        · simpa [eL] using hc
        · simp [eL, hx1]
      · by_cases h0 : 0 ≤ p (J + i) 0
        · exact hpos (J + i) (by omega) hi' ⟨hx1, h0⟩
        · have hlt : ((-(p (J + i) 0)).toNat - 1) < n := by push_cast at hx0 hc; omega
          refine Nat.find_min hex hlt ⟨J + i, by omega, hi', ?_⟩
          ext a; fin_cases a
          · simp [eL]
            omega
          · simp [eL, hx1]
  · rintro ⟨n, j, hk, ⟨he1, he2⟩, ht⟩
    refine ⟨fun i hi1 hik hx => ?_, fun hneg => ?_⟩
    · -- `V_+`
      rcases lt_trichotomy i (j + 1) with h | h | h
      · exact he2 i hi1 h ⟨hx.1, by have := hx.2; omega⟩
      · subst h
        have := hx.2
        rw [he1, (neg_eL_apply (n + 1)).1] at this
        omega
      · apply ht (i - (j + 1)) (by omega) (by omega)
        simp only [tailFrom, posAx, Set.mem_setOf_eq, Pi.sub_apply]
        rw [show j + 1 + (i - (j + 1)) = i by omega, he1, (neg_eL_apply (n + 1)).1, (neg_eL_apply (n + 1)).2]
        exact ⟨by rw [hx.1]; simp, by have := hx.2; omega⟩
    · -- `V_-^c`: the site `-(n+1)𝐞_1` is visited at time `j + 1`
      apply hneg (j + 1) (by omega) hk
      rw [he1]
      exact ⟨(neg_eL_apply (n + 1)).2, by rw [(neg_eL_apply (n + 1)).1]; omega⟩

/-! ### Reversal and symmetry (lines 3792-3800) -/

/-- Reversal up to time `j + 1` and translation by `(n+1)𝐞_1` maps `E_{n+1,j+1}` onto "first hit of `Λ_+ \ {0}` at
time `j + 1`, at `(n+1)𝐞_1`" (lines 3792-3795). -/
theorem rev_iff (n j : ℕ) (t : Fin (j + 1) → Fin (2 * 2)) :
    pathOf 0 (ext t) ∈ eSet n j ↔ pathOf 0 (ext (revWord t)) ∈ fSet n j := by
  have hq := pathOf_revWord t
  have hp0 : pathOf 0 (ext t) 0 = 0 := pathOf_zero _ _
  have hp := neg_eL_apply (n + 1)
  simp only [eSet, fSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i hi1 hij hx => ?_⟩
    · rw [hq (j + 1) le_rfl, Nat.sub_self, hp0, h1, zero_sub, neg_neg]
    · rw [hq i hij.le, h1] at hx
      apply h2 (j + 1 - i) (by omega) (by omega)
      obtain ⟨hx1, hx0⟩ := hx
      simp only [Pi.sub_apply, hp.1, hp.2, sub_zero, sub_neg_eq_add] at hx1 hx0
      exact ⟨hx1, by push_cast at hx0 ⊢; omega⟩
  · rintro ⟨h1, h2⟩
    have h1' : pathOf 0 (ext t) (j + 1) = -eL (n + 1) := by
      rw [hq (j + 1) le_rfl, Nat.sub_self, hp0, zero_sub] at h1
      rw [← h1, neg_neg]
    refine ⟨h1', fun i hi1 hij hx => ?_⟩
    apply h2 (j + 1 - i) (by omega) (by omega)
    rw [hq (j + 1 - i) (by omega), show j + 1 - (j + 1 - i) = i by omega, h1']
    obtain ⟨hx1, hx0⟩ := hx
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, hp.2, hx1, sub_zero]
    · simp only [Pi.sub_apply, hp.1]
      push_cast at hx0 ⊢
      omega

theorem psum_eSet_eq (n j : ℕ) : psum 0 (j + 1) (eSet n j) = psum 0 (j + 1) (fSet n j) :=
  psum_rev (j + 1) _ _ (rev_iff n j)

theorem fSet_disjoint (j : ℕ) : Pairwise (Function.onFun Disjoint fun n => fSet n j) := by
  intro n n' hne
  refine Set.disjoint_left.2 fun q h h' => hne ?_
  have := congrFun (h.1.symm.trans h'.1) 0
  simp [eL] at this
  omega

/-- First hits of `Λ_+ \ {0}` at time `j + 1` are the disjoint union over the site `(n+1)𝐞_1` hit. -/
theorem firstHit_eq_iUnion (j : ℕ) : firstHit posAx' j = ⋃ n, fSet n j := by
  ext q
  simp only [firstHit, fSet, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h0⟩, h2⟩
    refine ⟨(q (j + 1) 0).toNat - 1, ?_, h2⟩
    ext a; fin_cases a
    · simp [eL]
      omega
    · simp [eL, h1]
  · rintro ⟨n, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, h2⟩
    · rw [h1]; simp [eL]
    · rw [h1]; simp [eL]

/-- The reflection `x_1 ↦ -x_1` exchanges `Λ_+ \ {0}` and `Λ_-`: "symmetry between the two half-lines". -/
theorem refl_mem_negAx (x : Fin 2 → ℤ) : refl 0 x ∈ negAx ↔ x ∈ posAx' := by
  simp only [BeurlingPaths.refl, negAx, posAx', Set.mem_setOf_eq]
  simp

theorem refl_zero_zero : refl 0 (0 : Fin 2 → ℤ) = 0 := by
  ext a; fin_cases a <;> simp [BeurlingPaths.refl]

theorem psum_gSet_eq (j : ℕ) : psum 0 (j + 1) (firstHit posAx' j) = psum 0 (j + 1) (firstHit negAx j) := by
  have h := psum_refl 0 0 (j + 1) (firstHit negAx j) (firstHit posAx' j) (decided_firstHit negAx j) fun p => by
    simp only [firstHit, Set.mem_setOf_eq, refl_mem_negAx]
  rw [refl_zero_zero] at h
  exact h.symm

/-- `V_-^c` is the disjoint union over the time `j + 1 ≤ T` of the first hit of `Λ_-`. -/
theorem compl_avoid_eq (k : ℕ) : (avoid negAx k)ᶜ = ⋃ j, if j + 1 ≤ k then firstHit negAx j else ∅ := by
  ext p
  simp only [avoid, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_not, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi1, hik, hi⟩
    classical
    have hex : ∃ i, 1 ≤ i ∧ i ≤ k ∧ p i ∈ negAx := ⟨i, hi1, hik, hi⟩
    obtain ⟨hm1, hmk, hm⟩ := Nat.find_spec hex
    set m := Nat.find hex with hm_def
    refine ⟨m - 1, ?_⟩
    rw [if_pos (show m - 1 + 1 ≤ k by omega)]
    refine ⟨by rw [show m - 1 + 1 = m by omega]; exact hm, fun i hi1 him hx => ?_⟩
    exact Nat.find_min hex (show i < m by omega) ⟨hi1, by omega, hx⟩
  · rintro ⟨j, hj⟩
    split_ifs at hj with h
    · exact ⟨j + 1, by omega, h, hj.1⟩
    · exact absurd hj (Set.notMem_empty p)

theorem firstHit_disjoint (k : ℕ) :
    Pairwise (Function.onFun Disjoint fun j => if j + 1 ≤ k then firstHit negAx j else ∅) := by
  intro j j' hne
  simp only [Function.onFun]
  split_ifs
  · refine Set.disjoint_left.2 fun q h h' => hne ?_
    by_contra hc
    rcases Nat.lt_or_gt_of_ne hc with hl | hl
    · exact h'.2 (j + 1) (by omega) (by omega) h.1
    · exact h.2 (j' + 1) (by omega) (by omega) h'.1
  all_goals simp

section Assemble

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℕ → ℝ} {T : Ω → ℕ}
  {lam : ℝ}

/-- Lines 3795-3798: `∑_{n,j} P(E_{n,j}) = P(V_-^c)`. -/
theorem sum_E_eq (hlam : lam < 1) (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw)
    (hind : IndepFun W T μ) (hTlaw : ∀ k, μ {ω | T ω = k} = g lam k) :
    ∑' nj : ℕ × ℕ, μ (jointSet W T fun k => if nj.2 + 1 ≤ k then eSet nj.1 nj.2 else ∅) =
      μ (jointSet W T fun k => (avoid negAx k)ᶜ) := by
  have hE : ∀ n j, μ (jointSet W T fun k => if j + 1 ≤ k then eSet n j else ∅) =
      ENNReal.ofReal ((1 - lam) ^ (j + 1)) * psum 0 (j + 1) (fSet n j) := fun n j => by
    rw [killed_prob hlam hW hT hlaw hind hTlaw (j + 1) _ (decided_eSet n j), psum_eSet_eq]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [hE, ENNReal.tsum_mul_left]
  have hG : ∀ j, ∑' n, psum 0 (j + 1) (fSet n j) = psum 0 (j + 1) (firstHit negAx j) := fun j => by
    rw [← psum_iUnion 0 (j + 1) _ (fun n => decided_fSet n j) (fSet_disjoint j), ← firstHit_eq_iUnion,
      psum_gSet_eq]
  simp only [hG]
  -- the first hit of `Λ_-` at time `j + 1 ≤ T`
  have hdec : ∀ j k, Decided k (if j + 1 ≤ k then firstHit negAx j else ∅) := fun j k => by
    split_ifs with h
    · exact decided_mono (decided_firstHit negAx j) h
    · exact fun _ _ _ h => h
  have hset : (jointSet W T fun k => (avoid negAx k)ᶜ) =
      ⋃ j, jointSet W T fun k => if j + 1 ≤ k then firstHit negAx j else ∅ := by
    ext ω
    simp only [jointSet, Set.mem_setOf_eq, Set.mem_iUnion]
    rw [compl_avoid_eq, Set.mem_iUnion]
  rw [hset, measure_iUnion]
  · exact tsum_congr fun j =>
      (killed_prob hlam hW hT hlaw hind hTlaw (j + 1) _ (decided_firstHit negAx j)).symm
  · intro j j' hne
    exact Set.disjoint_left.2 fun ω h h' =>
      Set.disjoint_left.1 (firstHit_disjoint (T ω) hne) h h'
  · exact fun j => measurableSet_jointSet hW hT _ (hdec j)

/-- Lines 3798-3806: `P(V_-^c ∩ V_+) = P(V_+) P(V_-^c)`. -/
theorem indep_compl (hlam : lam < 1) (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw)
    (hind : IndepFun W T μ) (hTlaw : ∀ k, μ {ω | T ω = k} = g lam k) :
    μ (jointSet W T (avoid posAx) ∩ (jointSet W T (avoid negAx))ᶜ) =
      μ (jointSet W T (avoid posAx)) * μ (jointSet W T (avoid negAx))ᶜ := by
  have hset : jointSet W T (avoid posAx) ∩ (jointSet W T (avoid negAx))ᶜ =
      ⋃ nj : ℕ × ℕ, jointSet W T (pieceSet nj.1 nj.2) := by
    ext ω
    have := congrArg (fun S => (zd 2).walkPath 0 (W ω) ∈ S) (decomp (T ω))
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, eq_iff_iff] at this
    simp only [jointSet, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    exact this
  have hcompl : (jointSet W T (avoid negAx))ᶜ = jointSet W T fun k => (avoid negAx k)ᶜ := rfl
  rw [hset, measure_iUnion]
  · simp only [piece_prob hlam hW hT hlaw hind hTlaw, ENNReal.tsum_mul_right]
    rw [sum_E_eq hlam hW hT hlaw hind hTlaw, ← hcompl, mul_comm]
  · intro a b hab
    exact Set.disjoint_left.2 fun ω h h' => Set.disjoint_left.1 (piece_disjoint (T ω) hab) h h'
  · exact fun nj => measurableSet_jointSet hW hT _ (decided_pieceSet nj.1 nj.2)

/-- Lines 3771-3773 and 3806: from the independence of `V_-^c` and `V_+`, that of `V_-` and `V_+`. -/
theorem compl_step {A B : Set Ω} (hB : MeasurableSet B) (h : μ (A ∩ Bᶜ) = μ A * μ Bᶜ) :
    μ (A ∩ B) = μ A * μ B := by
  have h1 : μ (A ∩ B) + μ (A ∩ Bᶜ) = μ A := by
    rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff A hB
  have h2 := ENNReal.eq_sub_of_add_eq (measure_ne_top μ _) h1
  rw [h2, h, prob_compl_eq_one_sub hB, ENNReal.mul_sub fun _ _ => measure_ne_top μ A, mul_one,
    ENNReal.sub_sub_cancel (measure_ne_top μ A) (mul_le_of_le_one_right zero_le prob_le_one)]

/-- `x.halfline-independence`: `P(V_+ ∩ V_-) = P(V_+) P(V_-)`. -/
theorem halfline_indep (hlam : lam < 1) (hW : Measurable W) (hT : Measurable T) (hlaw : μ.map W = driverLaw)
    (hind : IndepFun W T μ) (hTlaw : ∀ k, μ {ω | T ω = k} = g lam k) :
    μ (jointSet W T (avoid posAx) ∩ jointSet W T (avoid negAx)) =
      μ (jointSet W T (avoid posAx)) * μ (jointSet W T (avoid negAx)) :=
  compl_step (measurableSet_jointSet hW hT _ (decided_avoid negAx))
    (indep_compl hlam hW hT hlaw hind hTlaw)

end Assemble

end LaplacianGrowth.ExternalDLA.Halfline
