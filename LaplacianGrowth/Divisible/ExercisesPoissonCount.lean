import LaplacianGrowth.Divisible.ExercisesPoissonChains
import LaplacianGrowth.Divisible.PoissonClocksChainBound

/-!
# Poisson clocks without bounded degree (`x.poisson3`): counting the vertex sequences, the union bound

`chapter-solutions.tex` at pin 65beea4, solution of `x.poisson3`:

* lines 4767-4772: "To bound the number of such sequences from a vertex `w`, let `k = dist(o, w)` and fix a path from
  `o` to `w` of length `k`. Prepending this path maps distinct sequences `w = v_0, …, v_N` with `v_j = v_{j-1}` or
  `v_j ∼ v_{j-1}` to distinct such sequences of length `N + k` from `o`, so there are at most `C_o^{N+k}(N+k)!` of
  them" (`stepSeqs`, `exists_ncard_stepSeqs_le`; the path is prepended one vertex at a time, along the reachability
  of `w` from `o`; any path works, its length is the `k` of the bound);
* lines 4777-4786: "Summing over these sequences, `P{a decreasing chain of length N from w in I} ≤ C_o^{N+k}(N+k)!
  a^N/N!`" (`measure_ringChainIn_le`; the chain is `RingChainIn`, the interval is `I = (s, t)`).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### The vertex sequences -/

/-- The sequences `v = v_0, v_1, …, v_n` with `v_j = v_{j-1}` or `v_j ∼ v_{j-1}` for `1 ≤ j ≤ n` (solution lines
4767-4771, the sequences of the exercise, chapter lines 1658-1659). -/
def stepSeqs (v : V) (n : ℕ) : Set (Fin (n + 1) → V) :=
  {w | w 0 = v ∧ ∀ j : Fin n, w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ)}

/-- A sequence read as the list `[v_n, …, v_1]` of the library's `ringWalks`. -/
def seqList {n : ℕ} (w : Fin (n + 1) → V) : List V := (List.ofFn fun j : Fin n => w j.succ).reverse

omit [DecidableEq V] in
lemma length_seqList {n : ℕ} (w : Fin (n + 1) → V) : (seqList w).length = n := by
  simp [seqList]

/-- Locally finite: there are finitely many sequences from `v` (they are the library's `ringWalks`). -/
lemma stepSeqs_finite (v : V) (n : ℕ) : (stepSeqs G v n).Finite := by
  have hinj : Set.InjOn (fun w : Fin (n + 1) → V => seqList w) (stepSeqs G v n) := by
    intro w hw w' hw' h
    have h1 : (List.ofFn fun j : Fin n => w j.succ) = List.ofFn fun j : Fin n => w' j.succ :=
      List.reverse_injective h
    have h2 := List.ofFn_injective h1
    funext i
    induction i using Fin.cases with
    | zero => rw [hw.1, hw'.1]
    | succ j => exact congrFun h2 j
  refine Set.Finite.of_finite_image ?_ hinj
  refine (ringWalks G n v).finite_toSet.subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have h := reverse_ofFn_mem_ringWalks G n w hw.2
  rw [hw.1] at h
  exact h

omit [DecidableEq V] in
/-- Prepending a vertex: `v, v'_0, …, v'_n` for `v'_0 = v` or `v'_0 ∼ v`. -/
lemma cons_mem_stepSeqs {v v' : V} (h : v' = v ∨ G.Adj v v') {n : ℕ} {w : Fin (n + 1) → V}
    (hw : w ∈ stepSeqs G v' n) : (Fin.cons v w : Fin (n + 2) → V) ∈ stepSeqs G v (n + 1) := by
  refine ⟨rfl, fun j => ?_⟩
  induction j using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hw.1]
    exact h
  | succ k =>
    simp only [← Fin.succ_castSucc, Fin.cons_succ]
    exact hw.2 k

/-- Solution lines 4768-4772, one vertex of the path: prepending `v` maps the sequences from a neighbour `v'` of `v`
injectively to the sequences from `v`, one longer. -/
lemma ncard_stepSeqs_le_of_adj {v v' : V} (h : G.Adj v v') (n : ℕ) :
    (stepSeqs G v' n).ncard ≤ (stepSeqs G v (n + 1)).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun w => (Fin.cons v w : Fin (n + 2) → V))
    (fun w hw => cons_mem_stepSeqs G (Or.inr h) hw) ?_ (stepSeqs_finite G v (n + 1))
  intro w _ w' _ hww
  exact Fin.cons_right_injective (α := fun _ => V) v hww

/-- Solution lines 4767-4772: prepending a path from `o` to `w` of length `k`, there are at most as many sequences
`w = v_0, …, v_N` as sequences of length `N + k` from `o`. -/
lemma exists_ncard_stepSeqs_le {o w : V} (h : Relation.ReflTransGen G.Adj o w) :
    ∃ k : ℕ, ∀ n, (stepSeqs G w n).ncard ≤ (stepSeqs G o (n + k)).ncard := by
  induction h with
  | refl => exact ⟨0, fun n => le_rfl⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, fun n => (ncard_stepSeqs_le_of_adj G hbc n).trans ((hk (n + 1)).trans_eq ?_)⟩
    rw [show n + 1 + k = n + (k + 1) by omega]

/-! ### Decreasing chains of rings in an interval -/

/-- There are rings `t > t_1 > ⋯ > t_N > s` at vertices `v_1, …, v_N` with `v_1 = v` or `v_1 ∼ v` and `v_j = v_{j-1}`
or `v_j ∼ v_{j-1}` (a decreasing chain of length `N` from `v` in the interval `(s, t)`, solution lines 4775-4786; the
ring `t_k^u` is `ringTime ω u k`, `k ≥ 1`). -/
def RingChainIn (ω : V × ℕ → ℝ) (s : ℝ) : V → ℝ → ℕ → Prop
  | _, _, 0 => True
  | v, t, N + 1 => ∃ u k, 1 ≤ k ∧ (u = v ∨ G.Adj v u) ∧ s < ringTime ω u k ∧ ringTime ω u k < t ∧
      RingChainIn ω s u (ringTime ω u k) N

variable {G}

omit [DecidableEq V] in
lemma ringChainIn_succ_iff {ω : V × ℕ → ℝ} {s : ℝ} {v : V} {t : ℝ} {N : ℕ} :
    RingChainIn G ω s v t (N + 1) ↔ ∃ u k, 1 ≤ k ∧ (u = v ∨ G.Adj v u) ∧ s < ringTime ω u k ∧
      ringTime ω u k < t ∧ RingChainIn G ω s u (ringTime ω u k) N :=
  Iff.rfl

omit [DecidableEq V] in
/-- A chain of length `N` contains chains of every length `M ≤ N`. -/
lemma RingChainIn.mono_length {ω : V × ℕ → ℝ} {s : ℝ} :
    ∀ {N M : ℕ} {v : V} {t : ℝ}, RingChainIn G ω s v t N → M ≤ N → RingChainIn G ω s v t M
  | _, 0, _, _, _, _ => trivial
  | 0, _ + 1, _, _, _, hMN => absurd hMN (by omega)
  | _ + 1, _ + 1, _, _, h, hMN => by
    obtain ⟨u, k, hk, hadj, hs, ht, hrest⟩ := ringChainIn_succ_iff.1 h
    exact ringChainIn_succ_iff.2 ⟨u, k, hk, hadj, hs, ht, RingChainIn.mono_length hrest (by omega)⟩

omit [DecidableEq V] in
/-- A chain below `t` is a chain below every `t' ≥ t`. -/
lemma RingChainIn.mono_top {ω : V × ℕ → ℝ} {s : ℝ} :
    ∀ {N : ℕ} {v : V} {t t' : ℝ}, RingChainIn G ω s v t N → t ≤ t' → RingChainIn G ω s v t' N
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, h, htt => by
    obtain ⟨u, k, hk, hadj, hs, ht, hrest⟩ := ringChainIn_succ_iff.1 h
    exact ringChainIn_succ_iff.2 ⟨u, k, hk, hadj, hs, ht.trans_le htt, hrest⟩

omit [DecidableEq V] in
lemma mem_chainEventAbove {ω : V × ℕ → ℝ} {s t : ℝ} : ∀ (d c : List (V × ℕ)),
    IsRingChainAbove s ω (d.reverse ++ c) → chainTopAbove s ω (d.reverse ++ c) < t →
      ω ∈ chainEventAbove s t (d.map Prod.fst) c
  | [], c, h1, h2 => by simpa [chainEventAbove] using And.intro h1 h2
  | e :: d, c, h1, h2 => by
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 h2
    simp only [List.map_cons, chainEventAbove, mem_iUnion]
    exact ⟨e.2, mem_chainEventAbove d (e :: c) h1 h2⟩

omit [DecidableEq V] in
/-- The rings of a chain `RingChainIn` as a list (the latest first), a chain of rings above `s` below `t`, at the
vertices of a sequence from `v`. -/
lemma exists_list_of_ringChainIn {ω : V × ℕ → ℝ} {s : ℝ} :
    ∀ (N : ℕ) (v : V) (t : ℝ), s < t → RingChainIn G ω s v t N →
      ∃ L : List (V × ℕ), IsRingChainAbove s ω L ∧ chainTopAbove s ω L < t ∧
        ∃ w ∈ stepSeqs G v N, L.reverse.map Prod.fst = seqList w
  | 0, v, t, hst, _ => ⟨[], trivial, hst, fun _ => v, ⟨rfl, fun j => j.elim0⟩, by simp [seqList]⟩
  | N + 1, v, t, _, h => by
    obtain ⟨u, k, _, hadj, hs, ht, hrest⟩ := ringChainIn_succ_iff.1 h
    obtain ⟨L, hL, hLt, w, hw, hLw⟩ := exists_list_of_ringChainIn N u (ringTime ω u k) hs hrest
    refine ⟨(u, k) :: L, ⟨hLt, hL⟩, ht, Fin.cons v w, cons_mem_stepSeqs G hadj hw, ?_⟩
    rw [List.reverse_cons, List.map_append, hLw]
    simp only [seqList, List.ofFn_succ, Fin.cons_succ, List.reverse_cons, List.map_cons, List.map_nil, hw.1]

variable (G)

/-- Solution lines 4777-4786: a union bound over the sequences `w = v_0, …, v_N`, each with the bound
`(t - s)^N/N!` of the factorial moment formula (`measure_chainEventAbove_nil_le`). -/
theorem measure_ringChainIn_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (w : V) (N : ℕ) :
    iidLaw (V × ℕ) ν {ω | RingChainIn G ω s w t N} ≤
      ((stepSeqs G w N).ncard : ℝ≥0∞) * ENNReal.ofReal ((t - s) ^ N / (N.factorial : ℝ)) := by
  classical
  set W : Finset (List V) := (stepSeqs_finite G w N).toFinset.image seqList with hW
  refine (measure_mono (t := ⋃ us ∈ W, chainEventAbove s t us []) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · intro ω hω
    obtain ⟨L, hL, hLt, x, hx, hLx⟩ := exists_list_of_ringChainIn N w t hst hω
    refine mem_iUnion₂.2 ⟨seqList x, Finset.mem_image.2 ⟨x, (Set.Finite.mem_toFinset _).2 hx, rfl⟩, ?_⟩
    rw [← hLx]
    exact mem_chainEventAbove L.reverse [] (by simpa using hL) (by simpa using hLt)
  · calc ∑ us ∈ W, iidLaw (V × ℕ) ν (chainEventAbove s t us [])
        ≤ ∑ us ∈ W, ENNReal.ofReal ((t - s) ^ N / (N.factorial : ℝ)) :=
          Finset.sum_le_sum fun us hus => by
            have h := measure_chainEventAbove_nil_le ν hν hs hst us
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hus
            rwa [length_seqList] at h
      _ = (W.card : ℝ≥0∞) * ENNReal.ofReal ((t - s) ^ N / (N.factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((stepSeqs G w N).ncard : ℝ≥0∞) * ENNReal.ofReal ((t - s) ^ N / (N.factorial : ℝ)) := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ (stepSeqs_finite G w N)]
          exact_mod_cast Finset.card_image_le

end LaplacianGrowth.PoissonClocks
