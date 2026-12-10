import LaplacianGrowth.Growth.IDLA.StackWalk
import LaplacianGrowth.Stack.Abelian
import LaplacianGrowth.Walk.StrongMarkov

/-! # Release on stacks, the abelian property, and the restart of the paused particles

Part of `LaplacianGrowth.Growth.IDLA.StackWalkRestart` (split along its sections; the main results are in that module). -/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA

variable {d : ℕ}

/-- The number of the particles `k < N` at the site `x` when particle `k` is at `p k`: the configuration of the
release, as a stack configuration (IDLA 86-87). -/
def ptclConfig (N : ℕ) (p : ℕ → Fin d → ℤ) (x : Fin d → ℤ) : ℤ :=
  ∑ k ∈ Finset.range N, if p k = x then 1 else 0

/-- Moving particle `c < N` from `x` to `y` moves one particle of the configuration from `x` to `y`. -/
theorem ptclConfig_update {N c : ℕ} (hc : c < N) (p : ℕ → Fin d → ℤ) (y z : Fin d → ℤ) :
    ptclConfig N (Function.update p c y) z =
      ptclConfig N p z - (Pi.single (p c) 1 : (Fin d → ℤ) → ℤ) z + (Pi.single y 1 : (Fin d → ℤ) → ℤ) z := by
  unfold ptclConfig
  have hcm : c ∈ Finset.range N := Finset.mem_range.2 hc
  rw [← Finset.add_sum_erase _ _ hcm, ← Finset.add_sum_erase _ _ hcm, Function.update_self]
  have : ∑ k ∈ (Finset.range N).erase c, (if Function.update p c y k = z then (1 : ℤ) else 0) =
      ∑ k ∈ (Finset.range N).erase c, (if p k = z then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Pi.single_apply, Pi.single_apply]
  by_cases h1 : y = z <;> by_cases h2 : p c = z
  · rw [if_pos h1, if_pos h2, if_pos h2.symm, if_pos h1.symm]; omega
  · rw [if_pos h1, if_neg h2, if_neg (Ne.symm h2), if_pos h1.symm]; omega
  · rw [if_neg h1, if_pos h2, if_pos h2.symm, if_neg (Ne.symm h1)]; omega
  · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h2), if_neg (Ne.symm h1)]; omega

theorem RelState.cur_lt {N : ℕ} {st : RelState d} (h : st.seg < 2 * N) : st.cur N < N := by
  unfold RelState.cur
  split_ifs <;> omega

/-! ### The release on stacks is a complete sequence of legal stack moves -/

section Stack

variable (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (u : (Fin d → ℤ) → ℕ → ℝ)

/-- The release run on the stacks `iidStacks hd u`: the streams are indexed by the sites, a particle at `x` reading the
next unused instruction of the stack at `x` (IDLA 74-78). -/
noncomputable def stackRun (n : ℕ) : RelState d × List (Fin d → ℤ) :=
  runW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u n

/-- The invariant of the release run on the stacks: the settled particles are among the first `N` and stand on distinct
sites, every particle whose restart segment is over has settled, and the sites read so far form a sequence of legal stack
moves (IDLA 56) from the configuration of the starting sites, ending in the configuration of the particles. -/
def StackInv (p : RelState d × List (Fin d → ℤ)) : Prop :=
  (∀ k ∈ p.1.settled, k < N) ∧ Set.InjOn p.1.ptcl ↑p.1.settled ∧ p.1.seg ≤ 2 * N ∧
    (∀ k < N, N + k < p.1.seg → k ∈ p.1.settled) ∧
    Stack.IsLegalSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) p.2 ∧
    ∀ x, (Stack.moveList (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) p.2).σ x = ptclConfig N p.1.ptcl x

theorem stackInv_zero : StackInv hd s N u (stackRun hd B s N u 0) :=
  ⟨by simp [stackRun, runW, relInit], by simp [stackRun, runW, relInit], by simp [stackRun, runW, relInit],
    by simp [stackRun, runW, relInit], trivial, fun x => rfl⟩

theorem stackInv_succ {n : ℕ} (h : StackInv hd s N u (stackRun hd B s N u n)) :
    StackInv hd s N u (stackRun hd B s N u (n + 1)) := by
  rcases hrun : stackRun hd B s N u n with ⟨st, ks⟩
  rw [hrun] at h
  obtain ⟨ha, hb, hc, hd', he, hf⟩ := h
  simp only at ha hb hc hd' he hf
  have hrun' : runW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u n =
      (st, ks) := hrun
  have hsucc : stackRun hd B s N u (n + 1) =
      (relStep B N st (readArrow hd (relReads N) (fun st : RelState d => st.ptcl (st.cur N)) (st, ks) u),
        if relReads N st then ks ++ [st.ptcl (st.cur N)] else ks) := by
    simp only [stackRun, runW, hrun']
  rw [hsucc]
  by_cases hr : relReads N st = true
  · -- a stack move at the site of the current particle
    obtain ⟨h1, h2, h3⟩ := (relReads_iff N st).1 hr
    have hcN : st.cur N < N := RelState.cur_lt h1
    rw [if_pos hr]
    simp only [readArrow, hr, if_true, relStep_of_reads B N hr]
    refine ⟨ha, hb.congr fun k hk => ?_, hc, hd', ?_, fun z => ?_⟩
    · dsimp only
      rw [Function.update_of_ne (by rintro rfl; exact h2 hk)]
    · dsimp only
      rw [Stack.isLegalSeq_concat]
      refine ⟨he, ?_⟩
      rw [hf]
      obtain ⟨k', hk', hk'x⟩ := Finset.mem_image.1 h3
      have hne : k' ≠ st.cur N := by rintro rfl; exact h2 hk'
      unfold ptclConfig
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hcN),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 (ha k' hk')⟩)]
      have h0 : 0 ≤ ∑ k ∈ ((Finset.range N).erase (st.cur N)).erase k',
          (if st.ptcl k = st.ptcl (st.cur N) then (1 : ℤ) else 0) :=
        Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num
      rw [if_pos rfl, if_pos hk'x]
      omega
    · dsimp only
      rw [Stack.moveList_concat]
      simp only [Stack.move]
      rw [Pi.add_apply, Pi.sub_apply, hf, Stack.moveList_used]
      simp only [Stack.StackState.init, zero_add]
      rw [ptclConfig_update hcN]
      rfl
  · -- no stack move: the segment ends, is skipped, or the release is over
    have hr' : relReads N st = false := by simpa using hr
    rw [if_neg hr]
    simp only [readArrow, hr', Bool.false_eq_true, if_false]
    by_cases h1 : st.seg < 2 * N
    · by_cases h2 : st.cur N ∈ st.settled
      · rw [relStep_of_skip B N h1 h2]
        refine ⟨ha, hb, by simp only; omega, fun k hk hNk => ?_, he, hf⟩
        simp only at hNk ⊢
        by_cases hlt : N + k < st.seg
        · exact hd' k hk hlt
        · have : st.cur N = k := by unfold RelState.cur; split_ifs <;> omega
          exact this ▸ h2
      · have h3 : st.ptcl (st.cur N) ∉ st.occ := fun h3 => by
          have := (relReads_iff N st).2 ⟨h1, h2, h3⟩
          rw [hr'] at this
          exact Bool.false_ne_true this
        have hcN : st.cur N < N := RelState.cur_lt h1
        rw [relStep_of_end B N h1 h2 h3]
        refine ⟨fun k hk => ?_, ?_, by simp only; omega, fun k hk hNk => ?_, he, hf⟩
        · simp only at hk
          split_ifs at hk
          · rcases Finset.mem_insert.1 hk with rfl | hk
            · exact hcN
            · exact ha k hk
          · exact ha k hk
        · simp only
          split_ifs
          · rw [Finset.coe_insert, Set.injOn_insert (fun h' => h2 (Finset.mem_coe.1 h'))]
            refine ⟨hb, fun ⟨k, hk, hkx⟩ => h3 (Finset.mem_image.2 ⟨k, Finset.mem_coe.1 hk, hkx⟩)⟩
          · exact hb
        · simp only at hNk ⊢
          by_cases hlt : N + k < st.seg
          · split_ifs
            · exact Finset.mem_insert_of_mem (hd' k hk hlt)
            · exact hd' k hk hlt
          · have hNs : N ≤ st.seg := by omega
            have : st.cur N = k := by unfold RelState.cur; split_ifs <;> omega
            rw [if_pos (Or.inl hNs), ← this]
            exact Finset.mem_insert_self _ _
    · rw [relStep_of_done B N h1]
      exact ⟨ha, hb, hc, hd', he, hf⟩

theorem stackInv (n : ℕ) : StackInv hd s N u (stackRun hd B s N u n) := by
  induction n with
  | zero => exact stackInv_zero hd B s N u
  | succ n ih => exact stackInv_succ hd B s N u ih

/-- At the end of the release (segment `2N`), every particle has settled, on distinct sites: the stack moves read form a
complete sequence of legal moves (IDLA 57-59), whose final configuration is the indicator of the occupied set. -/
theorem stackInv_end {st : RelState d} {ks : List (Fin d → ℤ)} (h : StackInv hd s N u (st, ks))
    (hend : 2 * N ≤ st.seg) (x : Fin d → ℤ) :
    (Stack.moveList (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) ks).σ x =
      if x ∈ st.occ then 1 else 0 := by
  obtain ⟨ha, hb, hc, hd', -, hf⟩ := h
  simp only at ha hb hc hd' hf
  have hS : st.settled = Finset.range N := by
    ext k
    rw [Finset.mem_range]
    exact ⟨ha k, fun hk => hd' k hk (by omega)⟩
  have himg := Finset.sum_image (s := st.settled) (g := st.ptcl) (f := fun y => if y = x then (1 : ℤ) else 0) hb
  rw [hf, ptclConfig, ← hS, RelState.occ, ← himg]
  exact Finset.sum_ite_eq' _ _ _

end Stack

/-! ### The abelian property: pausing does not change the outcome on stacks -/

/-- The release has ended along the arrows `a`. -/
def relDone (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) : Set (ℕ → Fin (2 * d)) :=
  {a | ∃ n, 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg}

theorem measurableSet_relDone (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    MeasurableSet (relDone B s N) := by
  have : relDone B s N = ⋃ n, {a | 2 * N ≤ (runQ (relInit s) (relStep B N) a n).seg} := by
    ext a; simp [relDone]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_of_prefix hd n fun a a' h ha => by
    rwa [Set.mem_setOf_eq, ← runQ_congr (relInit s) (relStep B N) h]

/-- The release run on the stacks ends almost surely: it does on the walks (`exists_segInv`, `ae_walksExit`, IDLA
129-130), and the arrows read have the same law (`map_arrowsW_eq`). -/
theorem ae_relDone_stack (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    ∀ᵐ u ∂stackLaw d,
      arrowsW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u ∈
        relDone B s N := by
  have hE := measurableSet_relDone hd B s N
  have hw : ∀ᵐ ω ∂walksLaw,
      arrowsW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω ∈ relDone B s N := by
    filter_upwards [ae_walksExit hd s] with ω hω
    obtain ⟨n, hn⟩ := exists_segInv hd B s N ω hω (2 * N) le_rfl
    have h1 : (walkRun hd B s N ω n).1 =
        runQ (relInit s) (relStep B N) (arrowsW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω) n :=
      congrArg Prod.fst (runW_eq hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω n)
    exact ⟨n, by rw [← h1, hn.1]⟩
  rw [← ae_map_iff (p := fun a => a ∈ relDone B s N) (measurable_arrowsW hd _ _ _ _).aemeasurable hE]
  unfold stackLaw
  rw [← map_arrowsW_eq hd (relInit s) (relReads N) (relStep B N) (RelState.cur N)
    (fun st : RelState d => st.ptcl (st.cur N)),
    ae_map_iff (p := fun a => a ∈ relDone B s N) (measurable_arrowsW hd _ _ _ _).aemeasurable hE]
  exact hw

/-- The outcome of the release on stacks that has ended at step `n`. -/
theorem stackRelease_eq_occ (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (u : (Fin d → ℤ) → ℕ → ℝ) {n : ℕ}
    (hn : 2 * N ≤ (runQ (relInit s) (relStep B N)
      (arrowsW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u) n).seg) :
    stackRelease hd B s N u = (stackRun hd B s N u n).1.occ ∧ 2 * N ≤ (stackRun hd B s N u n).1.seg := by
  have h1 : (stackRun hd B s N u n).1 = runQ (relInit s) (relStep B N)
      (arrowsW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u) n :=
    congrArg Prod.fst (runW_eq hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u n)
  rw [h1]
  exact ⟨relOut_eq B N s _ hn, hn⟩

/-- The abelian property for the release (FILL, IDLA 346-348, "by the abelian property, Corollary
`c.abelianproperty`, the outcome is the same as when the particles are released one at a time"): on stacks, when both
releases end, the paused process and its restart and the release one particle at a time (`B = univ`) end with the same
occupied set. Both are complete sequences of legal stack moves from the same configuration
(`stackInv_end`), so `Stack.moveList_eq_of_isCompleteSeq` applies. -/
theorem stackRelease_eq_univ (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (u : (Fin d → ℤ) → ℕ → ℝ)
    (h₁ : arrowsW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u ∈
      relDone B s N)
    (h₂ : arrowsW hd (relInit s) (relReads N) (relStep Set.univ N) (fun st : RelState d => st.ptcl (st.cur N)) u ∈
      relDone Set.univ s N) :
    stackRelease hd B s N u = stackRelease hd Set.univ s N u := by
  obtain ⟨n₁, hn₁⟩ := h₁
  obtain ⟨n₂, hn₂⟩ := h₂
  obtain ⟨e₁, f₁⟩ := stackRelease_eq_occ hd B s N u hn₁
  obtain ⟨e₂, f₂⟩ := stackRelease_eq_occ hd Set.univ s N u hn₂
  rw [e₁, e₂]
  have i₁ := stackInv hd B s N u n₁
  have i₂ := stackInv hd Set.univ s N u n₂
  rcases hr₁ : stackRun hd B s N u n₁ with ⟨st₁, ks₁⟩
  rcases hr₂ : stackRun hd Set.univ s N u n₂ with ⟨st₂, ks₂⟩
  rw [hr₁] at i₁ f₁
  rw [hr₂] at i₂ f₂
  have c₁ := stackInv_end hd s N u i₁ f₁
  have c₂ := stackInv_end hd s N u i₂ f₂
  have hcomp : ∀ {st : RelState d} {ks : List (Fin d → ℤ)},
      (∀ x, (Stack.moveList (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) ks).σ x =
        if x ∈ st.occ then 1 else 0) →
      Stack.IsCompleteSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) ks := by
    intro st ks hc x
    rw [hc x]
    split_ifs <;> norm_num
  have heq := Stack.moveList_eq_of_isCompleteSeq (iidStacks hd u) (ptclConfig N s) i₁.2.2.2.2.1 (hcomp c₁)
    i₂.2.2.2.2.1 (hcomp c₂)
  ext x
  have hx := congrArg (fun t => t.σ x) heq
  simp only [c₁, c₂] at hx
  split_ifs at hx with hx₁ hx₂ hx₂ <;> simp_all

/-- Step 1 of the proof of the inner bound (FILL, IDLA 341-349): if the paused particles are restarted in order, each
continuing its own walk until it first reaches an unoccupied site, then the set of occupied sites has the law of `A_N`.
Proof, as in the book: construct the walks from stacks of instructions (`stackLaw_map_stackRelease`, "every move uses
fresh randomness"), use the abelian property (`stackRelease_eq_univ`), and the release one at a time on stacks has the
law of IDLA (`stackLaw_map_stackRelease_univ`). -/
theorem walksLaw_map_restartRun (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    walksLaw.map (fun ω => restartRun d B s ω N) = idlaLaw d s N := by
  rw [← stackLaw_map_stackRelease hd B s N, ← stackLaw_map_stackRelease_univ hd s N]
  refine Measure.map_congr ?_
  filter_upwards [ae_relDone_stack hd B s N, ae_relDone_stack hd Set.univ s N] with u h₁ h₂
  exact stackRelease_eq_univ hd B s N u h₁ h₂

/-- IDLA 129-131 (FILL): "For independent uniform arrows, almost surely each walk leaves the finite occupied set, so
releasing the particles one at a time gives a complete sequence of legal moves". Stated for the paused process and its
restart with settling set `B` (the release one at a time is `B = univ`): almost surely the sites of the moves of the
release on the stacks `iidStacks hd u` form a complete sequence of legal moves from the configuration with particle
`k < N` at `s k`, and the final configuration is one particle at each site of `stackRelease hd B s N u`. -/
theorem ae_exists_isCompleteSeq_stackRelease (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    ∀ᵐ u ∂stackLaw d, ∃ l : List (Fin d → ℤ),
      Stack.IsLegalSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l ∧
      Stack.IsCompleteSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l ∧
      ∀ x, (Stack.moveList (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l).σ x =
        if x ∈ stackRelease hd B s N u then 1 else 0 := by
  filter_upwards [ae_relDone_stack hd B s N] with u hu
  obtain ⟨n, hn⟩ := hu
  obtain ⟨e, f⟩ := stackRelease_eq_occ hd B s N u hn
  have i := stackInv hd B s N u n
  rcases hr : stackRun hd B s N u n with ⟨st, ks⟩
  rw [hr] at i e f
  have c := stackInv_end hd s N u i f
  refine ⟨ks, i.2.2.2.2.1, fun x => ?_, fun x => ?_⟩
  · rw [c x]
    split_ifs <;> norm_num
  · rw [e]
    exact c x

/-- IDLA 131-132 (FILL): "by Corollary `c.abelianproperty` every other complete sequence produces the same cluster
from the same stacks". Almost surely, on the stacks `iidStacks hd u`, every complete sequence of legal moves from the
configuration with particle `k < N` at `s k` ends with one particle at each site of the cluster
`stackRelease hd Set.univ s N u` of the release one particle at a time, whose law is `idlaLaw d s N`
(`stackLaw_map_stackRelease_univ`): this is IDLA constructed from stacks of instructions (IDLA 74-78). -/
theorem ae_forall_isCompleteSeq_eq_stackRelease (hd : 1 ≤ d) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    ∀ᵐ u ∂stackLaw d, ∀ l : List (Fin d → ℤ),
      Stack.IsLegalSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l →
      Stack.IsCompleteSeq (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l →
      ∀ x, (Stack.moveList (iidStacks hd u) (Stack.StackState.init (ptclConfig N s)) l).σ x =
        if x ∈ stackRelease hd Set.univ s N u then 1 else 0 := by
  filter_upwards [ae_exists_isCompleteSeq_stackRelease hd Set.univ s N] with u hu l h c x
  obtain ⟨l₀, h₀, c₀, e₀⟩ := hu
  rw [Stack.moveList_eq_of_isCompleteSeq (iidStacks hd u) (ptclConfig N s) h c h₀ c₀]
  exact e₀ x

/-! ### The restarted particles perform independent walks (the strong Markov property) -/

section Restart

open ProbabilityTheory

/-- The walk depends on its instructions only through the arrows they select. -/
theorem walkPath_eq_of_arrowOf (hd : 1 ≤ d) (x : Fin d → ℤ) {v v' : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, arrowOf hd (v i) = arrowOf hd (v' i)) : (zd d).walkPath x v n = (zd d).walkPath x v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (zd d).stepTo ((zd d).walkPath x v n) (v n) = (zd d).stepTo ((zd d).walkPath x v' n) (v' n)
    rw [ih fun i hi => h i (by omega), stepTo_eq_head_arrowOf hd, stepTo_eq_head_arrowOf hd, h n (by omega)]

/-- The instructions of the walks `k < N` after the fixed times `t k`; the other walks keep all their instructions. -/
noncomputable def shiftDriversAt (N : ℕ) (t : Fin N → ℕ) (ω : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun k => if h : k < N then shiftDrivers (t ⟨k, h⟩) (ω k) else ω k

/-- The arrows selected by the first `t k` instructions of the walks `k < N`. -/
noncomputable def arrowPrefix (hd : 1 ≤ d) (N : ℕ) (t : Fin N → ℕ) (ω : ℕ → ℕ → ℝ) :
    (k : Fin N) → Fin (t k) → Fin (2 * d) :=
  fun k i => arrowOf hd (ω k i)

theorem measurable_arrowPrefix (hd : 1 ≤ d) (N : ℕ) (t : Fin N → ℕ) : Measurable (arrowPrefix hd N t) :=
  measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    (measurable_arrowOf hd).comp ((measurable_pi_apply (i : ℕ)).comp (measurable_pi_apply (k : ℕ)))

theorem measurable_shiftDriversAt (N : ℕ) (t : Fin N → ℕ) : Measurable (shiftDriversAt N t) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases h : k < N
  · simp only [shiftDriversAt, dif_pos h]
    exact (measurable_shiftDrivers _).comp (measurable_pi_apply k)
  · simp only [shiftDriversAt, dif_neg h]
    exact measurable_pi_apply k

/-- The walks after fixed times have the law of independent walks. -/
theorem walksLaw_map_shiftDriversAt (N : ℕ) (t : Fin N → ℕ) : walksLaw.map (shiftDriversAt N t) = walksLaw := by
  have hf : ∀ k, Measurable (fun v : ℕ → ℝ => if h : k < N then shiftDrivers (t ⟨k, h⟩) v else v) := fun k => by
    by_cases h : k < N
    · simp only [dif_pos h]; exact measurable_shiftDrivers _
    · simp only [dif_neg h]; exact measurable_id
  have hmap := Measure.infinitePi_map_pi (fun _ : ℕ => driverLaw) hf
  unfold walksLaw
  rw [show shiftDriversAt N t =
      fun ω k => (fun v : ℕ → ℝ => if h : k < N then shiftDrivers (t ⟨k, h⟩) v else v) (ω k) from rfl, hmap]
  congr 1
  funext k
  by_cases h : k < N
  · simp only [dif_pos h]; exact driverLaw_map_shiftDrivers _
  · simp only [dif_neg h]; exact Measure.map_id'

/-- The σ-algebra of the instructions `ω k i` of the walks at the positions `(k, i) ∈ S`. -/
abbrev walksCoordSigma (S : Set (ℕ × ℕ)) : MeasurableSpace (ℕ → ℕ → ℝ) :=
  ⨆ p ∈ S, MeasurableSpace.comap (fun ω : ℕ → ℕ → ℝ => ω p.1 p.2) inferInstance

/-- The Markov property at fixed times for independent walks (the fixed-time case of the strong Markov property used
at IDLA 795-797): the instructions of the walks `k < N` after the times `t k`, together with the other walks, are
independent of the arrows selected before these times, and have the law of independent walks. Proof: the instructions
`ω k i` are independent (`iIndepFun_uncurry_infinitePi'`), and the two families use disjoint sets of them. -/
theorem walksLaw_inter_shiftDriversAt (hd : 1 ≤ d) (N : ℕ) (t : Fin N → ℕ)
    (C : Set ((k : Fin N) → Fin (t k) → Fin (2 * d))) {E : Set (ℕ → ℕ → ℝ)} (hE : MeasurableSet E) :
    walksLaw (arrowPrefix hd N t ⁻¹' C ∩ shiftDriversAt N t ⁻¹' E) =
      walksLaw (arrowPrefix hd N t ⁻¹' C) * walksLaw E := by
  let S : Set (ℕ × ℕ) := {p | ∃ h : p.1 < N, p.2 < t ⟨p.1, h⟩}
  have hind : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ → ℕ → ℝ) => ω p.1 p.2) walksLaw :=
    iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : ℕ) => stepLaw) (X := fun _ _ => id) (fun _ _ => measurable_id)
  have hI := indep_iSup_of_disjoint
    (m := fun p : ℕ × ℕ => MeasurableSpace.comap (fun ω : ℕ → ℕ → ℝ => ω p.1 p.2) inferInstance)
    (fun p : ℕ × ℕ => (show Measurable fun ω : ℕ → ℕ → ℝ => ω p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).comap_le)
    ((iIndepFun_iff_iIndep (fun _ : ℕ × ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun (p : ℕ × ℕ) (ω : ℕ → ℕ → ℝ) => ω p.1 p.2) walksLaw).1 hind)
    (disjoint_compl_right (a := S))
  have hpre : Measurable[walksCoordSigma S] (arrowPrefix hd N t) :=
    @measurable_pi_lambda _ _ (fun k : Fin N => Fin (t k) → Fin (2 * d)) (walksCoordSigma S) _ _ fun k =>
      @measurable_pi_lambda _ _ (fun _ : Fin (t k) => Fin (2 * d)) (walksCoordSigma S) _ _ fun i =>
        (measurable_arrowOf hd).comp (Measurable.of_comap_le (le_iSup₂ (f := fun p (_ : p ∈ S) =>
          MeasurableSpace.comap (fun ω : ℕ → ℕ → ℝ => ω p.1 p.2) inferInstance) ((k : ℕ), (i : ℕ)) ⟨k.2, i.2⟩))
  have hsh : Measurable[walksCoordSigma Sᶜ] (shiftDriversAt N t) := by
    refine @measurable_pi_lambda _ _ (fun _ : ℕ => ℕ → ℝ) (walksCoordSigma Sᶜ) _ _ fun k =>
      @measurable_pi_lambda _ _ (fun _ : ℕ => ℝ) (walksCoordSigma Sᶜ) _ _ fun j => ?_
    by_cases h : k < N
    · have he : (fun ω : ℕ → ℕ → ℝ => shiftDriversAt N t ω k j) = fun ω => ω k (t ⟨k, h⟩ + j) := by
        funext ω; simp only [shiftDriversAt, dif_pos h, shiftDrivers]
      rw [he]
      exact Measurable.of_comap_le (le_iSup₂ (f := fun p (_ : p ∈ Sᶜ) =>
        MeasurableSpace.comap (fun ω : ℕ → ℕ → ℝ => ω p.1 p.2) inferInstance) (k, t ⟨k, h⟩ + j)
          (fun ⟨_, h'⟩ => (Nat.le_add_right _ _).not_gt h'))
    · have he : (fun ω : ℕ → ℕ → ℝ => shiftDriversAt N t ω k j) = fun ω => ω k j := by
        funext ω; simp only [shiftDriversAt, dif_neg h]
      rw [he]
      exact Measurable.of_comap_le (le_iSup₂ (f := fun p (_ : p ∈ Sᶜ) =>
        MeasurableSpace.comap (fun ω : ℕ → ℕ → ℝ => ω p.1 p.2) inferInstance) (k, j) (fun ⟨h', _⟩ => h h'))
  rw [(Indep_iff _ _ _).1 hI _ _ (hpre (Set.toFinite C).measurableSet) (hsh hE)]
  congr 1
  rw [← Measure.map_apply (measurable_shiftDriversAt N t) hE, walksLaw_map_shiftDriversAt]

/-- The instructions of the restarted walks (IDLA 342-343): particle `k < N` continues its walk `ω k` from its pause
time; the walks `k ≥ N`, not used by the release, keep all their instructions. -/
noncomputable def restartDrivers (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ) :
    ℕ → ℕ → ℝ :=
  fun k => if k < N then shiftDrivers (pauseTime d B s ω k) (ω k) else ω k

/-- Restarted particle `k` continues its walk from the site `Y_k` where it was paused (IDLA 342), driven by
`restartDrivers`. -/
theorem walkPath_restartDrivers (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ) {k : ℕ}
    (hk : k < N) :
    (fun t => (zd d).walkPath (s k) (ω k) (pauseTime d B s ω k + t)) =
      (zd d).walkPath (pausedRunExit d B s ω k) (restartDrivers d B s N ω k) := by
  funext t
  simp only [restartDrivers, if_pos hk]
  exact (zd d).walkPath_add _ _ _ _

open Classical in
/-- The restart is the release of the paused particles, in order, from the sites where they were paused, onto `I_N`,
each driven by its instructions in `restartDrivers` (IDLA 342-343). -/
theorem restartCluster_succ_eq (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ) {k : ℕ}
    (hk : k < N) :
    restartCluster d B s ω N (k + 1) =
      if pausedRunExit d B s ω k ∉ B then
        insert (exitSite (restartCluster d B s ω N k : Set (Fin d → ℤ))
          ((zd d).walkPath (pausedRunExit d B s ω k) (restartDrivers d B s N ω k))) (restartCluster d B s ω N k)
      else restartCluster d B s ω N k := by
  rw [restartCluster, walkPath_restartDrivers B s N ω hk]

/-- The history of the paused process up to the pause times: the particles settle in `I_N = I`, settle or are paused
at the sites `Y_k = y k`, at the times `t k` (`k < N`). -/
def pausedHistory (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (I : Finset (Fin d → ℤ))
    (y : ℕ → Fin d → ℤ) (t : Fin N → ℕ) : Set (ℕ → ℕ → ℝ) :=
  {ω | (pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k) ∧
    ∀ k (hk : k < N), Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k)) = (t ⟨k, hk⟩ : ℕ∞)}

/-- The history of the paused process up to the pause times `t` is decided by the arrows selected before these times. -/
theorem mem_pausedHistory_of_arrowPrefix (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (I : Finset (Fin d → ℤ)) (y : ℕ → Fin d → ℤ) (t : Fin N → ℕ) {ω ω' : ℕ → ℕ → ℝ}
    (hω : ω ∈ pausedHistory d B s N I y t) (heq : arrowPrefix hd N t ω = arrowPrefix hd N t ω') :
    ω' ∈ pausedHistory d B s N I y t := by
  obtain ⟨⟨hI, hy⟩, hT⟩ := hω
  have hpath : ∀ k (hk : k < N), ∀ m ≤ t ⟨k, hk⟩,
      (zd d).walkPath (s k) (ω k) m = (zd d).walkPath (s k) (ω' k) m :=
    fun k hk m hm => walkPath_eq_of_arrowOf hd _ fun i hi => congrFun (congrFun heq ⟨k, hk⟩) ⟨i, by omega⟩
  have hstep : ∀ k (hk : k < N), pausedRun d B s ω' k = pausedRun d B s ω k →
      Digraph.hitTime (↑(pausedRun d B s ω' k))ᶜ ((zd d).walkPath (s k) (ω' k)) = (t ⟨k, hk⟩ : ℕ∞) ∧
        pausedRunExit d B s ω' k = pausedRunExit d B s ω k := by
    intro k hk hrun
    have h1 : Digraph.hitTime (↑(pausedRun d B s ω' k))ᶜ ((zd d).walkPath (s k) (ω' k)) = (t ⟨k, hk⟩ : ℕ∞) := by
      rw [hrun]
      exact Digraph.isPathStoppingTimeENat_hitTime _ _ _ _ (hT k hk) (hpath k hk)
    refine ⟨h1, ?_⟩
    unfold pausedRunExit exitSite
    rw [h1, hT k hk, ENat.toNat_coe]
    exact (hpath k hk _ le_rfl).symm
  have hrun : ∀ j ≤ N, pausedRun d B s ω' j = pausedRun d B s ω j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih' := ih (by omega)
      have h2 := (hstep j (by omega) ih').2
      unfold pausedRunExit at h2
      simp only [pausedRun]
      rw [h2, ih']
  refine ⟨⟨by rw [hrun N le_rfl]; exact hI, fun k hk => ?_⟩, fun k hk => (hstep k hk (hrun k hk.le)).1⟩
  rw [(hstep k hk (hrun k hk.le)).2]
  exact hy k hk

/-- (iii) of the stack/walk equivalence (FILL, IDLA 795-797, "By the strong Markov property, conditional on `I_n` and the
positions of the paused particles, the restarted particles perform independent walks from these positions"): for every
value `I` of the settled set `I_N` and `y` of the sites `Y_k` (`k < N`) where the particles of the paused process
settle or are paused, the instructions `restartDrivers` of the restarted walks are independent of that event and have
the law `walksLaw` of independent walks. With `restartCluster_succ_eq`, conditional on the event, the restarted
particles perform independent walks from the sites `y k`. Proof: on the event that the pause times are `t`, an event
decided by the arrows selected before these times (`mem_pausedHistory_of_arrowPrefix`), `restartDrivers` is
`shiftDriversAt N t` (`walksLaw_inter_shiftDriversAt`); sum over `t`, the pause times being finite almost surely
(`ae_walksExit`). -/
theorem walksLaw_inter_restartDrivers (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (I : Finset (Fin d → ℤ)) (y : ℕ → Fin d → ℤ) {E : Set (ℕ → ℕ → ℝ)} (hE : MeasurableSet E) :
    walksLaw ({ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} ∩
        restartDrivers d B s N ⁻¹' E) =
      walksLaw {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} * walksLaw E := by
  have hG : walksLaw {ω : ℕ → ℕ → ℝ | ∀ k < N,
      Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k)) ≠ ⊤}ᶜ = 0 := by
    refine mem_ae_iff.1 ?_
    filter_upwards [ae_walksExit hd s] with ω hω k _
    simpa using hω k 0 (pausedRun d B s ω k)
  have hH : ∀ t, pausedHistory d B s N I y t =
      arrowPrefix hd N t ⁻¹' (arrowPrefix hd N t '' pausedHistory d B s N I y t) := fun t => by
    ext ω'
    exact ⟨fun h => ⟨ω', h, rfl⟩, fun ⟨ω, hω, heq⟩ => mem_pausedHistory_of_arrowPrefix hd B s N I y t hω heq⟩
  have hHm : ∀ t, MeasurableSet (pausedHistory d B s N I y t) := fun t => by
    have := measurable_arrowPrefix hd N t (Set.toFinite (arrowPrefix hd N t '' pausedHistory d B s N I y t)).measurableSet
    rwa [← hH t] at this
  have hrd : ∀ t ω, ω ∈ pausedHistory d B s N I y t → restartDrivers d B s N ω = shiftDriversAt N t ω := by
    intro t ω hω
    funext k
    simp only [restartDrivers, shiftDriversAt]
    split_ifs with hk
    · rw [pauseTime, hω.2 k hk, ENat.toNat_coe]
    · rfl
  have hdisj : ∀ t t' ω, ω ∈ pausedHistory d B s N I y t → ω ∈ pausedHistory d B s N I y t' → t = t' := by
    intro t t' ω h h'
    funext k
    exact ENat.coe_inj.1 ((h.2 k k.2).symm.trans (h'.2 k k.2))
  have hU : {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} ∩ restartDrivers d B s N ⁻¹' E ∩
      {ω : ℕ → ℕ → ℝ | ∀ k < N, Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k)) ≠ ⊤} =
      ⋃ t, (pausedHistory d B s N I y t ∩ shiftDriversAt N t ⁻¹' E) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hP, hE'⟩, hG'⟩
      have hmem : ω ∈ pausedHistory d B s N I y
          (fun k => (Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k))).toNat) :=
        ⟨hP, fun k hk => (ENat.coe_toNat (hG' k hk)).symm⟩
      exact ⟨_, hmem, by rw [← hrd _ ω hmem]; exact hE'⟩
    · rintro ⟨t, hω, hE'⟩
      exact ⟨⟨hω.1, by rw [hrd t ω hω]; exact hE'⟩, fun k hk => by rw [hω.2 k hk]; exact ENat.coe_ne_top _⟩
  have hU2 : {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} ∩
      {ω : ℕ → ℕ → ℝ | ∀ k < N, Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k)) ≠ ⊤} =
      ⋃ t, pausedHistory d B s N I y t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hP, hG'⟩
      have hmem : ω ∈ pausedHistory d B s N I y
          (fun k => (Digraph.hitTime (↑(pausedRun d B s ω k))ᶜ ((zd d).walkPath (s k) (ω k))).toNat) :=
        ⟨hP, fun k hk => (ENat.coe_toNat (hG' k hk)).symm⟩
      exact ⟨_, hmem⟩
    · rintro ⟨t, hω⟩
      exact ⟨hω.1, fun k hk => by rw [hω.2 k hk]; exact ENat.coe_ne_top _⟩
  rw [← measure_inter_conull (s := {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} ∩
      restartDrivers d B s N ⁻¹' E) hG,
    ← measure_inter_conull (s := {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k}) hG,
    hU, hU2,
    measure_iUnion (fun t t' htt' => Set.disjoint_left.2 fun ω h h' => htt' (hdisj t t' ω h.1 h'.1))
      (fun t => (hHm t).inter (measurable_shiftDriversAt N t hE)),
    measure_iUnion (fun t t' htt' => Set.disjoint_left.2 fun ω h h' => htt' (hdisj t t' ω h h')) hHm,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  rw [hH t]
  exact walksLaw_inter_shiftDriversAt hd N t _ hE

end Restart

/-! ### The restart is the release of the paused particles from the sites where they were paused -/

section RestartRelease

open Classical in
/-- The number of paused particles among the first `k`, when particle `j` settles or is paused at `y j`: particle `j` is
paused when `y j ∉ B` (IDLA 224-225). -/
noncomputable def pausedCount (B : Set (Fin d → ℤ)) (k : ℕ) (y : ℕ → Fin d → ℤ) : ℕ :=
  Nat.count (fun j => y j ∉ B) k

open Classical in
/-- The number of the `i`th paused particle among the first `N` (counted from `0`, for `i < pausedCount B N y`), the
paused particles being restarted in order (IDLA 342). For `i ≥ pausedCount B N y` the value is `N + i`, the number
of a walk that the paused process of `N` particles does not use. -/
noncomputable def pausedIdx (B : Set (Fin d → ℤ)) (N : ℕ) (y : ℕ → Fin d → ℤ) (i : ℕ) : ℕ :=
  if i < pausedCount B N y then Nat.nth (fun j => y j ∉ B) i else N + i

/-- The sites where the paused particles were paused, in the order of the restart (IDLA 342). -/
noncomputable def pausedSites (B : Set (Fin d → ℤ)) (N : ℕ) (y : ℕ → Fin d → ℤ) : ℕ → Fin d → ℤ :=
  fun i => y (pausedIdx B N y i)

/-- The walks of the restarted particles, in the order of the restart: the instructions of the `i`th paused particle
after its pause time ("each continuing its own walk", IDLA 342-343). -/
noncomputable def restartWalks (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (y : ℕ → Fin d → ℤ)
    (ω : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun i => restartDrivers d B s N ω (pausedIdx B N y i)

open Classical in
theorem pausedCount_zero (B : Set (Fin d → ℤ)) (y : ℕ → Fin d → ℤ) : pausedCount B 0 y = 0 := by
  unfold pausedCount
  exact Nat.count_zero _

open Classical in
theorem pausedCount_succ_of_mem {B : Set (Fin d → ℤ)} {y : ℕ → Fin d → ℤ} {k : ℕ} (h : y k ∈ B) :
    pausedCount B (k + 1) y = pausedCount B k y := by
  unfold pausedCount
  rw [Nat.count_succ, if_neg (not_not.2 h), Nat.add_zero]

open Classical in
theorem pausedCount_succ_of_notMem {B : Set (Fin d → ℤ)} {y : ℕ → Fin d → ℤ} {k : ℕ} (h : y k ∉ B) :
    pausedCount B (k + 1) y = pausedCount B k y + 1 := by
  unfold pausedCount
  rw [Nat.count_succ, if_pos h]

open Classical in
/-- The `i`th paused particle is one of the first `N` particles, and it was paused: it stopped outside `B`. -/
theorem pausedIdx_of_lt {B : Set (Fin d → ℤ)} {N : ℕ} {y : ℕ → Fin d → ℤ} {i : ℕ} (h : i < pausedCount B N y) :
    pausedIdx B N y i < N ∧ pausedSites B N y i ∉ B := by
  unfold pausedSites pausedIdx
  rw [if_pos h]
  unfold pausedCount at h
  exact ⟨Nat.nth_lt_of_lt_count h, Nat.nth_mem i fun hf => h.trans_le (Nat.count_le_card hf N)⟩

open Classical in
/-- A paused particle `k < N` is the `i`th paused particle, `i` being the number of paused particles before it. -/
theorem pausedIdx_pausedCount {B : Set (Fin d → ℤ)} {N : ℕ} {y : ℕ → Fin d → ℤ} {k : ℕ} (hk : k < N)
    (hp : y k ∉ B) : pausedCount B k y < pausedCount B N y ∧ pausedIdx B N y (pausedCount B k y) = k := by
  have hlt : pausedCount B k y < pausedCount B N y := by
    unfold pausedCount
    exact Nat.count_strict_mono hp hk
  refine ⟨hlt, ?_⟩
  unfold pausedIdx
  rw [if_pos hlt]
  unfold pausedCount
  exact Nat.nth_count hp

open Classical in
/-- Different restarted particles have different numbers. -/
theorem pausedIdx_injective (B : Set (Fin d → ℤ)) (N : ℕ) (y : ℕ → Fin d → ℤ) :
    Function.Injective (pausedIdx B N y) := by
  have hcount : ∀ i, i < pausedCount B N y → pausedCount B (pausedIdx B N y i) y = i := by
    intro i hi
    unfold pausedIdx
    rw [if_pos hi]
    unfold pausedCount at hi ⊢
    exact Nat.count_nth fun hf => hi.trans_le (Nat.count_le_card hf N)
  have hge : ∀ i, ¬ i < pausedCount B N y → pausedIdx B N y i = N + i := fun i hi => by
    unfold pausedIdx
    rw [if_neg hi]
  intro i j h
  by_cases hi : i < pausedCount B N y <;> by_cases hj : j < pausedCount B N y
  · rw [← hcount i hi, ← hcount j hj, h]
  · have := (pausedIdx_of_lt hi).1
    rw [h, hge j hj] at this
    omega
  · have := (pausedIdx_of_lt hj).1
    rw [← h, hge i hi] at this
    omega
  · rw [hge i hi, hge j hj] at h
    omega

/-- The number of paused particles is at most `N - #I_N` (IDLA 776-779, "the number of paused particles `n - #I_n`";
they are equal when every walk leaves the settled set). -/
theorem pausedCount_add_card_le (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ)
    (y : ℕ → Fin d → ℤ) (hy : ∀ k < N, pausedRunExit d B s ω k = y k) :
    pausedCount B N y + (pausedRun d B s ω N).card ≤ N := by
  classical
  have h : ∀ k ≤ N, pausedCount B k y + (pausedRun d B s ω k).card ≤ k := by
    intro k hk
    induction k with
    | zero => simp [pausedCount_zero, pausedRun]
    | succ k ih =>
      have ih' := ih (by omega)
      have hyk : exitSite (↑(pausedRun d B s ω k)) ((zd d).walkPath (s k) (ω k)) = y k := hy k (by omega)
      simp only [pausedRun, hyk]
      by_cases hB : y k ∈ B
      · rw [if_pos hB, pausedCount_succ_of_mem hB]
        exact (Nat.add_le_add_left (Finset.card_insert_le _ _) _).trans (by omega)
      · rw [if_neg hB, pausedCount_succ_of_notMem hB]
        omega
  exact h N le_rfl

/-- The restart, particle by particle, is the release of the paused particles (IDLA 342-343): after the restart
segments of the first `k` particles, the occupied set is the set `I_N` with the paused particles among them released
in order from the sites where they were paused, each driven by its instructions after its pause time. -/
theorem coe_restartCluster_eq_releaseRun (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ)
    (y : ℕ → Fin d → ℤ) (hy : ∀ k < N, pausedRunExit d B s ω k = y k) {k : ℕ} (hk : k ≤ N) :
    (restartCluster d B s ω N k : Set (Fin d → ℤ)) =
      releaseRun d ↑(pausedRun d B s ω N) (pausedSites B N y) (restartWalks d B s N y ω) (pausedCount B k y) := by
  classical
  induction k with
  | zero =>
    rw [pausedCount_zero]
    rfl
  | succ k ih =>
    have hkN : k < N := hk
    have ih' := ih hkN.le
    rw [restartCluster_succ_eq B s N ω hkN, hy k hkN]
    by_cases hB : y k ∈ B
    · rw [if_neg (not_not.2 hB), pausedCount_succ_of_mem hB]
      exact ih'
    · obtain ⟨-, hidx⟩ := pausedIdx_pausedCount hkN hB
      rw [if_pos hB, pausedCount_succ_of_notMem hB, Finset.coe_insert, ih']
      show _ = insert (exitSite _ ((zd d).walkPath (pausedSites B N y (pausedCount B k y))
        (restartWalks d B s N y ω (pausedCount B k y)))) _
      unfold pausedSites restartWalks
      rw [hidx]

/-- The occupied set after the restart is the sequential release (`releaseRun`, IDLA 613-618) of the paused particles
onto `I_N`, from the sites where they were paused, in order, each continuing its own walk (IDLA 342-343, 800-801:
"applied with the initially occupied set `I_n`"). Here `y k` is the site `Y_k` where particle `k < N` settled or was
paused. -/
theorem coe_restartRun_eq_releaseRun (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ)
    (y : ℕ → Fin d → ℤ) (hy : ∀ k < N, pausedRunExit d B s ω k = y k) :
    (restartRun d B s ω N : Set (Fin d → ℤ)) =
      releaseRun d ↑(pausedRun d B s ω N) (pausedSites B N y) (restartWalks d B s N y ω) (pausedCount B N y) :=
  coe_restartCluster_eq_releaseRun B s N ω y hy le_rfl

/-- Independent walks numbered again along an injection are independent walks. -/
theorem walksLaw_map_comp {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    walksLaw.map (fun (ω : ℕ → ℕ → ℝ) (i : ℕ) => ω (σ i)) = walksLaw := by
  have hm : Measurable fun (ω : ℕ → ℕ → ℝ) (i : ℕ) => ω (σ i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)
  unfold walksLaw
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  have hpre : (fun (ω : ℕ → ℕ → ℝ) (i : ℕ) => ω (σ i)) ⁻¹' Set.pi (S : Set ℕ) t =
      Set.pi (S.image σ : Set ℕ) fun j => t (Function.invFun σ j) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      rw [Function.leftInverse_invFun hσ i]
      exact h i hi
    · intro h i hi
      have := h (σ i) ⟨i, hi, rfl⟩
      rwa [Function.leftInverse_invFun hσ i] at this
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun i _ => ht i), hpre,
    Measure.infinitePi_pi _ fun j _ => ht _, Finset.prod_image fun i _ j _ h => hσ h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.leftInverse_invFun hσ i]

/-- (iii) of the stack/walk equivalence, in the form used with the cube lemma (FILL, IDLA 795-801; MS 892-894): for
every value `I` of the settled set `I_N` and `y` of the sites `Y_k` (`k < N`) where the particles of the paused process
settle or are paused, the walks `restartWalks` of the restarted particles, in the order of the restart, are independent
of that event and have the law `walksLaw` of independent walks. On the event, the occupied set after the restart is
`releaseRun d ↑I (pausedSites B N y) (restartWalks d B s N y ω) (pausedCount B N y)`
(`coe_restartRun_eq_releaseRun`): conditional on `I_N` and the sites of the paused particles, the restarted particles are
released onto `I_N` from these sites and perform independent walks. From `walksLaw_inter_restartDrivers`, the walks
being numbered again along the injection `pausedIdx`. -/
theorem walksLaw_inter_restartWalks (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (I : Finset (Fin d → ℤ)) (y : ℕ → Fin d → ℤ) {E : Set (ℕ → ℕ → ℝ)} (hE : MeasurableSet E) :
    walksLaw ({ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} ∩
        restartWalks d B s N y ⁻¹' E) =
      walksLaw {ω | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} * walksLaw E := by
  have hm : Measurable fun (ω : ℕ → ℕ → ℝ) (i : ℕ) => ω (pausedIdx B N y i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hpre : restartWalks d B s N y ⁻¹' E =
      restartDrivers d B s N ⁻¹' ((fun (ω : ℕ → ℕ → ℝ) (i : ℕ) => ω (pausedIdx B N y i)) ⁻¹' E) := rfl
  rw [hpre, walksLaw_inter_restartDrivers hd B s N I y (hm hE), ← Measure.map_apply hm hE,
    walksLaw_map_comp (pausedIdx_injective B N y)]

end RestartRelease
end LaplacianGrowth.IDLA
