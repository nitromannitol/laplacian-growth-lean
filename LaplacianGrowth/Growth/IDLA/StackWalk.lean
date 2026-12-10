import LaplacianGrowth.Growth.IDLA.StackWalkRelease

/-!
# Every move uses fresh randomness: releases driven by streams of instructions (FILL)

`chapter-idla-single-source.tex` (book pin `65beea4`), lines 74-78: "If the arrows are independent and uniform, then
releasing the particles one at a time and letting each one walk until it reaches an unoccupied site uses every arrow at
most once, so the particles perform independent simple random walks and we obtain IDLA"; lines 129-131 ("for
independent uniform arrows, almost surely each walk leaves the finite occupied set"); lines 344-346 ("every move uses
fresh randomness, so we may construct these walks from stacks of instructions"). The book uses these without proof;
they are a FILL here (the stack/walk equivalence, IDLA 344-349).

The argument (the cylinder formula). A *release rule* is a deterministic machine with states `S`: in each state it either
reads one arrow and moves to a new state, or moves without reading. It is run on independent streams of instructions
`w : K → ℕ → ℝ` (law `Measure.infinitePi fun _ => driverLaw`), reading at each reading step the next unused instruction
of the stream with key `key s`: for walks the key is the particle (the stream `ω i` of particle `i`, read at times
`0, 1, …`), for stacks it is the site (the stack `u x` at `x`, read in order). Each instruction is read at most once, so
the event "the first `n` arrows are `b`" fixes distinct instructions, one for each reading step, to sets of measure
`1/(2d)`: its probability is `(2d)^(-k)`, `k` the number of reading steps (`infinitePi_arrowsW_prefix`, by
`Measure.infinitePi_pi`). This does not depend on the keys, so the arrows read have the same law for every choice of
keys (`map_arrowsW_eq`), and so has every function of them.

## Main statements

* `infinitePi_arrowsW_prefix`: the cylinder formula, for every key function (walks or stacks).
* `map_arrowsW_eq`: the law of the arrows read does not depend on the key function.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA
variable {d : ℕ}

/-! ### The release on independent walks is the paused process and its restart -/

section Walk

variable (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ)

/-- The release run on independent walks: the streams are indexed by the particles, particle `i` reading its own
instructions `ω i` in order ("each continuing its own walk", IDLA 342-343). -/
noncomputable def walkRun (n : ℕ) : RelState d × List ℕ :=
  runW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω n

theorem walkRun_succ_of_reads {n : ℕ} {st : RelState d} {ks : List ℕ} (h : walkRun hd B s N ω n = (st, ks))
    (hr : relReads N st = true) :
    walkRun hd B s N ω (n + 1) =
      (⟨st.seg, Function.update st.ptcl (st.cur N)
          ((zd d).head (st.ptcl (st.cur N)) (arrowOf hd (ω (st.cur N) (ks.count (st.cur N))))), st.settled⟩,
        ks ++ [st.cur N]) := by
  have h' : runW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω n = (st, ks) := h
  simp only [walkRun, runW, h', readArrow, hr, if_true, relStep_of_reads B N hr]

theorem walkRun_succ_of_not_reads {n : ℕ} {st : RelState d} {ks : List ℕ} (h : walkRun hd B s N ω n = (st, ks))
    (hr : relReads N st = false) : walkRun hd B s N ω (n + 1) = (relStep B N st (arrow0 hd), ks) := by
  have h' : runW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω n = (st, ks) := h
  simp only [walkRun, runW, h', readArrow, hr, Bool.false_eq_true, if_false]

/-- Particle `k` is where its walk is after the number of its instructions read so far. -/
theorem walkRun_ptcl (n k : ℕ) :
    (walkRun hd B s N ω n).1.ptcl k = (zd d).walkPath (s k) (ω k) ((walkRun hd B s N ω n).2.count k) := by
  induction n with
  | zero => simp [walkRun, runW, relInit, Digraph.walkPath]
  | succ n ih =>
    rcases hrun : walkRun hd B s N ω n with ⟨st, ks⟩
    rw [hrun] at ih
    cases hr : relReads N st
    · rw [walkRun_succ_of_not_reads hd B s N ω hrun hr]
      simp only
      rw [relStep_ptcl_of_not_reads B N hr]
      exact ih
    · rw [walkRun_succ_of_reads hd B s N ω hrun hr]
      simp only
      by_cases hk : k = st.cur N
      · subst hk
        rw [Function.update_self, ih, List.count_append, List.count_singleton_self]
        show _ = (zd d).stepTo _ _
        rw [stepTo_eq_head_arrowOf hd]
      · rw [Function.update_of_ne hk, ih]
        simp [List.count_append, Ne.symm hk]

/-- One segment of the release on walks: if the particle `k` of the current segment has read `c` instructions and its
walk stays in the occupied set at times `c, …, c + t - 1`, then after `t` steps it is at the position of its walk at time
`c + t`, having read `t` more of its instructions. -/
theorem walkRun_segment {n₀ : ℕ} {st : RelState d} {ks : List ℕ} (h₀ : walkRun hd B s N ω n₀ = (st, ks))
    (hseg : st.seg < 2 * N) (hact : st.cur N ∉ st.settled) (t : ℕ)
    (hin : ∀ t' < t, (zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t') ∈ st.occ) :
    walkRun hd B s N ω (n₀ + t) =
      (⟨st.seg, Function.update st.ptcl (st.cur N)
          ((zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t)), st.settled⟩,
        ks ++ List.replicate t (st.cur N)) := by
  induction t with
  | zero =>
    have hp := walkRun_ptcl hd B s N ω n₀ (st.cur N)
    rw [h₀] at hp
    simp only [Nat.add_zero, List.replicate_zero, List.append_nil, h₀]
    rw [← hp, Function.update_eq_self]
  | succ t ih =>
    have ih' := ih fun t' ht' => hin t' (by omega)
    have hocc := occ_update hact st.seg ((zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t))
    have hreads : relReads N (⟨st.seg, Function.update st.ptcl (st.cur N)
        ((zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t)), st.settled⟩ : RelState d) =
        true := by
      refine (relReads_iff N _).2 ⟨hseg, hact, ?_⟩
      show Function.update st.ptcl (st.cur N) _ (st.cur N) ∈ _
      rw [Function.update_self, hocc]
      exact hin t (by omega)
    rw [show n₀ + (t + 1) = n₀ + t + 1 from rfl, walkRun_succ_of_reads hd B s N ω ih' hreads]
    have hv : (zd d).head ((zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t))
        (arrowOf hd (ω (st.cur N) (ks.count (st.cur N) + t))) =
        (zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + (t + 1)) :=
      (stepTo_eq_head_arrowOf hd _ _).symm
    simp only [RelState.cur_mk, Function.update_idem, List.count_append, List.count_replicate_self,
      List.replicate_succ', List.append_assoc]
    rw [Function.update_self, hv]

open Classical in
/-- The end of a segment: the particle of the current segment stands on an unoccupied site. -/
theorem walkRun_succ_of_end {n : ℕ} {st : RelState d} {ks : List ℕ} (h : walkRun hd B s N ω n = (st, ks))
    (h1 : st.seg < 2 * N) (h2 : st.cur N ∉ st.settled) (h3 : st.ptcl (st.cur N) ∉ st.occ) :
    walkRun hd B s N ω (n + 1) = (⟨st.seg + 1, st.ptcl,
      if N ≤ st.seg ∨ st.ptcl (st.cur N) ∈ B then insert (st.cur N) st.settled else st.settled⟩, ks) := by
  rw [walkRun_succ_of_not_reads hd B s N ω h (relReads_of_end N h3), relStep_of_end B N h1 h2 h3]

/-- The invariant at the start of segment `j` of the release on walks: the occupied set is `I_j` for `j ≤ N` and the set
after the restart of the first `j - N` particles for `j ≥ N`; a particle whose paused walk has not started has read
nothing and has not settled; a particle whose paused walk is over and whose restart has not started has read its
instructions up to its pause time and has settled exactly if `Y_k ∈ B`; a particle whose restart is over has settled. -/
def SegInv (j : ℕ) (p : RelState d × List ℕ) : Prop :=
  p.1.seg = j ∧ p.1.occ = (if j ≤ N then pausedRun d B s ω j else restartCluster d B s ω N (j - N)) ∧
    ∀ k < N, (j ≤ k → p.2.count k = 0 ∧ k ∉ p.1.settled) ∧
      (k < j → j ≤ N + k → p.2.count k = pauseTime d B s ω k ∧
        (k ∈ p.1.settled ↔ pausedRunExit d B s ω k ∈ B)) ∧
      (N + k < j → k ∈ p.1.settled)

theorem segInv_zero : SegInv B s N ω 0 (walkRun hd B s N ω 0) := by
  refine ⟨rfl, ?_, fun k _ => ⟨fun _ => ⟨by simp [walkRun, runW], by simp [walkRun, runW, relInit]⟩,
    fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  simp [walkRun, runW, relInit, RelState.occ, pausedRun]

/-- The walks leave every finite set, from every time on. -/
def WalksExit (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) : Prop :=
  ∀ k t₀ (F : Finset (Fin d → ℤ)), Digraph.hitTime (↑F)ᶜ (fun t => (zd d).walkPath (s k) (ω k) (t₀ + t)) ≠ ⊤

theorem count_append_replicate (ks : List ℕ) (k j τ : ℕ) :
    (ks ++ List.replicate τ j).count k = ks.count k + if k = j then τ else 0 := by
  rw [List.count_append, List.count_replicate]
  by_cases h : k = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- One segment of the paused process (IDLA 222-225, `j < N`): from the invariant at the start of segment `j`, particle `j`
walks until it leaves `I_j` (`WalksExit`), and the invariant holds at the start of segment `j + 1`, the occupied set growing
as in `pausedRun`. -/
theorem segInv_succ_paused (hω : WalksExit s ω) {j n : ℕ} (hj : j < 2 * N)
    (h : SegInv B s N ω j (walkRun hd B s N ω n)) (hjN : j < N) :
    ∃ n', SegInv B s N ω (j + 1) (walkRun hd B s N ω n') := by
  classical
  rcases hrun : walkRun hd B s N ω n with ⟨st, ks⟩
  rw [hrun] at h
  obtain ⟨hseg, hocc, hk⟩ := h
  simp only at hseg hocc hk
  -- the paused process: particle `j` walks until it leaves `I_j`
  have hcur : st.cur N = j := by simp [RelState.cur, hseg, hjN]
  obtain ⟨hc0, hjS⟩ := (hk j hjN).1 le_rfl
  have hns : st.cur N ∉ st.settled := hcur ▸ hjS
  have hocc' : st.occ = pausedRun d B s ω j := by rw [hocc, if_pos hjN.le]
  have hT : Digraph.hitTime (↑(pausedRun d B s ω j))ᶜ ((zd d).walkPath (s j) (ω j)) ≠ ⊤ := by
    simpa using hω j 0 (pausedRun d B s ω j)
  have hτ : Digraph.hitTime (↑(pausedRun d B s ω j))ᶜ ((zd d).walkPath (s j) (ω j)) =
      (pauseTime d B s ω j : ℕ∞) := (ENat.coe_toNat hT).symm
  have hin : ∀ t' < pauseTime d B s ω j,
      (zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t') ∈ st.occ := by
    intro t' ht'
    rw [hcur, hc0, zero_add, hocc']
    exact Finset.mem_coe.1 (mem_of_lt_hitTime (by rw [hτ]; exact_mod_cast ht'))
  have hs2 := walkRun_segment hd B s N ω hrun (by omega) hns _ hin
  rw [hcur, hc0, zero_add] at hs2
  have hYn : (zd d).walkPath (s j) (ω j) (pauseTime d B s ω j) ∉ pausedRun d B s ω j :=
    fun h' => exitSite_notMem hT (Finset.mem_coe.2 h')
  have hocc1 := occ_update hjS st.seg ((zd d).walkPath (s j) (ω j) (pauseTime d B s ω j))
  have hend := walkRun_succ_of_end hd B s N ω hs2 (by simp only; omega)
    (by rw [RelState.cur_mk, hcur]; exact hjS)
    (by rw [RelState.cur_mk, hcur]; dsimp only; rw [Function.update_self, hocc1, hocc']; exact hYn)
  refine ⟨n + pauseTime d B s ω j + 1, ?_⟩
  have hNs : ¬ N ≤ st.seg := by omega
  rw [hend]
  unfold SegInv
  dsimp only
  simp only [RelState.cur_mk, hcur, Function.update_self, hNs, false_or]
  refine ⟨by omega, ?_, fun k hkN => ⟨fun hjk => ?_, fun hkj hjk => ?_, fun hNk => by omega⟩⟩
  · rw [if_pos (show j + 1 ≤ N by omega), pausedRun]
    by_cases hB : (zd d).walkPath (s j) (ω j) (pauseTime d B s ω j) ∈ B
    · rw [if_pos hB, occ_settle hjS, hocc',
        if_pos (show exitSite (↑(pausedRun d B s ω j)) ((zd d).walkPath (s j) (ω j)) ∈ B from hB)]
      rfl
    · rw [if_neg hB, occ_update hjS, hocc',
        if_neg (show exitSite (↑(pausedRun d B s ω j)) ((zd d).walkPath (s j) (ω j)) ∉ B from hB)]
  · have hkj : k ≠ j := by omega
    obtain ⟨h1, h2⟩ := (hk k hkN).1 (by omega)
    refine ⟨by rw [count_append_replicate, if_neg hkj, Nat.add_zero, h1], ?_⟩
    split_ifs
    · simp [hkj, h2]
    · exact h2
  · by_cases hkj' : k = j
    · subst hkj'
      refine ⟨by rw [count_append_replicate, if_pos rfl, hc0, zero_add], ?_⟩
      show _ ↔ (zd d).walkPath (s k) (ω k) (pauseTime d B s ω k) ∈ B
      split_ifs with hB
      · exact ⟨fun _ => hB, fun _ => Finset.mem_insert_self _ _⟩
      · exact ⟨fun h => absurd h hjS, fun h => absurd h hB⟩
    · obtain ⟨h1, h2⟩ := (hk k hkN).2.1 (by omega) (by omega)
      refine ⟨by rw [count_append_replicate, if_neg hkj', Nat.add_zero, h1], ?_⟩
      split_ifs
      · simp [hkj', h2]
      · exact h2

/-- One segment of the restart (IDLA 341-344, `N ≤ j < 2N`): from the invariant at the start of segment `j`, particle
`j - N` is skipped if it settled in the paused process, and otherwise continues its walk from its pause time until it
reaches an unoccupied site (`WalksExit`); the invariant holds at the start of segment `j + 1`, the occupied set growing as
in `restartCluster`. -/
theorem segInv_succ_restart (hω : WalksExit s ω) {j n : ℕ} (hj : j < 2 * N)
    (h : SegInv B s N ω j (walkRun hd B s N ω n)) (hjN : ¬ j < N) :
    ∃ n', SegInv B s N ω (j + 1) (walkRun hd B s N ω n') := by
  classical
  rcases hrun : walkRun hd B s N ω n with ⟨st, ks⟩
  rw [hrun] at h
  obtain ⟨hseg, hocc, hk⟩ := h
  simp only at hseg hocc hk
  -- the restart: particle `j - N` continues its walk from its pause time
  have hcur : st.cur N = j - N := by simp [RelState.cur, hseg, hjN]
  have hiN : j - N < N := by omega
  obtain ⟨hcp, hsetB⟩ := (hk (j - N) hiN).2.1 (by omega) (by omega)
  have hocc' : st.occ = restartCluster d B s ω N (j - N) := by
    rw [hocc]
    split_ifs with h'
    · have : j = N := by omega
      subst this
      simp [restartCluster]
    · rfl
  by_cases hB : pausedRunExit d B s ω (j - N) ∈ B
  · -- particle `j - N` settled in the paused process: its restart segment is skipped
    have hset : st.cur N ∈ st.settled := hcur ▸ hsetB.2 hB
    refine ⟨n + 1, ?_⟩
    rw [walkRun_succ_of_not_reads hd B s N ω hrun (relReads_of_skip N hset),
      relStep_of_skip B N (by omega) hset]
    unfold SegInv
    dsimp only
    refine ⟨by omega, ?_, fun k hkN => ⟨fun hjk => by omega, fun hkj hjk => ?_, fun hNk => ?_⟩⟩
    · show st.occ = _
      rw [if_neg (by omega), show j + 1 - N = j - N + 1 by omega, hocc', restartCluster,
        if_neg (not_not.2 hB)]
    · exact (hk k hkN).2.1 (by omega) (by omega)
    · by_cases hki : k = j - N
      · subst hki; exact hsetB.2 hB
      · exact (hk k hkN).2.2 (by omega)
  · -- particle `j - N` was paused: it walks until it reaches an unoccupied site
    have hiS : j - N ∉ st.settled := fun h' => hB (hsetB.1 h')
    have hns : st.cur N ∉ st.settled := hcur ▸ hiS
    set i := j - N with hi
    set q : ℕ → Fin d → ℤ := fun t => (zd d).walkPath (s i) (ω i) (pauseTime d B s ω i + t) with hq
    have hT : Digraph.hitTime (↑(restartCluster d B s ω N i))ᶜ q ≠ ⊤ := hω i _ _
    set τ := (Digraph.hitTime (↑(restartCluster d B s ω N i))ᶜ q).toNat with hτdef
    have hτ : Digraph.hitTime (↑(restartCluster d B s ω N i))ᶜ q = (τ : ℕ∞) := (ENat.coe_toNat hT).symm
    have hin : ∀ t' < τ,
        (zd d).walkPath (s (st.cur N)) (ω (st.cur N)) (ks.count (st.cur N) + t') ∈ st.occ := by
      intro t' ht'
      rw [hcur, hcp, hocc']
      exact Finset.mem_coe.1 (mem_of_lt_hitTime (p := q) (by rw [hτ]; exact_mod_cast ht'))
    have hs2 := walkRun_segment hd B s N ω hrun (by omega) hns _ hin
    rw [hcur, hcp] at hs2
    have hYn : q τ ∉ restartCluster d B s ω N i := fun h' => exitSite_notMem hT (Finset.mem_coe.2 h')
    have hocc1 := occ_update hiS st.seg (q τ)
    have hend := walkRun_succ_of_end hd B s N ω hs2 (by simp only; omega)
      (by rw [RelState.cur_mk, hcur]; exact hiS)
      (by rw [RelState.cur_mk, hcur]; dsimp only; rw [Function.update_self, hocc1, hocc']; exact hYn)
    refine ⟨n + τ + 1, ?_⟩
    have hNs : N ≤ st.seg := by omega
    rw [hend]
    unfold SegInv
    dsimp only
    simp only [RelState.cur_mk, hcur, hNs, true_or, if_true]
    refine ⟨by omega, ?_, fun k hkN => ⟨fun hjk => by omega, fun hkj hjk => ?_, fun hNk => ?_⟩⟩
    · rw [if_neg (by omega), show j + 1 - N = i + 1 by omega, occ_settle hiS, hocc', restartCluster,
        if_pos hB]
      rfl
    · have hki : k ≠ i := by omega
      obtain ⟨h1, h2⟩ := (hk k hkN).2.1 (by omega) (by omega)
      refine ⟨by rw [count_append_replicate, if_neg hki, Nat.add_zero, h1], ?_⟩
      simp [hki, h2]
    · by_cases hki : k = i
      · subst hki; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hk k hkN).2.2 (by omega))

/-- One segment of the release on walks (IDLA 222-225 for `j < N`, 341-344 for `N ≤ j < 2N`): from the invariant at
the start of segment `j`, the walk of the particle of that segment leaves the occupied set (`WalksExit`), and the
invariant holds at the start of segment `j + 1`, the occupied set growing as in `pausedRun` (`segInv_succ_paused`) and
`restartCluster` (`segInv_succ_restart`). -/
theorem segInv_succ (hω : WalksExit s ω) {j n : ℕ} (hj : j < 2 * N)
    (h : SegInv B s N ω j (walkRun hd B s N ω n)) :
    ∃ n', SegInv B s N ω (j + 1) (walkRun hd B s N ω n') := by
  by_cases hjN : j < N
  · exact segInv_succ_paused hd B s N ω hω hj h hjN
  · exact segInv_succ_restart hd B s N ω hω hj h hjN

/-- The release on walks reaches the start of every segment `j ≤ 2N`. -/
theorem exists_segInv (hω : WalksExit s ω) (j : ℕ) (hj : j ≤ 2 * N) :
    ∃ n, SegInv B s N ω j (walkRun hd B s N ω n) := by
  induction j with
  | zero => exact ⟨0, segInv_zero hd B s N ω⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih (by omega)
    exact segInv_succ hd B s N ω hω (by omega) hn

/-- The release run on independent walks ends with the occupied set `restartRun d B s ω N` of the paused process and
its restart (IDLA 341-344), when the walks leave every finite set. -/
theorem relOut_walk (hω : WalksExit s ω) :
    relOut B s N (arrowsW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω) = restartRun d B s ω N := by
  obtain ⟨n, hn⟩ := exists_segInv hd B s N ω hω (2 * N) le_rfl
  have hrun := runW_eq hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω n
  have h1 : (walkRun hd B s N ω n).1 =
      runQ (relInit s) (relStep B N) (arrowsW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N) ω) n :=
    congrArg Prod.fst hrun
  rw [relOut_eq B N s _ (by rw [← h1, hn.1]), ← h1, hn.2.1]
  unfold restartRun
  split_ifs with h
  · have : N = 0 := by omega
    subst this
    simp [restartCluster]
  · rw [show 2 * N - N = N by omega]

end Walk

/-- Almost surely the walks leave every finite set, from every time on (a walk started in a finite set reaches its
outer boundary: `BallExit.hitTime_bdry_ae_ne_top`; IDLA 129-130). -/
theorem ae_walksExit (hd : 1 ≤ d) (s : ℕ → Fin d → ℤ) : ∀ᵐ ω ∂walksLaw, WalksExit s ω := by
  unfold WalksExit
  rw [ae_all_iff]; intro k
  rw [ae_all_iff]; intro t₀
  rw [ae_all_iff]; intro F
  have h1 : ∀ᵐ v ∂driverLaw, ∀ x, Digraph.hitTime (↑F)ᶜ ((zd d).walkPath x v) ≠ ⊤ := by
    rw [ae_all_iff]; intro x
    by_cases hx : x ∈ F
    · filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd (↑F) F.finite_toSet x (Or.inl hx)] with v hv
      obtain ⟨j, hj, -⟩ := Digraph.hitT_attain _ _ hv
      exact ne_top_of_le_ne_top (ENat.coe_ne_top j) (Digraph.hitT_le_of_mem _ _ j hj.1)
    · refine ae_of_all _ fun v => ?_
      rw [Digraph.hitTime_of_mem _ _ (show (zd d).walkPath x v 0 ∈ (↑F : Set (Fin d → ℤ))ᶜ from hx)]
      exact ENat.zero_ne_top
  have hmeas : Measurable fun ω : ℕ → ℕ → ℝ => shiftDrivers t₀ (ω k) :=
    (measurable_shiftDrivers t₀).comp (measurable_pi_apply k)
  have hmap : walksLaw.map (fun ω : ℕ → ℕ → ℝ => shiftDrivers t₀ (ω k)) = driverLaw := by
    rw [show (fun ω : ℕ → ℕ → ℝ => shiftDrivers t₀ (ω k)) = shiftDrivers t₀ ∘ (fun ω => ω k) from rfl,
      ← Measure.map_map (measurable_shiftDrivers t₀) (measurable_pi_apply k)]
    unfold walksLaw
    rw [Measure.infinitePi_map_eval, driverLaw_map_shiftDrivers]
  have h2 := ae_of_ae_map hmeas.aemeasurable (by rw [hmap]; exact h1)
  filter_upwards [h2] with ω hω
  have : (fun t => (zd d).walkPath (s k) (ω k) (t₀ + t)) =
      (zd d).walkPath ((zd d).walkPath (s k) (ω k) t₀) (shiftDrivers t₀ (ω k)) :=
    funext fun t => (zd d).walkPath_add _ _ _ _
  rw [this]
  exact hω _

/-! ### The release on independent stacks has the law of the release on independent walks -/

/-- The occupied set of the release of `N` particles (paused process with settling set `B`, then restart) driven by
the stacks `iidStacks hd u`: the streams are indexed by the sites, a particle at `x` reading the next unused instruction
of the stack `u x` (IDLA 74-78, 344-346). With `B = univ` nobody is paused, and this is the sequential release on the
stacks (IDLA 74-78, 129-131). -/
noncomputable def stackRelease (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (u : (Fin d → ℤ) → ℕ → ℝ) : Finset (Fin d → ℤ) :=
  relOut B s N (arrowsW hd (relInit s) (relReads N) (relStep B N) (fun st : RelState d => st.ptcl (st.cur N)) u)

/-- (ii) of the stack/walk equivalence (FILL, IDLA 341-346): the release of `N` particles by the paused process and the
restart, driven by independent uniform stacks, has the law of `restartRun` (the same release by independent walks, each
restarted particle continuing its own walk). Proof: both are the same function of the arrows read
(`relOut_walk` almost surely, `ae_walksExit`), whose law does not depend on the keys (`map_arrowsW_eq`). -/
theorem stackLaw_map_stackRelease (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    (stackLaw d).map (stackRelease hd B s N) = walksLaw.map fun ω => restartRun d B s ω N := by
  have hw : walksLaw.map (fun ω => restartRun d B s ω N) =
      walksLaw.map (relOut B s N ∘ arrowsW hd (relInit s) (relReads N) (relStep B N) (RelState.cur N)) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_walksExit hd s] with ω hω
    exact (relOut_walk hd B s N ω hω).symm
  rw [hw, ← Measure.map_map (measurable_relOut B N hd s) (measurable_arrowsW hd _ _ _ _)]
  unfold walksLaw stackLaw stackRelease
  rw [map_arrowsW_eq hd (relInit s) (relReads N) (relStep B N) (RelState.cur N)
      (fun st : RelState d => st.ptcl (st.cur N)),
    Measure.map_map (measurable_relOut B N hd s) (measurable_arrowsW hd _ _ _ _)]
  rfl

/-- With `B = univ` every particle settles in the paused process: `I_i = A_i`. -/
theorem pausedRun_univ (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (i : ℕ) :
    pausedRun d Set.univ s ω i = idlaCluster d s ω i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pausedRun, if_pos (Set.mem_univ _), idlaCluster, ih]

/-- With `B = univ` nobody is restarted: the paused process and its restart is the IDLA cluster `A_N`. -/
theorem restartRun_univ (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (N : ℕ) :
    restartRun d Set.univ s ω N = idlaCluster d s ω N := by
  have h : ∀ k, restartCluster d Set.univ s ω N k = pausedRun d Set.univ s ω N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [restartCluster, if_neg (not_not.2 (Set.mem_univ _)), ih]
  rw [restartRun, h, pausedRun_univ]

/-- (i) of the stack/walk equivalence (FILL, IDLA 74-78, 129-131): the occupied set of the sequential release of `N`
particles on independent uniform stacks has the law `idlaLaw d s N` of the IDLA cluster `A_N` of independent walks. -/
theorem stackLaw_map_stackRelease_univ (hd : 1 ≤ d) (s : ℕ → Fin d → ℤ) (N : ℕ) :
    (stackLaw d).map (stackRelease hd Set.univ s N) = idlaLaw d s N := by
  rw [stackLaw_map_stackRelease]
  unfold idlaLaw
  simp only [restartRun_univ]

end LaplacianGrowth.IDLA
