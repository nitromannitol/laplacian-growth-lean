import LaplacianGrowth.Divisible.ExercisesPoissonCount
import LaplacianGrowth.Divisible.PoissonClocksProc

/-!
# Poisson clocks without bounded degree (`x.poisson3`)

`chapter-divisible-sandpile.tex` at pin 65beea4, exercise `x.poisson3` (lines 1656-1672), solution in
`chapter-solutions.tex` lines 4766-4798. Let `G` be a locally finite connected graph with independent rate-`1` Poisson
clocks, and suppose that for a vertex `o` and `C_o < ∞`, for every `n ≥ 1` at most `C_o^n n!` sequences
`o = v_0, …, v_n` satisfy `v_j = v_{j-1}` or `v_j ∼ v_{j-1}`. Then condition (iii) of `d.toppling` holds for toppling
with these clocks.

The route of the solution:

* lines 4767-4786: for a vertex `w`, an interval `I = (s, s + a)` of length `a < 1/C_o` and `N ≥ 1`,
  `P{a decreasing chain of length N from w in I} ≤ C_o^{N+k}(N+k)! a^N/N!` (`measure_ringChainIn_le` with
  `exists_ncard_stepSeqs_le`, files `ExercisesPoissonCount` and `ExercisesPoissonChains`);
* lines 4787-4790: "For fixed `k` the ratio `(N+k)!/N!` grows polynomially in `N` while `(C_o a)^N` decays
  geometrically, so the bound tends to zero, and almost surely there is no infinite decreasing chain from `w` inside
  `I`" (`tendsto_chain_bound`, `measure_ringChainIn_all_eq_zero`: almost surely not every length occurs);
* lines 4792-4797: "Taking the union over the countably many vertices `w` and the countably many intervals with
  rational endpoints of length less than `1/C_o`" (`ae_isShortChains`) "proves condition (iii) almost surely, since
  an infinite strictly decreasing sequence of positive times converges, so one of its tails lies in such an interval,
  and that tail has its first ring at a vertex `w`" (`not_forall_ringChainIn`).

The library's `E.poisson2` (files `PoissonClocks*`) builds the toppling procedure of the clocks and proves
conditions (i)-(iii) from the property `IsGoodClocks` of the clocks: the increments are positive and from every vertex
and below every time the backward chains have bounded length. Under bounded degree that property is proved by the
bound `(deg_max + 1)^N t₀^N/N!`; here it is proved from the solution's statement (`isGoodClocks_of_isShortChains`),
with two FILL steps: an unbounded clock has infinitely many rings in a bounded interval, which gives chains of every
length at one vertex (`unbounded_of_isShortChains`, the step "Each clock rings only finitely often in a bounded
interval" of `E.poisson2`), and chains of every length from a vertex below a time give an infinite decreasing
chain, since each ring has only finitely many earlier rings at its vertex and its neighbours below a time
(`exists_next_ring`, the step "repeatedly choosing an earlier ring with infinitely many predecessors" of `E.poisson2`,
chapter lines 494-496).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

/-! ### The bound tends to zero -/

/-- Solution lines 4787-4789: for `0 < C`, `0 < a`, `C a < 1` and fixed `k`, `C^{N+k}(N+k)! a^N/N! → 0` (the ratio
`(N+k)!/N! ≤ (N+k)^k` grows polynomially while `(C a)^N` decays geometrically). -/
lemma tendsto_chain_bound {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (hCa : C * a < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => C ^ (N + k) * ((N + k).factorial : ℝ) * (a ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
  set r := C * a with hr
  have hr0 : 0 < r := mul_pos hC ha
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ k * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k (abs_lt.2 ⟨by linarith, hCa⟩)
  have h1 : Tendsto (fun N : ℕ => C ^ k * (((N + k : ℕ) : ℝ) ^ k * r ^ (N + k)) / r ^ k) atTop (𝓝 0) := by
    have h2 := ((h0.comp (tendsto_add_atTop_nat k)).const_mul (C ^ k)).div_const (r ^ k)
    rw [mul_zero, zero_div] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun N => ?_) (fun N => ?_)
  · exact mul_nonneg (mul_nonneg (pow_nonneg hC.le _) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg ha.le _) (Nat.cast_nonneg _))
  · have hnat : (N + k).factorial ≤ N.factorial * (N + k) ^ k := by
      have h3 := Nat.factorial_mul_descFactorial (show k ≤ N + k by omega)
      rw [Nat.add_sub_cancel] at h3
      rw [← h3]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    have hf : ((N + k).factorial : ℝ) ≤ (N.factorial : ℝ) * ((N + k : ℕ) : ℝ) ^ k := by exact_mod_cast hnat
    have hN : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hrk : r ^ k ≠ 0 := pow_ne_zero _ hr0.ne'
    have hg : C ^ k * (((N + k : ℕ) : ℝ) ^ k * r ^ (N + k)) / r ^ k =
        C ^ (N + k) * a ^ N * ((N + k : ℕ) : ℝ) ^ k := by
      rw [hr]
      field_simp
      ring
    show C ^ (N + k) * ((N + k).factorial : ℝ) * (a ^ N / (N.factorial : ℝ)) ≤
      C ^ k * (((N + k : ℕ) : ℝ) ^ k * r ^ (N + k)) / r ^ k
    rw [hg]
    calc C ^ (N + k) * ((N + k).factorial : ℝ) * (a ^ N / (N.factorial : ℝ))
        = C ^ (N + k) * a ^ N * (((N + k).factorial : ℝ) / (N.factorial : ℝ)) := by ring
      _ ≤ C ^ (N + k) * a ^ N * ((N + k : ℕ) : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hC.le _) (pow_nonneg ha.le _))
          rw [div_le_iff₀ hN, mul_comm]
          exact hf

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### Almost surely no long chains in the short intervals -/

/-- The constant of the exercise is at least `1` (the constant sequence `o, o` is one of the sequences counted for
`n = 1`). -/
lemma one_le_of_ncard_stepSeqs_le {o : V} {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ((stepSeqs G o n).ncard : ℝ) ≤ C ^ n * (n.factorial : ℝ)) : 1 ≤ C := by
  have h1 := hC 1 le_rfl
  have hne : (stepSeqs G o 1).Nonempty := ⟨fun _ => o, rfl, fun _ => Or.inl rfl⟩
  have h2 : 0 < (stepSeqs G o 1).ncard := (Set.ncard_pos (stepSeqs_finite G o 1)).2 hne
  have h3 : (1 : ℝ) ≤ (stepSeqs G o 1).ncard := by exact_mod_cast h2
  norm_num at h1
  linarith

/-- Solution lines 4777-4790: for a vertex `w` and an interval `(s, s + a)`, `0 ≤ s`, of length `a < 1/C_o`, almost
surely there are not decreasing chains of every length from `w` in it (their probability is at most
`C_o^{N+k}(N+k)! a^N/N!` for every `N ≥ 1`, which tends to zero). -/
theorem measure_ringChainIn_all_eq_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1)
    (hc : G.IsStronglyConnected) {o : V} {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ((stepSeqs G o n).ncard : ℝ) ≤ C ^ n * (n.factorial : ℝ)) (hC0 : 0 < C)
    (w : V) {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hCa : C * a < 1) :
    iidLaw (V × ℕ) ν {ω | ∀ N, RingChainIn G ω s w (s + a) N} = 0 := by
  obtain ⟨k, hk⟩ := exists_ncard_stepSeqs_le G (hc o w)
  have hle : ∀ N, 1 ≤ N → iidLaw (V × ℕ) ν {ω | ∀ N, RingChainIn G ω s w (s + a) N} ≤
      ENNReal.ofReal (C ^ (N + k) * ((N + k).factorial : ℝ) * (a ^ N / (N.factorial : ℝ))) := by
    intro N hN
    refine (measure_mono fun ω (hω : ∀ N, RingChainIn G ω s w (s + a) N) => hω N).trans
      ((measure_ringChainIn_le G ν hν hs (by linarith) w N).trans ?_)
    rw [show s + a - s = a by ring,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC0.le _) (Nat.cast_nonneg _)), ← ENNReal.ofReal_natCast]
    gcongr
    exact (Nat.cast_le.2 (hk N)).trans (hC (N + k) (by omega))
  have hlim : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (C ^ (N + k) * ((N + k).factorial : ℝ) * (a ^ N / (N.factorial : ℝ)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_chain_bound hC0 ha hCa k)
    rwa [ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩))

/-- What holds almost surely by solution lines 4777-4793: for every vertex `w` and every interval `(s, s + a)` with
rational endpoints, `0 ≤ s`, of length `a < 1/C`, not every length of decreasing chains from `w` in it occurs. -/
def IsShortChains (C : ℝ) (ω : V × ℕ → ℝ) : Prop :=
  ∀ (w : V) (s a : ℚ), 0 ≤ (s : ℝ) → 0 < (a : ℝ) → C * a < 1 → ∃ N, ¬ RingChainIn G ω s w ((s : ℝ) + a) N

/-- Solution lines 4792-4794: the union over the countably many vertices `w` and the countably many intervals with
rational endpoints. -/
theorem ae_isShortChains (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1)
    (hc : G.IsStronglyConnected) {o : V} {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ((stepSeqs G o n).ncard : ℝ) ≤ C ^ n * (n.factorial : ℝ)) (hC0 : 0 < C) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), IsShortChains G C ω := by
  haveI : Countable V := Digraph.countable_of_isStronglyConnected G hc
  unfold IsShortChains
  rw [ae_all_iff]
  intro w
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro a
  by_cases h : 0 ≤ (s : ℝ) ∧ 0 < (a : ℝ) ∧ C * a < 1
  · have h0 := measure_ringChainIn_all_eq_zero G ν hν hc hC hC0 w h.1 h.2.1 h.2.2
    have hae : ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), ∃ N, ¬ RingChainIn G ω s w ((s : ℝ) + a) N := by
      rw [ae_iff]
      simpa only [not_exists, not_not] using h0
    filter_upwards [hae] with ω hω _ _ _
    exact hω
  · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h

/-! ### From short chains to the clocks of `E.poisson2` -/

variable {G} {ω : V × ℕ → ℝ} {C : ℝ}

/-- A rational interval `(s, s + a)` around a limit `L ≥ 0`: `0 ≤ s ≤ L < s + a`, and `s < L` when `L > 0`. -/
lemma exists_rat_interval {L a : ℝ} (hL : 0 ≤ L) (ha : 0 < a) :
    ∃ s : ℚ, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ L ∧ (0 < L → (s : ℝ) < L) ∧ L < s + a := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show L - a < L by linarith)
  have hcast : ((max 0 q : ℚ) : ℝ) = max 0 (q : ℝ) := by rw [Rat.cast_max, Rat.cast_zero]
  refine ⟨max 0 q, ?_, ?_, fun hL0 => ?_, ?_⟩ <;> rw [hcast]
  · exact le_max_left _ _
  · exact max_le hL hq2.le
  · exact max_lt hL0 hq2
  · linarith [le_max_right (0 : ℝ) q]

/-- A rational `a` with `0 < a` and `C a < 1`. -/
lemma exists_rat_short (hC0 : 0 < C) : ∃ a : ℚ, 0 < (a : ℝ) ∧ C * a < 1 := by
  obtain ⟨a, ha0, haC⟩ := exists_rat_btwn (one_div_pos.2 hC0)
  refine ⟨a, ha0, ?_⟩
  rw [lt_div_iff₀ hC0] at haC
  linarith

omit [DecidableEq V] in
/-- FILL (`E.poisson2`, chapter line 498: "Each clock rings only finitely often in a bounded interval"): if the ring
times of the clock at `v` were bounded, with supremum `L`, the rings in a short rational interval around `L` would be
decreasing chains of every length at `v`. -/
theorem unbounded_of_isShortChains (hpos : ∀ v j, 0 < ω (v, j)) (hC0 : 0 < C) (h : IsShortChains G C ω) (v : V)
    (t : ℝ) : ∃ K, t < ringTime ω v K := by
  by_contra hcon
  push Not at hcon
  have hbdd : BddAbove (Set.range (ringTime ω v)) := ⟨t, by rintro _ ⟨K, rfl⟩; exact hcon K⟩
  set L := ⨆ K, ringTime ω v K
  have hlt : ∀ K, ringTime ω v K < L := fun K =>
    (ringTime_strictMono hpos v (Nat.lt_succ_self K)).trans_le (le_ciSup hbdd (K + 1))
  have hL0 : 0 < L := by
    have := hlt 0
    simp only [ringTime, Finset.range_zero, Finset.sum_empty] at this
    exact this
  obtain ⟨a, ha0, hCa⟩ := exists_rat_short hC0
  obtain ⟨s, hs0, _, hsL, hLs⟩ := exists_rat_interval hL0.le ha0
  obtain ⟨K0, hK0⟩ := exists_lt_of_lt_ciSup (hsL hL0)
  have key : ∀ N, ∀ t' : ℝ, ringTime ω v (K0 + N) < t' → RingChainIn G ω s v t' N := by
    intro N
    induction N with
    | zero => intro _ _; trivial
    | succ N ih =>
      intro t' ht'
      refine ringChainIn_succ_iff.2 ⟨v, K0 + (N + 1), by omega, Or.inl rfl, ?_, ht', ?_⟩
      · exact hK0.trans_le ((ringTime_strictMono hpos v).monotone (by omega))
      · exact ih _ (ringTime_strictMono hpos v (by omega))
  obtain ⟨N, hN⟩ := h v s a hs0 ha0 hCa
  exact hN (key N _ ((hlt _).trans hLs))

/-- FILL (`E.poisson2`, chapter lines 493-496: "each ring has only finitely many earlier rings at its vertex and its
neighbors", "repeatedly choosing an earlier ring with infinitely many predecessors"): if from `v` below `t` there are
decreasing chains of every length, then so there are from some ring `t_k^u < t`, `u = v` or `u ∼ v` (there are
finitely many such rings, and each length is reached through one of them). -/
theorem exists_next_ring (hpos : ∀ v j, 0 < ω (v, j)) (hunb : ∀ v (t : ℝ), ∃ K, t < ringTime ω v K) {v : V}
    {t : ℝ} (h : ∀ N, RingChainIn G ω 0 v t N) :
    ∃ u k, 1 ≤ k ∧ (u = v ∨ G.Adj v u) ∧ 0 < ringTime ω u k ∧ ringTime ω u k < t ∧
      ∀ N, RingChainIn G ω 0 u (ringTime ω u k) N := by
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ r : V × ℕ, ∃ N, (1 ≤ r.2 ∧ (r.1 = v ∨ G.Adj v r.1) ∧ 0 < ringTime ω r.1 r.2 ∧
      ringTime ω r.1 r.2 < t) → ¬ RingChainIn G ω 0 r.1 (ringTime ω r.1 r.2) N := by
    intro r
    by_cases hr : 1 ≤ r.2 ∧ (r.1 = v ∨ G.Adj v r.1) ∧ 0 < ringTime ω r.1 r.2 ∧ ringTime ω r.1 r.2 < t
    · obtain ⟨N, hN⟩ := hcon r.1 r.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h' => absurd h' hr⟩
  choose Nf hNf using hcon'
  choose K hK using fun u => hunb u t
  set S : Finset (V × ℕ) := (closedNbhd G v).biUnion fun u => (Finset.range (K u)).image fun k => (u, k)
  obtain ⟨u, k, hk, hadj, hs, ht, hrest⟩ := ringChainIn_succ_iff.1 (h (S.sup Nf + 1))
  have hkK : k < K u := (ringTime_strictMono hpos u).lt_iff_lt.1 (ht.trans (hK u))
  have hmem : (u, k) ∈ S :=
    Finset.mem_biUnion.2 ⟨u, (mem_closedNbhd G).2 hadj, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkK, rfl⟩⟩
  exact hNf (u, k) ⟨hk, hadj, hs, ht⟩ (hrest.mono_length (Finset.le_sup hmem))

/-- Solution lines 4794-4797: "an infinite strictly decreasing sequence of positive times converges, so one of its
tails lies in such an interval, and that tail has its first ring at a vertex `w`". Decreasing chains of every length
from `v` below `t` give an infinite decreasing chain (`exists_next_ring`); its times decrease to a limit `L ≥ 0`; a
tail lies in a short rational interval `(s, s + a)` with `s ≤ L`, and from its first vertex there are chains of every
length in that interval. -/
theorem not_forall_ringChainIn (hpos : ∀ v j, 0 < ω (v, j)) (hC0 : 0 < C) (h : IsShortChains G C ω) (v : V)
    (t : ℝ) : ¬ ∀ N, RingChainIn G ω 0 v t N := by
  intro hall
  have hunb := unbounded_of_isShortChains hpos hC0 h
  have step : ∀ p : {p : V × ℝ // ∀ N, RingChainIn G ω 0 p.1 p.2 N}, ∃ q : V × ℕ, 1 ≤ q.2 ∧
      (q.1 = p.1.1 ∨ G.Adj p.1.1 q.1) ∧ 0 < ringTime ω q.1 q.2 ∧ ringTime ω q.1 q.2 < p.1.2 ∧
        ∀ N, RingChainIn G ω 0 q.1 (ringTime ω q.1 q.2) N := fun p => by
    obtain ⟨u, k, h1, h2, h3, h4, h5⟩ := exists_next_ring hpos hunb p.2
    exact ⟨(u, k), h1, h2, h3, h4, h5⟩
  choose nxt hnxt using step
  let x : ℕ → {p : V × ℝ // ∀ N, RingChainIn G ω 0 p.1 p.2 N} := fun i =>
    Nat.recOn (motive := fun _ => {p : V × ℝ // ∀ N, RingChainIn G ω 0 p.1 p.2 N}) i ⟨(v, t), hall⟩
      fun _ p => ⟨((nxt p).1, ringTime ω (nxt p).1 (nxt p).2), (hnxt p).2.2.2.2⟩
  have hdec : ∀ i, (x (i + 1)).1.2 < (x i).1.2 := fun i => (hnxt (x i)).2.2.2.1
  have hpos1 : ∀ i, 0 < (x (i + 1)).1.2 := fun i => (hnxt (x i)).2.2.1
  have hposx : ∀ i, 0 < (x i).1.2 := fun i => (hpos1 i).trans (hdec i)
  have hbdd : BddBelow (Set.range fun i => (x i).1.2) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hposx i).le⟩
  set L := ⨅ i, (x i).1.2
  have hL0 : 0 ≤ L := le_ciInf fun i => (hposx i).le
  have hgt : ∀ i, L < (x i).1.2 := fun i => (ciInf_le hbdd (i + 1)).trans_lt (hdec i)
  obtain ⟨a, ha0, hCa⟩ := exists_rat_short hC0
  obtain ⟨s, hs0, hsL, _, hLs⟩ := exists_rat_interval hL0 ha0
  obtain ⟨i0, hi0⟩ := exists_lt_of_ciInf_lt hLs
  have key : ∀ N i, RingChainIn G ω s (x i).1.1 (x i).1.2 N := by
    intro N
    induction N with
    | zero => intro _; trivial
    | succ N ih =>
      intro i
      have h1 := hnxt (x i)
      refine ringChainIn_succ_iff.2 ⟨(nxt (x i)).1, (nxt (x i)).2, h1.1, h1.2.1, ?_, h1.2.2.2.1, ?_⟩
      · exact hsL.trans_lt (hgt (i + 1))
      · exact ih (i + 1)
  obtain ⟨N, hN⟩ := h (x i0).1.1 s a hs0 ha0 hCa
  exact hN ((key N i0).mono_top hi0.le)

omit [DecidableEq V] in
/-- Chains of the event `A_N(v₀, t₀)` of `E.poisson2` are decreasing chains in the interval `(0, t₀)`. -/
lemma ringChainIn_of_mem_backwardChain {v₀ : V} {t : ℝ} {N : ℕ} (h : ω ∈ backwardChain G v₀ t N) :
    RingChainIn G ω 0 v₀ t N := by
  obtain ⟨w, τ, hw0, hτ0, hτ, hlast, hj⟩ := h
  have key : ∀ m (i : Fin (N + 1)), (i : ℕ) + m = N → RingChainIn G ω 0 (w i) (τ i) m := by
    intro m
    induction m with
    | zero => intro _ _; trivial
    | succ m ih =>
      intro i hi
      have hiN : (i : ℕ) < N := by omega
      set j : Fin N := ⟨i, hiN⟩
      have hij : i = j.castSucc := Fin.ext rfl
      obtain ⟨⟨k, hk1, hk⟩, hadj⟩ := hj j
      refine ringChainIn_succ_iff.2 ⟨w j.succ, k, hk1, ?_, ?_, ?_, ?_⟩
      · rw [hij]
        exact hadj
      · rw [← hk]
        exact hlast.trans_le (hτ.antitone (Fin.le_last _))
      · rw [← hk, hij]
        exact hτ (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      · rw [← hk]
        exact ih j.succ (by show (i : ℕ) + 1 + m = N; omega)
  have h0 := key N 0 (by simp)
  rwa [hw0, hτ0] at h0

/-- The clocks are as in `IsGoodClocks` of `E.poisson2` (positive increments, and backward chains of bounded length
from every vertex below every time), from the conclusion of the solution (`not_forall_ringChainIn`). -/
theorem isGoodClocks_of_isShortChains (hpos : ∀ v j, 0 < ω (v, j)) (hC0 : 0 < C) (h : IsShortChains G C ω) :
    IsGoodClocks G ω := by
  refine ⟨hpos, fun v₀ n => ?_⟩
  by_contra hcon
  push Not at hcon
  exact not_forall_ringChainIn hpos hC0 h v₀ _ fun N => ringChainIn_of_mem_backwardChain (hcon N)

variable (G)

/-- Almost surely the clocks are as in `IsGoodClocks` (solution of `x.poisson3`). -/
theorem ae_isGoodClocks_of_ncard_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1)
    (hc : G.IsStronglyConnected) {o : V}
    (hC : ∀ n : ℕ, 1 ≤ n → ((stepSeqs G o n).ncard : ℝ) ≤ C ^ n * (n.factorial : ℝ)) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), IsGoodClocks G ω := by
  haveI : Countable V := Digraph.countable_of_isStronglyConnected G hc
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (one_le_of_ncard_stepSeqs_le G hC)
  filter_upwards [ae_increment_pos ν hν, ae_isShortChains G ν hν hc hC hC0] with ω h1 h2
  exact isGoodClocks_of_isShortChains h1 hC0 h2

/-- `x.poisson3`: under the counting hypothesis of the exercise (in place of bounded degree), almost surely the
displayed formula of `E.poisson2` defines a toppling procedure (exactly one toppling procedure satisfies it); in
particular condition (iii) of `d.toppling` holds for toppling with the clocks. -/
theorem poisson_clocks_toppling_procedure_of_ncard_le (hc : G.IsStronglyConnected) {o : V}
    (hC : ∀ n : ℕ, 1 ≤ n → ((stepSeqs G o n).ncard : ℝ) ≤ C ^ n * (n.factorial : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1) :
    ∀ᵐ ω ∂iidLaw (V × ℕ) ν, ∃! U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ∧
      ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
        (∑' k : ℕ, if ringTime ω v (k + 1) ≤ t then
          max (σ v + G.laplacian
            (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ) (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0
          else 0) / G.deg v := by
  filter_upwards [ae_isGoodClocks_of_ncard_le G ν hν hc hC] with ω h
  exact existsUnique_poissonClockProc G h

end LaplacianGrowth.PoissonClocks
