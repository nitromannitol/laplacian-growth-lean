import LaplacianGrowth.Divisible.NestProc
import LaplacianGrowth.Divisible.NestProcTimes
import LaplacianGrowth.Divisible.ParallelProc
import LaplacianGrowth.Divisible.OdometerSupport

/-!
# Toppling in nested volumes (`E.nest`): toppling in parallel inside a finite set

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 437-464. This file holds the second paragraph of the example
(lines 453-464): for a finite `A` and a configuration `η`, the odometers of toppling in parallel inside `A` are bounded
by a stabilizing odometer of `η 1_A` (`l.odom-support` (ii), `t.LAP` (ii), `p.generalLAP` (i)), so they converge, and
the limit configuration is stable on `A`; then the same for the rounds inside `V_n` started from `U_{n-1}`
(lines 463-464), which are the stages of `Nest.nestProc`. The last section holds the first paragraph (lines 439-451):
`Nest.nestProc` is a toppling procedure, it is legal, and `V_n` is stable at time `n`.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph.Nest

variable {V : Type*} (G : Digraph V)

/-! ### Functions of the number of rounds done by time `s` -/

/-- FILL: a function of `⌊s⌋₊` has left limit `g n` at the time `n + 1`. -/
theorem rounds_tendsto_left (g : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ≥0 => g ⌊s⌋₊) (𝓝[<] ((n + 1 : ℕ) : ℝ≥0)) (𝓝 (g n)) := by
  have hlt : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  have h2 : s < (n : ℝ≥0) + 1 := by exact_mod_cast hs.2
  show g n = g ⌊s⌋₊
  rw [parProc_floor_eq hs.1.le h2]

/-- FILL: a function of `⌊s⌋₊` is continuous at each time that is not a natural number. -/
theorem rounds_continuousAt (g : ℕ → ℝ) {t : ℝ≥0} (ht : ∀ n : ℕ, t ≠ n) :
    ContinuousAt (fun s : ℝ≥0 => g ⌊s⌋₊) t := by
  have h1 : (⌊t⌋₊ : ℝ≥0) < t := lt_of_le_of_ne (Nat.floor_le (parProc_zero_le t)) fun h => ht _ h.symm
  have hev : ∀ᶠ s in 𝓝 t, g ⌊s⌋₊ = g ⌊t⌋₊ := by
    filter_upwards [Ioo_mem_nhds h1 (Nat.lt_floor_add_one t)] with s hs
    rw [parProc_floor_eq hs.1.le hs.2]
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => g ⌊t⌋₊) t).congr (hev.mono fun _ hs => hs.symm)

/-- FILL: the left limit of a function of `⌊s⌋₊` at the time `n + 1` is `g n`. -/
theorem rounds_leftLim_nat (g : ℕ → ℝ) (n : ℕ) :
    Function.leftLim (fun s : ℝ≥0 => g ⌊s⌋₊) ((n + 1 : ℕ) : ℝ≥0) = g n := by
  haveI : NeBot (𝓝[<] ((n + 1 : ℕ) : ℝ≥0)) :=
    nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast Nat.succ_pos n⟩
  exact leftLim_eq_of_tendsto (rounds_tendsto_left g n)

/-- FILL: at a time `t > 0` that is not a natural number, the left limit of a function of `⌊s⌋₊` is its value. -/
theorem rounds_leftLim_not_nat (g : ℕ → ℝ) {t : ℝ≥0} (ht0 : 0 < t) (ht : ∀ n : ℕ, t ≠ n) :
    Function.leftLim (fun s : ℝ≥0 => g ⌊s⌋₊) t = g ⌊t⌋₊ := by
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  exact leftLim_eq_of_tendsto ((rounds_continuousAt g ht).tendsto.mono_left nhdsWithin_le_nhds)

/-- FILL: if `g a < g b` for `a ≤ b` and `g` is increasing, then `g n < g (n + 1)` for some `n` with `a ≤ n < b`. -/
theorem rounds_exists_step (g : ℕ → ℝ) (hg : Monotone g) {a b : ℕ} (hab : a ≤ b) (hlt : g a < g b) :
    ∃ n, a ≤ n ∧ n < b ∧ g n < g (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hlt (lt_irrefl _)
  | succ m hm ih =>
    by_cases h : g a < g m
    · obtain ⟨n, h1, h2, h3⟩ := ih h
      exact ⟨n, h1, h2.trans (Nat.lt_succ_self m), h3⟩
    · have heq : g m = g a := le_antisymm (not_lt.1 h) (hg hm)
      refine ⟨m, hm, Nat.lt_succ_self m, ?_⟩
      rw [heq]
      exact hlt

/-! ### The rounds inside `A` -/

/-- `E.nest` (65beea4 lines 444-447): one round of toppling in parallel inside `A`. -/
theorem insideOdometer_succ (A : Set V) (σ w : V → ℝ) (k : ℕ) (v : V) :
    insideOdometer G A σ w (k + 1) v = insideOdometer G A σ w k v +
      A.indicator (fun x => max (σ x + G.laplacian (insideOdometer G A σ w k) x - 1) 0 / G.deg x) v := rfl

/-- `E.nest` (65beea4 lines 444-447): before the first round the odometer is the starting odometer. -/
theorem insideOdometer_zero (A : Set V) (σ w : V → ℝ) : insideOdometer G A σ w 0 = w := rfl

/-- `E.nest` (65beea4 line 455): "vertices outside `A` never topple". -/
theorem insideOdometer_of_notMem (A : Set V) (σ w : V → ℝ) {v : V} (hv : v ∉ A) (k : ℕ) :
    insideOdometer G A σ w k v = w v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [insideOdometer_succ, Set.indicator_of_notMem hv, add_zero, ih]

/-- FILL: a round does not decrease the odometer. -/
theorem insideOdometer_le_succ (A : Set V) (σ w : V → ℝ) (k : ℕ) (v : V) :
    insideOdometer G A σ w k v ≤ insideOdometer G A σ w (k + 1) v := by
  rw [insideOdometer_succ]
  exact le_add_of_nonneg_right
    (Set.indicator_nonneg (fun x _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) v)

/-- `E.nest` (65beea4 line 461, "the increasing odometer"): the odometer of toppling in parallel inside `A` is increasing in the number of
rounds. -/
theorem insideOdometer_mono (A : Set V) (σ w : V → ℝ) (v : V) : Monotone fun k => insideOdometer G A σ w k v :=
  monotone_nat_of_le_succ fun k => insideOdometer_le_succ G A σ w k v

/-- `E.nest` (65beea4 lines 455-456): "replacing `η` by `η 1_A` leaves the odometers unchanged". -/
theorem insideOdometer_indicator (A : Set V) (η w : V → ℝ) (k : ℕ) :
    insideOdometer G A (A.indicator η) w k = insideOdometer G A η w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    by_cases hv : v ∈ A
    · simp only [insideOdometer_succ, ih, Set.indicator_of_mem hv]
    · simp only [insideOdometer_succ, ih, Set.indicator_of_notMem hv]

/-- `E.nest` (65beea4 lines 463-464, "apply this with `A = V_n` and `η = σ^U_{n-1}`"): the rounds inside `A` started from
the odometer `w` are `w` plus the rounds started from `0` for the configuration `σ + Δw`. -/
theorem insideOdometer_start (A : Set V) (σ w : V → ℝ) (k : ℕ) :
    insideOdometer G A σ w k = w + insideOdometer G A (σ + G.laplacian w) 0 k := by
  induction k with
  | zero => simp [insideOdometer_zero]
  | succ k ih =>
    funext v
    have hl : ∀ x, σ x + G.laplacian (insideOdometer G A σ w k) x =
        (σ + G.laplacian w) x + G.laplacian (insideOdometer G A (σ + G.laplacian w) 0 k) x := by
      intro x
      rw [ih, G.laplacian_add]
      simp only [Pi.add_apply]
      ring
    have h1 : insideOdometer G A σ w k v = w v + insideOdometer G A (σ + G.laplacian w) 0 k v := congrFun ih v
    rw [Pi.add_apply, insideOdometer_succ, insideOdometer_succ, h1, add_assoc]
    simp only [hl]

/-- FILL (the measurability that `d.toppling` asks of a toppling procedure; the book does not discuss it for
`E.nest`): the odometer after `k` rounds inside `A`, started from an odometer that is a measurable function of the
configuration, is a measurable function of the configuration (a finite expression in finitely many coordinates). -/
theorem measurable_insideOdometer (A : Set V) (W : (V → ℝ) → V → ℝ) (hW : ∀ x, Measurable fun σ => W σ x) (k : ℕ)
    (v : V) : Measurable fun σ : V → ℝ => insideOdometer G A σ (W σ) k v := by
  induction k generalizing v with
  | zero => exact hW v
  | succ k ih =>
    have hsum : Measurable fun σ : V → ℝ => ∑ i : Fin (G.deg v), insideOdometer G A σ (W σ) k (G.head v i) :=
      Finset.measurable_sum _ fun i _ => ih (G.head v i)
    have hlap : Measurable fun σ : V → ℝ => G.laplacian (insideOdometer G A σ (W σ) k) v := by
      simp only [laplacian_apply_eq]
      exact hsum.sub ((ih v).const_mul _)
    have hd : Measurable fun σ : V → ℝ => σ v + G.laplacian (insideOdometer G A σ (W σ) k) v - 1 :=
      ((measurable_pi_apply v).add hlap).sub_const 1
    by_cases hv : v ∈ A
    · simp only [insideOdometer_succ, Set.indicator_of_mem hv]
      exact (ih v).add ((hd.max measurable_const).div_const _)
    · simp only [insideOdometer_succ, Set.indicator_of_notMem hv, add_zero]
      exact ih v

/-! ### The rounds inside `A` as a toppling procedure -/

/-- `E.nest` (65beea4 lines 453-455 and 458-459): toppling in parallel inside `A` from the odometer `0`, one round at each
time `1, 2, …`. Every finite sequence of rounds is an initial part of this procedure. -/
noncomputable def insideProc (A : Set V) : ℝ≥0 → V → (V → ℝ) → ℝ := fun t v σ => insideOdometer G A σ 0 ⌊t⌋₊ v

/-- FILL: toppling in parallel inside `A` is a toppling procedure: it jumps only at positive integers. -/
theorem isTopplingProcedure_insideProc (A : Set V) : G.IsTopplingProcedure (insideProc G A) where
  measurable v := by
    have hH : Measurable fun q : ℕ × (V → ℝ) => insideOdometer G A q.2 0 q.1 v :=
      measurable_from_prod_countable_right fun n =>
        measurable_insideOdometer G A (fun _ => 0) (fun _ => measurable_const) n v
    exact hH.comp (measurable_fst.nat_floor.prodMk measurable_snd)
  nonneg t v σ := insideOdometer_mono G A σ 0 v (Nat.zero_le ⌊t⌋₊)
  zero v σ := by simp [insideProc, insideOdometer_zero]
  mono v σ a b hab := insideOdometer_mono G A σ 0 v (Nat.floor_mono hab)
  rightCont v σ t := by
    have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, insideOdometer G A σ 0 ⌊s⌋₊ v = insideOdometer G A σ 0 ⌊t⌋₊ v := by
      filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one t)] with s hs
      exact congrArg (fun m => insideOdometer G A σ 0 m v)
        (parProc_floor_eq ((Nat.floor_le (parProc_zero_le t)).trans hs.1) hs.2)
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev rfl
  jump v σ s r hsr hlt := by
    have hab : ⌊s⌋₊ ≤ ⌊r⌋₊ := Nat.floor_mono hsr.le
    obtain ⟨n, h1, h2, h3⟩ := rounds_exists_step (fun k => insideOdometer G A σ 0 k v)
      (insideOdometer_mono G A σ 0 v) hab hlt
    refine ⟨((n + 1 : ℕ) : ℝ≥0), ⟨?_, ?_⟩, ?_⟩
    · have h4 : (⌊s⌋₊ : ℝ≥0) + 1 ≤ ((n + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.add_le_add_right h1 1
      exact (Nat.lt_floor_add_one s).trans_le h4
    · exact (Nat.cast_le.2 (Nat.succ_le_of_lt h2)).trans (Nat.floor_le (parProc_zero_le r))
    · intro hcont
      haveI : NeBot (𝓝[<] ((n + 1 : ℕ) : ℝ≥0)) :=
        nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast Nat.succ_pos n⟩
      have hR : Tendsto (fun t => insideProc G A t v σ) (𝓝[<] ((n + 1 : ℕ) : ℝ≥0))
          (𝓝 (insideProc G A ((n + 1 : ℕ) : ℝ≥0) v σ)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have heq := tendsto_nhds_unique (rounds_tendsto_left (fun k => insideOdometer G A σ 0 k v) n) hR
      have hval : insideProc G A ((n + 1 : ℕ) : ℝ≥0) v σ = insideOdometer G A σ 0 (n + 1) v := by
        simp only [insideProc, Nat.floor_natCast]
      rw [hval] at heq
      exact (ne_of_lt h3) heq
  noBackwardChain σ := by
    rintro ⟨w, τ, hanti, hdisc, -⟩
    have hnat : ∀ i, ∃ n : ℕ, τ i = n := fun i => by
      by_contra hcon
      push Not at hcon
      exact hdisc i (rounds_continuousAt (fun k => insideOdometer G A σ 0 k (w i)) hcon)
    choose N hN using hnat
    have hNanti : StrictAnti N := fun i j hij => by
      have h := hanti hij
      rw [hN i, hN j] at h
      exact_mod_cast h
    have key : ∀ i, N i + i ≤ N 0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have : N (i + 1) < N i := hNanti (Nat.lt_succ_self i)
        omega
    have := key (N 0 + 1)
    omega

/-- `E.nest` (65beea4 lines 458-459, "each finite sequence of rounds is legal"): toppling in parallel inside `A` is
legal: at the time `k ≥ 1` the jump is `(σ^U_{k-1}(v) - 1)_+ 1_A(v) / deg v`, at other times there is no jump. -/
theorem isLegalProc_insideProc (A : Set V) (σ : V → ℝ) : G.IsLegalProc (insideProc G A) σ := by
  intro v t ht
  by_cases hint : ∃ n : ℕ, t = ((n + 1 : ℕ) : ℝ≥0)
  · obtain ⟨n, rfl⟩ := hint
    have hl : ∀ w, Function.leftLim (fun s => insideProc G A s w σ) ((n + 1 : ℕ) : ℝ≥0) =
        insideOdometer G A σ 0 n w := fun w => rounds_leftLim_nat (fun k => insideOdometer G A σ 0 k w) n
    have hval : insideProc G A ((n + 1 : ℕ) : ℝ≥0) v σ = insideOdometer G A σ 0 (n + 1) v := by
      simp only [insideProc, Nat.floor_natCast]
    simp only [hl, hval]
    rw [insideOdometer_succ, add_sub_cancel_left]
    by_cases hvA : v ∈ A
    · exact le_of_eq (by rw [Set.indicator_of_mem hvA])
    · rw [Set.indicator_of_notMem hvA]
      exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  · push Not at hint
    have hnn : ∀ m : ℕ, t ≠ m := by
      intro m hm
      rcases m with _ | m
      · exact ht.ne' (by simpa using hm)
      · exact hint m hm
    have hl : ∀ w, Function.leftLim (fun s => insideProc G A s w σ) t = insideProc G A t w σ :=
      fun w => rounds_leftLim_not_nat (fun k => insideOdometer G A σ 0 k w) ht hnn
    simp only [hl, sub_self]
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

/-! ### The odometers inside `A` converge and the limit is stable on `A` -/

/-- `E.nest` (65beea4 lines 456-458): "by `l.odom-support` (ii) and `t.LAP` (ii), `η 1_A` has a finite stabilizing
odometer". -/
theorem exists_mem_divF_indicator (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (A : Set V) (hA : A.Finite) (η : V → ℝ) : (G.divF (A.indicator η)).Nonempty := by
  classical
  have hfin : (Function.support (A.indicator η)).Finite := hA.subset fun x hx => by
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  obtain ⟨hstab, -⟩ := G.divStabilizes_of_finite_support hs hsym hc (A.indicator η) hfin
  obtain ⟨u, hu, -⟩ := id hstab
  exact ⟨_, (G.divOdometerLim_isLeast hs (fun x => one_le_deg_of_isStronglyConnected G hc x) _ hstab u hu).2.1⟩

/-- `E.nest` (65beea4 lines 458-461): "each finite sequence of rounds is legal for `η 1_A`, so by `p.generalLAP` (i)
its odometer is at most this stabilizing odometer". -/
theorem insideOdometer_le_of_mem_divF (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (A : Set V)
    (η f : V → ℝ) (hf : f ∈ G.divF (A.indicator η)) (k : ℕ) (v : V) : insideOdometer G A η 0 k v ≤ f v := by
  classical
  have h := G.procOdometer_le_of_mem_divF hs hsym hdeg (A.indicator η) (insideProc G A)
    (isTopplingProcedure_insideProc G A) (isLegalProc_insideProc G A _) f hf v
  have h3 : insideProc G A (k : ℝ≥0) v (A.indicator η) = insideOdometer G A η 0 k v := by
    simp only [insideProc, Nat.floor_natCast, insideOdometer_indicator]
  have h2 : ENNReal.ofReal (insideOdometer G A η 0 k v) ≤ ENNReal.ofReal (f v) := by
    refine le_trans ?_ h
    rw [← h3]
    exact le_iSup (fun t => ENNReal.ofReal (insideProc G A t v (A.indicator η))) (k : ℝ≥0)
  exact (ENNReal.ofReal_le_ofReal_iff (hf.1 v)).1 h2

/-- `E.nest` (65beea4 line 461): "thus the increasing odometer converges": the odometers of toppling in parallel
inside a finite `A` from the odometer `0` are bounded at every vertex. -/
theorem bddAbove_insideOdometer (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (A : Set V) (hA : A.Finite) (η : V → ℝ) (v : V) :
    BddAbove (Set.range fun k => insideOdometer G A η 0 k v) := by
  classical
  obtain ⟨f, hf⟩ := exists_mem_divF_indicator G hs hsym hc A hA η
  refine ⟨f v, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact insideOdometer_le_of_mem_divF G hs hsym (fun x => one_le_deg_of_isStronglyConnected G hc x) A η f hf k v

/-- `E.nest` (65beea4 lines 463-464): the rounds inside a finite `A` started from an odometer `w` are bounded at every
vertex (the rounds from `0` for `η = σ + Δw`, shifted by `w`). -/
theorem bddAbove_insideOdometer_start (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Infinite V] (A : Set V) (hA : A.Finite) (σ w : V → ℝ) (v : V) :
    BddAbove (Set.range fun k => insideOdometer G A σ w k v) := by
  obtain ⟨c, hc'⟩ := bddAbove_insideOdometer G hs hsym hc A hA (σ + G.laplacian w) v
  refine ⟨w v + c, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : insideOdometer G A (σ + G.laplacian w) 0 k v ≤ c := hc' ⟨k, rfl⟩
  have h2 : insideOdometer G A σ w k v = w v + insideOdometer G A (σ + G.laplacian w) 0 k v :=
    congrFun (insideOdometer_start G A σ w k) v
  show insideOdometer G A σ w k v ≤ w v + c
  linarith

/-- `E.nest` (65beea4 lines 461-463): "its increments, and hence the excesses on `A`, tend to zero, and by local
finiteness the configurations converge to a limit that is stable on `A`": if the rounds inside `A` are bounded at
every vertex, then the limit `w_∞` of the odometers has `σ + Δw_∞ ≤ 1` on `A`. -/
theorem add_laplacian_iSup_insideOdometer_le (hdeg : ∀ x, 1 ≤ G.deg x) (A : Set V) (σ w : V → ℝ)
    (hb : ∀ x, BddAbove (Set.range fun k => insideOdometer G A σ w k x)) (v : V) (hv : v ∈ A) :
    σ v + G.laplacian (fun x => ⨆ k, insideOdometer G A σ w k x) v ≤ 1 := by
  have hD : (G.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg v; omega)
  have ht : ∀ x, Tendsto (fun k => insideOdometer G A σ w k x) atTop (𝓝 (⨆ k, insideOdometer G A σ w k x)) :=
    fun x => tendsto_atTop_ciSup (insideOdometer_mono G A σ w x) (hb x)
  -- `ΔW_k(v) → Δw_∞(v)`, a finite sum over the neighbours of convergent sequences
  have hΔ : Tendsto (fun k => G.laplacian (insideOdometer G A σ w k) v) atTop
      (𝓝 (G.laplacian (fun x => ⨆ k, insideOdometer G A σ w k x) v)) := by
    simp only [laplacian_apply_eq]
    exact (tendsto_finsetSum _ fun i _ => ht (G.head v i)).sub ((ht v).const_mul _)
  have hs_lim : Tendsto (fun k => σ v + G.laplacian (insideOdometer G A σ w k) v - 1) atTop
      (𝓝 (σ v + G.laplacian (fun x => ⨆ k, insideOdometer G A σ w k x) v - 1)) :=
    (tendsto_const_nhds.add hΔ).sub_const 1
  -- the increments tend to `0`
  have hinc : Tendsto (fun k => insideOdometer G A σ w (k + 1) v - insideOdometer G A σ w k v) atTop (𝓝 0) := by
    have h := ((ht v).comp (tendsto_add_atTop_nat 1)).sub (ht v)
    rw [sub_self] at h
    exact h
  have hdiff : ∀ k, insideOdometer G A σ w (k + 1) v - insideOdometer G A σ w k v =
      max (σ v + G.laplacian (insideOdometer G A σ w k) v - 1) 0 / G.deg v := fun k => by
    rw [insideOdometer_succ, Set.indicator_of_mem hv, add_sub_cancel_left]
  have hq : Tendsto (fun k => max (σ v + G.laplacian (insideOdometer G A σ w k) v - 1) 0 / G.deg v) atTop
      (𝓝 0) := Tendsto.congr hdiff hinc
  have hbound := hq.const_mul (G.deg v : ℝ)
  rw [mul_zero] at hbound
  have key : ∀ x : ℝ, x ≤ (G.deg v : ℝ) * (max x 0 / G.deg v) := fun x => by
    calc x ≤ max x 0 := le_max_left _ _
      _ = (G.deg v : ℝ) * (max x 0 / G.deg v) := by field_simp
  have hle := le_of_tendsto_of_tendsto' hs_lim hbound fun k => key _
  linarith

/-- `E.nest` (65beea4 lines 453-463), second paragraph: for a finite `A` in an infinite graph and a configuration `η`,
the odometers of toppling in parallel inside `A` converge and the limit configuration is stable on `A`. -/
theorem insideOdometer_converges_stable (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Infinite V] (A : Set V) (hA : A.Finite) (η : V → ℝ) :
    (∀ v, BddAbove (Set.range fun k => insideOdometer G A η 0 k v)) ∧
      ∀ v ∈ A, η v + G.laplacian (fun x => ⨆ k, insideOdometer G A η 0 k x) v ≤ 1 := by
  classical
  have hb := bddAbove_insideOdometer G hs hsym hc A hA η
  exact ⟨hb, fun v hv => add_laplacian_iSup_insideOdometer_le G
    (fun x => one_le_deg_of_isStronglyConnected G hc x) A η 0 hb v hv⟩

/-! ### The stages -/

/-- `E.nest` (65beea4 line 450): `U_{n+1}` is the limit of the rounds inside `V_{n+1}` started from `U_n`. -/
theorem stageOdometer_succ (Vn : ℕ → Set V) (σ : V → ℝ) (n : ℕ) (v : V) :
    stageOdometer G Vn σ (n + 1) v = ⨆ k, insideOdometer G (Vn (n + 1)) σ (stageOdometer G Vn σ n) k v := rfl

/-- `E.nest` (65beea4 lines 463-464, with `A = V_{n+1}` and `η = σ^U_n`): the rounds of the stage between the times `n`
and `n + 1` are bounded at every vertex. -/
theorem bddAbove_stage (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) (n : ℕ) (v : V) :
    BddAbove (Set.range fun k => insideOdometer G (Vn (n + 1)) σ (stageOdometer G Vn σ n) k v) :=
  bddAbove_insideOdometer_start G hs hsym hc (Vn (n + 1)) (hfin (n + 1) (Nat.le_add_left 1 n)) σ _ v

/-- `E.nest` (65beea4 lines 453 and 463-464): "`V_n` is stable at time `n`": `σ + ΔU_n ≤ 1` on `V_n`, `n ≥ 1`. -/
theorem stageOdometer_stable (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) (n : ℕ) (v : V) (hv : v ∈ Vn (n + 1)) :
    σ v + G.laplacian (stageOdometer G Vn σ (n + 1)) v ≤ 1 := by
  classical
  exact add_laplacian_iSup_insideOdometer_le G (fun x => one_le_deg_of_isStronglyConnected G hc x) (Vn (n + 1)) σ
    (stageOdometer G Vn σ n) (fun x => bddAbove_stage G hs hsym hc Vn hfin σ n x) v hv

/-! ### The procedure of toppling in nested volumes -/

/-- `E.nest` (65beea4 lines 444-450): the odometer at `v` after `k` rounds of the stage between the times `n` and
`n + 1` (the rounds inside `V_{n+1}` started from `U_n`). -/
noncomputable def stageRound (Vn : ℕ → Set V) (σ : V → ℝ) (v : V) (n k : ℕ) : ℝ :=
  insideOdometer G (Vn (n + 1)) σ (stageOdometer G Vn σ n) k v

/-- `E.nest` (65beea4 lines 444-451): the procedure is constant between the times of the rounds, with the value
after `k` rounds of the stage between `n` and `n + 1` from the round `k` to the round `k + 1`. -/
theorem nestProc_eq_nestStep (Vn : ℕ → Set V) (σ : V → ℝ) (v : V) (t : ℝ≥0) :
    nestProc G Vn t v σ = nestStep (stageRound G Vn σ v) t := rfl

/-- `E.nest` (65beea4 line 450): at the integer time `n` the odometer is `U_n`. -/
theorem nestProc_natCast (Vn : ℕ → Set V) (σ : V → ℝ) (n : ℕ) (x : V) :
    nestProc G Vn (n : ℝ≥0) x σ = stageOdometer G Vn σ n x :=
  nestStep_natCast (stageRound G Vn σ x) n

/-- `E.nest` (65beea4 lines 450 and 460): the rounds of the stage between `n` and `n + 1` converge to `U_{n+1}`,
the starting odometer of the next stage. -/
theorem stageRound_tendsto (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) (v : V) (n : ℕ) :
    Tendsto (stageRound G Vn σ v n) atTop (𝓝 (stageRound G Vn σ v (n + 1) 0)) :=
  tendsto_atTop_ciSup (insideOdometer_mono G (Vn (n + 1)) σ (stageOdometer G Vn σ n) v)
    (bddAbove_stage G hs hsym hc Vn hfin σ n v)

/-- FILL: the procedure of toppling in nested volumes is increasing in time. -/
theorem nestProc_mono (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) (v : V) :
    Monotone fun t => nestProc G Vn t v σ :=
  nestStep_mono (stageRound G Vn σ v) (fun n => insideOdometer_mono G (Vn (n + 1)) σ (stageOdometer G Vn σ n) v)
    fun n k => (insideOdometer_mono G (Vn (n + 1)) σ (stageOdometer G Vn σ n) v).ge_of_tendsto
      (stageRound_tendsto G hs hsym hc Vn hfin σ v n) k

/-- FILL (the measurability that `d.toppling` asks of a toppling procedure): `U_n` is a measurable function of the
configuration, as a limit of measurable functions. -/
theorem measurable_stageOdometer (Vn : ℕ → Set V) (n : ℕ) (x : V) :
    Measurable fun σ : V → ℝ => stageOdometer G Vn σ n x := by
  induction n generalizing x with
  | zero =>
    show Measurable fun _ : V → ℝ => (0 : ℝ)
    exact measurable_const
  | succ n ih =>
    show Measurable fun σ : V → ℝ => ⨆ k, insideOdometer G (Vn (n + 1)) σ (stageOdometer G Vn σ n) k x
    exact Measurable.iSup fun k =>
      measurable_insideOdometer G (Vn (n + 1)) (fun σ => stageOdometer G Vn σ n) ih k x

/-- FILL (`d.toppling`, lines 189-213; the book defines the procedure in `E.nest`, 65beea4 lines 439-451, and does not
verify the conditions): toppling in nested volumes is a toppling procedure. The discontinuities are at
the times `n + 1 - 1/(k+1)`, `k ≥ 1`, of the rounds; at the integer times the odometer is continuous by line 450. -/
theorem isTopplingProcedure_nestProc (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Infinite V] (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) :
    G.IsTopplingProcedure (nestProc G Vn) where
  measurable v := by
    have hH : Measurable fun q : (ℕ × ℕ) × (V → ℝ) => stageRound G Vn q.2 v q.1.1 q.1.2 :=
      measurable_from_prod_countable_right fun p =>
        measurable_insideOdometer G (Vn (p.1 + 1)) (fun σ => stageOdometer G Vn σ p.1)
          (fun x => measurable_stageOdometer G Vn p.1 x) p.2 v
    exact hH.comp ((measurable_fst.nat_floor.prodMk (measurable_nestRounds.comp measurable_fst)).prodMk
      measurable_snd)
  nonneg t v σ := by
    have h := nestProc_mono G hs hsym hc Vn hfin σ v (parProc_zero_le t)
    simp only [nestProc_zero] at h
    exact h
  zero v σ := nestProc_zero G Vn σ v
  mono v σ := nestProc_mono G hs hsym hc Vn hfin σ v
  rightCont v σ t := by
    have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, nestProc G Vn u v σ = nestProc G Vn t v σ :=
      nestStep_eventually_right (stageRound G Vn σ v) t
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev rfl
  jump v σ s r hsr hlt := nestStep_jump (stageRound G Vn σ v) hsr hlt
  noBackwardChain σ := by
    rintro ⟨w, τ, hanti, hdisc, -⟩
    refine not_strictAnti_nestTime τ hanti fun i => ?_
    by_contra hcon
    push Not at hcon
    exact hdisc i (nestStep_continuousAt (stageRound G Vn σ (w i))
      (fun n => stageRound_tendsto G hs hsym hc Vn hfin σ (w i) n) hcon)

/-- `E.nest` (65beea4 line 451): "this procedure is legal": at the time `n + 1 - 1/(k+1)` of a round the jump is
`(σ^U_{n+1-1/k}(v) - 1)_+ 1_{V_{n+1}}(v) / deg v` (lines 444-447), at other times there is no jump. -/
theorem isLegalProc_nestProc (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) : G.IsLegalProc (nestProc G Vn) σ := by
  intro v t ht
  by_cases hround : ∃ n k, t = nestTime n (k + 1)
  · obtain ⟨n, k, rfl⟩ := hround
    have hl : ∀ w, Function.leftLim (fun s => nestProc G Vn s w σ) (nestTime n (k + 1)) =
        stageRound G Vn σ w n k := fun w => by
      haveI : NeBot (𝓝[<] (nestTime n (k + 1))) :=
        nhdsLT_neBot_of_exists_lt ⟨nestTime n k, nestTime_strictMono n (Nat.lt_succ_self k)⟩
      exact leftLim_eq_of_tendsto (nestStep_tendsto_left (stageRound G Vn σ w) n k)
    have hval : nestProc G Vn (nestTime n (k + 1)) v σ = stageRound G Vn σ v n (k + 1) :=
      nestStep_nestTime (stageRound G Vn σ v) n (k + 1)
    simp only [hl, hval, stageRound]
    rw [insideOdometer_succ, add_sub_cancel_left]
    by_cases hvA : v ∈ Vn (n + 1)
    · exact le_of_eq (by rw [Set.indicator_of_mem hvA])
    · rw [Set.indicator_of_notMem hvA]
      exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  · push Not at hround
    haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hl : ∀ w, Function.leftLim (fun s => nestProc G Vn s w σ) t = nestProc G Vn t w σ := fun w =>
      leftLim_eq_of_tendsto ((nestStep_continuousAt (stageRound G Vn σ w)
        (fun n => stageRound_tendsto G hs hsym hc Vn hfin σ w n) hround).tendsto.mono_left nhdsWithin_le_nhds)
    simp only [hl, sub_self]
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

/-- `E.nest` (65beea4 line 453): "`V_n` is stable at time `n`": `σ^U_n ≤ 1` on `V_n` for `n ≥ 1`. -/
theorem nestProc_stable (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (Vn : ℕ → Set V) (hfin : ∀ n, 1 ≤ n → (Vn n).Finite) (σ : V → ℝ) (n : ℕ) (hn : 1 ≤ n) (v : V)
    (hv : v ∈ Vn n) : σ v + G.laplacian (fun x => nestProc G Vn (n : ℝ≥0) x σ) v ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : (fun x => nestProc G Vn ((m + 1 : ℕ) : ℝ≥0) x σ) = stageOdometer G Vn σ (m + 1) :=
    funext fun x => nestProc_natCast G Vn σ (m + 1) x
  rw [h]
  exact stageOdometer_stable G hs hsym hc Vn hfin σ m v hv

/-- `E.nest` (65beea4 lines 439-464), toppling in nested volumes: in an infinite graph, for finite sets
`V_1 ⊂ V_2 ⊂ ⋯`, the procedure of lines 444-451 is a toppling procedure, it is legal, and `V_n` is stable at time
`n`; and for a finite `A` and a configuration `η` the odometers of toppling in parallel inside `A` converge and the
limit configuration is stable on `A`. -/
theorem toppling_in_nested_volumes (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Infinite V] :
    (∀ Vn : ℕ → Set V, (∀ n, 1 ≤ n → (Vn n).Finite ∧ (Vn n).Nonempty ∧ Vn n ⊆ Vn (n + 1)) →
      (∀ v, ∃ n, 1 ≤ n ∧ v ∈ Vn n) →
        G.IsTopplingProcedure (nestProc G Vn) ∧
        ∀ σ : V → ℝ, G.IsLegalProc (nestProc G Vn) σ ∧
          ∀ n : ℕ, 1 ≤ n → ∀ v ∈ Vn n, σ v + G.laplacian (fun x => nestProc G Vn (n : ℝ≥0) x σ) v ≤ 1) ∧
    ∀ A : Set V, A.Finite → A.Nonempty → ∀ η : V → ℝ,
      (∀ v, BddAbove (Set.range fun k => insideOdometer G A η 0 k v)) ∧
      ∀ v ∈ A, η v + G.laplacian (fun x => ⨆ k, insideOdometer G A η 0 k x) v ≤ 1 := by
  refine ⟨fun Vn hVn _ => ?_, fun A hA _ η => insideOdometer_converges_stable G hs hsym hc A hA η⟩
  have hfin : ∀ n, 1 ≤ n → (Vn n).Finite := fun n hn => (hVn n hn).1
  exact ⟨isTopplingProcedure_nestProc G hs hsym hc Vn hfin, fun σ =>
    ⟨isLegalProc_nestProc G hs hsym hc Vn hfin σ, fun n hn v hv => nestProc_stable G hs hsym hc Vn hfin σ n hn v hv⟩⟩

end LaplacianGrowth.Digraph.Nest
