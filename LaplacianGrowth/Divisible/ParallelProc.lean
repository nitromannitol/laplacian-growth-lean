import LaplacianGrowth.Divisible.Parallel
import LaplacianGrowth.Divisible.GeneralLAP
import LaplacianGrowth.Divisible.LeastAction

/-!
# Parallel toppling is a legal toppling procedure (`E.parallel.formal`)

`chapter-divisible-sandpile.tex`, lines 387-434.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

theorem parProc_zero_le (t : ℝ≥0) : (0 : ℝ≥0) ≤ t := zero_le

/-- `⌊s⌋₊ = n` when `n ≤ s < n + 1`. -/
theorem parProc_floor_eq {s : ℝ≥0} {n : ℕ} (h1 : (n : ℝ≥0) ≤ s) (h2 : s < (n : ℝ≥0) + 1) : ⌊s⌋₊ = n :=
  (Nat.floor_eq_iff (parProc_zero_le s)).2 ⟨h1, h2⟩

omit [DecidableEq V] in
/-- At an integer time `n`, parallel toppling has value `P_n`. -/
theorem parProc_natCast (σ : V → ℝ) (w : V) (n : ℕ) :
    G.parallelProc (n : ℝ≥0) w σ = G.parallelOdometer σ n w := by
  simp only [parallelProc, Nat.floor_natCast]

omit [DecidableEq V] in
/-- Parallel toppling is constant near each time that is not a natural number (book lines 398-399). -/
theorem parProc_eventually_const (σ : V → ℝ) (w : V) (t : ℝ≥0) (ht : ∀ n : ℕ, t ≠ n) :
    ∀ᶠ s in 𝓝 t, G.parallelOdometer σ ⌊s⌋₊ w = G.parallelOdometer σ ⌊t⌋₊ w := by
  have h1 : (⌊t⌋₊ : ℝ≥0) < t := lt_of_le_of_ne (Nat.floor_le (parProc_zero_le t)) fun h => ht _ h.symm
  filter_upwards [Ioo_mem_nhds h1 (Nat.lt_floor_add_one t)] with s hs
  rw [parProc_floor_eq hs.1.le hs.2]

omit [DecidableEq V] in
/-- Parallel toppling is continuous at each time that is not a natural number. -/
theorem parProc_continuousAt (σ : V → ℝ) (w : V) {t : ℝ≥0} (ht : ∀ n : ℕ, t ≠ n) :
    ContinuousAt (fun s => G.parallelOdometer σ ⌊s⌋₊ w) t :=
  (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => G.parallelOdometer σ ⌊t⌋₊ w) t).congr
    ((G.parProc_eventually_const σ w t ht).mono fun _ hs => hs.symm)

omit [DecidableEq V] in
/-- A discontinuity of parallel toppling is at a natural number. -/
theorem parProc_nat_of_discont (σ : V → ℝ) (w : V) {t : ℝ≥0}
    (h : ¬ ContinuousAt (fun s => G.parallelOdometer σ ⌊s⌋₊ w) t) : ∃ n : ℕ, t = n := by
  by_contra hcon
  push Not at hcon
  exact h (G.parProc_continuousAt σ w hcon)

omit [DecidableEq V] in
/-- The left limit of parallel toppling at the time `n + 1` is `P_n`. -/
theorem parProc_tendsto_leftLim_nat (σ : V → ℝ) (w : V) (n : ℕ) :
    Tendsto (fun s => G.parallelOdometer σ ⌊s⌋₊ w) (𝓝[<] ((n + 1 : ℕ) : ℝ≥0))
      (𝓝 (G.parallelOdometer σ n w)) := by
  have hlt : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  have h2 : s < (n : ℝ≥0) + 1 := by exact_mod_cast hs.2
  show G.parallelOdometer σ n w = G.parallelOdometer σ ⌊s⌋₊ w
  rw [parProc_floor_eq hs.1.le h2]

omit [DecidableEq V] in
/-- The left limit of parallel toppling at the time `n + 1` is `P_n` (the jump at `n + 1` is `P_{n+1} - P_n`). -/
theorem parProc_leftLim_nat (σ : V → ℝ) (w : V) (n : ℕ) :
    Function.leftLim (fun s => G.parallelProc s w σ) ((n + 1 : ℕ) : ℝ≥0) = G.parallelOdometer σ n w := by
  haveI : NeBot (𝓝[<] ((n + 1 : ℕ) : ℝ≥0)) :=
    nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast Nat.succ_pos n⟩
  exact leftLim_eq_of_tendsto (G.parProc_tendsto_leftLim_nat σ w n)

omit [DecidableEq V] in
/-- At a time `t > 0` that is not a natural number, the left limit equals the value. -/
theorem parProc_leftLim_not_nat (σ : V → ℝ) (w : V) {t : ℝ≥0} (ht0 : 0 < t) (ht : ∀ n : ℕ, t ≠ n) :
    Function.leftLim (fun s => G.parallelProc s w σ) t = G.parallelProc t w σ := by
  have h1 : (⌊t⌋₊ : ℝ≥0) < t := lt_of_le_of_ne (Nat.floor_le (parProc_zero_le t)) fun h => ht _ h.symm
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  refine leftLim_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h1] with s hs
  have h2 : s < (⌊t⌋₊ : ℝ≥0) + 1 := lt_of_lt_of_le hs.2 (Nat.lt_floor_add_one t).le
  show G.parallelOdometer σ ⌊t⌋₊ w = G.parallelOdometer σ ⌊s⌋₊ w
  rw [parProc_floor_eq hs.1.le h2]

omit [DecidableEq V] in
/-- If `P_a < P_b` for `a ≤ b`, then `P_n < P_{n+1}` for some `n` with `a ≤ n < b`. -/
theorem parProc_exists_step (σ : V → ℝ) (v : V) {a b : ℕ} (hab : a ≤ b)
    (hlt : G.parallelOdometer σ a v < G.parallelOdometer σ b v) :
    ∃ n, a ≤ n ∧ n < b ∧ G.parallelOdometer σ n v < G.parallelOdometer σ (n + 1) v := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd hlt (lt_irrefl _)
  | succ m hm ih =>
    by_cases h : G.parallelOdometer σ a v < G.parallelOdometer σ m v
    · obtain ⟨n, h1, h2, h3⟩ := ih h
      exact ⟨n, h1, h2.trans (Nat.lt_succ_self m), h3⟩
    · have heq : G.parallelOdometer σ m v = G.parallelOdometer σ a v :=
        le_antisymm (not_lt.1 h) (G.parallelOdometer_mono σ hm v)
      refine ⟨m, hm, Nat.lt_succ_self m, ?_⟩
      rw [heq]
      exact hlt

omit [DecidableEq V] in
/-- `σ ↦ P_k(v)` is measurable (each value depends on finitely many coordinates through `+`, `max`, `/`). -/
theorem measurable_parallelOdometer (k : ℕ) (v : V) : Measurable fun σ : V → ℝ => G.parallelOdometer σ k v := by
  induction k generalizing v with
  | zero =>
    simp only [parallelOdometer, Pi.zero_apply]
    exact measurable_const
  | succ k ih =>
    have hsum : Measurable fun σ : V → ℝ => ∑ i : Fin (G.deg v), G.parallelOdometer σ k (G.head v i) :=
      Finset.measurable_sum _ fun i _ => ih (G.head v i)
    have hlap : Measurable fun σ : V → ℝ => G.laplacian (G.parallelOdometer σ k) v := by
      simp only [laplacian_apply_eq]
      exact hsum.sub ((ih v).const_mul _)
    have hd : Measurable fun σ : V → ℝ => σ v + G.laplacian (G.parallelOdometer σ k) v - 1 :=
      ((measurable_pi_apply v).add hlap).sub_const 1
    simp only [parallelOdometer]
    exact (ih v).add ((hd.max measurable_const).div_const _)

omit [DecidableEq V] in
/-- Parallel toppling is a toppling procedure (`chapter-divisible-sandpile.tex` lines 397-399, where the book states it): `U_t = P_{⌊t⌋}` jumps
only at positive integers. -/
theorem isTopplingProcedure_parallelProc : G.IsTopplingProcedure G.parallelProc where
  measurable v := by
    have hH : Measurable fun q : ℕ × (V → ℝ) => G.parallelOdometer q.2 q.1 v :=
      measurable_from_prod_countable_right fun n => G.measurable_parallelOdometer n v
    exact hH.comp (measurable_fst.nat_floor.prodMk measurable_snd)
  nonneg t v σ := G.parallelOdometer_nonneg σ ⌊t⌋₊ v
  zero v σ := by simp [parallelProc, parallelOdometer]
  mono v σ a b hab := G.parallelOdometer_mono σ (Nat.floor_mono hab) v
  rightCont v σ t := by
    have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, G.parallelOdometer σ ⌊s⌋₊ v = G.parallelOdometer σ ⌊t⌋₊ v := by
      filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one t)] with s hs
      exact congrArg (fun m => G.parallelOdometer σ m v)
        (parProc_floor_eq ((Nat.floor_le (parProc_zero_le t)).trans hs.1) hs.2)
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev rfl
  jump v σ s r hsr hlt := by
    have hab : ⌊s⌋₊ ≤ ⌊r⌋₊ := Nat.floor_mono hsr.le
    obtain ⟨n, h1, h2, h3⟩ := G.parProc_exists_step σ v hab hlt
    refine ⟨((n + 1 : ℕ) : ℝ≥0), ⟨?_, ?_⟩, ?_⟩
    · have h4 : (⌊s⌋₊ : ℝ≥0) + 1 ≤ ((n + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.add_le_add_right h1 1
      exact (Nat.lt_floor_add_one s).trans_le h4
    · exact (Nat.cast_le.2 (Nat.succ_le_of_lt h2)).trans (Nat.floor_le (parProc_zero_le r))
    · intro hcont
      haveI : NeBot (𝓝[<] ((n + 1 : ℕ) : ℝ≥0)) :=
        nhdsLT_neBot_of_exists_lt ⟨0, by exact_mod_cast Nat.succ_pos n⟩
      have hR : Tendsto (fun t => G.parallelProc t v σ) (𝓝[<] ((n + 1 : ℕ) : ℝ≥0))
          (𝓝 (G.parallelProc ((n + 1 : ℕ) : ℝ≥0) v σ)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have heq := tendsto_nhds_unique (G.parProc_tendsto_leftLim_nat σ v n) hR
      rw [parProc_natCast G σ v (n + 1)] at heq
      exact (ne_of_lt h3) heq
  noBackwardChain σ := by
    rintro ⟨w, τ, hanti, hdisc, -⟩
    have hnat : ∀ i, ∃ n : ℕ, τ i = n := fun i => G.parProc_nat_of_discont σ (w i) (hdisc i)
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

omit [DecidableEq V] in
/-- Parallel toppling is legal (book lines 398-399): at an integer time `k ≥ 1` the jump is exactly `(σ^U_{k-1}(v) - 1)_+ / deg v`
and `U_{k-} = P_{k-1}`; at other times there is no jump. -/
theorem isLegalProc_parallelProc (σ : V → ℝ) : G.IsLegalProc G.parallelProc σ := by
  intro v t ht
  by_cases hint : ∃ n : ℕ, t = ((n + 1 : ℕ) : ℝ≥0)
  · obtain ⟨n, rfl⟩ := hint
    have hl : ∀ w, Function.leftLim (fun s => G.parallelProc s w σ) ((n + 1 : ℕ) : ℝ≥0) =
        G.parallelOdometer σ n w := fun w => G.parProc_leftLim_nat σ w n
    simp only [hl, parProc_natCast, parallelOdometer]
    exact le_of_eq (by ring)
  · push Not at hint
    have hnn : ∀ m : ℕ, t ≠ m := by
      intro m hm
      rcases m with _ | m
      · exact ht.ne' (by simpa using hm)
      · exact hint m hm
    have hl : ∀ w, Function.leftLim (fun s => G.parallelProc s w σ) t = G.parallelProc t w σ :=
      fun w => G.parProc_leftLim_not_nat σ w ht hnn
    simp only [hl, sub_self]
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

omit [DecidableEq V] in
/-- The odometer of parallel toppling is the limit of the `P_k`. -/
theorem procOdometer_parallelProc (σ : V → ℝ) (v : V) :
    procOdometer G.parallelProc σ v = ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k v) := by
  unfold procOdometer
  refine le_antisymm (iSup_le fun t => le_iSup_of_le ⌊t⌋₊ le_rfl)
    (iSup_le fun k => le_iSup_of_le ((k : ℕ) : ℝ≥0) (le_of_eq ?_))
  simp only [parProc_natCast]

omit [DecidableEq V] in
/-- The partial odometers `P_k(v)` converge to the odometer, as real numbers, when it is finite. -/
theorem parProc_tendsto_of_fin (σ : V → ℝ) (v : V) (hfin : procOdometer G.parallelProc σ v < ⊤) :
    Tendsto (fun k => G.parallelOdometer σ k v) atTop (𝓝 (procOdometer G.parallelProc σ v).toReal) := by
  have hmono : Monotone fun k => ENNReal.ofReal (G.parallelOdometer σ k v) :=
    fun a b hab => ENNReal.ofReal_le_ofReal (G.parallelOdometer_mono σ hab v)
  have ht : Tendsto (fun k => ENNReal.ofReal (G.parallelOdometer σ k v)) atTop
      (𝓝 (procOdometer G.parallelProc σ v)) := by
    rw [procOdometer_parallelProc]
    exact tendsto_atTop_iSup hmono
  refine Tendsto.congr (fun k => ?_) ((ENNReal.tendsto_toReal hfin.ne).comp ht)
  exact ENNReal.toReal_ofReal (G.parallelOdometer_nonneg σ k v)

/-- Book lines 408-411: if `σ` stabilizes, parallel toppling has a finite odometer. -/
theorem procOdometer_parallelProc_lt_top (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Nontrivial V] (σ : V → ℝ) (hσ : G.DivStabilizes σ) (v : V) : procOdometer G.parallelProc σ v < ⊤ := by
  obtain ⟨f, hf⟩ := (G.divStabilizes_iff_nonempty hs hc σ).1 hσ
  exact lt_of_le_of_lt
    (G.procOdometer_le_of_mem_divF hs hsym (one_le_deg_of_isStronglyConnected G hc) σ G.parallelProc
      (G.isTopplingProcedure_parallelProc) (G.isLegalProc_parallelProc σ) f hf v)
    ENNReal.ofReal_lt_top

omit [DecidableEq V] in
/-- Book lines 412-421: a finite odometer makes parallel toppling stabilizing. -/
theorem isStabilizing_parallelProc (_hs : G.IsSimple) (_hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ)
    (hfin : ∀ v, procOdometer G.parallelProc σ v < ⊤) : G.IsStabilizing G.parallelProc σ := by
  refine ⟨hfin, Pi.le_def.2 fun v => ?_⟩
  have hD : (G.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg v; omega)
  -- `Δ P_k(v) → Δ U_∞(v)`, a finite sum over the neighbours of convergent sequences
  have hΔ : Tendsto (fun k => G.laplacian (G.parallelOdometer σ k) v) atTop
      (𝓝 (G.laplacian (fun w => (procOdometer G.parallelProc σ w).toReal) v)) := by
    simp only [laplacian_apply_eq]
    exact (tendsto_finsetSum _ fun i _ => parProc_tendsto_of_fin G σ (G.head v i) (hfin (G.head v i))).sub
      ((parProc_tendsto_of_fin G σ v (hfin v)).const_mul _)
  have hs_lim : Tendsto (fun k => σ v + G.laplacian (G.parallelOdometer σ k) v - 1) atTop
      (𝓝 (σ v + G.laplacian (fun w => (procOdometer G.parallelProc σ w).toReal) v - 1)) :=
    (tendsto_const_nhds.add hΔ).sub_const 1
  -- the increments `P_{k+1}(v) - P_k(v) = (σ_k(v) - 1)_+ / deg v` tend to `0`
  have hinc : Tendsto (fun k => G.parallelOdometer σ (k + 1) v - G.parallelOdometer σ k v) atTop (𝓝 0) := by
    have h := ((parProc_tendsto_of_fin G σ v (hfin v)).comp (tendsto_add_atTop_nat 1)).sub
      (parProc_tendsto_of_fin G σ v (hfin v))
    rw [sub_self] at h
    exact h
  have hdiff : ∀ k, G.parallelOdometer σ (k + 1) v - G.parallelOdometer σ k v =
      max (σ v + G.laplacian (G.parallelOdometer σ k) v - 1) 0 / G.deg v := fun k => by
    simp only [parallelOdometer]
    ring
  have hq : Tendsto (fun k => max (σ v + G.laplacian (G.parallelOdometer σ k) v - 1) 0 / G.deg v) atTop (𝓝 0) :=
    Tendsto.congr hdiff hinc
  have hbound := hq.const_mul (G.deg v : ℝ)
  rw [mul_zero] at hbound
  have key : ∀ x : ℝ, x ≤ (G.deg v : ℝ) * (max x 0 / G.deg v) := fun x => by
    calc x ≤ max x 0 := le_max_left _ _
      _ = (G.deg v : ℝ) * (max x 0 / G.deg v) := by field_simp
  have hle := le_of_tendsto_of_tendsto' hs_lim hbound fun k => key _
  show σ v + G.laplacian (fun w => (procOdometer G.parallelProc σ w).toReal) v ≤ 1
  linarith

end LaplacianGrowth.Digraph
