import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.Toppling
import LaplacianGrowth.Rotor.Recurrence

/-!
# The least action principle for legal toppling procedures (`p.generalLAP`, `l.monotonicity`)

`chapter-divisible-sandpile.tex` (book `65beea4`): `p.generalLAP` lines 305-318, proof 320-355; `l.monotonicity` lines
366-372, proof 373-379.
-/

open scoped ENNReal NNReal
open Filter Topology

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A monotone function whose values are at most `c` strictly before a time `t > 0` has left limit at most `c` at `t`. -/
theorem genLAP_leftLim_le {g : ℝ≥0 → ℝ} (hg : Monotone g) {t : ℝ≥0} (ht : 0 < t) {c : ℝ}
    (h : ∀ s, s < t → g s ≤ c) : Function.leftLim g t ≤ c := by
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact le_of_tendsto (hg.tendsto_leftLim t)
    (Filter.eventually_of_mem (self_mem_nhdsWithin : Set.Iio t ∈ 𝓝[<] t) fun s hs => h s hs)

omit [DecidableEq V] in
/-- The first time the procedure at `v` exceeds `c` is at most any time it does. -/
theorem genLAP_sInf_le (L : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) (v : V) (c : ℝ) {t : ℝ≥0}
    (h : c < L t v σ) : sInf {s : ℝ≥0 | c < L s v σ} ≤ t :=
  csInf_le (OrderBot.bddBelow _) h

omit [DecidableEq V] in
/-- Before the first time `sInf {s | c < L s v σ}`, the procedure is at most `c`. -/
theorem genLAP_before (L : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) (v : V) (c : ℝ) {t : ℝ≥0}
    (ht : t < sInf {s : ℝ≥0 | c < L s v σ}) : L t v σ ≤ c := by
  by_contra h
  exact absurd (genLAP_sInf_le L σ v c (not_le.1 h)) (not_le.2 ht)

omit [DecidableEq V] in
/-- No backward chain: a discontinuity time can not accumulate from above at `T` along the same vertex. -/
theorem genLAP_no_accum (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (σ : V → ℝ) (v : V) (T : ℝ≥0)
    (hstep : ∀ y, T < y → ∃ d, T < d ∧ d < y ∧ ¬ ContinuousAt (fun t => L t v σ) d) : False := by
  choose! Φ h1 h2 h3 using hstep
  have hgt : ∀ n : ℕ, T < Φ^[n] (T + 1) := by
    intro n
    induction n with
    | zero => exact lt_add_one T
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  have hanti : StrictAnti (fun n : ℕ => Φ^[n + 1] (T + 1)) := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    show Φ^[n + 1 + 1] (T + 1) < Φ^[n + 1] (T + 1)
    rw [Function.iterate_succ_apply' Φ (n + 1)]
    exact h2 _ (hgt (n + 1))
  exact hL.noBackwardChain σ ⟨fun _ => v, fun n => Φ^[n + 1] (T + 1), hanti,
    fun n => by
      show ¬ ContinuousAt (fun t => L t v σ) (Φ^[n + 1] (T + 1))
      rw [Function.iterate_succ_apply']
      exact h3 _ (hgt n),
    fun n => Or.inl rfl⟩

omit [DecidableEq V] in
/-- The first exceedance time `T` of `c` by `L · v σ` is an exceedance: `c < L_T(v)`. -/
theorem genLAP_sInf_mem (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ}
    (hbad : ∃ t, c < L t v σ) : c < L (sInf {s : ℝ≥0 | c < L s v σ}) v σ := by
  by_contra hcon
  push Not at hcon
  refine genLAP_no_accum G L hL σ v (sInf {s : ℝ≥0 | c < L s v σ}) (fun y hy => ?_)
  obtain ⟨c', hc1, hc2⟩ := exists_between hy
  obtain ⟨s, hs, hsc⟩ :=
    exists_lt_of_csInf_lt (show ({s : ℝ≥0 | c < L s v σ}).Nonempty from hbad) hc1
  have hs' : c < L s v σ := hs
  have hlt : L (sInf {s : ℝ≥0 | c < L s v σ}) v σ < L c' v σ :=
    lt_of_le_of_lt hcon (lt_of_lt_of_le hs' (hL.mono v σ hsc.le))
  obtain ⟨d, hd, hdisc⟩ := hL.jump v σ _ c' hc1 hlt
  exact ⟨d, hd.1, lt_of_le_of_lt hd.2 hc2, hdisc⟩

omit [DecidableEq V] in
/-- The first exceedance time is positive, since `L_0 = 0 ≤ c` (book lines 330-331). -/
theorem genLAP_sInf_pos (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ} (hc : 0 ≤ c)
    (hbad : ∃ t, c < L t v σ) : 0 < sInf {s : ℝ≥0 | c < L s v σ} := by
  refine lt_of_le_of_ne zero_le fun h0 => ?_
  have h := genLAP_sInf_mem G L hL σ v hbad
  rw [← h0, hL.zero] at h
  linarith

omit [DecidableEq V] in
/-- At the first exceedance time, the procedure jumps: it is discontinuous there. -/
theorem genLAP_sInf_discont (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ} (hc : 0 ≤ c)
    (hbad : ∃ t, c < L t v σ) : ¬ ContinuousAt (fun t => L t v σ) (sInf {s : ℝ≥0 | c < L s v σ}) := by
  have hT := genLAP_sInf_mem G L hL σ v hbad
  have hpos := genLAP_sInf_pos G L hL σ v hc hbad
  have hlim : Function.leftLim (fun t => L t v σ) (sInf {s : ℝ≥0 | c < L s v σ}) ≤ c :=
    genLAP_leftLim_le (hL.mono v σ) hpos fun s hs => genLAP_before L σ v c hs
  intro hcont
  haveI : NeBot (𝓝[<] (sInf {s : ℝ≥0 | c < L s v σ})) := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have h1 : Tendsto (fun t => L t v σ) (𝓝[<] (sInf {s : ℝ≥0 | c < L s v σ}))
      (𝓝 (L (sInf {s : ℝ≥0 | c < L s v σ}) v σ)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique ((hL.mono v σ).tendsto_leftLim (sInf {s : ℝ≥0 | c < L s v σ})) h1
  linarith

omit [DecidableEq V] in
/-- Algebra of one legal step at `v`: if `L_T(v)` exceeds `f(v)` while the left limit is at most `f(v)`,
some neighbour `w` has left limit above `f(w)`. -/
theorem genLAP_alg_nbr (σ f ℓ : V → ℝ) (v : V) (Lt : ℝ) (hdeg : 1 ≤ G.deg v)
    (hf : σ + G.laplacian f ≤ 1) (hleg : Lt - ℓ v ≤ max (σ v + G.laplacian ℓ v - 1) 0 / G.deg v)
    (hlt : f v < Lt) (hle : ℓ v ≤ f v) : ∃ i : Fin (G.deg v), f (G.head v i) < ℓ (G.head v i) := by
  have hD : (0 : ℝ) < G.deg v := Nat.cast_pos.mpr (by omega)
  have hf' : σ v + G.laplacian f v ≤ 1 := hf v
  rw [laplacian_apply_eq] at hf'
  rw [laplacian_apply_eq, le_div_iff₀ hD] at hleg
  have hpos : 0 < (Lt - ℓ v) * (G.deg v : ℝ) := mul_pos (by linarith) hD
  have hX : (Lt - ℓ v) * (G.deg v : ℝ) ≤
      σ v + (∑ i : Fin (G.deg v), ℓ (G.head v i) - (G.deg v : ℝ) * ℓ v) - 1 := by
    rcases le_max_iff.1 hleg with h | h
    · exact h
    · linarith
  have key : ∑ i : Fin (G.deg v), ℓ (G.head v i) =
      ∑ i : Fin (G.deg v), f (G.head v i) - ∑ i : Fin (G.deg v), (f (G.head v i) - ℓ (G.head v i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm : 0 < (Lt - f v) * (G.deg v : ℝ) := mul_pos (by linarith) hD
  have hneg : ∑ i : Fin (G.deg v), (f (G.head v i) - ℓ (G.head v i)) < 0 := by
    linarith
  by_contra hcon
  push Not at hcon
  have hnn : 0 ≤ ∑ i : Fin (G.deg v), (f (G.head v i) - ℓ (G.head v i)) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.2 (hcon i)
  linarith

omit [DecidableEq V] in
/-- The neighbour supplied by `genLAP_alg_nbr` at a legal jump, in the form used by the iteration. -/
theorem genLAP_exists_nbr (L : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) (hleg : G.IsLegalProc L σ)
    (hdeg : ∀ x, 1 ≤ G.deg x) (f : V → ℝ) (hf : σ + G.laplacian f ≤ 1) (v : V) {T : ℝ≥0} (hT : 0 < T)
    (hLT : f v < L T v σ) (hlow : Function.leftLim (fun s => L s v σ) T ≤ f v) :
    ∃ w, G.Adj v w ∧ f w < Function.leftLim (fun s => L s w σ) T := by
  obtain ⟨i, hi⟩ := genLAP_alg_nbr G σ f (fun w => Function.leftLim (fun s => L s w σ) T) v (L T v σ)
    (hdeg v) hf (hleg v T hT) hLT hlow
  exact ⟨G.head v i, ⟨i, rfl⟩, hi⟩

omit [DecidableEq V] in
/-- `p.generalLAP` (i) (book lines 321-350). -/
theorem procOdometer_le_of_mem_divF (_hs : G.IsSimple) (_hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ)
    (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (hleg : G.IsLegalProc L σ) (f : V → ℝ)
    (hf : f ∈ G.divF σ) (v : V) : procOdometer L σ v ≤ ENNReal.ofReal (f v) := by
  obtain ⟨hf0, hfσ⟩ := hf
  have hall : ∀ w t, L t w σ ≤ f w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w0, t0, h0⟩ := hcon
    have hnext : ∀ w, (∃ t, f w < L t w σ) → ∃ u, (∃ t, f u < L t u σ) ∧
        sInf {s : ℝ≥0 | f u < L s u σ} < sInf {s : ℝ≥0 | f w < L s w σ} ∧ G.Adj w u := by
      intro w hw
      have hpos := genLAP_sInf_pos G L hL σ w (hf0 w) hw
      have hlow : Function.leftLim (fun t => L t w σ) (sInf {s : ℝ≥0 | f w < L s w σ}) ≤ f w :=
        genLAP_leftLim_le (hL.mono w σ) hpos fun s hs => genLAP_before L σ w (f w) hs
      have hLT := genLAP_sInf_mem G L hL σ w hw
      obtain ⟨u, hadj, hu⟩ := genLAP_exists_nbr G L σ hleg hdeg f hfσ w hpos hLT hlow
      obtain ⟨s, hs, hsu⟩ : ∃ s < sInf {s : ℝ≥0 | f w < L s w σ}, f u < L s u σ := by
        by_contra hc
        push Not at hc
        exact absurd (genLAP_leftLim_le (hL.mono u σ) hpos hc) (not_le.2 hu)
      exact ⟨u, ⟨s, hsu⟩, lt_of_le_of_lt (genLAP_sInf_le L σ u (f u) hsu) hs, hadj⟩
    haveI : Nonempty V := ⟨w0⟩
    choose! next hnb hnlt hnadj using hnext
    have hiter : ∀ n : ℕ, ∃ t, f (next^[n] w0) < L t (next^[n] w0) σ := by
      intro n
      induction n with
      | zero => exact ⟨t0, h0⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact hnb _ ih
    obtain ⟨w, hw⟩ : ∃ w : ℕ → V, ∀ n, w n = next^[n] w0 := ⟨_, fun n => rfl⟩
    have hbad : ∀ n, ∃ t, f (w n) < L t (w n) σ := fun n => by rw [hw]; exact hiter n
    have hsucc : ∀ n, w (n + 1) = next (w n) := fun n => by
      rw [hw, hw, Function.iterate_succ_apply']
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0, ∀ n, τ n = sInf {s : ℝ≥0 | f (w n) < L s (w n) σ} :=
      ⟨_, fun n => rfl⟩
    have hanti : StrictAnti τ := by
      refine strictAnti_nat_of_succ_lt fun n => ?_
      rw [hτ, hτ, hsucc]
      exact hnlt _ (hbad n)
    exact hL.noBackwardChain σ ⟨w, τ, hanti,
      fun n => by rw [hτ]; exact genLAP_sInf_discont G L hL σ (w n) (hf0 (w n)) (hbad n),
      fun n => by rw [hsucc]; exact Or.inr (hnadj _ (hbad n))⟩
  unfold procOdometer
  exact iSup_le fun t => ENNReal.ofReal_le_ofReal (hall v t)

omit [DecidableEq V] in
/-- `p.generalLAP` (ii) (book lines 352-354). -/
theorem procOdometer_eq_divOdometerInf (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x)
    (σ : V → ℝ) (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsTopplingProcedure L) (hleg : G.IsLegalProc L σ)
    (hstab : G.IsStabilizing L σ) (v : V) : procOdometer L σ v = G.divOdometerInf σ v := by
  obtain ⟨hfin, hsub⟩ := hstab
  have hmem : (fun x => (procOdometer L σ x).toReal) ∈ G.divF σ :=
    ⟨fun x => ENNReal.toReal_nonneg, hsub⟩
  have heq : ENNReal.ofReal ((procOdometer L σ v).toReal) = procOdometer L σ v :=
    ENNReal.ofReal_toReal (hfin v).ne
  unfold divOdometerInf
  refine le_antisymm (le_iInf₂ fun f hf => procOdometer_le_of_mem_divF G hs hsym hdeg σ L hL hleg f hf v) ?_
  exact (iInf₂_le (fun x => (procOdometer L σ x).toReal) hmem).trans heq.le

omit [DecidableEq V] in
/-- `l.monotonicity` (lines 366-372). -/
theorem divOdometerInf_mono (σ η : V → ℝ) (h : σ ≤ η) (v : V) : G.divOdometerInf σ v ≤ G.divOdometerInf η v := by
  unfold divOdometerInf
  refine le_iInf₂ fun f hf => iInf₂_le f ?_
  have hf2 : 0 ≤ f ∧ η + G.laplacian f ≤ 1 := hf
  show 0 ≤ f ∧ σ + G.laplacian f ≤ 1
  refine ⟨hf2.1, fun x => ?_⟩
  have hx := hf2.2 x
  simp only [Pi.add_apply] at hx ⊢
  linarith [h x]

end LaplacianGrowth.Digraph
