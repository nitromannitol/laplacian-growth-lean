import LaplacianGrowth.Percolation.Duality

/-!
# The crossing probability of the square is at least `1/2`: Step 2 of the solution of `x.percolation-annulus-cycle`

`chapter-solutions.tex` at `65beea4`, Step 2 of part (b), lines 5219-5225. For `R = [0, n + 1] × [0, n]`, the probabilities that `R` has a horizontal
crossing and that `R*` has a vertical crossing add up to `1` (Step 1, `Duality.lean`; `hcrossing_add_dualVCrossing_eq_one`). A quarter-turn
followed by a translation maps `R*` onto `R` (vertical edges on its left and right sides deleted) and exchanges the two lattices, so the two
probabilities are equal at `p = 1/2` (`dualVCrossing_prob_eq`), and each is `1/2` (`hcrossing_prob_eq_half`). Stopping a horizontal crossing of
`R` at its first visit to the line `x = n` gives a horizontal crossing of `[0, n]²` (`hcrossing_square_of_hcrossing`, `half_le_crossProb`).
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-! ### Measure preservation of the exchange of the two lattices -/

/-- If `f` and `g` preserve `μ` and `f ∘ g = id`, then `μ (f ⁻¹' s) = μ s` for every set `s` (no measurability of `s` needed). -/
theorem measure_preimage_eq_of_inv {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f g : α → α}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (h : ∀ x, f (g x) = x) (s : Set α) :
    μ (f ⁻¹' s) = μ s := by
  apply le_antisymm
  · have := Measure.le_map_apply (μ := μ) hf.measurable.aemeasurable s
    rwa [hf.map_eq] at this
  · have h1 : g ⁻¹' (f ⁻¹' s) = s := by ext x; simp [h]
    have := Measure.le_map_apply (μ := μ) hg.measurable.aemeasurable (f ⁻¹' s)
    rwa [hg.map_eq, h1] at this

/-- The state exchange `open ↔ closed`: an edge and its dual have opposite states. -/
def Config.neg (ω : Config) : Config := fun e => !ω e

theorem bernoulliLaw_half_map_not : (bernoulliLaw (1 / 2)).map not = bernoulliLaw (1 / 2) := by
  have h : ENNReal.ofReal (1 - 1 / 2 : ℝ) = ENNReal.ofReal (1 / 2) := by norm_num
  unfold bernoulliLaw
  have e1 : (Measure.dirac true).map not = Measure.dirac false := Measure.map_dirac' (measurable_of_countable not) true
  have e2 : (Measure.dirac false).map not = Measure.dirac true := Measure.map_dirac' (measurable_of_countable not) false
  rw [Measure.map_add _ _ (measurable_of_countable _), Measure.map_smul, Measure.map_smul, e1, e2, h, add_comm]

/-- At `p = 1/2` the exchange of the states of all the edges preserves the law of percolation. -/
theorem measurePreserving_neg : MeasurePreserving Config.neg (percLaw (1 / 2)) (percLaw (1 / 2)) := by
  haveI := bernoulliLaw_isProb (p := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨measurable_pi_lambda _ fun e => (measurable_of_countable not).comp (measurable_pi_apply e), ?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : Edge => bernoulliLaw (1 / 2)) (f := fun _ => not)
    (fun _ => measurable_of_countable _)
  unfold percLaw
  simp only [bernoulliLaw_half_map_not] at this
  exact this

/-- The quarter-turn followed by a translation, `(x, y) ↦ (y + 1, x)` on the vertices of `R*`, seen as a bijection of the edges: it sends an edge to the
edge crossed by the dual edge whose image is that edge. -/
def Edge.quarter : Edge ≃ Edge where
  toFun e := if e.2 then ((e.1.2, e.1.1), true) else ((e.1.2 + 1, e.1.1 - 1), false)
  invFun e := if e.2 then ((e.1.2, e.1.1), true) else ((e.1.2 + 1, e.1.1 - 1), false)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp

/-- The exchange of the two lattices: the configuration `ω` of `ℤ²` seen as the dual configuration, rotated onto `ℤ²`. -/
def Config.exchange (ω : Config) : Config := Config.neg (Config.reindex Edge.quarter ω)

theorem measure_preimage_reindex (σ : Edge ≃ Edge) (s : Set Config) :
    percLaw (1 / 2) (Config.reindex σ ⁻¹' s) = percLaw (1 / 2) s :=
  measure_preimage_eq_of_inv (measurePreserving_reindex (by norm_num) (by norm_num) σ)
    (measurePreserving_reindex (by norm_num) (by norm_num) σ.symm)
    (fun ω => by funext e; simp [Config.reindex]) s

theorem measure_preimage_neg (s : Set Config) : percLaw (1 / 2) (Config.neg ⁻¹' s) = percLaw (1 / 2) s :=
  measure_preimage_eq_of_inv measurePreserving_neg measurePreserving_neg
    (fun ω => by funext e; simp [Config.neg]) s

/-- The exchange of the two lattices preserves the law of percolation at `p = 1/2` (`chapter-solutions.tex` line 5221: "the edges of `R*` are
independent and open with probability `1/2`"). -/
theorem measure_preimage_exchange (s : Set Config) : percLaw (1 / 2) (Config.exchange ⁻¹' s) = percLaw (1 / 2) s := by
  have : Config.exchange ⁻¹' s = Config.reindex Edge.quarter ⁻¹' (Config.neg ⁻¹' s) := rfl
  rw [this, measure_preimage_reindex, measure_preimage_neg]

/-! ### The quarter-turn maps `R*` onto `R` -/

/-- The quarter-turn followed by a translation on the vertices. -/
def qv (u : Vtx) : Vtx := (u.2 + 1, u.1)

/-- Its inverse. -/
def qv' (u : Vtx) : Vtx := (u.2, u.1 - 1)

theorem qv_qv' (u : Vtx) : qv (qv' u) = u := by simp [qv, qv']

theorem vadj_qv {u v : Vtx} : VAdj (qv u) (qv v) ↔ VAdj u v := by
  simp only [VAdj, qv]; omega

theorem quarter_edgeOf {u v : Vtx} (h : VAdj u v) : Edge.quarter (edgeOf (qv u) (qv v)) = dualCrossed u v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · have h2 : ¬ x = x' := by omega
    simp [edgeOf, dualCrossed, Edge.quarter, qv, h1, h2]
    omega
  · have h2 : x = x' := by omega
    simp [edgeOf, dualCrossed, Edge.quarter, qv, h1, h2]
    omega

theorem edgeInRect_dualCrossed {n : ℤ} {a b : Vtx} (hab : VAdj a b) (ha : InRect 0 n (-1) n a) (hb : InRect 0 n (-1) n b)
    (h1 : ¬ (a.2 = -1 ∧ b.2 = -1)) (h2 : ¬ (a.2 = n ∧ b.2 = n)) : EdgeInRect 0 (n + 1) 0 n (dualCrossed a b) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  simp only [InRect, VAdj] at ha hb hab h1 h2
  by_cases hy : y = y'
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega

/-- A dual vertical crossing of `R*` is a horizontal crossing of `R` for the exchanged configuration. -/
theorem dualVCrossing_iff_exchange (n : ℤ) (ω : Config) :
    DualVCrossing ω (n + 1) n ↔ HCrossing (Config.exchange ω) 0 (n + 1) 0 n := by
  constructor
  · rintro ⟨k, γ, hγ, hR, -, h0, hl, hb, ht⟩
    refine ⟨k, fun i => qv (γ i), fun i => ?_, fun i => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨ha, hc⟩ := hγ i
      refine ⟨vadj_qv.2 ha, ?_⟩
      simp only [Config.exchange, Config.neg, Config.reindex]
      rw [quarter_edgeOf ha, hc]
      rfl
    · have := hR i
      simp only [InRect, qv, add_sub_cancel_right] at this ⊢
      omega
    · simp [qv, h0]
    · simp [qv, hl]
    · apply hb
      simp only [qv] at hi
      omega
    · apply ht
      simp only [qv] at hi
      omega
  · rintro ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩
    have hη : ∀ i, qv (qv' (γ i)) = γ i := fun i => qv_qv' _
    have hadj : ∀ i : Fin k, VAdj (qv' (γ i.castSucc)) (qv' (γ i.succ)) := fun i => by
      have := (hγ i).1
      rw [← hη i.castSucc, ← hη i.succ, vadj_qv] at this
      exact this
    have hb' : ∀ i, (qv' (γ i)).2 = -1 → i = 0 := fun i hi => hb i (by simp [qv'] at hi; omega)
    have ht' : ∀ i, (qv' (γ i)).2 = n → i = Fin.last k := fun i hi => ht i (by simp [qv'] at hi; omega)
    have hR' : ∀ i, InRect 0 n (-1) n (qv' (γ i)) := fun i => by
      have := hR i
      simp only [InRect, qv'] at this ⊢
      omega
    refine ⟨k, fun i => qv' (γ i), fun i => ⟨hadj i, ?_⟩, fun i => by simpa only [add_sub_cancel_right] using hR' i, fun i => ?_, ?_, ?_, hb', ht'⟩
    · have := (hγ i).2
      have e := quarter_edgeOf (hadj i)
      simp only [Config.exchange, Config.neg, Config.reindex] at this
      rw [hη, hη] at e
      rw [← e]
      simpa using this
    · refine edgeInRect_dualCrossed (hadj i) (hR' _) (hR' _) ?_ ?_
      · rintro ⟨h1, h2⟩
        have a1 := hb' _ h1
        have a2 := hb' _ h2
        rw [← a2] at a1
        exact absurd a1 (Fin.castSucc_lt_succ).ne
      · rintro ⟨h1, h2⟩
        have a1 := ht' _ h1
        have a2 := ht' _ h2
        rw [← a2] at a1
        exact absurd a1 (Fin.castSucc_lt_succ).ne
    · simp [qv', h0]
    · simp [qv', hl]

/-- The event that `[a, b] × [c, d]` has a horizontal crossing is measurable: it is the countable union, over the lengths `k` and the vertex
sequences `γ`, of the events that the finitely many edges of `γ` are open. -/
theorem measurableSet_hcrossing (a b c d : ℤ) : MeasurableSet {ω : Config | HCrossing ω a b c d} := by
  have he : ∀ e : Edge, Measurable fun ω : Config => ω e = true := fun e =>
    (measurable_of_countable fun b : Bool => b = true).comp (measurable_pi_apply e)
  rw [measurableSet_setOf]
  unfold HCrossing IsOpenPath
  exact Measurable.exists fun k => Measurable.exists fun γ =>
    (Measurable.forall fun i => measurable_const.and (he _)).and measurable_const

/-- Step 2 (`chapter-solutions.tex` at `65beea4`, line 5219): "By Step 1, the probabilities that `R` has a horizontal crossing and that `R*` has a
vertical crossing add up to `1`", for `R = [0, n + 1] × [0, n]`. By Step 1 (`hcrossing_iff_not_dualVCrossing`) the second event is the complement
of the first, which is measurable (`measurableSet_hcrossing`). -/
theorem hcrossing_add_dualVCrossing_eq_one (n : ℤ) (hn : 0 ≤ n) :
    percLaw (1 / 2) {ω | HCrossing ω 0 (n + 1) 0 n} + percLaw (1 / 2) {ω | DualVCrossing ω (n + 1) n} = 1 := by
  haveI := percLaw_isProb (p := 1 / 2) (by norm_num) (by norm_num)
  have h : {ω | DualVCrossing ω (n + 1) n} = {ω | HCrossing ω 0 (n + 1) 0 n}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
    rw [hcrossing_iff_not_dualVCrossing (m := n + 1) (n := n) (by omega) hn, not_not]
  rw [h, measure_add_measure_compl (measurableSet_hcrossing _ _ _ _), measure_univ]

/-- Step 2 (line 5219): "A quarter-turn followed by a translation maps `R*` [...] onto `R` with the vertical edges on its left and right sides
deleted. Since the edges of `R*` are independent and open with probability `1/2`, and a horizontal crossing of `R` uses no deleted edge, the two
probabilities are equal": `R*` has a vertical crossing exactly when the exchanged configuration has a horizontal crossing of `R`
(`dualVCrossing_iff_exchange`), and the exchange preserves the law at `p = 1/2` (`measure_preimage_exchange`). -/
theorem dualVCrossing_prob_eq (n : ℤ) :
    percLaw (1 / 2) {ω | DualVCrossing ω (n + 1) n} = percLaw (1 / 2) {ω | HCrossing ω 0 (n + 1) 0 n} := by
  have h : {ω | DualVCrossing ω (n + 1) n} = Config.exchange ⁻¹' {ω | HCrossing ω 0 (n + 1) 0 n} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    exact dualVCrossing_iff_exchange n ω
  rw [h, measure_preimage_exchange]

/-- Step 2 (line 5219): the two probabilities add up to `1` (`hcrossing_add_dualVCrossing_eq_one`) and are equal (`dualVCrossing_prob_eq`), "so
each is `1/2`": `R = [0, n + 1] × [0, n]` has a horizontal crossing with probability exactly `1/2`. -/
theorem hcrossing_prob_eq_half (n : ℤ) (hn : 0 ≤ n) : percLaw (1 / 2) {ω | HCrossing ω 0 (n + 1) 0 n} = 2⁻¹ := by
  have h := hcrossing_add_dualVCrossing_eq_one n hn
  rw [dualVCrossing_prob_eq] at h
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [mul_two]
  exact h

/-! ### From `R` to the square -/

/-- Line 5219: "Stopping a horizontal crossing of `R` at its first visit to the line `x = n` gives one of `[0, n]²`": the crossing without its
last vertex is an open path in `[0, n]²` from the left side to the line `x = n`, and `hcrossing_of_isOpenPath` cuts it at its first visit to that
line. -/
theorem hcrossing_square_of_hcrossing {ω : Config} {n : ℤ} (hn : 0 ≤ n) (h : HCrossing ω 0 (n + 1) 0 n) : HCrossing ω 0 n 0 n := by
  obtain ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩ := h
  cases k with
  | zero =>
    exfalso
    have h3 : (0 : ℤ) = n + 1 := h0.symm.trans hl
    omega
  | succ l =>
    have hlt : ∀ i : Fin (l + 1), (γ i.castSucc).1 ≠ n + 1 := fun i hi => by
      have := ht _ hi
      exact absurd this (Fin.castSucc_lt_last i).ne
    refine hcrossing_of_isOpenPath (k := l) (fun i => γ i.castSucc) (fun i => ?_) (fun i => ?_) ?_ ?_
    · have := hγ i.castSucc
      rwa [Fin.succ_castSucc] at this
    · have := hR i.castSucc
      have h2 := hlt i
      simp only [InRect] at this ⊢
      omega
    · simpa using h0
    · have := (hγ (Fin.last l)).1
      have hl' : (γ (Fin.last l).succ).1 = n + 1 := by rw [Fin.succ_last]; exact hl
      have h2 := hlt (Fin.last l)
      have h3 := hR (Fin.last l).castSucc
      simp only [VAdj, InRect] at this h3
      show (γ (Fin.last l).castSucc).1 = n
      omega

/-- `Π(n, n) ≥ 1/2` for every integer `n ≥ 1` (`chapter-solutions.tex` at `65beea4`, line 5219, equation `eq:square`, lines 5220-5224): the
horizontal crossing of `R = [0, n + 1] × [0, n]` has probability `1/2` (`hcrossing_prob_eq_half`), and stopping it gives one of `[0, n]²`
(`hcrossing_square_of_hcrossing`). -/
theorem half_le_crossProb (n : ℤ) (hn : 1 ≤ n) : 2⁻¹ ≤ crossProb (1 / 2) n n := by
  rw [← hcrossing_prob_eq_half n (by omega)]
  exact measure_mono fun ω hω => hcrossing_square_of_hcrossing (by omega) hω

/-- A horizontal crossing of `[a, b] × [c, d]` for the configuration seen through the diagonal reflection is a vertical crossing of
`[c, d] × [a, b]` for the original one (reflection in the diagonal). -/
theorem vcrossing_of_hcrossing_swap {ω : Config} {a b c d : ℤ} (h : HCrossing (Config.reindex Edge.swap ω) a b c d) :
    VCrossing ω c d a b := by
  obtain ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩ := h
  refine ⟨k, fun i => ((γ i).2, (γ i).1), fun i => ?_, fun i => ?_, h0, hl, hb, ht⟩
  · obtain ⟨ha, hc⟩ := hγ i
    refine ⟨?_, ?_⟩
    · simp only [VAdj] at ha ⊢
      omega
    · have e := edgeOf_swap ha
      simp only [Config.reindex] at hc
      show ω (edgeOf ((γ i.castSucc).2, (γ i.castSucc).1) ((γ i.succ).2, (γ i.succ).1)) = true
      rw [e]
      exact hc
  · have := hR i
    simp only [InRect] at this ⊢
    omega

/-- By reflection in the diagonal, `[0, n]²` has a vertical crossing with probability at least `1/2` as well (`chapter-solutions.tex` at `65beea4`, line 5225). -/
theorem half_le_vcrossing (n : ℤ) (hn : 1 ≤ n) : 2⁻¹ ≤ percLaw (1 / 2) {ω | VCrossing ω 0 n 0 n} :=
  calc (2 : ENNReal)⁻¹ ≤ crossProb (1 / 2) n n := half_le_crossProb n hn
    _ = percLaw (1 / 2) (Config.reindex Edge.swap ⁻¹' {ω | HCrossing ω 0 n 0 n}) :=
      (measure_preimage_reindex Edge.swap _).symm
    _ ≤ percLaw (1 / 2) {ω | VCrossing ω 0 n 0 n} := measure_mono fun _ hω => vcrossing_of_hcrossing_swap hω

end LaplacianGrowth.Percolation
