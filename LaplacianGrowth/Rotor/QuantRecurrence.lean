import LaplacianGrowth.Rotor.DirectedRecurrence

/-!
# Quantitative recurrence (`t.quant-recurrence`)

`chapter-rotor-basic.tex` at `65beea4`, lines 1511-1560. Book proof: with `J = ⌊(log t)/(4 log 9)⌋`, the number `S` of annuli `j ≤ J` that contain a closed
cycle around the origin satisfies `ℙ{S < δJ/2} ≤ exp(-½δ(1-log 2)J)` (Markov for `2^{-S}`); otherwise `m = ⌈δJ/2⌉` nested cycles in `ccube(0, 3·9^J)` give
`T(m) ≤ 98 m t^{1/2} < t`, hence `u_t(0) ≥ 2m ≥ δJ`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LaplacianGrowth

/-! ### The number of layers with a cycle -/

section Chernoff

open Classical in
/-- `S`: the number of `j ∈ [1, J]` such that the annulus `ccube(0, 3·9^j) ∖ ccube(0, 9^j)` contains a closed cycle around the origin. -/
noncomputable def layerCount (J : ℕ) (ω : (Fin 2 → ℤ) → Bool) : ℕ :=
  ((Finset.Icc 1 J).filter (fun j => ω ∈ Ev (scale j))).card

/-- The factor `2^{-I_j}`. -/
noncomputable def halfFactor (j : ℕ) (ω : (Fin 2 → ℤ) → Bool) : ENNReal :=
  open Classical in if ω ∈ Ev (scale j) then 2⁻¹ else 1

theorem prod_halfFactor (J : ℕ) (ω : (Fin 2 → ℤ) → Bool) :
    ∏ j ∈ Finset.Icc 1 J, halfFactor j ω = 2⁻¹ ^ layerCount J ω := by
  classical
  unfold halfFactor layerCount
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem measurable_halfFactor (j : ℕ) : Measurable (halfFactor j) := by
  classical
  unfold halfFactor
  exact Measurable.ite (measurableSet_Ev' _) measurable_const measurable_const

theorem iIndepFun_halfFactor : iIndepFun halfFactor percHalf := by
  classical
  have h := (iIndepSet_Ev).iIndepFun_indicator (β := ENNReal) (m := inferInstance)
  have h2 := h.comp (fun _ (b : ENNReal) => if b = 0 then (1 : ENNReal) else 2⁻¹)
    (fun _ => Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  convert h2 using 1
  funext j ω
  by_cases hω : ω ∈ Ev (scale j) <;> simp [halfFactor, hω]

theorem aux_lintegral_le (p : ENNReal) (hp1 : p ≤ 1) (δ : ℝ) (hδ : ENNReal.ofReal δ ≤ p) :
    2⁻¹ * p + (1 - p) ≤ ENNReal.ofReal (1 - δ / 2) := by
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ p = ENNReal.ofReal x := ⟨p.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hpt).symm⟩
  have hx1 : x ≤ 1 := by simpa using (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (by simpa using hp1)
  have hδx : δ ≤ x := (ENNReal.ofReal_le_ofReal_iff hx0).1 hδ
  have h12 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0,
    ← ENNReal.ofReal_add (by positivity) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem lintegral_halfFactor_le {δ : ℝ} (hb : ∀ j, ENNReal.ofReal δ ≤ percHalf (Ev (scale j))) (j : ℕ) :
    ∫⁻ ω, halfFactor j ω ∂percHalf ≤ ENNReal.ofReal (1 - δ / 2) := by
  classical
  have hE := measurableSet_Ev' (scale j)
  have : halfFactor j = (Ev (scale j)).indicator (fun _ => (2⁻¹ : ENNReal)) + (Ev (scale j))ᶜ.indicator (fun _ => (1 : ENNReal)) := by
    funext ω
    by_cases hω : ω ∈ Ev (scale j) <;> simp [halfFactor, hω]
  rw [this]
  simp only [Pi.add_apply]
  rw [lintegral_add_left (measurable_const.indicator hE), lintegral_indicator_const hE,
    lintegral_indicator_const hE.compl, one_mul, prob_compl_eq_one_sub hE]
  exact aux_lintegral_le _ prob_le_one δ (hb j)

theorem real_chernoff_bound {δ : ℝ} (hδ1 : δ ≤ 1) (J : ℕ) :
    (1 - δ / 2) ^ J / ((1 / 2 : ℝ) ^ (δ * J / 2)) ≤ Real.exp (-(1 / 2) * δ * (1 - Real.log 2) * J) := by
  have h1 : (1 - δ / 2) ^ J ≤ Real.exp (-(δ / 2) * J) := by
    calc (1 - δ / 2) ^ J ≤ (Real.exp (-(δ / 2))) ^ J :=
          pow_le_pow_left₀ (by linarith) (by simpa using Real.one_sub_le_exp_neg (δ / 2)) J
      _ = Real.exp (-(δ / 2) * J) := by rw [← Real.exp_nat_mul, mul_comm]
  have h2 : ((1 / 2 : ℝ) ^ (δ * J / 2)) = Real.exp (-(Real.log 2 * (δ * J / 2))) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    congr 1; ring
  rw [h2, div_le_iff₀ (Real.exp_pos _)]
  refine h1.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1; ring

/-- `t.quant-recurrence`, `chapter-rotor-basic.tex` lines 1527-1537: the indicators `I_j` are independent with
`P{I_j = 1} ≥ δ`, and Markov's inequality for `2^{-S}` gives `ℙ{S < δJ/2} ≤ exp(-½δ(1-log 2)J)`. -/
theorem prob_layerCount_lt {δ : ℝ} (hδ1 : δ ≤ 1) (hb : ∀ j, ENNReal.ofReal δ ≤ percHalf (Ev (scale j))) (J : ℕ) :
    percHalf {ω | (layerCount J ω : ℝ) < δ * J / 2} ≤ ENNReal.ofReal (Real.exp (-(1 / 2) * δ * (1 - Real.log 2) * J)) := by
  set ε : ℝ := (1 / 2 : ℝ) ^ (δ * J / 2) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) _
  have hmeas : Measurable fun ω => ∏ j ∈ Finset.Icc 1 J, halfFactor j ω :=
    Finset.measurable_prod _ fun j _ => measurable_halfFactor j
  have hsub : {ω | (layerCount J ω : ℝ) < δ * J / 2} ⊆ {ω | ENNReal.ofReal ε ≤ ∏ j ∈ Finset.Icc 1 J, halfFactor j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [prod_halfFactor]
    have h12 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [h12, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hω.le
    simpa [hε, Real.rpow_natCast] using this
  have hmarkov := mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal ε) (μ := percHalf)
  have hint : ∫⁻ ω, ∏ j ∈ Finset.Icc 1 J, halfFactor j ω ∂percHalf ≤ ENNReal.ofReal ((1 - δ / 2) ^ J) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ iIndepFun_halfFactor measurable_halfFactor]
    calc ∏ j ∈ Finset.Icc 1 J, ∫⁻ ω, halfFactor j ω ∂percHalf ≤ ∏ _j ∈ Finset.Icc 1 J, ENNReal.ofReal (1 - δ / 2) :=
          Finset.prod_le_prod' fun j _ => lintegral_halfFactor_le hb j
      _ = ENNReal.ofReal ((1 - δ / 2) ^ J) := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ENNReal.ofReal_pow (by linarith)]
  have h3 : ENNReal.ofReal ε * percHalf {ω | (layerCount J ω : ℝ) < δ * J / 2} ≤ ENNReal.ofReal ((1 - δ / 2) ^ J) :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmarkov.trans hint)
  calc percHalf {ω | (layerCount J ω : ℝ) < δ * J / 2}
      = ENNReal.ofReal (1 / ε) * (ENNReal.ofReal ε * percHalf {ω | (layerCount J ω : ℝ) < δ * J / 2}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hε0.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 / ε) * ENNReal.ofReal ((1 - δ / 2) ^ J) := by gcongr
    _ = ENNReal.ofReal ((1 - δ / 2) ^ J / ε) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (real_chernoff_bound hδ1 J)

end Chernoff

/-! ### The cycles give many returns -/

section Returns

theorem count_ge_of_pathCircuitTime_lt {V : Type*} [DecidableEq V] (p : ℕ → V) (o : V) (m d t : ℕ)
    (h : pathCircuitTime d p o m < (t : ℕ∞)) : m * d ≤ Nat.count (fun r => p r = o) t := by
  unfold pathCircuitTime at h
  split_ifs at h with hex
  · have hspec := Nat.find_spec hex
    have hlt : Nat.find hex < t := by exact_mod_cast h
    exact hspec.2.trans (Nat.count_monotone _ hlt.le)
  · exact absurd h (by simp)

/-- A closed cycle of a half-dual lattice, to have a default value. -/
def HalfCycle.diamond : HalfCycle := ⟨4, ![(0, 1), (1, 2), (0, 3), (-1, 2)], by norm_num, by decide, by decide⟩

/-- The `⌈δJ/2⌉` nested cycles of the layers `j ≤ J` give `u_t(0) ≥ δ J` as soon as `T(m) < t`: the lattice points of `ccube(0, 3·9^J)` number at
most `49 t^{1/2}`, so `T(m) ≤ 98 m t^{1/2} ≤ 98 J t^{1/2} < t`. -/
theorem odometer_ge_of_layers (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (e : Fin 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (J t : ℕ)
    (hJ : 1 ≤ J) (hS : δ * J / 2 ≤ layerCount J ω) (hsq : ((9 : ℝ) ^ J) ^ 4 ≤ t) (hT : 98 * (J : ℝ) * Real.sqrt t < t) :
    δ * J ≤ Nat.count (fun r => mirrorPath L ω e r = 0) t := by
  classical
  set m : ℕ := ⌈δ * J / 2⌉₊ with hm
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hm1 : 1 ≤ m := Nat.ceil_pos.2 (by positivity)
  have hmS : m ≤ layerCount J ω := Nat.ceil_le.2 hS
  have hmJ : (m : ℝ) ≤ J := by
    have : m ≤ J := Nat.ceil_le.2 (by nlinarith)
    exact_mod_cast this
  -- the layers
  set P : ℕ → Prop := fun j => j ∈ Finset.Icc 1 J ∧ ω ∈ Ev (scale j) with hP
  have hPfin : (setOf P).Finite := (Finset.Icc 1 J).finite_toSet.subset fun j hj => hj.1
  have hcardP : hPfin.toFinset.card = layerCount J ω := by
    unfold layerCount
    congr 1
    ext j
    simp [hP]
  set jj : ℕ → ℕ := fun k => Nat.nth P (k - 1) with hjj
  have hjP : ∀ k, 1 ≤ k → k ≤ m → P (jj k) := fun k h1 h2 => Nat.nth_mem_of_lt_card hPfin (by omega)
  have hjmono : ∀ i j, 1 ≤ i → i < j → j ≤ m → jj i < jj j := fun i j h1 h2 h3 =>
    Nat.nth_strictMonoOn hPfin (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) (by omega)
  have hspec : ∀ k, ∃ Λ : HalfCycle, 1 ≤ k → k ≤ m → Λ.IsClosedFor ω ∧ Λ.Surrounds ∧ Λ.curve ⊆ annul (scale (jj k)) := by
    intro k
    by_cases h : 1 ≤ k ∧ k ≤ m
    · obtain ⟨Λ, hΛ⟩ := (hjP k h.1 h.2).2
      exact ⟨Λ, fun _ _ => hΛ⟩
    · exact ⟨HalfCycle.diamond, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ hΛ using hspec
  -- the lattice points of `ccube(0, 3·9^J)`
  set n : ℕ := 3 * 9 ^ J with hn
  set F : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(n : ℤ)) n) with hF
  have hcard : F.card = (2 * n + 1) ^ 2 := by
    simp only [hF, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hjmJ : jj m ≤ J := by
    have := (hjP m hm1 le_rfl).1
    exact (Finset.mem_Icc.1 this).2
  have hFmem : ∀ v, ptR v ∈ ccube (3 * scale (jj m)) → v ∈ F := by
    intro v hv
    have hsc : scale (jj m) ≤ (9 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjmJ
    simp only [hF, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    fin_cases i
    · have h0 := hv.1
      simp only [ptR, Set.mem_Icc] at h0
      constructor
      · have : (((-(n : ℤ)) : ℤ) : ℝ) ≤ ((v 0 : ℤ) : ℝ) := by push_cast [hn]; linarith [h0.1]
        exact_mod_cast this
      · have : ((v 0 : ℤ) : ℝ) ≤ (((n : ℤ)) : ℝ) := by push_cast [hn]; linarith [h0.2]
        exact_mod_cast this
    · have h0 := hv.2
      simp only [ptR, Set.mem_Icc] at h0
      constructor
      · have : (((-(n : ℤ)) : ℤ) : ℝ) ≤ ((v 1 : ℤ) : ℝ) := by push_cast [hn]; linarith [h0.1]
        exact_mod_cast this
      · have : ((v 1 : ℤ) : ℝ) ≤ (((n : ℤ)) : ℝ) := by push_cast [hn]; linarith [h0.2]
        exact_mod_cast this
  have hcirc := circuitTime_le_of_cycles L ω e m hm1 jj hjmono Λ (fun k h1 h2 => (hΛ k h1 h2).1)
    (fun k h1 h2 => (hΛ k h1 h2).2.1) (fun k h1 h2 => (hΛ k h1 h2).2.2) F hFmem
  -- `T(m) < t`
  have hcardR : (F.card : ℝ) ≤ 49 * Real.sqrt t := by
    have h1 : (2 * (n : ℝ) + 1) ≤ 7 * 9 ^ J := by
      have : (1 : ℝ) ≤ 9 ^ J := one_le_pow₀ (by norm_num)
      simp only [hn]; push_cast; linarith
    have h2 : ((9 : ℝ) ^ J) ^ 2 ≤ Real.sqrt t := by
      rw [show (((9 : ℝ) ^ J) ^ 2) = Real.sqrt (((9 : ℝ) ^ J) ^ 4) by
        rw [show (((9 : ℝ) ^ J) ^ 4) = (((9 : ℝ) ^ J) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hsq
    rw [hcard]
    push_cast
    calc (2 * (n : ℝ) + 1) ^ 2 ≤ (7 * 9 ^ J) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 49 * ((9 : ℝ) ^ J) ^ 2 := by ring
      _ ≤ 49 * Real.sqrt t := by linarith
  have hlt : m * (2 * F.card) < t := by
    have : (m : ℝ) * (2 * F.card) < t := by
      calc (m : ℝ) * (2 * F.card) ≤ J * (2 * (49 * Real.sqrt t)) := by
            apply mul_le_mul hmJ (by linarith) (by positivity) hJpos.le
        _ = 98 * (J : ℝ) * Real.sqrt t := by ring
        _ < t := hT
    exact_mod_cast this
  have hcirc2 : pathCircuitTime 2 (mirrorPath L ω e) 0 m < (t : ℕ∞) :=
    lt_of_le_of_lt hcirc (by exact_mod_cast hlt)
  have hcnt := count_ge_of_pathCircuitTime_lt (mirrorPath L ω e) 0 m 2 t hcirc2
  have hceil : δ * J / 2 ≤ m := Nat.le_ceil _
  have : (δ * J : ℝ) ≤ ((m * 2 : ℕ) : ℝ) := by push_cast; linarith
  exact this.trans (by exact_mod_cast hcnt)

end Returns

/-! ### The theorem -/

section Main

theorem measurable_count (o : Fin 2 → ℤ) (t : ℕ) : Measurable fun x : ℕ → Fin 2 → ℤ => Nat.count (fun r => x r = o) t := by
  have : (fun x : ℕ → Fin 2 → ℤ => Nat.count (fun r => x r = o) t) = fun x => ∑ r ∈ Finset.range t, if x r = o then 1 else 0 := by
    funext x
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun r _ =>
    Measurable.ite (show MeasurableSet {a : ℕ → Fin 2 → ℤ | a r = o} from (measurable_pi_apply (X := fun _ : ℕ => Fin 2 → ℤ) r) (measurableSet_singleton o))
      measurable_const measurable_const

theorem layer_bound (hL : Percolation.LayerEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j, ENNReal.ofReal δ ≤ percHalf (Ev (scale j)) := by
  unfold Percolation.LayerEstimate at hL
  obtain ⟨δ, hδ, hlay⟩ := hL
  have hb : ∀ j, ENNReal.ofReal δ ≤ percHalf (Ev (scale j)) := by
    intro j
    have := hlay (9 ^ j) (Nat.one_le_pow _ _ (by norm_num))
    have h9 : (((9 ^ j : ℕ)) : ℝ) = scale j := by simp [scale]
    rw [h9] at this
    exact this
  refine ⟨δ, hδ, ?_, hb⟩
  have := (hb 0).trans prob_le_one
  exact (ENNReal.ofReal_le_one).1 this

/-- Proof of `t.quant-recurrence`, `chapter-rotor-basic.tex` lines 1527 and 1540-1551, the arithmetic of
`J = ⌊(log t)/(4 log 9)⌋` once `t ≥ 9^8` and `100 log t ≤ √t`: `J ≥ 1`; `J ≥ (log t)/(8 log 9)` (line 1551);
`(9^J)^4 ≤ t` (FILL: the square `ccube(0, 3·9^J)` then has at most `49 t^{1/2}` sites, line 1542); and
`98 J t^{1/2} < t` (line 1548, "for all large $t$"). -/
theorem quant_J_bounds (t : ℕ) (ht9 : 9 ^ 8 ≤ t) (hNt : 100 * Real.log t ≤ Real.sqrt t) :
    1 ≤ ⌊Real.log t / (4 * Real.log 9)⌋₊ ∧
      Real.log t / (8 * Real.log 9) ≤ (⌊Real.log t / (4 * Real.log 9)⌋₊ : ℝ) ∧
      ((9 : ℝ) ^ ⌊Real.log t / (4 * Real.log 9)⌋₊) ^ 4 ≤ t ∧
      98 * (⌊Real.log t / (4 * Real.log 9)⌋₊ : ℝ) * Real.sqrt t < t := by
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog9' : 1 / 4 ≤ Real.log 9 := by
    have h1 : Real.log 2 ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
    have := Real.log_two_gt_d9
    linarith
  have htpos : (0 : ℝ) < t := by
    have : (0 : ℝ) < 9 ^ 8 := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast ht9)
  set J : ℕ := ⌊Real.log t / (4 * Real.log 9)⌋₊ with hJ
  have hlogt : 8 * Real.log 9 ≤ Real.log t := by
    have : Real.log ((9 : ℝ) ^ 8) ≤ Real.log t := Real.log_le_log (by norm_num) (by exact_mod_cast ht9)
    rwa [Real.log_pow] at this
  have hJup : (J : ℝ) ≤ Real.log t / (4 * Real.log 9) := Nat.floor_le (by positivity)
  have hJlo : Real.log t / (4 * Real.log 9) < J + 1 := Nat.lt_floor_add_one _
  have h8 : Real.log t / (8 * Real.log 9) ≤ J := by
    have e1 : Real.log t / (8 * Real.log 9) = Real.log t / (4 * Real.log 9) - Real.log t / (8 * Real.log 9) := by
      field_simp; ring
    have e2 : 1 ≤ Real.log t / (8 * Real.log 9) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hJ1 : 1 ≤ J := by
    have e2 : 1 ≤ Real.log t / (8 * Real.log 9) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast e2.trans h8
  have hsq : ((9 : ℝ) ^ J) ^ 4 ≤ t := by
    have h9 : (9 : ℝ) = Real.exp (Real.log 9) := (Real.exp_log (by norm_num)).symm
    have : ((9 : ℝ) ^ J) ^ 4 = Real.exp (4 * J * Real.log 9) := by
      rw [h9, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
      push_cast
      congr 1; ring
    rw [this, ← Real.exp_log htpos]
    refine Real.exp_le_exp.2 ?_
    have := (le_div_iff₀ (by positivity : 0 < 4 * Real.log 9)).1 hJup
    linarith
  have hT : 98 * (J : ℝ) * Real.sqrt t < t := by
    have h1 : (J : ℝ) ≤ Real.log t := by
      refine hJup.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ Real.log t := by linarith
      nlinarith
    have h2 := hNt
    have h3 : 0 < Real.sqrt t := Real.sqrt_pos.2 htpos
    have h4 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    nlinarith
  exact ⟨hJ1, h8, hsq, hT⟩

/-- `t.quant-recurrence`, library form (`chapter-rotor-basic.tex` lines 1524-1557); its steps: the mirror walk
coupling (line 1525, `measure_preimage_eq_of_cyl`), `J` and its bounds (`quant_J_bounds`), the event `S < δJ/2` and its
probability (lines 1531-1537, `prob_layerCount_lt`), the odometer on the complement (lines 1540-1550,
`odometer_ge_of_layers`), and the constants `c`, `a` (lines 1551-1556). -/
theorem t_quant_recurrence_lib (hL : Percolation.LayerEstimate) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ L : DirectedLattice, ∀ t : ℕ, t₀ ≤ t →
      L.digraph.uniformRotorLaw {ρ | ((L.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < c * Real.log t} ≤
        ENNReal.ofReal ((t : ℝ) ^ (-a)) := by
  obtain ⟨δ, hδ0, hδ1, hb⟩ := layer_bound hL
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog9' : 1 / 4 ≤ Real.log 9 := by
    have h1 : Real.log 2 ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
    have := Real.log_two_gt_d9
    linarith
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < 1 - Real.log 2 := by linarith
  refine ⟨δ * (1 - Real.log 2) / (16 * Real.log 9), δ / (8 * Real.log 9), by positivity, by positivity, ?_⟩
  -- `100 log t ≤ √t` for large `t`
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ x : ℝ, N ≤ x → 100 * Real.log x ≤ Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound (c := 1 / 100) (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    refine ⟨max N 1, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have h2 := hN x (le_trans (le_max_left _ _) hx)
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
      ← Real.sqrt_eq_rpow] at h2
    linarith
  refine ⟨max (max (9 ^ 8) ⌈N⌉₊) 1, le_max_right _ _, fun L t ht => ?_⟩
  have ht9 : 9 ^ 8 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htN : N ≤ t := le_trans (Nat.le_ceil N) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
  have htpos : (0 : ℝ) < t := by
    have : (0 : ℝ) < 9 ^ 8 := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast ht9)
  -- `J = ⌊log t / (4 log 9)⌋` and its bounds
  obtain ⟨hJ1, h8, hsq, hT⟩ := quant_J_bounds t ht9 (hN t htN)
  set J : ℕ := ⌊Real.log t / (4 * Real.log 9)⌋₊ with hJ
  have hcJ : δ / (8 * Real.log 9) * Real.log t ≤ δ * J := by
    calc δ / (8 * Real.log 9) * Real.log t = δ * (Real.log t / (8 * Real.log 9)) := by ring
      _ ≤ δ * J := mul_le_mul_of_nonneg_left h8 hδ0.le
  haveI := isProb_uniformRotorLaw L
  haveI : IsProbabilityMeasure (uniformLaw 2) := uniformLaw_isProb 2 (by norm_num)
  have hA : MeasurableSet {x : ℕ → Fin 2 → ℤ | (Nat.count (fun r => x r = 0) t : ℝ) < δ / (8 * Real.log 9) * Real.log t} :=
    measurableSet_lt (measurable_from_top.comp (measurable_count 0 t) : Measurable fun x : ℕ → Fin 2 → ℤ =>
      ((Nat.count (fun r => x r = 0) t : ℕ) : ℝ)) measurable_const
  have key := measure_preimage_eq_of_cyl L.digraph.uniformRotorLaw
    ((uniformLaw 2).prod percHalf)
    (measurable_rotorPath L) (measurable_mirrorPath L) (fun n w => mirror_rotor_coupling L n w) hA
  have hsub : (fun x : Fin 2 × ((Fin 2 → ℤ) → Bool) => fun n => mirrorPath L x.2 x.1 n) ⁻¹'
      {x : ℕ → Fin 2 → ℤ | (Nat.count (fun r => x r = 0) t : ℝ) < δ / (8 * Real.log 9) * Real.log t} ⊆
      (Set.univ : Set (Fin 2)) ×ˢ {ω | (layerCount J ω : ℝ) < δ * J / 2} := by
    rintro ⟨e, ω⟩ hx
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hS
    have h1 := odometer_ge_of_layers L ω e hδ0 hδ1 J t hJ1 (not_lt.1 hS) hsq hT
    have h2 : (Nat.count (fun r => mirrorPath L ω e r = 0) t : ℝ) < δ / (8 * Real.log 9) * Real.log t := hx
    linarith
  have hexp : Real.exp (-(1 / 2) * δ * (1 - Real.log 2) * J) ≤
      (t : ℝ) ^ (-(δ * (1 - Real.log 2) / (16 * Real.log 9))) := by
    rw [Real.rpow_def_of_pos htpos]
    refine Real.exp_le_exp.2 ?_
    have e1 : Real.log t * -(δ * (1 - Real.log 2) / (16 * Real.log 9)) =
        -((δ * (1 - Real.log 2) / 2) * (Real.log t / (8 * Real.log 9))) := by
      field_simp
      ring
    rw [e1]
    have := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ δ * (1 - Real.log 2) / 2)
    nlinarith
  calc L.digraph.uniformRotorLaw {ρ | ((L.digraph.rotorOdometer ρ 0 t 0 : ℕ) : ℝ) < δ / (8 * Real.log 9) * Real.log t}
      = ((uniformLaw 2).prod percHalf) ((fun x : Fin 2 × ((Fin 2 → ℤ) → Bool) => fun n => mirrorPath L x.2 x.1 n) ⁻¹'
        {x : ℕ → Fin 2 → ℤ | (Nat.count (fun r => x r = 0) t : ℝ) < δ / (8 * Real.log 9) * Real.log t}) := key
    _ ≤ ((uniformLaw 2).prod percHalf) ((Set.univ : Set (Fin 2)) ×ˢ {ω | (layerCount J ω : ℝ) < δ * J / 2}) :=
        measure_mono hsub
    _ = percHalf {ω | (layerCount J ω : ℝ) < δ * J / 2} := by rw [Measure.prod_prod, measure_univ, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(1 / 2) * δ * (1 - Real.log 2) * J)) := prob_layerCount_lt hδ1 hb J
    _ ≤ _ := ENNReal.ofReal_le_ofReal hexp

end Main

end LaplacianGrowth
