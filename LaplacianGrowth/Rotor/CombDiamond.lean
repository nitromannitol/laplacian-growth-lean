import LaplacianGrowth.Rotor.CombDiamondGood

/-!
# The shape theorem on the comb

`chapter-rotor-basic.tex` at `65beea4`, lines 2282-2410 (`t.comb-diamond`, `c.comb-range-growth`): the label `h(x)` of a vertex of
the comb is a sum of independent `[0,1]`-valued variables, `ℙ` of a large deviation is bounded by Hoeffding's inequality
(`Rotor/CombConcentration.lean`), and on the complement of a union bound the circuit range `A_n = {h ≤ n}` is squeezed between two
balls (`l.comb-circuits`, `Rotor/CombCircuits.lean`).
-/

open MeasureTheory

namespace LaplacianGrowth

/-! ### Eventually good, and the range -/

section RangeGrowth
open Filter Topology

lemma rg_tendsto_h : Tendsto (fun n : ℕ => Real.sqrt (Real.log n / n)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (nhds 0) := by
    have := h1.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def] using h3

lemma rg_sqrt_div (n : ℕ) (hn : 0 < n) :
    Real.sqrt ((n : ℝ) * Real.log n) / n = Real.sqrt (Real.log n / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) * Real.log n = (n : ℝ) ^ 2 * (Real.log n / n) := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
  field_simp

lemma rg_ratio (c : ℝ) (s : ℝ) : Tendsto (fun n : ℕ => (2 * (n : ℝ) + s * (c * Real.sqrt ((n : ℝ) * Real.log n))) / n)
    atTop (nhds 2) := by
  have h := ((rg_tendsto_h.const_mul (s * c)).const_add 2)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← rg_sqrt_div n hn]
  field_simp

lemma rg_ball_tendsto (d : ℕ) (hd : 1 ≤ d) (K : ℝ)
    (hK : ∀ R : ℝ, 0 ≤ R → (combBall d R).Finite ∧
      |((combBall d R).ncard : ℝ) - 2 ^ d / (d.factorial : ℝ) * R ^ d| ≤ K * (R + 1) ^ (d - 1))
    (R : ℕ → ℝ) (hR : Tendsto (fun n : ℕ => R n / n) atTop (nhds 2)) :
    Tendsto (fun n : ℕ => ((combBall d (R n)).ncard : ℝ) / (n : ℝ) ^ d) atTop
      (nhds (2 ^ (2 * d) / (d.factorial : ℝ))) := by
  set a : ℝ := 2 ^ d / (d.factorial : ℝ) with ha
  have hmain : Tendsto (fun n : ℕ => a * (R n / n) ^ d) atTop (nhds (a * 2 ^ d)) :=
    (hR.pow d).const_mul a
  have hev : ∀ᶠ n : ℕ in atTop, 1 < R n / n := hR.eventually (lt_mem_nhds (by norm_num))
  have herr : Tendsto (fun n : ℕ => ((combBall d (R n)).ncard : ℝ) / (n : ℝ) ^ d - a * (R n / n) ^ d)
      atTop (nhds 0) := by
    have hb : Tendsto (fun n : ℕ => K * ((R n / n + 1 / n) ^ (d - 1) * (1 / (n : ℝ)))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => R n / n + 1 / (n : ℝ)) atTop (nhds (2 + 0)) :=
        hR.add tendsto_one_div_atTop_nhds_zero_nat
      have h2 := (h1.pow (d - 1)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h3 := h2.const_mul K
      simpa using h3
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hev, eventually_gt_atTop 0] with n h1 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hR0 : 0 ≤ R n := by
      have : 0 < R n / n := by linarith
      exact (div_pos_iff_of_pos_right hn').1 this |>.le
    obtain ⟨-, hk⟩ := hK (R n) hR0
    have e1 : ((combBall d (R n)).ncard : ℝ) / (n : ℝ) ^ d - a * (R n / n) ^ d
        = (((combBall d (R n)).ncard : ℝ) - a * R n ^ d) / (n : ℝ) ^ d := by
      rw [div_pow]; field_simp
    rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ d),
      div_le_iff₀ (by positivity)]
    have e2 : K * ((R n / n + 1 / n) ^ (d - 1) * (1 / (n : ℝ))) * (n : ℝ) ^ d = K * (R n + 1) ^ (d - 1) := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have : R n / n + 1 / n = (R n + 1) / n := by ring
      rw [this, div_pow]
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    rw [e2]; exact hk
  have := hmain.add herr
  rw [add_zero] at this
  have e3 : a * 2 ^ d = 2 ^ (2 * d) / (d.factorial : ℝ) := by
    rw [ha, two_mul, pow_add]; ring
  rw [e3] at this
  refine this.congr' (Eventually.of_forall fun n => by ring)

lemma rg_time_tendsto (d : ℕ) (c c1 : ℝ) (T : ℕ → ℝ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → |T n - c1 * (n : ℝ) ^ (d + 1)| ≤
      c * (n : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt (Real.log n)) :
    Tendsto (fun n : ℕ => T n / (n : ℝ) ^ (d + 1)) atTop (nhds c1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hb := rg_tendsto_h.const_mul c
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hN hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) ^ (d + 1) := by positivity
  have e1 : T n / (n : ℝ) ^ (d + 1) - c1 = (T n - c1 * (n : ℝ) ^ (d + 1)) / (n : ℝ) ^ (d + 1) := by
    field_simp
  have e2 : (n : ℝ) ^ ((d : ℝ) + 1 / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_add hn']
    have : (d : ℝ) + 1 / 2 + 1 / 2 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have e3 : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hsn : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [Real.norm_eq_abs, e1, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (h n hN).trans (le_of_eq ?_)
  rw [Real.sqrt_div' _ hn'.le, e3, ← e2]
  field_simp

theorem range_growth_of_good (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (G : Digraph (Fin d → ℤ)) (_hG : IsCombMechanism G)
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)))
    (hgood : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite)
    (hsand : (∀ n : ℕ, (G.circuitTime ρ 0 n).toNat < (G.circuitTime ρ 0 (n + 1)).toNat) ∧
      ∀ n t : ℕ, (G.circuitTime ρ 0 n).toNat ≤ t → t < (G.circuitTime ρ 0 (n + 1)).toNat →
        (G.circuitRange ρ 0 n).ncard ≤ (G.rotorRange ρ 0 t).ncard ∧
        (G.rotorRange ρ 0 t).ncard ≤ (G.circuitRange ρ 0 (n + 1)).ncard) :
    Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
      (nhds (combRangeConst d)) := by
  obtain ⟨N, hN⟩ := hgood
  obtain ⟨K, hK0, hK⟩ := comb_ball_card d (by omega)
  have hRm : Tendsto (fun n : ℕ => (2 * (n : ℝ) - c * Real.sqrt ((n : ℝ) * Real.log n)) / n) atTop (nhds 2) := by
    refine (rg_ratio c (-1)).congr (fun n => ?_)
    ring_nf
  have hRp : Tendsto (fun n : ℕ => (2 * (n : ℝ) + c * Real.sqrt ((n : ℝ) * Real.log n)) / n) atTop (nhds 2) := by
    refine (rg_ratio c 1).congr (fun n => ?_)
    ring_nf
  have hlow := rg_ball_tendsto d (by omega) K hK _ hRm
  have hup := rg_ball_tendsto d (by omega) K hK _ hRp
  have hA : Tendsto (fun n : ℕ => ((G.circuitRange ρ 0 n).ncard : ℝ) / (n : ℝ) ^ d) atTop
      (nhds (2 ^ (2 * d) / (d.factorial : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
        hRm.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hRp.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hn0 h1 h2
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hp0 : 0 ≤ 2 * (n : ℝ) + c * Real.sqrt ((n : ℝ) * Real.log n) := by
        have : 0 < (2 * (n : ℝ) + c * Real.sqrt ((n : ℝ) * Real.log n)) / n := by linarith
        exact ((div_pos_iff_of_pos_right hn').1 this).le
      obtain ⟨⟨hs1, hs2, -⟩, -⟩ := hN n hn
      have hfin : (G.circuitRange ρ 0 n).Finite := ((hK _ hp0).1).subset hs2
      exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard hs1 hfin) (by positivity)
    · filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
        hRp.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn hn0 h2
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hp0 : 0 ≤ 2 * (n : ℝ) + c * Real.sqrt ((n : ℝ) * Real.log n) := by
        have : 0 < (2 * (n : ℝ) + c * Real.sqrt ((n : ℝ) * Real.log n)) / n := by linarith
        exact ((div_pos_iff_of_pos_right hn').1 this).le
      obtain ⟨⟨hs1, hs2, -⟩, -⟩ := hN n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard hs2 ((hK _ hp0).1)) (by positivity)
  have hTl : Tendsto (fun n : ℕ => (((G.circuitTime ρ 0 n).toNat : ℕ) : ℝ) / (n : ℝ) ^ (d + 1)) atTop
      (nhds (2 ^ (2 * d + 1) / ((d + 1).factorial : ℝ))) :=
    rg_time_tendsto d c _ _ N (fun n hn => (hN n hn).1.2.2.2)
  exact comb_squeeze d (by omega) (fun n => (G.circuitRange ρ 0 n).ncard)
    (fun n => (G.circuitTime ρ 0 n).toNat) (fun t => (G.rotorRange ρ 0 t).ncard) N
    (fun n _ => hsand.1 n) (fun n t _ h1 h2 => hsand.2 n t h1 h2) hA hTl

end RangeGrowth

/-! ### The theorems -/

section Final

open Filter Topology

theorem comb_diamond_main (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G → LabelConc G → ∀ n : ℕ, 2 ≤ n →
      G.uniformRotorLaw {ρ | ¬ (DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite)} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-a)) := by
  obtain ⟨C₁, Cu, hC₁, hCu, hU⟩ := diamond_union d hd a ha
  obtain ⟨c, hc, n0, hn0, hD⟩ := diamond_deterministic d hd C₁ hC₁
  refine ⟨c, max Cu ((n0 : ℝ) ^ a), hc, lt_max_of_lt_left hCu, fun G hG hL n hn => ?_⟩
  have hpos : ∀ v, 1 ≤ G.deg v := comb_deg_pos (by omega) G hG
  haveI : IsProbabilityMeasure G.uniformRotorLaw := by
    haveI : ∀ v : {v : Fin d → ℤ // v ∉ (∅ : Set (Fin d → ℤ))}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
      fun v => uniformLaw_isProb _ (by have := hpos v.1; omega)
    unfold Digraph.uniformRotorLaw
    infer_instance
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hnn : n0 ≤ n
  · refine (measure_mono ?_).trans ((hU G hL n hn).trans ?_)
    · intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      by_contra hno
      push Not at hno
      exact hρ (hD G hG ρ n hnn hno)
    · apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hnpos.le _)
  · push Not at hnn
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (n : ℝ) < n0 := by exact_mod_cast hnn
    have h2 : (n : ℝ) ^ a ≤ (n0 : ℝ) ^ a := Real.rpow_le_rpow hnpos.le h1.le ha.le
    have h3 : (n : ℝ) ^ (-a) * (n : ℝ) ^ a = 1 := by
      rw [← Real.rpow_add hnpos]; simp
    have h4 : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hnpos _
    calc (1 : ℝ) = (n : ℝ) ^ a * (n : ℝ) ^ (-a) := by rw [mul_comm]; exact h3.symm
      _ ≤ (n0 : ℝ) ^ a * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right h2 h4.le
      _ ≤ max Cu ((n0 : ℝ) ^ a) * (n : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right (le_max_right _ _) h4.le

/-- `t.comb-diamond` (`chapter-rotor-basic.tex` line 2282). -/
theorem comb_diamond (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G → IsCombHalfTurn G →
      (∀ᵐ ρ ∂G.uniformRotorLaw, ∀ n : ℕ, G.circuitTime ρ 0 n < ⊤) ∧
      ∀ n : ℕ, 2 ≤ n → G.uniformRotorLaw {ρ | ¬ DiamondGood G c n ρ} ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-a)) := by
  obtain ⟨c, C, hc, hC, hmain⟩ := comb_diamond_main d hd a ha
  refine ⟨c, C, hc, hC, fun G hG hH => ⟨?_, fun n hn => ?_⟩⟩
  · -- part (a), as in the book (lines 2344-2347): for fixed `m`, the probability that `{h ≤ m}` is infinite is at most
    -- `C n^{-a}` for every large `n ≥ m`, hence zero; a countable union over `m`.
    have hL := label_conc hd G hG hH
    have hpos : ∀ v, 1 ≤ G.deg v := comb_deg_pos (by omega) G hG
    haveI : IsProbabilityMeasure G.uniformRotorLaw := by
      haveI : ∀ v : {v : Fin d → ℤ // v ∉ (∅ : Set (Fin d → ℤ))}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
        fun v => uniformLaw_isProb _ (by have := hpos v.1; omega)
      unfold Digraph.uniformRotorLaw
      infer_instance
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (n : ℝ) ^ (-a))) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
      have h2 := ENNReal.tendsto_ofReal (h1.const_mul C)
      simpa using h2
    have hzero : ∀ m : ℕ, G.uniformRotorLaw {ρ | ¬ {x : Fin d → ℤ | G.combLabel ρ x ≤ m}.Finite} = 0 := by
      intro m
      refine le_antisymm (ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨max m 2, fun n hn => ?_⟩)) bot_le
      refine (measure_mono ?_).trans (hmain G hG hL n (le_trans (le_max_right _ _) hn))
      intro ρ hρ hgood
      exact hρ (hgood.2.subset fun x (hx : G.combLabel ρ x ≤ m) => (hx.trans (le_trans (le_max_left _ _) hn) : G.combLabel ρ x ≤ n))
    have hae : ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ m : ℕ, {x : Fin d → ℤ | G.combLabel ρ x ≤ m}.Finite :=
      ae_all_iff.2 fun m => by
        rw [ae_iff]
        simpa using hzero m
    filter_upwards [hae] with ρ hρ n
    exact circuitTime_lt_top_of_ge G ρ 0 (Nat.le_succ n)
      ((comb_circuits G hG ρ (n + 1) (hρ (n + 1))).1 (n + 1) (by omega) le_rfl)
  · refine (measure_mono ?_).trans (hmain G hG (label_conc hd G hG hH) n hn)
    intro ρ hρ
    exact fun h => hρ h.1

/-- `c.comb-range-growth` (`chapter-rotor-basic.tex` at 65beea4, statement lines 2387-2400, proof lines 2402-2418).
Line 2403, "Apply Theorem t.comb-diamond with a = 2": `comb_diamond_main d hd 2` (part (b) of `t.comb-diamond` together
with the finiteness of `{h ≤ n}`); lines 2403-2405, summability of `C n^{-2}` and the Borel-Cantelli lemma:
`ae_eventually_good`; lines 2405-2411, `#A_n` and `T(n)` from the count of `#B(0,R)`: `range_growth_of_good`
(`comb_ball_card`, `rg_ball_tendsto`, `rg_time_tendsto`); lines 2412-2414, `A_n ⊆ R_t ⊆ A_{n+1}` by
`eq:comb-circuit-range`: `comb_range_sandwich`; lines 2414-2417, the squeeze: `comb_squeeze`. -/
theorem comb_range_growth (d : ℕ) (hd : 2 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (hH : IsCombHalfTurn G) :
    ∀ᵐ ρ ∂G.uniformRotorLaw,
      Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
        (nhds (combRangeConst d)) := by
  obtain ⟨c2, C2, hc2, hC2, hmain2⟩ := comb_diamond_main d hd 2 (by norm_num)
  have hL := label_conc hd G hG hH
  have hae := ae_eventually_good G c2 C2 (fun n hn => hmain2 G hG hL n hn)
  filter_upwards [hae] with ρ hρ
  obtain ⟨N, hN⟩ := hρ
  have hF : ∀ n : ℕ, {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite := fun n =>
    (hN (max N n) (le_max_left _ _)).2.subset (fun x (hx : G.combLabel ρ x ≤ n) => (le_trans hx (le_max_right _ _) : G.combLabel ρ x ≤ max N n))
  exact range_growth_of_good d hd c2 G hG ρ ⟨N, hN⟩ (comb_range_sandwich (by omega) G hG ρ hF)

end Final

end LaplacianGrowth
