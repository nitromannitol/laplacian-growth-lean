import LaplacianGrowth.Rotor.CombDiamondHoeffding

/-!
# Label concentration and the good event of the comb

Moved unchanged from `LaplacianGrowth.Rotor.CombDiamond`, which imports this file.
-/

open MeasureTheory

namespace LaplacianGrowth

section LabelConc
variable {d : ℕ}
variable {d : ℕ}

theorem integral_edgeInd_mem (δ : ℕ) (hδ : 1 ≤ δ) (f : Fin δ → ℝ) (hf : ∀ r, f r ∈ Set.Icc (0:ℝ) 1) :
    ∫ r, f r ∂(uniformLaw δ) ∈ Set.Icc (0:ℝ) 1 := by
  rw [uniformLaw_integral δ hδ f]
  have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun r _ => (hf r).1) hδ'.le
  · rw [div_le_one hδ']
    calc ∑ r, f r ≤ ∑ _r : Fin δ, (1:ℝ) := Finset.sum_le_sum fun r _ => (hf r).2
      _ = δ := by simp

/-- Proof of `t.comb-diamond`, `chapter-rotor-basic.tex` lines 2318-2324 ("At most $d$ summands fail to be fair coins: the
constant and the at most $d-1$ changes of coordinate direction. Consequently $|\EE\mathsf h(x)-r/2|\leq d/2$"): for
`‖x‖₁ = m + 1`, the mean `1 + E` of the label of `x` (the constant `1` and the `m` edge indicators along the path to the
root) is within `d/2` of `(m + 1)/2`. -/
theorem comb_label_mean_bound (hd : 2 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (hH : IsCombHalfTurn G)
    {x : Fin d → ℤ} (hx : x ≠ 0) {m : ℕ} (hm : combDist x = m + 1) :
    |1 + ∑ k : Fin m, ∫ r, edgeInd G (combPar (combPar^[k.val] x)) (combPar (combPar (combPar^[k.val] x)))
        (combPar^[k.val] x) r ∂(uniformLaw (G.deg (combPar (combPar^[k.val] x)))) - ((m : ℝ) + 1) / 2| ≤
      (d : ℝ) / 2 := by
  classical
  have hpos : ∀ v, 1 ≤ G.deg v := comb_deg_pos (by omega) G hG
  let vs : Fin m → (Fin d → ℤ) := fun k => combPar (combPar^[k.val] x)
  let f : ∀ k : Fin m, Fin (G.deg (vs k)) → ℝ :=
    fun k => edgeInd G (vs k) (combPar (vs k)) (combPar^[k.val] x)
  have hf : ∀ k r, f k r ∈ Set.Icc (0 : ℝ) 1 := fun k r => edgeInd_mem G _ _ _ r
  have hevenv : ∀ v : Fin d → ℤ, v ≠ 0 → Even (G.deg v) := fun v hv => comb_deg_even G hG hv
  -- the means
  set E : ℝ := ∑ k : Fin m, ∫ r, f k r ∂(uniformLaw (G.deg (vs k))) with hEdef
  have hmean : ∀ k : Fin m, |(∫ r, f k r ∂(uniformLaw (G.deg (vs k)))) - 1 / 2| ≤
      (1 / 2) * (if ¬ CombStraight (combPar^[k.val] x) then 1 else 0) := by
    intro k
    by_cases hs : CombStraight (combPar^[k.val] x)
    · have hy : combPar^[k.val] x ≠ 0 := iter_ne_zero (by have := k.2; omega)
      have hpy : combPar (combPar^[k.val] x) ≠ 0 := by
        rw [← Function.iterate_succ_apply' combPar k.val x]
        exact iter_ne_zero (by have := k.2; omega)
      have := edgeInd_mean G hG hH hevenv hy hpy hs
      have h2 : (∫ r, f k r ∂(uniformLaw (G.deg (vs k)))) = 1 / 2 := this
      simp [h2, hs]
    · have hm1 := integral_edgeInd_mem (G.deg (vs k)) (hpos _) (f k) (hf k)
      simp only [hs, not_false_eq_true, if_true, mul_one]
      rw [abs_le]
      constructor <;> linarith [hm1.1, hm1.2]
  have hEbound : |1 + E - ((m : ℝ) + 1) / 2| ≤ (d : ℝ) / 2 := by
    have hE1 : E = (m : ℝ) / 2 + ∑ k : Fin m, ((∫ r, f k r ∂(uniformLaw (G.deg (vs k)))) - 1 / 2) := by
      rw [hEdef, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcard := comb_nonstraight_count (by omega : 1 ≤ d) hx
    rw [hm, Nat.add_sub_cancel] at hcard
    have hsum : ∑ k : Fin m, (1 / 2 : ℝ) * (if ¬ CombStraight (combPar^[k.val] x) then 1 else 0) ≤ ((d : ℝ) - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) * (if ¬ CombStraight (combPar^[k] x) then 1 else 0)) m]
      rw [← Finset.mul_sum, Finset.sum_boole]
      have : ((Finset.filter (fun k => ¬ CombStraight (combPar^[k] x)) (Finset.range m)).card : ℝ) ≤ (d : ℝ) - 1 := by
        have h3 : ((Finset.filter (fun k => ¬ CombStraight (combPar^[k] x)) (Finset.range m)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        rw [Nat.cast_sub (by omega : 1 ≤ d)] at h3
        simpa using h3
      linarith
    have hsum2 : |∑ k : Fin m, ((∫ r, f k r ∂(uniformLaw (G.deg (vs k)))) - 1 / 2)| ≤ ((d : ℝ) - 1) / 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hmean k).trans hsum)
    have : 1 + E - ((m : ℝ) + 1) / 2 = 1 / 2 + ∑ k : Fin m, ((∫ r, f k r ∂(uniformLaw (G.deg (vs k)))) - 1 / 2) := by
      rw [hE1]; ring
    rw [this]
    have := abs_le.1 hsum2
    rw [abs_le]
    constructor <;> nlinarith [this.1, this.2]
  exact hEbound

/-- Proof of `t.comb-diamond`, `chapter-rotor-basic.tex` lines 2317-2331: the label `h(x)` is `1` plus a sum of `r - 1`
independent `[0,1]`-valued edge indicators (lines 2318-2319), its mean is within `d/2` of `r/2` (lines 2319-2324,
`comb_label_mean_bound`), and Hoeffding's inequality (`l.comb-concentration`, lines 2327-2331) bounds the deviation, for
every `u ≥ 0` in place of the book's `C_1 \sqrt{n \log n}`. -/
theorem label_conc (hd : 2 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (hH : IsCombHalfTurn G) :
    LabelConc G := by
  classical
  intro x hx u hu
  have hpos : ∀ v, 1 ≤ G.deg v := comb_deg_pos (by omega) G hG
  haveI : IsProbabilityMeasure G.uniformRotorLaw := by
    haveI : ∀ v : {v : Fin d → ℤ // v ∉ (∅ : Set (Fin d → ℤ))}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
      fun v => uniformLaw_isProb _ (by have := hpos v.1; omega)
    unfold Digraph.uniformRotorLaw
    infer_instance
  obtain ⟨m, hm⟩ : ∃ m, combDist x = m + 1 := ⟨combDist x - 1, by have := combDist_pos hx; omega⟩
  have hd2 : (1 : ℝ) ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm0
  · -- the label is 1
    subst h0
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    intro ρ hρ
    simp only [Set.mem_setOf_eq] at hρ
    have h1 : G.combLabel ρ x = 1 := by
      have := comb_label_eq_sum G ρ 0 hm
      simpa using this
    rw [h1, hm] at hρ
    norm_num at hρ
    have : |(1 : ℝ) - ((0 + 1 : ℕ) : ℝ) / 2| = 1 / 2 := by norm_num [abs_of_pos]
    linarith [abs_nonneg ((1 : ℝ) - ((0 + 1 : ℕ) : ℝ) / 2)]
  · let vs : Fin m → (Fin d → ℤ) := fun k => combPar (combPar^[k.val] x)
    have hdist : ∀ k : Fin m, combDist (vs k) = m - k.val := by
      intro k
      have := combDist_iterate_par x (k.val + 1)
      show combDist (combPar (combPar^[k.val] x)) = _
      rw [← Function.iterate_succ_apply' combPar k.val x, this, hm]
      omega
    have hinj : Function.Injective vs := by
      intro k k' h
      have h1 := hdist k
      have h2 := hdist k'
      rw [h] at h1
      apply Fin.ext
      have := k.2
      have := k'.2
      omega
    let f : ∀ k : Fin m, Fin (G.deg (vs k)) → ℝ :=
      fun k => edgeInd G (vs k) (combPar (vs k)) (combPar^[k.val] x)
    have hf : ∀ k r, f k r ∈ Set.Icc (0 : ℝ) 1 := fun k r => edgeInd_mem G _ _ _ r
    have hH1 := hoeffding_coords G hpos hm0 vs hinj f hf u hu
    have hS : ∀ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)),
        (G.combLabel ρ x : ℝ) = 1 + ∑ k : Fin m, f k (ρ ⟨vs k, Set.notMem_empty _⟩) := by
      intro ρ
      rw [comb_label_eq_sum G ρ m hm]
      push_cast
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun k => (combInd G ρ (combPar^[k] x) : ℝ)) m]
      exact Finset.sum_congr rfl fun k _ => combInd_eq_edgeInd G ρ _
    -- the means: `|E h(x) - r/2| ≤ d/2`
    set E : ℝ := ∑ k : Fin m, ∫ r, f k r ∂(uniformLaw (G.deg (vs k))) with hEdef
    have hEbound : |1 + E - ((m : ℝ) + 1) / 2| ≤ (d : ℝ) / 2 := comb_label_mean_bound hd G hG hH hx hm
    have hcd : (combDist x : ℝ) = (m : ℝ) + 1 := by rw [hm]; push_cast; ring
    refine (measure_mono ?_).trans (hH1.trans ?_)
    · intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      rw [hS ρ, hcd] at hρ
      have h4 : |1 + ∑ k : Fin m, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - ((m : ℝ) + 1) / 2| ≤
          |∑ k : Fin m, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - E| + |1 + E - ((m : ℝ) + 1) / 2| := by
        have : 1 + ∑ k : Fin m, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - ((m : ℝ) + 1) / 2 =
            (∑ k : Fin m, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - E) + (1 + E - ((m : ℝ) + 1) / 2) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    · apply ENNReal.ofReal_le_ofReal
      rw [hcd]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
      have : -2 * u ^ 2 / (m : ℝ) ≤ -2 * u ^ 2 / ((m : ℝ) + 1) := by
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hm0' (by linarith)
      exact this
end LabelConc

def DiamondGood {d : ℕ} (G : Digraph (Fin d → ℤ)) (c : ℝ) (n : ℕ) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) : Prop :=
  combBall d (2 * n - c * Real.sqrt (n * Real.log n)) ⊆ G.circuitRange ρ 0 n ∧
  G.circuitRange ρ 0 n ⊆ combBall d (2 * n + c * Real.sqrt (n * Real.log n)) ∧
  G.circuitTime ρ 0 n < ⊤ ∧
  |((G.circuitTime ρ 0 n).toNat : ℝ) - 2 ^ (2 * d + 1) / ((d + 1).factorial : ℝ) * (n : ℝ) ^ (d + 1)| ≤
    c * (n : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt (Real.log n)

lemma combDist_cast {d : ℕ} (x : Fin d → ℤ) : (combDist x : ℝ) = ((∑ j, |x j| : ℤ) : ℝ) := by
  unfold combDist
  have h : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

lemma mem_combBall_iff {d : ℕ} {x : Fin d → ℤ} {R : ℝ} : x ∈ combBall d R ↔ (combDist x : ℝ) ≤ R := by
  rw [combDist_cast]; rfl

lemma combBall_mono' {d : ℕ} {R R' : ℝ} (h : R ≤ R') : combBall d R ⊆ combBall d R' := fun x hx => by
  rw [mem_combBall_iff] at *; linarith

lemma label_zero {d : ℕ} (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) :
    G.combLabel ρ 0 = 0 := by simp [Digraph.combLabel]

lemma label_dist_le {d : ℕ} (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)))
    (n : ℕ) (b : ℝ) (hn : 2 ≤ n) (hbn : b ≤ n / 2)
    (H : ∀ x : Fin d → ℤ, x ≠ 0 → (combDist x : ℝ) ≤ 4 * n →
      |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2| ≤ b)
    (x : Fin d → ℤ) (hx : G.combLabel ρ x ≤ n) : combDist x ≤ 4 * n := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  set y := combPar^[combDist x - 4 * n] x with hy
  have hdy : combDist y = 4 * n := by rw [hy, combDist_iterate_par]; omega
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, combDist_zero] at hdy
    omega
  have hdesc : CombDesc y x := ⟨_, rfl⟩
  have h1 := combLabel_le_of_desc G ρ hdesc
  have h2 := H y hy0 (by rw [hdy]; norm_num)
  rw [hdy] at h2
  have h3 := (abs_le.1 h2).1
  push_cast at h3
  have h5 : (G.combLabel ρ x : ℝ) ≤ n := by exact_mod_cast hx
  have h4 : (G.combLabel ρ y : ℝ) ≤ G.combLabel ρ x := by exact_mod_cast h1
  have h6 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma diamond_core {d : ℕ} (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G)
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (n : ℕ) (b : ℝ) (hn : 2 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n / 2)
    (H : ∀ x : Fin d → ℤ, x ≠ 0 → (combDist x : ℝ) ≤ 4 * n →
      |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2| ≤ b)
    (hfin : ∀ R : ℝ, 0 ≤ R → (combBall d R).Finite) :
    {x | G.combLabel ρ x ≤ n}.Finite ∧
    (∀ k : ℕ, k ≤ n → G.circuitRange ρ 0 k = {x | G.combLabel ρ x ≤ k}) ∧
    (∀ k : ℕ, k ≤ n → (G.circuitRange ρ 0 k).Finite) ∧
    (∀ k : ℕ, k ≤ n → combBall d (2 * k - 2 * b) ⊆ G.circuitRange ρ 0 k ∧
      G.circuitRange ρ 0 k ⊆ combBall d (2 * k + 2 * b)) ∧
    G.circuitTime ρ 0 n = ((2 * ∑ k ∈ Finset.Icc 1 n, ((G.circuitRange ρ 0 k).ncard - 1) : ℕ) : ℕ∞) := by
  have hF : {x | G.combLabel ρ x ≤ n}.Finite := by
    refine (hfin (4 * n) (by positivity)).subset fun x hx => ?_
    rw [mem_combBall_iff]
    exact_mod_cast label_dist_le G ρ n b hn hbn H x hx
  obtain ⟨-, hR, -, hT⟩ := comb_circuits G hG ρ n hF
  have hincl : ∀ k : ℕ, k ≤ n → combBall d (2 * k - 2 * b) ⊆ G.circuitRange ρ 0 k ∧
      G.circuitRange ρ 0 k ⊆ combBall d (2 * k + 2 * b) := by
    intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    rw [hR k hk]
    constructor
    · intro x hx
      rw [mem_combBall_iff] at hx
      show G.combLabel ρ x ≤ k
      by_cases hx0 : x = 0
      · rw [hx0, label_zero]; omega
      · have h := (abs_le.1 (H x hx0 (by linarith))).2
        have : (G.combLabel ρ x : ℝ) ≤ k := by linarith
        exact_mod_cast this
    · intro x hx
      have hx' : G.combLabel ρ x ≤ k := hx
      have hxn : G.combLabel ρ x ≤ n := hx'.trans hk
      have hd4 := label_dist_le G ρ n b hn hbn H x hxn
      rw [mem_combBall_iff]
      by_cases hx0 : x = 0
      · rw [hx0, combDist_zero]; push_cast; linarith
      · have h := (abs_le.1 (H x hx0 (by exact_mod_cast hd4))).1
        have : (G.combLabel ρ x : ℝ) ≤ k := by exact_mod_cast hx'
        linarith
  have hfinR : ∀ k : ℕ, k ≤ n → (G.circuitRange ρ 0 k).Finite := fun k hk =>
    (hfin (2 * k + 2 * b) (by positivity)).subset (hincl k hk).2
  exact ⟨hF, hR, hfinR, hincl, hT⟩

lemma eventually_log_le (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log n ≤ ε * n := by
  have h := Real.isLittleO_log_id_atTop.def hε
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [id, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (by rw [abs_of_nonneg (Nat.cast_nonneg n)]))

lemma one_le_log_nat (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma one_le_sqrt_nlog (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.sqrt (n * Real.log n) := by
  have h1 := one_le_log_nat n hn
  have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.one_le_sqrt]
  nlinarith

lemma b_le_half (C₁ : ℝ) (hC : 0 < C₁) (d n : ℕ) (hlog : Real.log n ≤ 1 / (16 * C₁ ^ 2) * n)
    (hdn : 2 * d ≤ n) (hn : 3 ≤ n) : C₁ * Real.sqrt (n * Real.log n) + (d : ℝ) / 2 ≤ n / 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hdn' : 2 * (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hs : Real.sqrt (n * Real.log n) ≤ n / (4 * C₁) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have : (n / (4 * C₁)) ^ 2 = n * (1 / (16 * C₁ ^ 2) * n) := by field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog hn0.le
  have h2 : C₁ * Real.sqrt (n * Real.log n) ≤ C₁ * (n / (4 * C₁)) := mul_le_mul_of_nonneg_left hs hC.le
  have h3 : C₁ * (n / (4 * C₁)) = n / 4 := by field_simp
  linarith

lemma sqrt_prod_eq (d n : ℕ) :
    (n : ℝ) ^ d * Real.sqrt (n * Real.log n) = (n : ℝ) ^ ((d : ℝ) + 1 / 2) * Real.sqrt (Real.log n) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow, Real.rpow_add' (Nat.cast_nonneg n)
    (by positivity), Real.rpow_natCast]
  ring

theorem diamond_deterministic (d : ℕ) (hd : 2 ≤ d) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ (G : Digraph (Fin d → ℤ)), IsCombMechanism G → ∀ (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (n : ℕ),
      n0 ≤ n →
      (∀ x : Fin d → ℤ, x ≠ 0 → (combDist x : ℝ) ≤ 4 * n →
        |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2| ≤ C₁ * Real.sqrt (n * Real.log n) + (d : ℝ) / 2) →
      DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite := by
  obtain ⟨K, hK0, hK⟩ := comb_ball_card d (by omega)
  obtain ⟨M, hM, hMest⟩ := comb_time_estimate d hd K hK0 hK
  obtain ⟨N, hN⟩ := eventually_log_le (1 / (16 * C₁ ^ 2)) (by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨2 * (C₁ + d) + M * (C₁ + d), by positivity, max (max N 3) (2 * d), ?_, ?_⟩
  · have : 3 ≤ max (max N 3) (2 * d) := (le_max_right N 3).trans ((le_max_left _ _))
    omega
  intro G hG ρ n hn H
  have hn3 : 3 ≤ n := (((le_max_right N 3).trans (le_max_left _ _)).trans hn)
  have hnN : N ≤ n := (((le_max_left N 3).trans (le_max_left _ _)).trans hn)
  have hdn : 2 * d ≤ n := (le_max_right _ _).trans hn
  set b : ℝ := C₁ * Real.sqrt (n * Real.log n) + (d : ℝ) / 2 with hb
  have hs1 := one_le_sqrt_nlog n hn3
  have hs0 : (0 : ℝ) ≤ Real.sqrt (n * Real.log n) := Real.sqrt_nonneg _
  have hb1 : 1 ≤ b := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ C₁ * Real.sqrt (n * Real.log n) := by positivity
    linarith
  have hbn : b ≤ n / 2 := b_le_half C₁ hC₁ d n (hN n hnN) hdn hn3
  have hbs : b ≤ (C₁ + d) * Real.sqrt (n * Real.log n) := by
    rw [hb]; nlinarith
  have hfin : ∀ R : ℝ, 0 ≤ R → (combBall d R).Finite := fun R hR => (hK R hR).1
  obtain ⟨hF, hR, hfinR, hincl, hT⟩ := diamond_core G hG ρ n b (by omega) hb1 hbn H hfin
  have hcs : 2 * b ≤ (2 * (C₁ + d) + M * (C₁ + d)) * Real.sqrt (n * Real.log n) := by
    have : 0 ≤ M * (C₁ + d) * Real.sqrt (n * Real.log n) := by positivity
    nlinarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hF⟩
  · exact (combBall_mono' (by linarith)).trans (hincl n le_rfl).1
  · exact (hincl n le_rfl).2.trans (combBall_mono' (by linarith))
  · rw [hT]; exact ENat.coe_lt_top _
  · rw [hT, ENat.toNat_coe]
    have key := hMest n b (fun k => (G.circuitRange ρ 0 k).ncard) (by omega) hb1 hbn (by
      intro k hk1 hkn
      refine ⟨?_, ?_, ?_⟩
      · have h0 : (0 : Fin d → ℤ) ∈ G.circuitRange ρ 0 k := by
          rw [hR k hkn]; show G.combLabel ρ 0 ≤ k; rw [label_zero]; omega
        exact (Set.ncard_pos (hfinR k hkn)).2 ⟨0, h0⟩
      · exact Set.ncard_le_ncard (hincl k hkn).1 (hfinR k hkn)
      · exact Set.ncard_le_ncard (hincl k hkn).2 (hfin _ (by positivity)))
    refine key.trans ?_
    have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
    have := sqrt_prod_eq d n
    calc M * b * (n : ℝ) ^ d ≤ M * ((C₁ + d) * Real.sqrt (n * Real.log n)) * (n : ℝ) ^ d := by
          gcongr
      _ ≤ (2 * (C₁ + d) + M * (C₁ + d)) * ((n : ℝ) ^ d * Real.sqrt (n * Real.log n)) := by
          have : 0 ≤ (C₁ + d) * ((n : ℝ) ^ d * Real.sqrt (n * Real.log n)) := by positivity
          nlinarith
      _ = _ := by rw [this]; ring

lemma diamond_card (d : ℕ) (hd : 2 ≤ d) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 2 ≤ n → ∃ S : Finset (Fin d → ℤ),
      (∀ x : Fin d → ℤ, (combDist x : ℝ) ≤ 4 * n → x ∈ S) ∧ (S.card : ℝ) ≤ C' * (n : ℝ) ^ d := by
  obtain ⟨K, hK0, hK⟩ := comb_ball_card d (by omega)
  refine ⟨2 ^ d / (d.factorial : ℝ) * 4 ^ d + K * 5 ^ (d - 1) + 1, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨hfin, hb⟩ := hK (4 * n) (by positivity)
  refine ⟨hfin.toFinset, fun x hx => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    show ((∑ j, |x j| : ℤ) : ℝ) ≤ 4 * n
    rw [← combDist_cast]; exact hx
  · have hcard : (hfin.toFinset.card : ℝ) = ((combBall d (4 * n)).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
    rw [hcard]
    have h1 := (abs_le.mp hb).2
    have h2 : (4 * (n : ℝ) + 1) ^ (d - 1) ≤ 5 ^ (d - 1) * (n : ℝ) ^ d := by
      have : (4 * (n : ℝ) + 1) ≤ 5 * n := by linarith
      calc (4 * (n : ℝ) + 1) ^ (d - 1) ≤ (5 * n) ^ (d - 1) := pow_le_pow_left₀ (by positivity) this _
        _ = 5 ^ (d - 1) * (n : ℝ) ^ (d - 1) := mul_pow _ _ _
        _ ≤ 5 ^ (d - 1) * (n : ℝ) ^ d := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by positivity)
    have h3 : 2 ^ d / (d.factorial : ℝ) * (4 * (n : ℝ)) ^ d
        = 2 ^ d / (d.factorial : ℝ) * 4 ^ d * (n : ℝ) ^ d := by
      rw [mul_pow]; ring
    have hK2 : K * (4 * (n : ℝ) + 1) ^ (d - 1) ≤ K * 5 ^ (d - 1) * (n : ℝ) ^ d := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK0
    have : 0 < (n : ℝ) ^ d := by positivity
    nlinarith

lemma diamond_exp (a : ℝ) (ha : 0 < a) (d n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD1 : 1 ≤ D)
    (hD : D ≤ 4 * n) :
    Real.exp (-2 * (Real.sqrt (2 * (a + d)) * Real.sqrt (n * Real.log n)) ^ 2 / D)
      ≤ (n : ℝ) ^ (-(a + d)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Real.rpow_def_of_pos hn0, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  apply Real.exp_le_exp.mpr
  have hD0 : 0 < D := by linarith
  have key : 2 * (a + d) * (n * Real.log n) * 2 / (4 * n) = (a + d) * Real.log n := by
    field_simp; ring
  have hnn : 0 ≤ 2 * (a + d) * (n * Real.log n) * 2 := by positivity
  have : 2 * (a + d) * (n * Real.log n) * 2 / (4 * n) ≤
      2 * (a + d) * (n * Real.log n) * 2 / D :=
    div_le_div_of_nonneg_left hnn hD0 hD
  have e : -2 * (2 * (a + d) * (n * Real.log n)) / D
      = -(2 * (a + d) * (n * Real.log n) * 2 / D) := by ring
  rw [e]
  have e2 : Real.log n * -(a + d) = -((a + d) * Real.log n) := by ring
  rw [e2]
  linarith

theorem diamond_union (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∃ C₁ C : ℝ, 0 < C₁ ∧ 0 < C ∧ ∀ G : Digraph (Fin d → ℤ), LabelConc G → ∀ n : ℕ, 2 ≤ n →
      G.uniformRotorLaw {ρ | ∃ x : Fin d → ℤ, x ≠ 0 ∧ (combDist x : ℝ) ≤ 4 * n ∧
          C₁ * Real.sqrt (n * Real.log n) + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-a)) := by
  obtain ⟨C', hC', hcard⟩ := diamond_card d hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨Real.sqrt (2 * (a + d)), 2 * C', Real.sqrt_pos.mpr (by positivity), by positivity,
    fun G hG n hn => ?_⟩
  obtain ⟨S, hS, hSc⟩ := hcard n hn
  have hn0 : (0 : ℝ) < n := by positivity
  set u : ℝ := Real.sqrt (2 * (a + d)) * Real.sqrt (n * Real.log n) with hu
  have hu0 : 0 ≤ u := by positivity
  set T := S.filter (fun x => x ≠ 0 ∧ (combDist x : ℝ) ≤ 4 * n) with hT
  have hsub : {ρ | ∃ x : Fin d → ℤ, x ≠ 0 ∧ (combDist x : ℝ) ≤ 4 * n ∧
          u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|} ⊆
      ⋃ x ∈ T, {ρ | u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|} := by
    rintro ρ ⟨x, hx0, hx4, hxl⟩
    simp only [Set.mem_iUnion]
    exact ⟨x, by simp [hT, hS x hx4, hx0, hx4], hxl⟩
  have hterm : ∀ x ∈ T, G.uniformRotorLaw
      {ρ | u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|}
      ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-(a + d))) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hx0 : x ≠ 0 := hx'.2.1
    have hx4 : (combDist x : ℝ) ≤ 4 * n := hx'.2.2
    refine (hG x hx0 u hu0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hD1 : (1 : ℝ) ≤ combDist x := by
      have : 0 < combDist x := by
        unfold combDist
        have h1 : ∃ j, x j ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (funext h)
        obtain ⟨j, hj⟩ := h1
        have : 0 < |x j| := abs_pos.mpr hj
        have h2 : |x j| ≤ ∑ i, |x i| :=
          Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        omega
      exact_mod_cast this
    have := diamond_exp a ha d n hn (combDist x : ℝ) hD1 hx4
    linarith
  calc G.uniformRotorLaw _ ≤ G.uniformRotorLaw (⋃ x ∈ T, {ρ | u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|}) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ T, G.uniformRotorLaw {ρ | u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ T, ENNReal.ofReal (2 * (n : ℝ) ^ (-(a + d))) := Finset.sum_le_sum hterm
    _ = (T.card : ENNReal) * ENNReal.ofReal (2 * (n : ℝ) ^ (-(a + d))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((T.card : ℝ) * (2 * (n : ℝ) ^ (-(a + d)))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * C' * (n : ℝ) ^ (-a)) := by
        apply ENNReal.ofReal_le_ofReal
        have hTS : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le _ _
        have hp : (n : ℝ) ^ d * (n : ℝ) ^ (-(a + d)) = (n : ℝ) ^ (-a) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; congr 1; ring
        have hq : 0 < (n : ℝ) ^ (-(a + d)) := Real.rpow_pos_of_pos hn0 _
        calc (T.card : ℝ) * (2 * (n : ℝ) ^ (-(a + d))) ≤ (C' * (n : ℝ) ^ d) * (2 * (n : ℝ) ^ (-(a + d))) := by
              apply mul_le_mul_of_nonneg_right (hTS.trans hSc) (by positivity)
          _ = 2 * C' * ((n : ℝ) ^ d * (n : ℝ) ^ (-(a + d))) := by ring
          _ = 2 * C' * (n : ℝ) ^ (-a) := by rw [hp]

theorem ae_eventually_good {d : ℕ} (G : Digraph (Fin d → ℤ)) (c C : ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → G.uniformRotorLaw {ρ | ¬ (DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite)} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-2 : ℝ))) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite := by
  classical
  let s : ℕ → Set (G.RotorConfig (∅ : Set (Fin d → ℤ))) := fun n =>
    if 2 ≤ n then {ρ | ¬ (DiamondGood G c n ρ ∧ {x : Fin d → ℤ | G.combLabel ρ x ≤ n}.Finite)} else ∅
  have hs : ∀ n, G.uniformRotorLaw (s n) ≤ ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-2 : ℝ)) := by
    intro n
    by_cases hn : 2 ≤ n
    · simp only [s, if_pos hn]
      refine (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp [s, hn]
  have hsum : Summable (fun n : ℕ => max C 0 * (n : ℝ) ^ (-2 : ℝ)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left _
  have hfin : (∑' n, G.uniformRotorLaw (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-2 : ℝ))) ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ρ hρ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hρ
  refine ⟨max N 2, fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  simp only [s, if_pos h2, Set.mem_setOf_eq, not_not] at h1
  exact h1

theorem circuitTime_lt_top_of_ge {V : Type*} [DecidableEq V] (G : Digraph V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) {n m : ℕ} (hnm : n ≤ m)
    (hm : G.circuitTime ρ o m < ⊤) : G.circuitTime ρ o n < ⊤ := by
  classical
  have hex : ∃ t, G.IsCircuitEnd ρ o m t := by
    by_contra hne
    simp only [Digraph.circuitTime, dif_neg hne] at hm
    exact lt_irrefl _ hm
  obtain ⟨t, ht1, ht2⟩ := hex
  have hex' : ∃ t, G.IsCircuitEnd ρ o n t :=
    ⟨t, ht1, le_trans (Nat.mul_le_mul_right _ hnm) ht2⟩
  simp only [Digraph.circuitTime, dif_pos hex']
  exact ENat.coe_lt_top _

/-- Data about two consecutive circuit times of the comb. -/
theorem comb_circuit_step {d : ℕ} (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G)
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (hF : ∀ n : ℕ, {x | G.combLabel ρ x ≤ n}.Finite) (n : ℕ) :
    ∃ a b : ℕ, G.circuitTime ρ 0 n = a ∧ G.circuitTime ρ 0 (n + 1) = b ∧ a < b ∧
      G.circuitRange ρ 0 n = {x | G.combLabel ρ x ≤ n} ∧
      G.circuitRange ρ 0 (n + 1) = {x | G.combLabel ρ x ≤ n + 1} ∧
      ∀ s, s ≤ b → G.combLabel ρ (G.rotorWalk ρ 0 s) ≤ n + 1 := by
  obtain ⟨b, hb, -, -, -, hA1, hsum1, hvis⟩ := comb_circuits_aux G ρ hG (n + 1) (hF (n + 1)) (n + 1) le_rfl
  obtain ⟨a, ha, -, -, -, hA0, hsum0, -⟩ := comb_circuits_aux G ρ hG (n + 1) (hF (n + 1)) n (Nat.le_succ n)
  refine ⟨a, b, ha, hb, ?_, hA0, hA1, hvis⟩
  rw [hsum1, hsum0, Finset.sum_Icc_succ_top (by omega)]
  have h2 : 2 ≤ {x | G.combLabel ρ x ≤ n + 1}.ncard := by
    let e : Fin d → ℤ := Pi.single ⟨0, by omega⟩ 1
    have he : e ≠ 0 := by
      intro h
      have := congrFun h ⟨0, by omega⟩
      simp [e] at this
    have hpar : combPar e = 0 := by
      obtain ⟨j, hj, hp⟩ := combPar_spec he
      have hji : j = ⟨0, by omega⟩ := by
        by_contra hne
        exact hj (by simp [e, hne])
      subst hji
      rw [hp]
      funext k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk; simp [e]
      · simp [e, hk]
    have h1 : G.combLabel ρ e = 1 := combLabel_of_par_eq_zero G ρ he hpar
    have hsub : ({0, e} : Set (Fin d → ℤ)) ⊆ {x | G.combLabel ρ x ≤ n + 1} := by
      intro x hx
      rcases hx with rfl | rfl
      · simp [Digraph.combLabel]
      · simp only [Set.mem_setOf_eq, h1]; omega
    have := Set.ncard_le_ncard hsub (hF (n + 1))
    rwa [Set.ncard_pair he.symm] at this
  omega

theorem comb_range_sandwich {d : ℕ} (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G)
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (hF : ∀ n : ℕ, {x | G.combLabel ρ x ≤ n}.Finite) :
    (∀ n : ℕ, (G.circuitTime ρ 0 n).toNat < (G.circuitTime ρ 0 (n + 1)).toNat) ∧
    ∀ n t : ℕ, (G.circuitTime ρ 0 n).toNat ≤ t → t < (G.circuitTime ρ 0 (n + 1)).toNat →
      (G.circuitRange ρ 0 n).ncard ≤ (G.rotorRange ρ 0 t).ncard ∧
      (G.rotorRange ρ 0 t).ncard ≤ (G.circuitRange ρ 0 (n + 1)).ncard := by
  refine ⟨fun n => ?_, fun n t h1 h2 => ?_⟩
  · obtain ⟨a, b, ha, hb, hab, -⟩ := comb_circuit_step hd G hG ρ hF n
    rw [ha, hb, ENat.toNat_coe, ENat.toNat_coe]
    exact hab
  · obtain ⟨a, b, ha, hb, hab, hA0, hA1, hvis⟩ := comb_circuit_step hd G hG ρ hF n
    rw [ha, ENat.toNat_coe] at h1
    rw [hb, ENat.toNat_coe] at h2
    have hsub2 : G.rotorRange ρ 0 t ⊆ G.circuitRange ρ 0 (n + 1) := by
      rintro x ⟨s, hs, rfl⟩
      rw [hA1]
      exact hvis s (by omega)
    have hfin2 : (G.circuitRange ρ 0 (n + 1)).Finite := by
      rw [hA1]; exact hF (n + 1)
    have hfin1 : (G.rotorRange ρ 0 t).Finite := hfin2.subset hsub2
    refine ⟨?_, Set.ncard_le_ncard hsub2 hfin2⟩
    have hsub1 : G.circuitRange ρ 0 n ⊆ G.rotorRange ρ 0 t := by
      intro x hx
      cases n with
      | zero =>
        have : x = 0 := hx
        exact ⟨0, Nat.zero_le _, by subst this; rfl⟩
      | succ m =>
        obtain ⟨r, -, hr, rfl⟩ := hx
        rw [ha] at hr
        exact ⟨r, (by exact_mod_cast hr : r ≤ a).trans h1, rfl⟩
    exact Set.ncard_le_ncard hsub1 hfin1

end LaplacianGrowth
