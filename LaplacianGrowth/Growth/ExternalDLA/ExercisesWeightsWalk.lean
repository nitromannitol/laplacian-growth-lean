import LaplacianGrowth.Growth.ExternalDLA.ExercisesWeightsPaths
import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Walk.Markov

/-!
# Simple random walk on `ℤ` and the central binomial weights (`x.central-binomial-weights`)

`chapter-solutions.tex` at `65beea4`, solution of `x.central-binomial-weights` (lines 3718-3746). Simple random walk
`(S_m)` on `ℤ` from `0` is `(zd 1).walkPath 0` under `driverLaw`; `b_k = 4^{-k} C(2k, k)` is `Polya.bm k`.

* FILL (used silently in "of the `4^ℓ` paths", line 3731): the first `k` steps are `k` independent fair signs (`bit`,
  `walk_coord`), so an event of the first `k` steps has probability `#paths / 2^k` (`driverLaw_bits`): the count of the
  solution's part (a) as a probability.
* (a), lines 3720-3731: `P{S_m ≠ 0 for 1 ≤ m ≤ 2ℓ} = C(2ℓ, ℓ)/4^ℓ = b_ℓ` (`nonzero_prob`, from
  `WeightsPaths.card_nonzero`).
* (b), lines 3733-3745: `P{T = 2j - 2} = P{S_{2j-2} = 0} b_{n-j} = b_{j-1} b_{n-j}` by the Markov property at time
  `2j - 2` (`lastZero_prob`), and the events `{T = 2j - 2}` partition the space (`sum_bm_mul_bm`).
-/

open MeasureTheory Finset Classical
open scoped ENNReal

namespace LaplacianGrowth.WeightsWalk

open LaplacianGrowth.Digraph LaplacianGrowth.WeightsPaths

/-- The sign of the step selected by the instruction `u`: up (`true`) when `⌊2u⌋₊ = 0` (FILL: probability = number
of paths / `4^ℓ`, line 3731). -/
noncomputable def bit (u : ℝ) : Bool := decide (⌊(2 : ℝ) * u⌋₊ = 0)

/-- One step of the walk on `ℤ`: the coordinate moves by `±1` according to `bit u`. -/
theorem stepTo_zd_one (x : Fin 1 → ℤ) (u : ℝ) : ((zd 1).stepTo x u) 0 = x 0 + stepZ (bit u) := by
  have h : 0 < (zd 1).deg x := show 0 < 2 * 1 by norm_num
  rw [walk1_stepTo_eq (zd 1) x h u]
  have hk : ((zd 1).stepIndex x h u).val = min ⌊(2 : ℝ) * u⌋₊ 1 := by
    show min ⌊(((2 * 1 : ℕ)) : ℝ) * u⌋₊ (2 * 1 - 1) = _
    norm_num
  by_cases h0 : ⌊(2 : ℝ) * u⌋₊ = 0
  · have hv : ((zd 1).stepIndex x h u).val = 0 := by rw [hk, h0]; rfl
    rw [show (zd 1).stepIndex x h u = ⟨0, h⟩ from Fin.ext hv, zdAux_head_lt x 0 h (by norm_num)]
    simp [bit, h0, stepZ]
  · have hv : ((zd 1).stepIndex x h u).val = 1 := by rw [hk]; omega
    rw [show (zd 1).stepIndex x h u = ⟨1, show 1 < 2 * 1 by norm_num⟩ from Fin.ext hv,
      zdAux_head_ge x 1 _ (by norm_num)]
    simp [bit, h0, stepZ, sub_eq_add_neg]

/-- `S_m` is the sum of the first `m` signs. -/
theorem walk_coord (ω : ℕ → ℝ) (k : ℕ) : ∀ m, m ≤ k →
    ((zd 1).walkPath 0 ω m) 0 = ps (fun i : Fin k => bit (ω i)) m := by
  intro m
  induction m with
  | zero => intro _; simp [ps_zero, Digraph.walkPath]
  | succ m ih =>
    intro hm
    show ((zd 1).stepTo ((zd 1).walkPath 0 ω m) (ω m)) 0 = _
    rw [stepTo_zd_one, ih (by omega), ps_succ]
    simp [WeightsPaths.ext, show m < k by omega]

theorem walk_eq_zero_iff (y : Fin 1 → ℤ) : y = 0 ↔ y 0 = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h⟩

/-- `S_m + m` is even. -/
theorem even_walk_add (ω : ℕ → ℝ) : ∀ m : ℕ, Even (((zd 1).walkPath 0 ω m) 0 + m) := by
  intro m
  induction m with
  | zero => simp [Digraph.walkPath]
  | succ m ih =>
    show Even (((zd 1).stepTo ((zd 1).walkPath 0 ω m) (ω m)) 0 + ((m + 1 : ℕ) : ℤ))
    rw [stepTo_zd_one]
    obtain ⟨c, hc⟩ := ih
    cases bit (ω m)
    · exact ⟨c, by simp only [stepZ]; push_cast; linarith⟩
    · exact ⟨c + 1, by simp only [stepZ]; push_cast; linarith⟩

/-- The walk is at `0` only at even times (line 3734). -/
theorem even_of_walk_eq_zero (ω : ℕ → ℝ) (m : ℕ) (h : (zd 1).walkPath 0 ω m = 0) : Even m := by
  have := even_walk_add ω m
  rw [(walk_eq_zero_iff _).1 h, zero_add] at this
  exact_mod_cast this

/-! ### The first `k` signs are independent fair signs -/

theorem setOf_bit_true : {u : ℝ | bit u = true} = Set.Iio (1 / 2) := by
  ext u
  simp only [bit, decide_eq_true_eq, Set.mem_setOf_eq, Set.mem_Iio, Nat.floor_eq_zero]
  constructor <;> intro h <;> linarith

theorem setOf_bit_eq_neg : {u : ℝ | bit u = false} = Set.Ici (1 / 2) := by
  ext u
  simp only [bit, decide_eq_false_iff_not, Set.mem_setOf_eq, Set.mem_Ici, Nat.floor_eq_zero, not_lt]
  constructor <;> intro h <;> linarith

theorem stepLaw_Iio_half : stepLaw (Set.Iio (1 / 2)) = 2⁻¹ := by
  rw [stepLaw, Measure.restrict_apply measurableSet_Iio]
  have he : Set.Iio (1 / 2 : ℝ) ∩ Set.Ico 0 1 = Set.Ico 0 (1 / 2) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [he, Real.volume_Ico, sub_zero, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem stepLaw_bit (b : Bool) : stepLaw {u : ℝ | bit u = b} = 2⁻¹ := by
  cases b
  · rw [setOf_bit_eq_neg, ← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, stepLaw_Iio_half,
      ENNReal.one_sub_inv_two]
  · rw [setOf_bit_true, stepLaw_Iio_half]

theorem measurableSet_bit (b : Bool) : MeasurableSet {u : ℝ | bit u = b} := by
  cases b
  · rw [setOf_bit_eq_neg]; exact measurableSet_Ici
  · rw [setOf_bit_true]; exact measurableSet_Iio

/-- One sequence of `k` signs has probability `2^{-k}` (FILL: probability = number of paths / `4^ℓ`, line 3731). -/
theorem driverLaw_bits_eq (k : ℕ) (β : Fin k → Bool) :
    driverLaw {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) = β} = (2⁻¹ : ℝ≥0∞) ^ k := by
  let t : ℕ → Set ℝ := fun i => if h : i < k then {u | bit u = β ⟨i, h⟩} else Set.univ
  have hset : {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) = β} = Set.pi (range k : Set ℕ) t := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, mem_coe, mem_range, t]
    constructor
    · intro h i hi
      rw [dif_pos hi]
      exact congrFun h ⟨i, hi⟩
    · intro h
      funext i
      have := h i i.isLt
      rw [dif_pos i.isLt] at this
      exact this
  have ht : ∀ i ∈ range k, MeasurableSet (t i) := by
    intro i _
    simp only [t]
    split_ifs
    · exact measurableSet_bit _
    · exact MeasurableSet.univ
  rw [hset, driverLaw, Measure.infinitePi_pi (μ := fun _ : ℕ => stepLaw) ht]
  rw [prod_congr rfl fun i hi => by
    simp only [t, dif_pos (mem_range.1 hi)]
    exact stepLaw_bit _, prod_const, card_range]

/-- FILL (probability = number of paths / `4^ℓ`, used silently at line 3731): an event of the first `k` signs has
probability `#A / 2^k`. -/
theorem driverLaw_bits (k : ℕ) (A : Finset (Fin k → Bool)) :
    driverLaw {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) ∈ A} = A.card * (2⁻¹ : ℝ≥0∞) ^ k := by
  have hset : {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) ∈ A} =
      ⋃ β ∈ A, {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) = β} := by
    ext ω
    simp
  have hm : ∀ β ∈ A, MeasurableSet {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) = β} := by
    intro β _
    have : {ω : ℕ → ℝ | (fun i : Fin k => bit (ω i)) = β} = ⋂ i : Fin k, {ω | bit (ω i) = β i} := by
      ext ω
      simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply (i : ℕ) : Measurable fun ω : ℕ → ℝ => ω i) (measurableSet_bit (β i))
  rw [hset, measure_biUnion_finset (fun β _ β' _ hne => Set.disjoint_left.2 fun ω h h' => hne (h.symm.trans h')) hm,
    sum_congr rfl fun β _ => driverLaw_bits_eq k β, sum_const, nsmul_eq_mul]

/-! ### Part (a) -/

/-- Part (a) (lines 3720-3731): `P{S_m ≠ 0 for 1 ≤ m ≤ 2ℓ} = b_ℓ`. -/
theorem nonzero_prob (ℓ : ℕ) :
    (driverLaw {ω | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * ℓ → (zd 1).walkPath 0 ω m ≠ 0}).toReal = Polya.bm ℓ := by
  cases ℓ with
  | zero =>
    have he : {ω : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * 0 → (zd 1).walkPath 0 ω m ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun ω m hm1 hm => absurd hm (by omega)
    rw [he, measure_univ]
    simp [Polya.bm]
  | succ l =>
    have hk : 2 * (l + 1) = 2 * l + 1 + 1 := by ring
    have hset : {ω : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (l + 1) → (zd 1).walkPath 0 ω m ≠ 0} =
        {ω : ℕ → ℝ | (fun i : Fin (2 * l + 1 + 1) => bit (ω i)) ∈
          univ.filter fun β : Fin (2 * l + 1 + 1) → Bool => ∀ m, 1 ≤ m → m ≤ 2 * l + 1 + 1 → ps β m ≠ 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, mem_filter, mem_univ, true_and]
      rw [hk]
      refine forall_congr' fun m => imp_congr_right fun _ => imp_congr_right fun hm => ?_
      rw [Ne, walk_eq_zero_iff, walk_coord ω _ m hm]
    rw [hset, driverLaw_bits, card_nonzero, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat, Polya.bm, inv_pow, ← div_eq_mul_inv,
      show 2 * l + 1 + 1 = 2 * (l + 1) by ring, pow_mul]
    norm_num

/-! ### Part (b) -/

/-- Part (b) (lines 3734-3741): `P{T = 2j - 2} = P{S_{2j-2} = 0} b_{n-j} = b_{j-1} b_{n-j}`, by the Markov property at
time `2j - 2` and part (a). -/
theorem lastZero_prob (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (driverLaw {ω | (zd 1).walkPath 0 ω (2 * j - 2) = 0 ∧
        ∀ m : ℕ, 2 * j - 2 < m → m ≤ 2 * n - 2 → (zd 1).walkPath 0 ω m ≠ 0}).toReal =
      Polya.bm (j - 1) * Polya.bm (n - j) := by
  have hset : {ω | (zd 1).walkPath 0 ω (2 * j - 2) = 0 ∧
      ∀ m : ℕ, 2 * j - 2 < m → m ≤ 2 * n - 2 → (zd 1).walkPath 0 ω m ≠ 0} =
        {ω | (zd 1).walkPath 0 ω (2 * j - 2) = 0} ∩ shiftDrivers (2 * j - 2) ⁻¹'
          {ω | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (n - j) → (zd 1).walkPath 0 ω m ≠ 0} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    refine and_congr_right fun h0 => ⟨fun h m hm1 hm => ?_, fun h m hm1 hm => ?_⟩
    · have e := (zd 1).walkPath_add 0 ω (2 * j - 2) m
      rw [h0] at e
      rw [← e]
      exact h (2 * j - 2 + m) (by omega) (by omega)
    · obtain ⟨m', rfl⟩ : ∃ m', m = 2 * j - 2 + m' := ⟨m - (2 * j - 2), by omega⟩
      have e := (zd 1).walkPath_add 0 ω (2 * j - 2) m'
      rw [h0] at e
      rw [e]
      exact h m' (by omega) (by omega)
  have hA : MeasurableSet[driverSigma (2 * j - 2)] {ω : ℕ → ℝ | (zd 1).walkPath 0 ω (2 * j - 2) = 0} :=
    measurable_walkPath_driverSigma (zd 1) 0 (2 * j - 2) (measurableSet_singleton 0)
  have hB : MeasurableSet {ω : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (n - j) → (zd 1).walkPath 0 ω m ≠ 0} := by
    have : {ω : ℕ → ℝ | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * (n - j) → (zd 1).walkPath 0 ω m ≠ 0} =
        ⋂ m ∈ (Icc 1 (2 * (n - j)) : Set ℕ), (fun ω => (zd 1).walkPath 0 ω m) ⁻¹' {0}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter, mem_coe, mem_Icc, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun h m hm => h m hm.1 hm.2, fun h m h1 h2 => h m ⟨h1, h2⟩⟩
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      measurable_walkPath_apply (zd 1) 0 m (measurableSet_singleton 0).compl
  have hAval : driverLaw {ω : ℕ → ℝ | (zd 1).walkPath 0 ω (2 * j - 2) = 0} = ENNReal.ofReal (Polya.bm (j - 1)) := by
    have := Polya.pj_zd_one (2 * j - 2) 0 0
    simp only [Pi.zero_apply, sub_zero] at this
    rw [show 2 * j - 2 = 2 * (j - 1) by omega, Polya.q_two_mul_zero] at this
    rw [show 2 * j - 2 = 2 * (j - 1) by omega]
    exact this
  rw [hset, driverLaw_inter_preimage_shiftDrivers _ _ hA _ hB, ENNReal.toReal_mul, hAval, nonzero_prob,
    ENNReal.toReal_ofReal (by unfold Polya.bm; positivity)]

/-- Lines 3744-3745: the events `{T = 2j - 2}`, `1 ≤ j ≤ n`, partition the space, so `∑_j b_{j-1} b_{n-j} = 1`. -/
theorem sum_bm_mul_bm (n : ℕ) (hn : 1 ≤ n) : ∑ j ∈ Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) = 1 := by
  let E : ℕ → Set (ℕ → ℝ) := fun j => {ω | (zd 1).walkPath 0 ω (2 * j - 2) = 0 ∧
    ∀ m : ℕ, 2 * j - 2 < m → m ≤ 2 * n - 2 → (zd 1).walkPath 0 ω m ≠ 0}
  have hE : ∀ j ∈ Icc 1 n, MeasurableSet (E j) := by
    intro j _
    have : E j = (fun ω => (zd 1).walkPath 0 ω (2 * j - 2)) ⁻¹' {0} ∩
        ⋂ m ∈ (Ioc (2 * j - 2) (2 * n - 2) : Set ℕ), (fun ω => (zd 1).walkPath 0 ω m) ⁻¹' {0}ᶜ := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        mem_coe, mem_Ioc, Set.mem_compl_iff]
      exact and_congr_right fun _ => ⟨fun h m hm => h m hm.1 hm.2, fun h m h1 h2 => h m ⟨h1, h2⟩⟩
    rw [this]
    exact (measurable_walkPath_apply (zd 1) 0 _ (measurableSet_singleton 0)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun m _ =>
        measurable_walkPath_apply (zd 1) 0 m (measurableSet_singleton 0).compl)
  have hdisj : (↑(Icc 1 n) : Set ℕ).PairwiseDisjoint E := by
    intro j hj j' hj' hne
    refine Set.disjoint_left.2 fun ω h h' => ?_
    simp only [mem_coe, mem_Icc] at hj hj'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h.2 (2 * j' - 2) (by omega) (by omega) h'.1
    · exact h'.2 (2 * j - 2) (by omega) (by omega) h.1
  have hcover : (⋃ j ∈ Icc 1 n, E j) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    set T := Nat.findGreatest (fun m => (zd 1).walkPath 0 ω m = 0) (2 * n - 2)
    have hT0 : (zd 1).walkPath 0 ω T = 0 := Nat.findGreatest_spec (P := fun m => (zd 1).walkPath 0 ω m = 0)
      (Nat.zero_le _) rfl
    have hTle : T ≤ 2 * n - 2 := Nat.findGreatest_le _
    obtain ⟨c, hc⟩ := even_of_walk_eq_zero ω T hT0
    simp only [Set.mem_iUnion, mem_Icc]
    refine ⟨c + 1, ⟨by omega, by omega⟩, ?_, fun m hm1 hm2 hz => ?_⟩
    · rw [show 2 * (c + 1) - 2 = T by omega]
      exact hT0
    · exact Nat.findGreatest_is_greatest (show T < m by omega) hm2 hz
  have h := measure_biUnion_finset hdisj hE (μ := driverLaw)
  rw [hcover, measure_univ] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), ENNReal.toReal_one] at h'
  rw [h']
  exact sum_congr rfl fun j hj => (lastZero_prob n j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).symm

end LaplacianGrowth.WeightsWalk
