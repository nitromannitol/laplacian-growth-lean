import LaplacianGrowth.Potential.ReflectionCoupling
import LaplacianGrowth.Potential.SlicedBall

/-!
# `l.reflectioncoupling` (`chapter-discrete-potential-theory.tex`, lines 1806-1826 and 1883-1906): the coupling before the meeting time

Invariants of the reflection coupling (book lines 1792-1802): until the walks meet, `Y_t - X_t = m 𝐞_i` with `m` odd and positive, and the sum of the `i`th coordinates
stays `2 x_i + 1`.

The proof of the bound (book lines 1883-1906): before the walks meet the first walk stays in `{z_i ≤ x_i}` and
`|Y - x| ≤ |X - x| + 1` (1886-1890); exiting `𝔹(x, R)` before the meeting forces the first walk to exit `𝔹(x, R - 1)`
before leaving the half-space (1892-1894); the probability of this event is the same for lazy and simple random walk
(1894-1895, an equality, `lazy_E_eq_simple`, FILL by the exit distribution of `l.exitharmonic`), and `l.slicedball`
bounds it (1896-1904). Book `65beea4`.
-/

namespace LaplacianGrowth.PolynomialGrowth

variable {d : ℕ}

theorem unitVec_eq_single (i : Fin d) : unitVec d i.val = Pi.single i 1 := by
  funext l
  by_cases h : l = i
  · subst h; simp [unitVec]
  · have : l.val ≠ i.val := fun h' => h (Fin.ext h')
    simp [unitVec, h, this]

theorem unitVec_apply_of_ne (j : ℕ) (i : Fin d) (h : j ≠ i.val) : unitVec d j i = 0 := by
  simp [unitVec, Ne.symm h]

/-- The invariant of the reflection coupling for the pair of positions `p`, started at `x` and `x + 𝐞_i`. -/
def CouplingInv (x : Fin d → ℤ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  p.1 = p.2 ∨ ∃ m : ℤ, 1 ≤ m ∧ Odd m ∧ p.2 = p.1 + m • (Pi.single i 1 : Fin d → ℤ) ∧ p.1 i + p.2 i = 2 * x i + 1

theorem couplingInv_zero (x : Fin d → ℤ) (i : Fin d) : CouplingInv x i (x, x + unitVec d i.val) := by
  right
  refine ⟨1, le_rfl, odd_one, ?_, ?_⟩
  · rw [unitVec_eq_single]; simp
  · rw [unitVec_eq_single]; simp; ring

/-- The step of the coupling with the draw `(j, c)` as parameters. -/
noncomputable def stepAux (d : ℕ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j c : ℕ) : (Fin d → ℤ) × (Fin d → ℤ) :=
  let e := unitVec d j
  let s : Fin d → ℤ := if c = 0 then e else if c = 1 then -e else 0
  if p.1 = p.2 ∨ j ≠ i.val then (p.1 + s, p.2 + s)
  else if 1 < p.2 i - p.1 i then (p.1 + s, p.2 - s)
  else if c = 0 then (p.1 + e, p.2) else if c = 1 then (p.1, p.2 - e) else if c = 2 then (p.1 - e, p.2 + e) else p

theorem couplingInv_stepAux (x : Fin d → ℤ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j c : ℕ)
    (h : CouplingInv x i p) : CouplingInv x i (stepAux d i p j c) := by
  unfold stepAux
  by_cases hA : p.1 = p.2 ∨ j ≠ i.val
  · rw [if_pos hA]
    rcases hA with h12 | hji
    · left; simp [h12]
    · rcases h with h12 | ⟨m, hm1, hmo, hp2, hsum⟩
      · left; simp [h12]
      · right
        have hs : (if c = 0 then unitVec d j else if c = 1 then -unitVec d j else 0) i = 0 := by
          have : unitVec d j i = 0 := unitVec_apply_of_ne j i hji
          split_ifs <;> simp [this]
        refine ⟨m, hm1, hmo, ?_, ?_⟩
        · simp only [hp2]; abel
        · simp only [Pi.add_apply, hs, add_zero]; exact hsum
  · rw [if_neg hA]
    push Not at hA
    obtain ⟨h12, hji⟩ := hA
    have he : unitVec d j = Pi.single i 1 := by rw [hji, unitVec_eq_single]
    rcases h with h | ⟨m, hm1, hmo, hp2, hsum⟩
    · exact absurd h h12
    have hdiff : p.2 i - p.1 i = m := by simp [hp2]
    by_cases hB : 1 < p.2 i - p.1 i
    · rw [if_pos hB]
      have hm3 : 3 ≤ m := by
        obtain ⟨k, hk⟩ := hmo
        omega
      right
      have hsi : (if c = 0 then unitVec d j else if c = 1 then -unitVec d j else 0) =
          ((if c = 0 then (1 : ℤ) else if c = 1 then -1 else 0) • Pi.single i 1 : Fin d → ℤ) := by
        rw [he]; split_ifs <;> simp
      rw [hsi]
      set k : ℤ := if c = 0 then 1 else if c = 1 then -1 else 0 with hk
      have hk1 : k ≤ 1 := by rw [hk]; split_ifs <;> norm_num
      have hk2 : -1 ≤ k := by rw [hk]; split_ifs <;> norm_num
      refine ⟨m - 2 * k, by omega, ?_, ?_, ?_⟩
      · obtain ⟨q, hq⟩ := hmo
        exact ⟨q - k, by omega⟩
      · simp only [hp2]
        ext l
        by_cases hl : l = i
        · subst hl; simp; ring
        · simp [hl]
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
    · rw [if_neg hB]
      have hm : m = 1 := by omega
      subst hm
      have hp2' : p.2 = p.1 + unitVec d j := by rw [hp2, he]; simp
      by_cases h0 : c = 0
      · rw [if_pos h0]; left; simp [hp2']
      by_cases h1 : c = 1
      · rw [if_neg h0, if_pos h1]; left; simp [hp2']
      by_cases h2 : c = 2
      · rw [if_neg h0, if_neg h1, if_pos h2]
        right
        refine ⟨3, by norm_num, ⟨1, by norm_num⟩, ?_, ?_⟩
        · rw [hp2', he]; ext l
          by_cases hl : l = i
          · subst hl; simp; ring
          · simp [hl]
        · rw [hp2', he]; simp; linarith
      · rw [if_neg h0, if_neg h1, if_neg h2]
        right
        exact ⟨1, le_rfl, odd_one, hp2, hsum⟩

theorem couplingInv_step (x : Fin d → ℤ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (u : ℝ)
    (h : CouplingInv x i p) : CouplingInv x i (reflectStep d i p u) :=
  couplingInv_stepAux x i p _ _ h

theorem couplingInv_path (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) (n : ℕ) : CouplingInv x i (reflectPath d x i ω n) := by
  induction n with
  | zero => exact couplingInv_zero x i
  | succ n ih => exact couplingInv_step x i _ _ ih

/-- Before the walks meet, `X` stays in the half-space `{z_i ≤ x_i}` and `|Y - x| ≤ |X - x| + 1` (book lines 1886-1890). -/
theorem coupling_before_meet (x : Fin d → ℤ) (i : Fin d) {p : (Fin d → ℤ) × (Fin d → ℤ)} (h : CouplingInv x i p) (hne : p.1 ≠ p.2) :
    p.1 i ≤ x i ∧ zdNorm (p.2 - x) ≤ zdNorm (p.1 - x) + 1 := by
  rcases h with h | ⟨m, hm1, hmo, hp2, hsum⟩
  · exact absurd h hne
  have hY : p.2 i = 2 * x i + 1 - p.1 i := by linarith
  have hX : p.1 i ≤ x i := by
    have : p.2 i = p.1 i + m := by simp [hp2]
    omega
  refine ⟨hX, ?_⟩
  have hoth : ∀ l, l ≠ i → p.2 l = p.1 l := fun l hl => by simp [hp2, hl]
  have hsq : BallExit.nsq (p.2 - x) = BallExit.nsq (p.1 - x) + 2 * ((x i - p.1 i : ℤ) : ℝ) + 1 := by
    unfold BallExit.nsq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ (fun l => (((p.1 - x) l : ℤ) : ℝ) ^ 2) (Finset.mem_univ i)]
    have : ∑ l ∈ Finset.univ.erase i, (((p.2 - x) l : ℤ) : ℝ) ^ 2 = ∑ l ∈ Finset.univ.erase i, (((p.1 - x) l : ℤ) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun l hl => by simp [hoth l (Finset.ne_of_mem_erase hl)]
    rw [this]
    simp only [Pi.sub_apply, hY]
    push_cast
    ring
  have hcoord := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (p.1 - x) i
  have ha : ((x i - p.1 i : ℤ) : ℝ) ≤ zdNorm (p.1 - x) := by
    have h1 : |(((p.1 - x) i : ℤ) : ℝ)| = ((x i - p.1 i : ℤ) : ℝ) := by
      have : ((p.1 - x) i : ℤ) = -(x i - p.1 i) := by simp
      rw [this]; push_cast
      rw [abs_neg, abs_of_nonneg]
      have : (p.1 i : ℝ) ≤ x i := by exact_mod_cast hX
      linarith
    linarith
  have h2 := BallExit.zdNorm_sq (p.2 - x)
  have h1 := BallExit.zdNorm_sq (p.1 - x)
  have h0 := BallExit.zdNorm_nonneg (p.1 - x)
  have h3 := BallExit.zdNorm_nonneg (p.2 - x)
  by_contra hcon
  push Not at hcon
  nlinarith

/-! ### The first walk is a lazy walk: the Markov property of the instructions -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- The index `⌊4 d u⌋` (capped at `4d - 1`) of the instruction `u`; `lazyDraw` is its quotient and remainder by `4`. -/
noncomputable def kk (d : ℕ) (u : ℝ) : ℕ := min ⌊(4 * d : ℝ) * u⌋₊ (4 * d - 1)

theorem measurable_kk : Measurable (kk d) :=
  (measurable_from_top (f := fun n : ℕ => min n (4 * d - 1))).comp ((Nat.measurable_floor).comp (measurable_const.mul measurable_id))

theorem kk_lt (hd : 1 ≤ d) (u : ℝ) : kk d u < 4 * d := by
  unfold kk; have := Nat.min_le_right ⌊(4 * d : ℝ) * u⌋₊ (4 * d - 1); omega

theorem stepLaw_kk (hd : 1 ≤ d) {k : ℕ} (hk : k < 4 * d) : stepLaw {u | kk d u = k} = ENNReal.ofReal (1 / (4 * d : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < 4 * d := by linarith
  have hm : MeasurableSet {u : ℝ | kk d u = k} := measurable_kk (measurableSet_singleton k)
  unfold stepLaw
  rw [Measure.restrict_apply hm]
  have : {u : ℝ | kk d u = k} ∩ Set.Ico 0 1 = Set.Ico ((k : ℝ) / (4 * d)) (((k : ℝ) + 1) / (4 * d)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hfl : ⌊(4 * d : ℝ) * u⌋₊ = k := by
        have : ⌊(4 * d : ℝ) * u⌋₊ < 4 * d := by
          rw [Nat.floor_lt (by positivity)]
          push_cast
          nlinarith
        unfold kk at h1
        rw [min_eq_left (by omega)] at h1
        exact h1
      rw [Nat.floor_eq_iff (by positivity)] at hfl
      constructor
      · rw [div_le_iff₀ hd0]; linarith [hfl.1]
      · rw [lt_div_iff₀ hd0]; linarith [hfl.2]
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hd0] at h1
      rw [lt_div_iff₀ hd0] at h2
      have hu0 : 0 ≤ u := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hu1 : u < 1 := by
        have : (k : ℝ) + 1 ≤ 4 * d := by exact_mod_cast hk
        nlinarith
      refine ⟨?_, hu0, hu1⟩
      have hfl : ⌊(4 * d : ℝ) * u⌋₊ = k := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor <;> linarith
      unfold kk
      rw [hfl]; omega
  rw [this, Real.volume_Ico]
  congr 1
  field_simp
  ring

/-- The indicator `1{ω_n ∈ A}`. -/
noncomputable def selA (n : ℕ) (A : Set ℝ) (ω : ℕ → ℝ) : ℝ := A.indicator (fun _ => (1 : ℝ)) (ω n)

theorem measurable_selA (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : Measurable (selA n A) :=
  (measurable_const.indicator hA).comp (measurable_pi_apply n)

theorem integral_selA (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) : ∫ ω, selA n A ω ∂driverLaw = (stepLaw A).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h1 : (fun ω => selA n A ω) = Set.indicator ((fun ω : ℕ → ℝ => ω n) ⁻¹' A) (fun _ => (1 : ℝ)) := by
    funext ω; by_cases h : ω n ∈ A <;> simp [selA, Set.indicator, h]
  rw [h1, integral_indicator_const _ ((measurable_pi_apply n) hA), Measure.real]
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) n).measure_preimage hA.nullMeasurableSet
  unfold driverLaw
  rw [this]
  simp

/-- The Markov property at time `n` in integral form for a general event `A` of the next instruction. -/
theorem setIntegral_selA_mul (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (f : (ℕ → ℝ) → ℝ)
    (hf : Measurable[driverSigma n] f) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, f ω * selA n A ω ∂driverLaw = (stepLaw A).toReal * ∫ ω in s, f ω ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  have hΦ : Measurable[driverSigma n] (s.indicator f) := by
    letI : MeasurableSpace (ℕ → ℝ) := driverSigma n
    exact Measurable.indicator hf hs
  have hind : IndepFun (s.indicator f) (selA n A) driverLaw := by
    unfold IndepFun
    refine indep_of_indep_of_le (BallExit.indep_driver_present n) hΦ.comap_le ?_
    have : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ => ω n) inferInstance] (selA n A) :=
      (measurable_const.indicator hA).comp (comap_measurable (fun ω : ℕ → ℝ => ω n))
    exact this.comap_le
  have hΦ' : Measurable (s.indicator f) := hΦ.mono (walkSM_driverSigma_le n) le_rfl
  have h1 : ∫ ω in s, f ω * selA n A ω ∂driverLaw = ∫ ω, (s.indicator f) ω * selA n A ω ∂driverLaw := by
    rw [← integral_indicator hsm]
    congr 1; funext ω
    by_cases h : ω ∈ s <;> simp [Set.indicator, h]
  rw [h1, hind.integral_fun_mul_eq_mul_integral hΦ'.aestronglyMeasurable (measurable_selA n hA).aestronglyMeasurable,
    integral_selA n hA, integral_indicator hsm, mul_comm]

theorem measurable_coord_driverSigma (n : ℕ) : Measurable[driverSigma (n + 1)] fun ω : ℕ → ℝ => ω n := by
  have : (fun ω : ℕ → ℝ => ω n) = (fun a : Fin (n + 1) → ℝ => a ⟨n, Nat.lt_succ_self n⟩) ∘ (fun ω (i : Fin (n + 1)) => ω i) := rfl
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

/-- The position of the pair at time `n` is determined by the first `n` instructions. -/
theorem measurable_reflectPath (x : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    Measurable[driverSigma n] fun ω => reflectPath d x i ω n := by
  induction n with
  | zero =>
    letI : MeasurableSpace (ℕ → ℝ) := driverSigma 0
    exact measurable_const
  | succ n ih =>
    have h1 : Measurable[driverSigma (n + 1)] fun ω => reflectPath d x i ω n := ih.mono (Digraph.schr_driverSigma_mono (Nat.le_succ n)) le_rfl
    have h2 : Measurable[driverSigma (n + 1)] fun ω : ℕ → ℝ => kk d (ω n) := measurable_kk.comp (measurable_coord_driverSigma n)
    letI : MeasurableSpace (ℕ → ℝ) := driverSigma (n + 1)
    exact (measurable_of_countable (fun q : ((Fin d → ℤ) × (Fin d → ℤ)) × ℕ => stepAux d i q.1 (q.2 / 4) (q.2 % 4))).comp (h1.prodMk h2)

/-! ### The step of the first walk is lazy -/

theorem sum_first_stepAux (g : (Fin d → ℤ) → ℝ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j : Fin d) :
    ∑ c ∈ Finset.range 4, g (stepAux d i p j.val c).1 =
      g (p.1 + Pi.single j 1) + g (p.1 - Pi.single j 1) + 2 * g p.1 := by
  have he : unitVec d j.val = Pi.single j 1 := unitVec_eq_single j
  unfold stepAux
  simp only [he, Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases hA : p.1 = p.2 ∨ j.val ≠ i.val
  · simp [hA]; ring_nf
  · by_cases hB : 1 < p.2 i - p.1 i
    · simp [hA, hB]; ring_nf
    · simp [hA, hB]; ring_nf

theorem sum_range_four_mul (F : ℕ → ℕ → ℝ) : ∀ n : ℕ, ∑ k ∈ Finset.range (4 * n), F (k / 4) (k % 4) = ∑ j ∈ Finset.range n, ∑ c ∈ Finset.range 4, F j c := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ (fun j => ∑ c ∈ Finset.range 4, F j c) n]
    have key : ∀ c ∈ Finset.range 4, F ((4 * n + c) / 4) ((4 * n + c) % 4) = F n c := by
      intro c hc
      have hc' := Finset.mem_range.1 hc
      have h1 : (4 * n + c) / 4 = n := by omega
      have h2 : (4 * n + c) % 4 = c := by omega
      rw [h1, h2]
    rw [Finset.sum_congr rfl key]

/-- Summed over the `4d` draws, the next position of the first walk gives `4d g(X) + Δg(X)`. -/
theorem sum_lazy_steps_gen (g : (Fin d → ℤ) → ℝ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    ∑ k ∈ Finset.range (4 * d), g (stepAux d i p (k / 4) (k % 4)).1 = 4 * d * g p.1 + (zd d).laplacian g p.1 := by
  rw [sum_range_four_mul (fun j c => g (stepAux d i p j c).1) d,
    Finset.sum_range (fun j : ℕ => ∑ c ∈ Finset.range 4, g (stepAux d i p j c).1)]
  have : ∀ j : Fin d, ∑ c ∈ Finset.range 4, g (stepAux d i p j.val c).1 =
      (g (p.1 + Pi.single j 1) + g (p.1 - Pi.single j 1) - 2 * g p.1) + 4 * g p.1 := fun j => by
    rw [sum_first_stepAux]; ring
  simp only [this, Finset.sum_add_distrib]
  rw [zd_laplacian_apply]
  simp
  ring

theorem sum_lazy_steps (g : (Fin d → ℤ) → ℝ) (i : Fin d)
    (p : (Fin d → ℤ) × (Fin d → ℤ)) (hg : (zd d).laplacian g p.1 = 0) :
    ∑ k ∈ Finset.range (4 * d), g (stepAux d i p (k / 4) (k % 4)).1 = 4 * d * g p.1 := by
  rw [sum_lazy_steps_gen, hg, add_zero]

theorem stepAux_first_mem (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j : Fin d) (c : ℕ) :
    (stepAux d i p j.val c).1 = p.1 ∨ (stepAux d i p j.val c).1 = p.1 + Pi.single j 1 ∨ (stepAux d i p j.val c).1 = p.1 - Pi.single j 1 := by
  have he : unitVec d j.val = Pi.single j 1 := unitVec_eq_single j
  unfold stepAux
  simp only [he]
  by_cases hA : p.1 = p.2 ∨ j.val ≠ i.val
  · rw [if_pos hA]; simp only []; split_ifs <;> simp [sub_eq_add_neg]
  · rw [if_neg hA]
    by_cases hB : 1 < p.2 i - p.1 i
    · rw [if_pos hB]; simp only []; split_ifs <;> simp [sub_eq_add_neg]
    · rw [if_neg hB]; split_ifs <;> simp [sub_eq_add_neg]

/-- The position of the first walk. -/
noncomputable def lazyX (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) (n : ℕ) : Fin d → ℤ := (reflectPath d x i ω n).1

theorem nsq_pm_le (y : Fin d → ℤ) (j : Fin d) :
    BallExit.nsq (y + Pi.single j 1) ≤ 2 * BallExit.nsq y + 2 ∧ BallExit.nsq (y - Pi.single j 1) ≤ 2 * BallExit.nsq y + 2 := by
  have h1 : ((y j : ℤ) : ℝ) ^ 2 ≤ BallExit.nsq y :=
    Finset.single_le_sum (f := fun l => ((y l : ℤ) : ℝ) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  rw [BallExit.nsq_add_single, BallExit.nsq_sub_single]
  constructor <;> nlinarith [sq_nonneg (((y j : ℤ) : ℝ) - 1), sq_nonneg (((y j : ℤ) : ℝ) + 1)]

theorem nsq_stepAux_first_le (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) {k : ℕ} (hk : k < 4 * d) :
    BallExit.nsq (stepAux d i p (k / 4) (k % 4)).1 ≤ 2 * BallExit.nsq p.1 + 2 := by
  have hj : k / 4 < d := by omega
  have := stepAux_first_mem i p ⟨k / 4, hj⟩ (k % 4)
  have h0 := BallExit.nsq_nonneg p.1
  simp only [] at this
  rcases this with h | h | h
  · rw [h]; linarith
  · rw [h]; exact (nsq_pm_le p.1 ⟨k / 4, hj⟩).1
  · rw [h]; exact (nsq_pm_le p.1 ⟨k / 4, hj⟩).2

theorem lazyX_nsq_bound (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) : ∃ C : ℝ, ∀ ω, BallExit.nsq (lazyX d x i ω n) ≤ C := by
  induction n with
  | zero => exact ⟨BallExit.nsq x, fun ω => le_rfl⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 * C + 2, fun ω => ?_⟩
    have := nsq_stepAux_first_le i (reflectPath d x i ω n) (k := kk d (ω n)) (kk_lt hd _)
    have h2 := hC ω
    show BallExit.nsq (stepAux d i (reflectPath d x i ω n) (kk d (ω n) / 4) (kk d (ω n) % 4)).1 ≤ _
    unfold lazyX at h2
    linarith

theorem measurable_lazyX (x : Fin d → ℤ) (i : Fin d) (n : ℕ) : Measurable[driverSigma n] fun ω => lazyX d x i ω n :=
  measurable_fst.comp (measurable_reflectPath x i n)

theorem integrable_lazyX (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    Integrable (fun ω => g (lazyX d x i ω n)) driverLaw := by
  obtain ⟨c, hc⟩ := lazyX_nsq_bound hd x i n
  obtain ⟨M, hM⟩ := bounded_on_nsq g c
  exact Integrable.of_bound (((measurable_of_countable g).comp (measurable_lazyX x i n)).mono
    (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable M (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hM _ (hc ω))

/-- `∫_s g(X_{n+1}) = ∫_s g(X_n) + (4d)⁻¹ ∫_s Δg(X_n)` for events `s` determined by the first `n` instructions and the
first walk `X` of the coupling (book lines 1744-1752: the step of `X` has the law of lazy random walk whatever the
position of `Y`). -/
theorem setIntegral_lazy_succ_gen (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) (i : Fin d) (n : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, g (lazyX d x i ω (n + 1)) ∂driverLaw =
      ∫ ω in s, g (lazyX d x i ω n) ∂driverLaw + (4 * (d : ℝ))⁻¹ * ∫ ω in s, (zd d).laplacian g (lazyX d x i ω n) ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c, hc⟩ := lazyX_nsq_bound hd x i n
  obtain ⟨M, hM⟩ := bounded_on_nsq g (2 * c + 2)
  have hPm := measurable_reflectPath x i n
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  set F : ℕ → (ℕ → ℝ) → ℝ := fun k ω => g (stepAux d i (reflectPath d x i ω n) (k / 4) (k % 4)).1 with hF
  have hFm : ∀ k, Measurable[driverSigma n] (F k) := fun k =>
    (measurable_of_countable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => g (stepAux d i p (k / 4) (k % 4)).1)).comp hPm
  have hFm' : ∀ k, Measurable (F k) := fun k => (hFm k).mono (walkSM_driverSigma_le n) le_rfl
  have hFb : ∀ k, k < 4 * d → ∀ ω, |F k ω| ≤ M := fun k hk ω => hM _ (by
    have := nsq_stepAux_first_le i (reflectPath d x i ω n) hk
    have h2 := hc ω
    unfold lazyX at h2
    linarith)
  have hsel : ∀ k ω, |selA n {u | kk d u = k} ω| ≤ 1 := fun k ω => by
    unfold selA; by_cases h : ω n ∈ {u : ℝ | kk d u = k} <;> simp [Set.indicator, h]
  have hAm : ∀ k, MeasurableSet {u : ℝ | kk d u = k} := fun k => measurable_kk (measurableSet_singleton k)
  have hint : ∀ k ∈ Finset.range (4 * d), Integrable (F k) driverLaw := fun k hk =>
    Integrable.of_bound (hFm' k).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hFb k (Finset.mem_range.1 hk) ω)
  have hint2 : ∀ k ∈ Finset.range (4 * d), Integrable (fun ω => F k ω * selA n {u | kk d u = k} ω) driverLaw := fun k hk =>
    Integrable.of_bound ((hFm' k).mul (measurable_selA n (hAm k))).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hFb k (Finset.mem_range.1 hk) ω
      calc |F k ω| * |selA n {u | kk d u = k} ω| ≤ M * 1 :=
            mul_le_mul h1 (hsel k ω) (abs_nonneg _) (le_trans (abs_nonneg _) h1)
        _ = M := mul_one _)
  have hdec : ∀ ω, g (lazyX d x i ω (n + 1)) = ∑ k ∈ Finset.range (4 * d), F k ω * selA n {u | kk d u = k} ω := by
    intro ω
    rw [Finset.sum_eq_single (kk d (ω n))]
    · have : selA n {u | kk d u = kk d (ω n)} ω = 1 := by simp [selA]
      rw [this, mul_one]
      rfl
    · intro k _ hk
      have : selA n {u | kk d u = k} ω = 0 := by
        have : ω n ∉ {u : ℝ | kk d u = k} := fun h => hk h.symm
        simp [selA, Set.indicator_of_notMem this]
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (kk_lt hd _)) h
  have hsum : ∀ ω ∈ s, ∑ k ∈ Finset.range (4 * d), F k ω =
      4 * d * g (lazyX d x i ω n) + (zd d).laplacian g (lazyX d x i ω n) := fun ω _ => sum_lazy_steps_gen g i _
  have hd0 : (4 * d : ℝ) ≠ 0 := by positivity
  have hprob : ∀ k ∈ Finset.range (4 * d), (stepLaw {u | kk d u = k}).toReal = (4 * d : ℝ)⁻¹ := fun k hk => by
    rw [stepLaw_kk hd (Finset.mem_range.1 hk), ENNReal.toReal_ofReal (by positivity), one_div]
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k hk => (hint2 k hk).integrableOn)]
  rw [Finset.sum_congr rfl (fun k hk => setIntegral_selA_mul n (hAm k) (F k) (hFm k) s hs)]
  rw [Finset.sum_congr rfl (fun k hk => by rw [hprob k hk])]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k hk => (hint k hk).integrableOn)]
  rw [setIntegral_congr_fun hsm hsum]
  rw [integral_add ((integrable_lazyX hd g x i n).const_mul _).integrableOn
      (integrable_lazyX hd ((zd d).laplacian g) x i n).integrableOn,
    integral_const_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]

/-- `∫_s g(X_{n+1}) = ∫_s g(X_n)` for `g` harmonic at the positions `X_n` on `s` (`setIntegral_lazy_succ_gen`). -/
theorem setIntegral_lazy_succ (hd : 1 ≤ d) (g : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) (i : Fin d) (n : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s)
    (hg : ∀ ω ∈ s, (zd d).laplacian g (lazyX d x i ω n) = 0) :
    ∫ ω in s, g (lazyX d x i ω (n + 1)) ∂driverLaw = ∫ ω in s, g (lazyX d x i ω n) ∂driverLaw := by
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  rw [setIntegral_lazy_succ_gen hd g x i n s hs, setIntegral_congr_fun hsm (g := fun _ => (0 : ℝ)) hg,
    integral_zero, mul_zero, add_zero]

/-! ### Stopping the first walk: the exit from a ball before leaving a half-space -/

theorem isStoppingTime_hitTime_lazyX (x : Fin d → ℤ) (i : Fin d) (A : Set (Fin d → ℤ)) :
    IsStoppingTime BallExit.driverFiltration (fun ω => Digraph.hitTime A (fun n => lazyX d x i ω n)) := by
  intro n
  have hset : {ω : ℕ → ℝ | Digraph.hitTime A (fun m => lazyX d x i ω m) ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1), {ω | lazyX d x i ω k ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      have hne : Digraph.hitTime A (fun m => lazyX d x i ω m) ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain A _ hne
      refine ⟨j, ?_, hj⟩
      rw [hjeq] at h
      have : j ≤ n := by exact_mod_cast h
      omega
    · rintro ⟨k, hk, hkA⟩
      exact (Digraph.hitT_le_of_mem A (fun m => lazyX d x i ω m) k hkA).trans (by exact_mod_cast Nat.lt_succ_iff.1 hk)
  change MeasurableSet[driverSigma n] {ω : ℕ → ℝ | Digraph.hitTime A (fun m => lazyX d x i ω m) ≤ (n : ℕ∞)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : MeasurableSet[driverSigma k] {ω : ℕ → ℝ | lazyX d x i ω k ∈ A} :=
    measurable_lazyX x i k (Set.to_countable A).measurableSet
  exact Digraph.schr_driverSigma_mono hkn _ this

theorem bd_single (i : Fin d) (z : Fin d → ℤ) : bd (EuclideanSpace.single i (1 : ℝ)) z = ((z i : ℤ) : ℝ) := by
  simp [bd, PiLp.single_apply]

theorem measurable_lazyPath (x : Fin d → ℤ) (i : Fin d) : Measurable fun ω : ℕ → ℝ => fun m : ℕ => lazyX d x i ω m :=
  measurable_pi_lambda _ fun m => (measurable_lazyX x i m).mono (walkSM_driverSigma_le m) le_rfl

/-! ### The first walk against simple random walk, by the exit distribution

Book lines 1894-1895 (book `65beea4`): "the probability of this event is the same for lazy and simple random walk". The book gives no
argument for this sentence; the equality is filled (FILL) by the exit distribution argument of `l.exitharmonic` (book lines 292-318):
`h = zdExitExp d A 1_{Bc}` is discrete harmonic in the finite set `A = 𝔹^∙(x, R') ∩ {y_i ≤ x_i}` with boundary values `1_{Bc}`; `h(X_{n ∧ τ})` has the
constant expectation `h(x)` for the first walk `X` of the coupling (its step is lazy whatever `Y` does); the lazy walk leaves `A` almost surely,
and `h(X_τ)` is the indicator of the event, so its probability is `h(x)`, the probability of the same event for simple random walk from `x`. -/

/-- `A = 𝔹^∙(x, R') ∩ {y_i ≤ x_i}`: its complement is the union of the complement of the ball and of the complement of the half-space. -/
def exitSet (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (R' : ℝ) : Set (Fin d → ℤ) :=
  ((zdBallAt d x R')ᶜ ∪ {y : Fin d → ℤ | x i < y i})ᶜ

section ExitSet

variable {x : Fin d → ℤ} {i : Fin d} {R' : ℝ}

theorem exitSet_compl : (exitSet d x i R')ᶜ = (zdBallAt d x R')ᶜ ∪ {y : Fin d → ℤ | x i < y i} := compl_compl _

theorem mem_exitSet {y : Fin d → ℤ} : y ∈ exitSet d x i R' ↔ zdNorm (y - x) < R' ∧ y i ≤ x i := by
  simp [exitSet, zdBallAt]

theorem exitSet_finite : (exitSet d x i R').Finite := by
  refine ((finite_zdBall (d := d) R').image fun z => z + x).subset fun y hy => ?_
  refine ⟨y - x, ?_, by simp⟩
  exact (mem_exitSet.1 hy).1

/-- At the exit time `t` from `A` the path is in the ball complement exactly when it leaves the ball no later than the half-space
(FILL for the exit distribution argument, book lines 1894-1895). -/
theorem exit_dichotomy (p : ℕ → Fin d → ℤ) (t : ℕ) (ht : Digraph.hitTime (exitSet d x i R')ᶜ p = t) :
    Digraph.hitTime (zdBallAt d x R')ᶜ p ≤ Digraph.hitTime {y : Fin d → ℤ | x i < y i} p ↔ p t ∈ (zdBallAt d x R')ᶜ := by
  have hB : Digraph.hitTime (exitSet d x i R')ᶜ p ≤ Digraph.hitTime (zdBallAt d x R')ᶜ p :=
    FiniteVolume.hitTime_mono (by rw [exitSet_compl]; exact Set.subset_union_left) p
  have hH : Digraph.hitTime (exitSet d x i R')ᶜ p ≤ Digraph.hitTime {y : Fin d → ℤ | x i < y i} p :=
    FiniteVolume.hitTime_mono (by rw [exitSet_compl]; exact Set.subset_union_right) p
  have hmem : p t ∈ (exitSet d x i R')ᶜ := by
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ p (by rw [ht]; exact ENat.coe_ne_top t)
    rw [ht] at hjeq
    have : j = t := by exact_mod_cast hjeq.symm
    subst this; exact hj
  rw [ht] at hB hH
  constructor
  · intro hle
    by_contra hnot
    rw [exitSet_compl] at hmem
    have hH' : p t ∈ {y : Fin d → ℤ | x i < y i} := hmem.resolve_left hnot
    have h1 := Digraph.hitT_le_of_mem _ p t hH'
    have h2 : Digraph.hitTime (zdBallAt d x R')ᶜ p = t := le_antisymm (hle.trans h1) hB
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ p (by rw [h2]; exact ENat.coe_ne_top t)
    rw [h2] at hjeq
    have : j = t := by exact_mod_cast hjeq.symm
    subst this; exact hnot hj
  · intro hB'
    exact (Digraph.hitT_le_of_mem _ p t hB').trans hH

end ExitSet

/-- The first exit from `A` of a path starting in `A` and moving to a neighbour or staying put lands on the outer boundary of `A`
(FILL for the exit distribution argument, book lines 1894-1895). -/
theorem exit_mem_outerBoundary (A : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) (hp0 : p 0 ∈ A)
    (hstep : ∀ n, p (n + 1) = p n ∨ ∃ k, (zd d).head (p n) k = p (n + 1)) (t : ℕ) (ht : Digraph.hitTime Aᶜ p = t) :
    p t ∈ (zd d).outerBoundary A := by
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ p (by rw [ht]; exact ENat.coe_ne_top t)
  rw [ht] at hjeq
  have : j = t := by exact_mod_cast hjeq.symm
  subst this
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; exact absurd hp0 hj
  obtain ⟨s, rfl⟩ : ∃ s, j = s + 1 := ⟨j - 1, by omega⟩
  have hs : p s ∈ A := by
    by_contra hnot
    have := Digraph.hitT_le_of_mem Aᶜ p s (show p s ∈ Aᶜ from hnot)
    rw [ht] at this
    have : s + 1 ≤ s := by exact_mod_cast this
    omega
  refine ⟨hj, p s, hs, ?_⟩
  rcases hstep s with h | ⟨k, hk⟩
  · exact absurd (h ▸ hs) hj
  · exact ⟨k, hk⟩

/-- The first walk of the coupling moves to a neighbour or stays put (FILL, book lines 1744-1752: its step is lazy). -/
theorem lazyX_step_rel (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) (n : ℕ) :
    lazyX d x i ω (n + 1) = lazyX d x i ω n ∨ ∃ k, (zd d).head (lazyX d x i ω n) k = lazyX d x i ω (n + 1) := by
  have hk := kk_lt hd (ω n)
  have hj : kk d (ω n) / 4 < d := by omega
  have := stepAux_first_mem i (reflectPath d x i ω n) ⟨kk d (ω n) / 4, hj⟩ (kk d (ω n) % 4)
  show (stepAux d i (reflectPath d x i ω n) (kk d (ω n) / 4) (kk d (ω n) % 4)).1 = lazyX d x i ω n ∨
    ∃ k, (zd d).head (lazyX d x i ω n) k = (stepAux d i (reflectPath d x i ω n) (kk d (ω n) / 4) (kk d (ω n) % 4)).1
  simp only [] at this
  rcases this with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨⟨(⟨kk d (ω n) / 4, hj⟩ : Fin d).val, by show _ < 2 * d; omega⟩, by rw [h]; exact zdAux_head_castAdd _ _⟩
  · exact Or.inr ⟨⟨d + (⟨kk d (ω n) / 4, hj⟩ : Fin d).val, by show _ < 2 * d; omega⟩, by rw [h]; exact zdAux_head_natAdd _ _⟩

/-- The first walk stopped at the exit time from `A` and truncated at time `n`. -/
noncomputable def stopIdx (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) (ω : ℕ → ℝ) : ℕ :=
  (min (n : ℕ∞) (Digraph.hitTime Aᶜ (fun m => lazyX d x i ω m))).toNat

/-- For `g` discrete harmonic in `A` and `x ∈ A`, `E g(X_{n ∧ τ_{Aᶜ}}) = g(x)` for the first walk of the coupling (the lazy step is the same whatever `Y` does, so
`g(X_m)` is a martingale until the exit from `A`). FILL (book lines 1894-1895). -/
theorem lazy_stopped_expectation (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (hg : ∀ y ∈ A, (zd d).laplacian g y = 0)
    (x : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    Integrable (fun ω => g (lazyX d x i ω (stopIdx A x i n ω))) driverLaw ∧
      ∫ ω, g (lazyX d x i ω (stopIdx A x i n ω)) ∂driverLaw = g x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction n with
  | zero =>
    have h0 : ∀ ω, lazyX d x i ω (stopIdx A x i 0 ω) = x := fun ω => by simp [stopIdx, lazyX, reflectPath]
    simp_rw [h0]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    obtain ⟨ihi, ihe⟩ := ih
    set τ : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime Aᶜ (fun m => lazyX d x i ω m) with hτ
    set s : Set (ℕ → ℝ) := {ω | (n : ℕ∞) < τ ω} with hs
    have hsS : MeasurableSet[driverSigma n] s := by
      have h1 : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | τ ω ≤ (n : ℕ∞)} := isStoppingTime_hitTime_lazyX x i Aᶜ n
      have : s = {ω : ℕ → ℝ | τ ω ≤ (n : ℕ∞)}ᶜ := by
        ext ω; simp [hs, not_le]
      rw [this]; exact h1.compl
    have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hsS
    have hgs : ∀ ω ∈ s, (zd d).laplacian g (lazyX d x i ω n) = 0 := by
      intro ω hω
      refine hg _ ?_
      by_contra hnot
      have := Digraph.hitT_le_of_mem Aᶜ (fun m => lazyX d x i ω m) n hnot
      exact absurd hω (not_lt.2 this)
    have hid : ∀ ω, g (lazyX d x i ω (stopIdx A x i (n + 1) ω)) =
        g (lazyX d x i ω (stopIdx A x i n ω)) + s.indicator (fun ω => g (lazyX d x i ω (n + 1)) - g (lazyX d x i ω n)) ω := by
      intro ω
      by_cases hlt : (n : ℕ∞) < τ ω
      · have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ τ ω := by
          rw [Nat.cast_succ]; exact Order.add_one_le_of_lt hlt
        have e1 : stopIdx A x i (n + 1) ω = n + 1 := by
          show (min ((n + 1 : ℕ) : ℕ∞) (τ ω)).toNat = n + 1
          rw [min_eq_left h1, ENat.toNat_coe]
        have e2 : stopIdx A x i n ω = n := by
          show (min (n : ℕ∞) (τ ω)).toNat = n
          rw [min_eq_left hlt.le, ENat.toNat_coe]
        rw [e1, e2, Set.indicator_of_mem (show ω ∈ s from hlt)]
        ring
      · have hle : τ ω ≤ (n : ℕ∞) := not_lt.1 hlt
        have h1 : τ ω ≤ ((n + 1 : ℕ) : ℕ∞) := hle.trans (by exact_mod_cast Nat.le_succ n)
        have e1 : stopIdx A x i (n + 1) ω = (τ ω).toNat := by
          show (min ((n + 1 : ℕ) : ℕ∞) (τ ω)).toNat = (τ ω).toNat
          rw [min_eq_right h1]
        have e2 : stopIdx A x i n ω = (τ ω).toNat := by
          show (min (n : ℕ∞) (τ ω)).toNat = (τ ω).toNat
          rw [min_eq_right hle]
        rw [e1, e2, Set.indicator_of_notMem (show ω ∉ s from hlt)]
        simp
    have hI1 : Integrable (fun ω => g (lazyX d x i ω (n + 1))) driverLaw := integrable_lazyX hd g x i (n + 1)
    have hI0 : Integrable (fun ω => g (lazyX d x i ω n)) driverLaw := integrable_lazyX hd g x i n
    have hind : Integrable (s.indicator (fun ω => g (lazyX d x i ω (n + 1)) - g (lazyX d x i ω n))) driverLaw :=
      (hI1.sub hI0).indicator hsm
    have hzero : ∫ ω, s.indicator (fun ω => g (lazyX d x i ω (n + 1)) - g (lazyX d x i ω n)) ω ∂driverLaw = 0 := by
      rw [integral_indicator hsm, integral_sub hI1.integrableOn hI0.integrableOn,
        setIntegral_lazy_succ hd g x i n s hsS hgs, sub_self]
    simp_rw [hid]
    exact ⟨ihi.add hind, by rw [integral_add ihi hind, ihe, hzero, add_zero]⟩


/-- `Δ|y|² = 2d` on `ℤ^d`. -/
theorem zd_laplacian_nsq (y : Fin d → ℤ) : (zd d).laplacian BallExit.nsq y = 2 * d := by
  unfold Digraph.laplacian
  exact BallExit.sum_head_nsq d y

/-- For the first walk of the coupling, `E|X_{n ∧ τ}|² = |x|² + (1/2) ∑_{m<n} P(m < τ)`, `τ` the exit time from `A`
(the lazy step adds `1/2` to `|X|²` on average). FILL (book lines 1894-1895: the lazy walk leaves the finite set
`A`). -/
theorem lazy_stopped_nsq (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    Integrable (fun ω => BallExit.nsq (lazyX d x i ω (stopIdx A x i n ω))) driverLaw ∧
      ∫ ω, BallExit.nsq (lazyX d x i ω (stopIdx A x i n ω)) ∂driverLaw = BallExit.nsq x +
        (1 / 2) * ∑ m ∈ Finset.range n,
          (driverLaw {ω | (m : ℕ∞) < Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k)}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  induction n with
  | zero =>
    have h0 : ∀ ω, lazyX d x i ω (stopIdx A x i 0 ω) = x := fun ω => by simp [stopIdx, lazyX, reflectPath]
    simp_rw [h0]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    obtain ⟨ihi, ihe⟩ := ih
    set τ : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime Aᶜ (fun m => lazyX d x i ω m) with hτ
    set s : Set (ℕ → ℝ) := {ω | (n : ℕ∞) < τ ω} with hs
    have hsS : MeasurableSet[driverSigma n] s := by
      have h1 : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | τ ω ≤ (n : ℕ∞)} := isStoppingTime_hitTime_lazyX x i Aᶜ n
      have : s = {ω : ℕ → ℝ | τ ω ≤ (n : ℕ∞)}ᶜ := by
        ext ω; simp [hs, not_le]
      rw [this]; exact h1.compl
    have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hsS
    have hid : ∀ ω, BallExit.nsq (lazyX d x i ω (stopIdx A x i (n + 1) ω)) =
        BallExit.nsq (lazyX d x i ω (stopIdx A x i n ω)) +
          s.indicator (fun ω => BallExit.nsq (lazyX d x i ω (n + 1)) - BallExit.nsq (lazyX d x i ω n)) ω := by
      intro ω
      by_cases hlt : (n : ℕ∞) < τ ω
      · have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ τ ω := by
          rw [Nat.cast_succ]; exact Order.add_one_le_of_lt hlt
        have e1 : stopIdx A x i (n + 1) ω = n + 1 := by
          show (min ((n + 1 : ℕ) : ℕ∞) (τ ω)).toNat = n + 1
          rw [min_eq_left h1, ENat.toNat_coe]
        have e2 : stopIdx A x i n ω = n := by
          show (min (n : ℕ∞) (τ ω)).toNat = n
          rw [min_eq_left hlt.le, ENat.toNat_coe]
        rw [e1, e2, Set.indicator_of_mem (show ω ∈ s from hlt)]
        ring
      · have hle : τ ω ≤ (n : ℕ∞) := not_lt.1 hlt
        have h1 : τ ω ≤ ((n + 1 : ℕ) : ℕ∞) := hle.trans (by exact_mod_cast Nat.le_succ n)
        have e1 : stopIdx A x i (n + 1) ω = (τ ω).toNat := by
          show (min ((n + 1 : ℕ) : ℕ∞) (τ ω)).toNat = (τ ω).toNat
          rw [min_eq_right h1]
        have e2 : stopIdx A x i n ω = (τ ω).toNat := by
          show (min (n : ℕ∞) (τ ω)).toNat = (τ ω).toNat
          rw [min_eq_right hle]
        rw [e1, e2, Set.indicator_of_notMem (show ω ∉ s from hlt)]
        simp
    have hI1 := integrable_lazyX hd BallExit.nsq x i (n + 1)
    have hI0 := integrable_lazyX hd BallExit.nsq x i n
    have hind : Integrable (s.indicator (fun ω => BallExit.nsq (lazyX d x i ω (n + 1)) -
        BallExit.nsq (lazyX d x i ω n))) driverLaw := (hI1.sub hI0).indicator hsm
    have hstep : ∫ ω, s.indicator (fun ω => BallExit.nsq (lazyX d x i ω (n + 1)) -
        BallExit.nsq (lazyX d x i ω n)) ω ∂driverLaw = (1 / 2) * (driverLaw s).toReal := by
      rw [integral_indicator hsm, integral_sub hI1.integrableOn hI0.integrableOn,
        setIntegral_lazy_succ_gen hd _ x i n s hsS, add_sub_cancel_left]
      simp only [zd_laplacian_nsq]
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      field_simp
      ring
    simp_rw [hid]
    refine ⟨ihi.add hind, ?_⟩
    rw [integral_add ihi hind, ihe, hstep, Finset.sum_range_succ]
    ring

/-- The first walk of the coupling started in a finite set `A` leaves it almost surely: by `lazy_stopped_nsq`,
`(n/2) P(τ = ∞) ≤ E|X_{n ∧ τ}|²`, which stays bounded since `X_{n ∧ τ}` is in `A` or one step outside it.
FILL (book lines 1894-1895). -/
theorem lazy_exit_ae (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ) (hx : x ∈ A) (i : Fin d) :
    driverLaw {ω | Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k) = ⊤} = 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨C0, hC0⟩ := (hA.image BallExit.nsq).bddAbove
  have hA0 : ∀ y ∈ A, BallExit.nsq y ≤ C0 := fun y hy => hC0 ⟨y, hy, rfl⟩
  have hC0nn : 0 ≤ C0 := (BallExit.nsq_nonneg x).trans (hA0 x hx)
  -- the stopped walk stays in `A` or one step outside it
  have hbd : ∀ n ω, BallExit.nsq (lazyX d x i ω (stopIdx A x i n ω)) ≤ 2 * C0 + 2 := by
    intro n ω
    by_cases hlt : (n : ℕ∞) < Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k)
    · have e : stopIdx A x i n ω = n := by
        show (min (n : ℕ∞) (Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k))).toNat = n
        rw [min_eq_left hlt.le, ENat.toNat_coe]
      rw [e]
      have hmem : lazyX d x i ω n ∈ A := by
        by_contra hnot
        exact absurd hlt (not_lt.2 (Digraph.hitT_le_of_mem Aᶜ (fun k => lazyX d x i ω k) n hnot))
      linarith [hA0 _ hmem]
    · have hle := not_lt.1 hlt
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) hle)
      have e : stopIdx A x i n ω = t := by
        show (min (n : ℕ∞) (Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k))).toNat = t
        rw [min_eq_right hle, ← ht, ENat.toNat_coe]
      rw [e]
      obtain ⟨-, y, hy, k, hk⟩ :=
        exit_mem_outerBoundary A (fun m => lazyX d x i ω m) hx (lazyX_step_rel hd x i ω) t ht.symm
      rw [show lazyX d x i ω t = (zd d).head y k from hk.symm]
      linarith [BallExit.nsq_head_le' y k, hA0 y hy]
  set p := (driverLaw {ω | Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k) = ⊤}).toReal with hp
  have hn : ∀ n : ℕ, (n : ℝ) * p ≤ 2 * (2 * C0 + 2) := by
    intro n
    obtain ⟨hint, heq⟩ := lazy_stopped_nsq hd A x i n
    have h1 : ∫ ω, BallExit.nsq (lazyX d x i ω (stopIdx A x i n ω)) ∂driverLaw ≤ 2 * C0 + 2 := by
      have := integral_mono hint (integrable_const (2 * C0 + 2)) (hbd n)
      simpa using this
    have h2 : (n : ℝ) * p ≤ ∑ m ∈ Finset.range n,
        (driverLaw {ω | (m : ℕ∞) < Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k)}).toReal := by
      calc (n : ℝ) * p = ∑ m ∈ Finset.range n, p := by simp
        _ ≤ _ := Finset.sum_le_sum fun m _ => ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono fun ω (hω : Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k) = ⊤) => by
              show (m : ℕ∞) < Digraph.hitTime Aᶜ (fun k => lazyX d x i ω k)
              rw [hω]; exact ENat.coe_lt_top m)
    linarith [BallExit.nsq_nonneg x]
  have hp0 : p = 0 := by
    by_contra hne
    have hpos : 0 < p := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    obtain ⟨n, hn'⟩ := exists_nat_gt (2 * (2 * C0 + 2) / p)
    rw [div_lt_iff₀ hpos] at hn'
    linarith [hn n]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hp0).resolve_right (measure_ne_top _ _)

/-! #### Translation of simple random walk -/

theorem head_add_left (x y : Fin d → ℤ) (k : Fin (2 * d)) : (zd d).head (x + y) k = x + (zd d).head y k := by
  obtain ⟨k, hk⟩ := k
  by_cases h : k < d
  · have e1 := zdAux_head_lt (d := d) (x + y) k hk h
    have e2 := zdAux_head_lt (d := d) y k hk h
    refine e1.trans ?_
    rw [add_assoc, ← e2]
    rfl
  · have e1 := zdAux_head_ge (d := d) (x + y) k hk h
    have e2 := zdAux_head_ge (d := d) y k hk h
    refine e1.trans ?_
    rw [add_sub_assoc, ← e2]
    rfl

/-- Translation invariance of simple random walk: the walk from `x` is `x` plus the walk from `0`. -/
theorem walkPath_start_add (hd : 1 ≤ d) (x : Fin d → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    (zd d).walkPath x ω n = x + (zd d).walkPath 0 ω n := by
  induction n with
  | zero => simp [Digraph.walkPath]
  | succ n ih =>
    rw [BallExit.walkPath_succ_zd hd, BallExit.walkPath_succ_zd hd, ih, head_add_left]

theorem hitTime_add_left {α : Type*} [AddCommGroup α] (x : α) (A A' : Set α) (h : ∀ y, x + y ∈ A ↔ y ∈ A') (q : ℕ → α) :
    Digraph.hitTime A (fun n => x + q n) = Digraph.hitTime A' q := by
  unfold Digraph.hitTime
  simp only [h]

/-! #### The exit probability of simple random walk (items of the book route: `l.slicedball` with `b = e_i`, `r = 0`, `R - 1`) -/

/-- The event of `l.slicedball` for simple random walk started at `x`: it leaves `𝔹^∙(x, R')` no later than the half-space `{y_i ≤ x_i}`. -/
def simpleExitEvent (d : ℕ) (x : Fin d → ℤ) (i : Fin d) (R' : ℝ) : Set (ℕ → ℝ) :=
  {ω | Digraph.hitTime (zdBallAt d x R')ᶜ ((zd d).walkPath x ω) ≤ Digraph.hitTime {y : Fin d → ℤ | x i < y i} ((zd d).walkPath x ω)}

/-- `l.slicedball` (applied with `b = e_i`, `r = 0` and `R'` in place of `R`, after translating the walk to start at `x`; book lines 1896-1904). -/
theorem simple_exit_le (hd : 1 ≤ d) {R' : ℝ} (hR : 0 < R') (x : Fin d → ℤ) (i : Fin d) :
    (driverLaw (simpleExitEvent d x i R')).toReal ≤ d * (R' + 1) / R' ^ 2 := by
  set b : EucSpace d := EuclideanSpace.single i (1 : ℝ) with hb
  have hbn : ‖b‖ = 1 := by simp [hb]
  have h := slicedball hd hR (le_refl (0 : ℝ)) hbn
  have hset : simpleExitEvent d x i R' = {ω | Digraph.hitTime (zdBall d R')ᶜ ((zd d).walkPath 0 ω) ≤
      Digraph.hitTime (Hout d b 0) ((zd d).walkPath 0 ω)} := by
    ext ω
    have hp : (zd d).walkPath x ω = fun n => x + (zd d).walkPath 0 ω n := funext (walkPath_start_add hd x ω)
    simp only [simpleExitEvent, Set.mem_setOf_eq, hp]
    rw [hitTime_add_left x _ (zdBall d R')ᶜ (fun y => by simp [zdBallAt, zdBall]),
      hitTime_add_left x _ (Hout d b 0) (fun y => by
        simp [Hout, inner_eq_bd, hb, bd_single, not_le])]
  rw [hset]
  have e : (d : ℝ) * (0 + 1) * (R' + 1) / R' ^ 2 = d * (R' + 1) / R' ^ 2 := by ring
  rwa [e] at h

/-- `E_x[1_{Bc}(X_{τ_{∂A}})]` for simple random walk from `x` is the probability of `simpleExitEvent`: the walk leaves `A` through `∂A`, and the exit
site is in the ball complement exactly when the walk leaves the ball no later than the half-space (FILL, book lines 1894-1895). -/
theorem exit_expectation_eq (hd : 1 ≤ d) {R' : ℝ} (hR : 0 < R') (x : Fin d → ℤ) (i : Fin d) :
    zdExitExp d (exitSet d x i R') ((zdBallAt d x R')ᶜ.indicator fun _ => (1 : ℝ)) x = (driverLaw (simpleExitEvent d x i R')).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hx : x ∈ exitSet d x i R' := mem_exitSet.2 ⟨by simpa [zdNorm] using hR, le_rfl⟩
  have hEm : MeasurableSet (simpleExitEvent d x i R') := by
    have h1 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime (zdBallAt d x R')ᶜ ((zd d).walkPath x ω)) :=
      (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)
    have h2 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime {y : Fin d → ℤ | x i < y i} ((zd d).walkPath x ω)) :=
      (Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)
    exact (h1.prodMk h2) (Set.to_countable {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2}).measurableSet
  have hae := BallExit.hitTime_bdry_ae_ne_top hd (exitSet d x i R') exitSet_finite x (Or.inl hx)
  have key : ∀ᵐ ω ∂driverLaw, ((zdBallAt d x R')ᶜ.indicator fun _ => (1 : ℝ))
      ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary (exitSet d x i R')) ((zd d).walkPath x ω)).toNat) =
        (simpleExitEvent d x i R').indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hω
    have hle : Digraph.hitTime (exitSet d x i R')ᶜ ((zd d).walkPath x ω) ≤ Digraph.hitTime ((zd d).outerBoundary (exitSet d x i R')) ((zd d).walkPath x ω) :=
      FiniteVolume.hitTime_mono (fun y hy => hy.1) _
    have hne : Digraph.hitTime (exitSet d x i R')ᶜ ((zd d).walkPath x ω) ≠ ⊤ := ne_top_of_le_ne_top hω hle
    obtain ⟨s, hs, hseq⟩ := Digraph.hitT_attain _ _ hne
    obtain ⟨m, hms, hm⟩ := BallExit.exists_mem_bdry hd (exitSet d x i R') x hx ω s hs
    have hge : Digraph.hitTime ((zd d).outerBoundary (exitSet d x i R')) ((zd d).walkPath x ω) ≤ Digraph.hitTime (exitSet d x i R')ᶜ ((zd d).walkPath x ω) := by
      rw [hseq]
      exact (Digraph.hitT_le_of_mem _ _ m hm).trans (by exact_mod_cast hms)
    have hτ : Digraph.hitTime (exitSet d x i R')ᶜ ((zd d).walkPath x ω) = t := by
      exact (le_antisymm hle hge).trans ht.symm
    rw [← ht, ENat.toNat_coe]
    have hd := exit_dichotomy ((zd d).walkPath x ω) t hτ
    by_cases hB : (zd d).walkPath x ω t ∈ (zdBallAt d x R')ᶜ
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem (show ω ∈ simpleExitEvent d x i R' from hd.2 hB)]
    · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem (show ω ∉ simpleExitEvent d x i R' from fun h => hB (hd.1 h))]
  unfold zdExitExp
  rw [integral_congr_ae key, integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real]

/-- Book lines 1894-1895 (book `65beea4`): "The probability of this event is the same for lazy and simple random walk."
The first walk of the coupling (a lazy random walk) leaves `𝔹^∙(x, R')` no later than the half-space `{y_i ≤ x_i}`
with the same probability as simple random walk from `x`. FILL, by the exit distribution of `l.exitharmonic` (book
lines 292-318): `h = zdExitExp d A 1_{Bc}` is harmonic in the finite set `A = 𝔹^∙(x, R') ∩ {y_i ≤ x_i}` with
boundary values `1_{Bc}`, so `E h(X_{n ∧ τ}) = h(x)` (`lazy_stopped_expectation`); `τ < ∞` almost surely
(`lazy_exit_ae`) and `h(X_τ)` is the indicator of the event, so by dominated convergence its probability is `h(x)`,
which is the probability for simple random walk (`exit_expectation_eq`). -/
theorem lazy_E_eq_simple (hd : 1 ≤ d) {R' : ℝ} (hR : 0 < R') (x : Fin d → ℤ) (i : Fin d) :
    (driverLaw {ω | Digraph.hitTime (zdBallAt d x R')ᶜ (fun m => lazyX d x i ω m) ≤
      Digraph.hitTime {y : Fin d → ℤ | x i < y i} (fun m => lazyX d x i ω m)}).toReal =
        (driverLaw (simpleExitEvent d x i R')).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hx : x ∈ exitSet d x i R' := mem_exitSet.2 ⟨by simpa [zdNorm] using hR, le_rfl⟩
  set A := exitSet d x i R' with hA
  set φ : (Fin d → ℤ) → ℝ := (zdBallAt d x R')ᶜ.indicator fun _ => (1 : ℝ) with hφ
  set h : (Fin d → ℤ) → ℝ := zdExitExp d A φ with hhdef
  obtain ⟨hb, hh⟩ := BallExit.exitharmonic d hd A exitSet_finite φ h (fun _ => rfl)
  have hnn : ∀ y, 0 ≤ h y := fun y => integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hle1 : ∀ y, h y ≤ 1 := fun y => by
    rw [hhdef]
    unfold zdExitExp
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω => Set.indicator_apply_le' (fun _ => le_rfl)
        (fun _ => zero_le_one))).trans ?_
    simp
  set E : Set (ℕ → ℝ) := {ω | Digraph.hitTime (zdBallAt d x R')ᶜ (fun m => lazyX d x i ω m) ≤
      Digraph.hitTime {y : Fin d → ℤ | x i < y i} (fun m => lazyX d x i ω m)} with hE
  have hEm : MeasurableSet E := by
    have h1 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime (zdBallAt d x R')ᶜ (fun m => lazyX d x i ω m)) :=
      (Digraph.measurable_hitTime _).comp (measurable_lazyPath x i)
    have h2 : Measurable fun ω : ℕ → ℝ => (Digraph.hitTime {y : Fin d → ℤ | x i < y i} (fun m => lazyX d x i ω m)) :=
      (Digraph.measurable_hitTime _).comp (measurable_lazyPath x i)
    exact (h1.prodMk h2) (Set.to_countable {p : ℕ∞ × ℕ∞ | p.1 ≤ p.2}).measurableSet
  have hfin : ∀ᵐ ω ∂driverLaw, Digraph.hitTime Aᶜ (fun m => lazyX d x i ω m) ≠ ⊤ := by
    rw [ae_iff]
    simpa using lazy_exit_ae hd A exitSet_finite x hx i
  -- after the exit time the stopped value is `h(X_τ) = 1_{Bc}(X_τ)`, the indicator of the event
  have hlim : ∀ᵐ ω ∂driverLaw, Tendsto (fun n => h (lazyX d x i ω (stopIdx A x i n ω))) atTop
      (nhds (E.indicator (fun _ => (1 : ℝ)) ω)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hω
    have hbd := exit_mem_outerBoundary A (fun m => lazyX d x i ω m) hx (lazyX_step_rel hd x i ω) t ht.symm
    have hdi := exit_dichotomy (fun m => lazyX d x i ω m) t ht.symm
    have hval : h (lazyX d x i ω t) = E.indicator (fun _ => (1 : ℝ)) ω := by
      rw [hb _ hbd, hφ]
      by_cases hB : lazyX d x i ω t ∈ (zdBallAt d x R')ᶜ
      · rw [Set.indicator_of_mem hB, Set.indicator_of_mem (show ω ∈ E from hdi.2 hB)]
      · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem (show ω ∉ E from fun h' => hB (hdi.1 h'))]
    rw [← hval]
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t, fun n hn => ?_⟩)
    have e : stopIdx A x i n ω = t := by
      show (min (n : ℕ∞) (Digraph.hitTime Aᶜ (fun m => lazyX d x i ω m))).toNat = t
      rw [← ht, min_eq_right (by exact_mod_cast hn : (t : ℕ∞) ≤ n), ENat.toNat_coe]
    show h (lazyX d x i ω t) = h (lazyX d x i ω (stopIdx A x i n ω))
    rw [e]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (lazy_stopped_expectation hd A h hh x i n).1.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]; exact hle1 _) hlim
  have hconst : (fun n => ∫ ω, h (lazyX d x i ω (stopIdx A x i n ω)) ∂driverLaw) = fun _ => h x :=
    funext fun n => (lazy_stopped_expectation hd A h hh x i n).2
  rw [hconst] at hdct
  have heq := tendsto_nhds_unique hdct tendsto_const_nhds
  rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real] at heq
  exact heq.trans (exit_expectation_eq hd hR x i)

/-- Before the meeting time the first walk stays in the half-space and the second one is within one of it
(book lines 1886-1894): if the coupled pair exits the ball of radius `R` before the walks meet, the first walk
exits the ball of radius `R - 1` before leaving the half-space `{z_i ≤ x_i}`. -/
theorem exit_before_meet_subset {R : ℝ} (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ)
    (h : Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} (reflectPath d x i ω) <
      Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} (reflectPath d x i ω)) :
    ∃ n : ℕ, Digraph.hitTime (zdBallAt d x (R - 1))ᶜ (fun m => lazyX d x i ω m) ≤
        Digraph.hitTime {y : Fin d → ℤ | x i < y i} (fun m => lazyX d x i ω m) ∧
      Digraph.hitTime (zdBallAt d x (R - 1))ᶜ (fun m => lazyX d x i ω m) ≤ (n : ℕ∞) := by
  have hne : Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} (reflectPath d x i ω) ≠ ⊤ :=
    ne_top_of_lt h
  obtain ⟨t, ht, hteq⟩ := Digraph.hitT_attain _ _ hne
  have hbm : ∀ s, s ≤ t → (reflectPath d x i ω s).1 ≠ (reflectPath d x i ω s).2 := by
    intro s hs heq
    have h1 := Digraph.hitT_le_of_mem {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} (reflectPath d x i ω) s heq
    have h2 : ((s : ℕ) : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast hs
    rw [hteq] at h
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 h2)
  have hcb := fun s (hs : s ≤ t) => coupling_before_meet x i (couplingInv_path x i ω s) (hbm s hs)
  have hmem : lazyX d x i ω t ∈ (zdBallAt d x (R - 1))ᶜ := by
    obtain ⟨_, hY⟩ := hcb t le_rfl
    simp only [zdBallAt, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    unfold lazyX
    rcases ht with h1 | h1
    · simp only [zdBallAt, Set.mem_setOf_eq, not_lt] at h1; linarith
    · simp only [zdBallAt, Set.mem_setOf_eq, not_lt] at h1; linarith
  have hTR := Digraph.hitT_le_of_mem _ (fun m => lazyX d x i ω m) t hmem
  refine ⟨t, ?_, hTR⟩
  by_contra hlt
  rw [not_le] at hlt
  have hlt' := lt_of_lt_of_le hlt hTR
  obtain ⟨u, hu, hueq⟩ := Digraph.hitT_attain _ _ (ne_top_of_lt hlt')
  rw [hueq] at hlt'
  have hut : u ≤ t := by exact_mod_cast hlt'.le
  have := (hcb u hut).1
  exact absurd hu (not_lt.2 this)

/-- `l.reflectioncoupling` (book lines 1806-1826, proof 1883-1906): the invariants of the coupling (`coupling_before_meet`), the reduction to the first walk exiting
`𝔹^∙(x, R - 1)` before leaving `{z_i ≤ x_i}` (`exit_before_meet_subset`), the equality with simple random walk (`lazy_E_eq_simple`, FILL), and `l.slicedball`
with `b = e_i`, `r = 0`, `R - 1` (`simple_exit_le`). -/
theorem reflectioncoupling (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (i : Fin d) :
    (driverLaw {ω | Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} (reflectPath d x i ω) <
      Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} (reflectPath d x i ω)}).toReal ≤ 4 * d / R := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set S := {ω | Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} (reflectPath d x i ω) <
      Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} (reflectPath d x i ω)} with hS
  by_cases hR2 : R < 2
  · have h1 : (driverLaw S).toReal ≤ 1 := measureReal_le_one
    have h2 : (1 : ℝ) ≤ 4 * d / R := by
      rw [le_div_iff₀ hR]; nlinarith
    linarith
  · rw [not_lt] at hR2
    have hR1 : 0 < R - 1 := by linarith
    set B : ℝ := d * ((R - 1) + 1) / (R - 1) ^ 2 with hB
    have hB0 : 0 ≤ B := by positivity
    have hBle : B ≤ 4 * d / R := by
      rw [hB, div_le_div_iff₀ (by positivity) hR]
      have : R * R ≤ 4 * (R - 1) ^ 2 := by nlinarith
      nlinarith [(by positivity : (0 : ℝ) ≤ d)]
    refine le_trans ?_ hBle
    -- exiting `𝔹(x, R)` before the meeting: the first walk exits `𝔹(x, R - 1)` before leaving the half-space
    set Ev : Set (ℕ → ℝ) := {ω | Digraph.hitTime (zdBallAt d x (R - 1))ᶜ (fun m => lazyX d x i ω m) ≤
        Digraph.hitTime {y : Fin d → ℤ | x i < y i} (fun m => lazyX d x i ω m)} with hEv
    have hsub : S ⊆ Ev := fun ω hω => (exit_before_meet_subset x i ω hω).choose_spec.1
    calc (driverLaw S).toReal ≤ (driverLaw Ev).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      -- the probability of this event is the same for lazy and simple random walk
      _ = (driverLaw (simpleExitEvent d x i (R - 1))).toReal := lazy_E_eq_simple hd1 hR1 x i
      -- `l.slicedball` with `b = e_i`, `r = 0` and `R - 1` in place of `R`
      _ ≤ B := simple_exit_le hd1 hR1 x i

end LaplacianGrowth.PolynomialGrowth
