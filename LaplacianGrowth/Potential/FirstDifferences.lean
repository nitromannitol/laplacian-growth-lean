import LaplacianGrowth.Potential.ReflectionCouplingProof

/-!
# `l.first-differences` (`chapter-discrete-potential-theory.tex`, lines 1915-1953) and `t.polynomialgrowth` (lines 1961-1984)

Both walks of the reflection coupling are lazy random walks: the lazy step of the second walk is a permutation of the lazy step of the first one
(book lines 1745-1790). Optional stopping for each walk at the time `T = τ_R ∧ T_meet` then gives `h(x + 𝐞_i) - h(x) = E[h(Y_T) - h(X_T)]`.
-/

namespace LaplacianGrowth.PolynomialGrowth

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ}

/-- The second walk of the coupling also takes a lazy step: the sum over the four outcomes. -/
theorem sum_second_stepAux (g : (Fin d → ℤ) → ℝ) (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j : Fin d) :
    ∑ c ∈ Finset.range 4, g (stepAux d i p j.val c).2 =
      g (p.2 + Pi.single j 1) + g (p.2 - Pi.single j 1) + 2 * g p.2 := by
  have he : unitVec d j.val = Pi.single j 1 := unitVec_eq_single j
  unfold stepAux
  simp only [he, Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases hA : p.1 = p.2 ∨ j.val ≠ i.val
  · simp [hA]; ring
  · by_cases hB : 1 < p.2 i - p.1 i
    · simp only [if_neg hA, if_pos hB]; simp [sub_eq_add_neg]; ring
    · simp only [if_neg hA, if_neg hB]; simp [sub_eq_add_neg]; ring

theorem stepAux_second_mem (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j : Fin d) (c : ℕ) :
    (stepAux d i p j.val c).2 = p.2 ∨ (stepAux d i p j.val c).2 = p.2 + Pi.single j 1 ∨ (stepAux d i p j.val c).2 = p.2 - Pi.single j 1 := by
  have he : unitVec d j.val = Pi.single j 1 := unitVec_eq_single j
  unfold stepAux
  simp only [he]
  by_cases hA : p.1 = p.2 ∨ j.val ≠ i.val
  · rw [if_pos hA]; simp only []; split_ifs <;> simp [sub_eq_add_neg]
  · rw [if_neg hA]
    by_cases hB : 1 < p.2 i - p.1 i
    · rw [if_pos hB]; simp only []; split_ifs <;> simp [sub_eq_add_neg]
    · rw [if_neg hB]; split_ifs <;> simp [sub_eq_add_neg]

theorem nsq_stepAux_second_le (i : Fin d) (p : (Fin d → ℤ) × (Fin d → ℤ)) {k : ℕ} (hk : k < 4 * d) :
    BallExit.nsq (stepAux d i p (k / 4) (k % 4)).2 ≤ 2 * BallExit.nsq p.2 + 2 := by
  have hj : k / 4 < d := by omega
  have := stepAux_second_mem i p ⟨k / 4, hj⟩ (k % 4)
  have h0 := BallExit.nsq_nonneg p.2
  simp only [] at this
  rcases this with h | h | h
  · rw [h]; linarith
  · rw [h]; exact (nsq_pm_le p.2 ⟨k / 4, hj⟩).1
  · rw [h]; exact (nsq_pm_le p.2 ⟨k / 4, hj⟩).2

/-- A component `P` of the pair of walks behaves as a lazy random walk (the lazy steps of the coupling). -/
def IsLazyComp (d : ℕ) (i : Fin d) (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) : Prop :=
  (∀ (g : (Fin d → ℤ) → ℝ) (p : (Fin d → ℤ) × (Fin d → ℤ)),
    ∑ k ∈ Finset.range (4 * d), g (P (stepAux d i p (k / 4) (k % 4))) = 4 * d * g (P p) + (zd d).laplacian g (P p)) ∧
  ∀ (p : (Fin d → ℤ) × (Fin d → ℤ)) (k : ℕ), k < 4 * d →
    BallExit.nsq (P (stepAux d i p (k / 4) (k % 4))) ≤ 2 * BallExit.nsq (P p) + 2

theorem sum_lazy_gen (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) (i : Fin d)
    (hP : ∀ (g : (Fin d → ℤ) → ℝ) (p : (Fin d → ℤ) × (Fin d → ℤ)) (j : Fin d),
      ∑ c ∈ Finset.range 4, g (P (stepAux d i p j.val c)) = g (P p + Pi.single j 1) + g (P p - Pi.single j 1) + 2 * g (P p))
    (g : (Fin d → ℤ) → ℝ) (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    ∑ k ∈ Finset.range (4 * d), g (P (stepAux d i p (k / 4) (k % 4))) = 4 * d * g (P p) + (zd d).laplacian g (P p) := by
  rw [sum_range_four_mul (fun j c => g (P (stepAux d i p j c))) d,
    Finset.sum_range (fun j : ℕ => ∑ c ∈ Finset.range 4, g (P (stepAux d i p j c)))]
  have : ∀ j : Fin d, ∑ c ∈ Finset.range 4, g (P (stepAux d i p j.val c)) =
      (g (P p + Pi.single j 1) + g (P p - Pi.single j 1) - 2 * g (P p)) + 4 * g (P p) := fun j => by
    rw [hP]; ring
  simp only [this, Finset.sum_add_distrib]
  rw [zd_laplacian_apply]
  simp
  ring

theorem isLazyComp_fst (i : Fin d) : IsLazyComp d i Prod.fst :=
  ⟨fun g p => sum_lazy_gen Prod.fst i (fun g p j => sum_first_stepAux g i p j) g p,
    fun p _ hk => nsq_stepAux_first_le i p hk⟩

theorem isLazyComp_snd (i : Fin d) : IsLazyComp d i Prod.snd :=
  ⟨fun g p => sum_lazy_gen Prod.snd i (fun g p j => sum_second_stepAux g i p j) g p,
    fun p _ hk => nsq_stepAux_second_le i p hk⟩

theorem comp_nsq_bound {P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)} {i : Fin d} (hP : IsLazyComp d i P) (hd : 1 ≤ d)
    (x : Fin d → ℤ) (n : ℕ) (hP0 : ∃ C, BallExit.nsq (P (x, x + unitVec d i.val)) ≤ C) :
    ∃ C : ℝ, ∀ ω, BallExit.nsq (P (reflectPath d x i ω n)) ≤ C := by
  induction n with
  | zero => obtain ⟨C, hC⟩ := hP0; exact ⟨C, fun ω => hC⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨2 * C + 2, fun ω => ?_⟩
    have := hP.2 (reflectPath d x i ω n) (kk d (ω n)) (kk_lt hd _)
    have h2 := hC ω
    show BallExit.nsq (P (stepAux d i (reflectPath d x i ω n) (kk d (ω n) / 4) (kk d (ω n) % 4))) ≤ _
    linarith

theorem measurable_comp_path (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) (g : (Fin d → ℤ) → ℝ) :
    Measurable[driverSigma n] fun ω => g (P (reflectPath d x i ω n)) :=
  (measurable_of_countable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => g (P p))).comp (measurable_reflectPath x i n)

/-- One step of a component of the coupled pair: `∫_s g(P_{n+1}) = ∫_s g(P_n) + (4d)⁻¹ ∫_s Δg(P_n)` for events `s` of the first `n` instructions
(book lines 1744-1752: the step has the law of a lazy random walk step whatever the position of the other walk). -/
theorem setIntegral_comp_succ (hd : 1 ≤ d) {P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)} {i : Fin d} (hP : IsLazyComp d i P)
    (hP0 : ∀ x : Fin d → ℤ, ∃ C, BallExit.nsq (P (x, x + unitVec d i.val)) ≤ C)
    (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (n : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, g (P (reflectPath d x i ω (n + 1))) ∂driverLaw =
      ∫ ω in s, g (P (reflectPath d x i ω n)) ∂driverLaw +
        (4 * d : ℝ)⁻¹ * ∫ ω in s, (zd d).laplacian g (P (reflectPath d x i ω n)) ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (4 * d : ℝ) ≠ 0 := by positivity
  obtain ⟨c, hc⟩ := comp_nsq_bound hP hd x n (hP0 x)
  obtain ⟨M, hM⟩ := bounded_on_nsq g (2 * c + 2)
  obtain ⟨M', hM'⟩ := bounded_on_nsq ((zd d).laplacian g) c
  have hPm := measurable_reflectPath x i n
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  set F : ℕ → (ℕ → ℝ) → ℝ := fun k ω => g (P (stepAux d i (reflectPath d x i ω n) (k / 4) (k % 4))) with hF
  have hFm : ∀ k, Measurable[driverSigma n] (F k) := fun k =>
    (measurable_of_countable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => g (P (stepAux d i p (k / 4) (k % 4))))).comp hPm
  have hFm' : ∀ k, Measurable (F k) := fun k => (hFm k).mono (walkSM_driverSigma_le n) le_rfl
  have hFb : ∀ k, k < 4 * d → ∀ ω, |F k ω| ≤ M := fun k hk ω => hM _ (by
    have := hP.2 (reflectPath d x i ω n) k hk
    have h2 := hc ω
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
  have hdec : ∀ ω, g (P (reflectPath d x i ω (n + 1))) = ∑ k ∈ Finset.range (4 * d), F k ω * selA n {u | kk d u = k} ω := by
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
  have hsum : ∀ ω, ∑ k ∈ Finset.range (4 * d), F k ω =
      4 * d * g (P (reflectPath d x i ω n)) + (zd d).laplacian g (P (reflectPath d x i ω n)) := fun ω => hP.1 g _
  have hprob : ∀ k ∈ Finset.range (4 * d), (stepLaw {u | kk d u = k}).toReal = (4 * d : ℝ)⁻¹ := fun k hk => by
    rw [stepLaw_kk hd (Finset.mem_range.1 hk), ENNReal.toReal_ofReal (by positivity), one_div]
  obtain ⟨M0, hM0⟩ := bounded_on_nsq g c
  have hgi : Integrable (fun ω => g (P (reflectPath d x i ω n))) driverLaw :=
    Integrable.of_bound ((measurable_comp_path P x i n g).mono (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable M0
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hM0 _ (hc ω))
  have hli : Integrable (fun ω => (zd d).laplacian g (P (reflectPath d x i ω n))) driverLaw :=
    Integrable.of_bound ((measurable_comp_path P x i n ((zd d).laplacian g)).mono (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable M'
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hM' _ (hc ω))
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun k hk => (hint2 k hk).integrableOn)]
  rw [Finset.sum_congr rfl (fun k hk => setIntegral_selA_mul n (hAm k) (F k) (hFm k) s hs)]
  rw [Finset.sum_congr rfl (fun k hk => by rw [hprob k hk])]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k hk => (hint k hk).integrableOn)]
  simp_rw [hsum]
  rw [integral_add (hgi.const_mul _).integrableOn hli.integrableOn, integral_const_mul]
  field_simp

/-! ### Stopping a component of the pair -/

/-- The component `P` of the pair, stopped at `T`: `g(P_{n ∧ T})`. -/
noncomputable def stopU (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (g : (Fin d → ℤ) → ℝ)
    (T : (ℕ → ℝ) → ℕ∞) : ℕ → (ℕ → ℝ) → ℝ
  | 0 => fun ω => g (P (reflectPath d x i ω 0))
  | n + 1 => fun ω => if (n : ℕ∞) < T ω then g (P (reflectPath d x i ω (n + 1))) else stopU P x i g T n ω

section stop

variable {P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)} {x : Fin d → ℤ} {i : Fin d} {g : (Fin d → ℤ) → ℝ} {T : (ℕ → ℝ) → ℕ∞}

theorem measurableSet_lt_T (hT : IsStoppingTime BallExit.driverFiltration T) (n : ℕ) :
    MeasurableSet[driverSigma n] {ω | (n : ℕ∞) < T ω} := by
  have h := hT n
  have : {ω | (n : ℕ∞) < T ω} = {ω | T ω ≤ (n : ℕ∞)}ᶜ := by ext ω; simp
  rw [this]
  exact h.compl

theorem measurable_comp_path' (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (n : ℕ) (g : (Fin d → ℤ) → ℝ) :
    Measurable fun ω => g (P (reflectPath d x i ω n)) :=
  (measurable_comp_path P x i n g).mono (walkSM_driverSigma_le n) le_rfl

theorem measurable_stopU (hT : IsStoppingTime BallExit.driverFiltration T) (n : ℕ) : Measurable (stopU P x i g T n) := by
  induction n with
  | zero => exact measurable_comp_path' P x i 0 g
  | succ n ih =>
    exact Measurable.ite (walkSM_driverSigma_le n _ (measurableSet_lt_T hT n)) (measurable_comp_path' P x i (n + 1) g) ih

theorem stopU_eq_of_le (n : ℕ) (ω : ℕ → ℝ) (h : (n : ℕ∞) ≤ T ω) : stopU P x i g T n ω = g (P (reflectPath d x i ω n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (n : ℕ∞) < T ω := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h
    simp [stopU, this]

theorem abs_stopU_le (M : ℝ) (hbd : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → |g (P (reflectPath d x i ω m))| ≤ M) (n : ℕ) (ω : ℕ → ℝ) :
    |stopU P x i g T n ω| ≤ M := by
  induction n with
  | zero => exact hbd ω 0 (by simp)
  | succ n ih =>
    by_cases h : (n : ℕ∞) < T ω
    · simp only [stopU, if_pos h]
      exact hbd ω (n + 1) (by exact_mod_cast Order.add_one_le_of_lt h)
    · simp only [stopU, if_neg h]; exact ih

/-- The mean of the stopped component changes by `(4d)⁻¹ ∫_{n < T} Δg(P_n)` from time `n` to `n + 1` (book lines 182-186
for the stopped process); used for the FILL `lazyX_exit_ae_finite`, where the proof of optional stopping is repeated
by hand as the book allows at lines 242-244. -/
theorem integral_stopU_succ (hd : 1 ≤ d) (hP : IsLazyComp d i P) (hP0 : ∀ x : Fin d → ℤ, ∃ C, BallExit.nsq (P (x, x + unitVec d i.val)) ≤ C)
    (hT : IsStoppingTime BallExit.driverFiltration T) (M : ℝ)
    (hbd : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → |g (P (reflectPath d x i ω m))| ≤ M) (n : ℕ) :
    ∫ ω, stopU P x i g T (n + 1) ω ∂driverLaw = ∫ ω, stopU P x i g T n ω ∂driverLaw +
      (4 * d : ℝ)⁻¹ * ∫ ω in {ω | (n : ℕ∞) < T ω}, (zd d).laplacian g (P (reflectPath d x i ω n)) ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set S : Set (ℕ → ℝ) := {ω | (n : ℕ∞) < T ω} with hS
  have hSm : MeasurableSet[driverSigma n] S := measurableSet_lt_T hT n
  have hSm' : MeasurableSet S := walkSM_driverSigma_le n _ hSm
  have hint : ∀ m, Integrable (stopU P x i g T m) driverLaw := fun m =>
    Integrable.of_bound (measurable_stopU hT m).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_stopU_le M hbd m ω)
  rw [← integral_add_compl hSm' (hint (n + 1)), ← integral_add_compl hSm' (hint n)]
  have h1 : ∫ ω in S, stopU P x i g T (n + 1) ω ∂driverLaw = ∫ ω in S, g (P (reflectPath d x i ω (n + 1))) ∂driverLaw :=
    setIntegral_congr_fun hSm' fun ω hω => by simp [stopU, show (n : ℕ∞) < T ω from hω]
  have h2 : ∫ ω in Sᶜ, stopU P x i g T (n + 1) ω ∂driverLaw = ∫ ω in Sᶜ, stopU P x i g T n ω ∂driverLaw :=
    setIntegral_congr_fun hSm'.compl fun ω hω => by
      have : ¬ (n : ℕ∞) < T ω := hω
      simp [stopU, this]
  have h3 : ∫ ω in S, stopU P x i g T n ω ∂driverLaw = ∫ ω in S, g (P (reflectPath d x i ω n)) ∂driverLaw :=
    setIntegral_congr_fun hSm' fun ω hω => stopU_eq_of_le n ω (le_of_lt hω)
  rw [h1, h2, h3, setIntegral_comp_succ hd hP hP0 g x n S hSm]
  ring

/-- The component at the stopping time. -/
noncomputable def stopG (P : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) (g : (Fin d → ℤ) → ℝ)
    (T : (ℕ → ℝ) → ℕ∞) (ω : ℕ → ℝ) : ℝ := g (P (reflectPath d x i ω (T ω).toNat))

/-- The stopped component `g(P_{n ∧ T})` is measurable with respect to the first `n` instructions. -/
theorem measurable_stopU_sigma (hT : IsStoppingTime BallExit.driverFiltration T) (n : ℕ) :
    Measurable[driverSigma n] (stopU P x i g T n) := by
  induction n with
  | zero => exact measurable_comp_path P x i 0 g
  | succ n ih =>
    exact Measurable.ite (Digraph.schr_driverSigma_mono (Nat.le_succ n) _ (measurableSet_lt_T hT n))
      (measurable_comp_path P x i (n + 1) g) (ih.mono (Digraph.schr_driverSigma_mono (Nat.le_succ n)) le_rfl)

/-- Book lines 1936-1937, "since `h` is harmonic also for lazy random walk": when `Δg = 0` along the path before `T`,
the stopped component `g(P_{n ∧ T})` is a martingale for the instruction filtration. FILL (the step the book takes for
granted; the remark at book lines 182-186): on an event `s` of the first `n` instructions, `g(P_{(n+1) ∧ T})` and
`g(P_{n ∧ T})` agree off `{n < T}`, and on `s ∩ {n < T}` the one-step identity `setIntegral_comp_succ` changes the
mean by `(4d)⁻¹ ∫_{s ∩ {n < T}} Δg(P_n) = 0`. -/
theorem martingale_stopU (hd : 1 ≤ d) (hP : IsLazyComp d i P)
    (hP0 : ∀ x : Fin d → ℤ, ∃ C, BallExit.nsq (P (x, x + unitVec d i.val)) ≤ C)
    (hT : IsStoppingTime BallExit.driverFiltration T) (M : ℝ)
    (hbd : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → |g (P (reflectPath d x i ω m))| ≤ M)
    (hharm : ∀ ω (n : ℕ), (n : ℕ∞) < T ω → (zd d).laplacian g (P (reflectPath d x i ω n)) = 0) :
    Martingale (stopU P x i g T) BallExit.driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hint : ∀ m, Integrable (stopU P x i g T m) driverLaw := fun m =>
    Integrable.of_bound (measurable_stopU hT m).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_stopU_le M hbd m ω)
  refine martingale_of_setIntegral_eq_succ (fun n => (measurable_stopU_sigma hT n).stronglyMeasurable) hint
    fun n s hs => ?_
  have hs' : MeasurableSet[driverSigma n] s := hs
  have hSm : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | (n : ℕ∞) < T ω} := measurableSet_lt_T hT n
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs'
  have hSm' : MeasurableSet {ω : ℕ → ℝ | (n : ℕ∞) < T ω} := walkSM_driverSigma_le n _ hSm
  rw [← integral_inter_add_sdiff hSm' (hint n).integrableOn,
    ← integral_inter_add_sdiff hSm' (hint (n + 1)).integrableOn]
  have h1 : ∫ ω in s ∩ {ω | (n : ℕ∞) < T ω}, stopU P x i g T (n + 1) ω ∂driverLaw =
      ∫ ω in s ∩ {ω | (n : ℕ∞) < T ω}, g (P (reflectPath d x i ω (n + 1))) ∂driverLaw :=
    setIntegral_congr_fun (hsm.inter hSm') fun ω hω => by
      simp [stopU, show (n : ℕ∞) < T ω from hω.2]
  have h2 : ∫ ω in s \ {ω | (n : ℕ∞) < T ω}, stopU P x i g T (n + 1) ω ∂driverLaw =
      ∫ ω in s \ {ω | (n : ℕ∞) < T ω}, stopU P x i g T n ω ∂driverLaw :=
    setIntegral_congr_fun (hsm.diff hSm') fun ω hω => by
      have : ¬ (n : ℕ∞) < T ω := hω.2
      simp [stopU, this]
  have h3 : ∫ ω in s ∩ {ω | (n : ℕ∞) < T ω}, stopU P x i g T n ω ∂driverLaw =
      ∫ ω in s ∩ {ω | (n : ℕ∞) < T ω}, g (P (reflectPath d x i ω n)) ∂driverLaw :=
    setIntegral_congr_fun (hsm.inter hSm') fun ω hω => stopU_eq_of_le n ω (le_of_lt hω.2)
  have h4 : ∫ ω in s ∩ {ω | (n : ℕ∞) < T ω}, (zd d).laplacian g (P (reflectPath d x i ω n)) ∂driverLaw = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) (hsm.inter hSm') fun ω hω => hharm ω n hω.2]
    simp
  rw [h1, h2, h3, setIntegral_comp_succ hd hP hP0 g x n _ (hs'.inter hSm), h4]
  ring

/-- Book lines 1936-1942: since `h` is harmonic also for lazy random walk (`martingale_stopU`), optional stopping
(`t.DOST`(a), the library's `martingale_optionalStopping`, with the bound `|g(P_{n ∧ T})| ≤ M` and `T < ∞` almost
surely) gives `E g(P_T) = g(P_0)` for each walk of the coupling. -/
theorem integral_stopG_harmonic (hd : 1 ≤ d) (hP : IsLazyComp d i P) (hP0 : ∀ x : Fin d → ℤ, ∃ C, BallExit.nsq (P (x, x + unitVec d i.val)) ≤ C)
    (hT : IsStoppingTime BallExit.driverFiltration T) (M : ℝ)
    (hbd : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → |g (P (reflectPath d x i ω m))| ≤ M)
    (hharm : ∀ ω (n : ℕ), (n : ℕ∞) < T ω → (zd d).laplacian g (P (reflectPath d x i ω n)) = 0)
    (hfin : ∀ᵐ ω ∂driverLaw, T ω ≠ ⊤) :
    Integrable (stopG P x i g T) driverLaw ∧ ∫ ω, stopG P x i g T ω ∂driverLaw = g (P (x, x + unitVec d i.val)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hM := martingale_stopU hd hP hP0 hT M hbd hharm
  have hbdZ : ∀ n, ∀ᵐ ω ∂driverLaw, |stoppedProcess (stopU P x i g T) T n ω| ≤ M := fun n =>
    ae_of_all _ fun ω => by
      rw [BallExit.stoppedProcess_eq_toNat]
      exact abs_stopU_le M hbd _ ω
  -- optional stopping, `t.DOST`(a)
  obtain ⟨hI, hval⟩ := martingale_optionalStopping driverLaw BallExit.driverFiltration (stopU P x i g T) T hM hT hfin
    (Or.inl ⟨fun _ => M, integrable_const M, hbdZ⟩)
  -- the stopped martingale at the time `T` is `g(P_T)`
  have hsv : stoppedValue (stopU P x i g T) T =ᵐ[driverLaw] stopG P x i g T := by
    filter_upwards [hfin] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hω
    have e : stoppedValue (stopU P x i g T) T ω = stopU P x i g T k ω := by
      show stopU P x i g T (T ω).untopA ω = _
      rw [← hk]
      rfl
    rw [e, stopU_eq_of_le k ω hk.le, stopG, ← hk, ENat.toNat_coe]
  refine ⟨hI.congr hsv, ?_⟩
  rw [← integral_congr_ae hsv, hval]
  simp [stopU, reflectPath]

end stop

/-! ### The first walk leaves a ball almost surely -/

theorem laplacian_nsq_shift (x y : Fin d → ℤ) : (zd d).laplacian (fun w => BallExit.nsq (w - x)) y = 2 * d := by
  rw [zd_laplacian_apply]
  have : ∀ j : Fin d, BallExit.nsq (y + Pi.single j 1 - x) + BallExit.nsq (y - Pi.single j 1 - x) - 2 * BallExit.nsq (y - x) = 2 := fun j => by
    have e1 : y + Pi.single j 1 - x = (y - x) + Pi.single j 1 := add_sub_right_comm _ _ _
    have e2 : y - Pi.single j 1 - x = (y - x) - Pi.single j 1 := sub_right_comm _ _ _
    rw [e1, e2, BallExit.nsq_add_single, BallExit.nsq_sub_single]; ring
  simp only [this]
  simp
  ring

theorem nsq_lazyX_succ_le (hd : 1 ≤ d) (x : Fin d → ℤ) (i : Fin d) (ω : ℕ → ℝ) (n : ℕ) :
    BallExit.nsq (lazyX d x i ω (n + 1) - x) ≤ 2 * BallExit.nsq (lazyX d x i ω n - x) + 2 := by
  have hk := kk_lt hd (ω n)
  have hj : kk d (ω n) / 4 < d := by omega
  have := stepAux_first_mem i (reflectPath d x i ω n) ⟨kk d (ω n) / 4, hj⟩ (kk d (ω n) % 4)
  have h0 := BallExit.nsq_nonneg (lazyX d x i ω n - x)
  show BallExit.nsq ((stepAux d i (reflectPath d x i ω n) (kk d (ω n) / 4) (kk d (ω n) % 4)).1 - x) ≤ _
  rcases this with h | h | h
  · simp only [] at h; rw [h]; show BallExit.nsq (lazyX d x i ω n - x) ≤ _; linarith
  · simp only [] at h; rw [h, add_sub_right_comm]; exact (nsq_pm_le (lazyX d x i ω n - x) _).1
  · simp only [] at h; rw [h, sub_right_comm]; exact (nsq_pm_le (lazyX d x i ω n - x) _).2

/-- FILL: the exit time `T` of the lazy walk from the ball is finite almost surely (the printed proof uses it without
proof when it applies optional stopping at `T`). -/
theorem lazyX_exit_ae_finite (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (i : Fin d) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime (zdBallAt d x R)ᶜ (fun m => lazyX d x i ω m) ≠ ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set T : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime (zdBallAt d x R)ᶜ (fun m => lazyX d x i ω m) with hT
  have hTs : IsStoppingTime BallExit.driverFiltration T := isStoppingTime_hitTime_lazyX x i _
  set g : (Fin d → ℤ) → ℝ := fun w => BallExit.nsq (w - x) with hg
  set M : ℝ := 2 * R ^ 2 + 2 with hM
  have hbd : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → |g (Prod.fst (reflectPath d x i ω m))| ≤ M := by
    intro ω m hm
    show |BallExit.nsq (lazyX d x i ω m - x)| ≤ M
    rw [abs_of_nonneg (BallExit.nsq_nonneg _)]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : lazyX d x i ω 0 = x := rfl
      rw [this, sub_self]
      have : BallExit.nsq (0 : Fin d → ℤ) = 0 := by simp [BallExit.nsq]
      rw [this, hM]; positivity
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hlt : (m' : ℕ∞) < T ω := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m') hm
      have hin : zdNorm (lazyX d x i ω m' - x) < R := by
        by_contra hc
        exact absurd (Digraph.hitT_le_of_mem _ (fun m => lazyX d x i ω m) m' (show lazyX d x i ω m' ∈ (zdBallAt d x R)ᶜ from hc)) (not_le.2 hlt)
      have h1 := nsq_lazyX_succ_le hd x i ω m'
      have h2 : BallExit.nsq (lazyX d x i ω m' - x) ≤ R ^ 2 := by
        rw [← BallExit.zdNorm_sq]
        have := BallExit.zdNorm_nonneg (lazyX d x i ω m' - x)
        nlinarith
      rw [hM]; linarith
  have hP0 : ∀ y : Fin d → ℤ, ∃ C, BallExit.nsq (Prod.fst (y, y + unitVec d i.val)) ≤ C := fun y => ⟨_, le_rfl⟩
  have hint : ∀ n, Integrable (stopU Prod.fst x i g T n) driverLaw := fun n =>
    Integrable.of_bound (measurable_stopU hTs n).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact abs_stopU_le M hbd n ω)
  -- the identity `E U_n = (1/2) Σ_{m<n} P(m < T)`
  have hid : ∀ n : ℕ, ∫ ω, stopU Prod.fst x i g T n ω ∂driverLaw =
      ∑ m ∈ Finset.range n, 1 / 2 * (driverLaw {ω | (m : ℕ∞) < T ω}).toReal := by
    intro n
    induction n with
    | zero => simp [stopU, g, reflectPath, BallExit.nsq]
    | succ n ih =>
      rw [integral_stopU_succ hd (isLazyComp_fst i) hP0 hTs M hbd n, ih, Finset.sum_range_succ]
      congr 1
      have : ∀ ω, (zd d).laplacian g (Prod.fst (reflectPath d x i ω n)) = 2 * d := fun ω => laplacian_nsq_shift x _
      simp only [this]
      rw [setIntegral_const, Measure.real, smul_eq_mul]
      field_simp
      ring
  have hle : ∀ n : ℕ, ∑ m ∈ Finset.range n, 1 / 2 * (driverLaw {ω | (m : ℕ∞) < T ω}).toReal ≤ M := fun n => by
    rw [← hid n]
    have := abs_stopU_le M hbd n
    calc _ ≤ ∫ ω, M ∂driverLaw := integral_mono (hint n) (integrable_const _) fun ω => (le_abs_self _).trans (this ω)
      _ = M := by simp
  set p : ℝ := (driverLaw {ω | T ω = ⊤}).toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hpm : ∀ m : ℕ, p ≤ (driverLaw {ω | (m : ℕ∞) < T ω}).toReal := fun m =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω (hω : T ω = ⊤) => by
      show (m : ℕ∞) < T ω; rw [hω]; exact ENat.coe_lt_top m)
  have hzero : p = 0 := by
    by_contra hne
    have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / p)
    have h1 : ∑ m ∈ Finset.range n, 1 / 2 * p ≤ ∑ m ∈ Finset.range n, 1 / 2 * (driverLaw {ω | (m : ℕ∞) < T ω}).toReal :=
      Finset.sum_le_sum fun m _ => by have := hpm m; linarith
    have h2 := (h1.trans (hle n))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [div_lt_iff₀ hpos] at hn
    linarith
  have : driverLaw {ω | T ω = ⊤} = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hzero with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  rw [ae_iff]
  simpa using this

/-! ### The maximum principle in the ball and the oscillation -/

/-- A neighbour of a point of the ball lies in the closure `𝔹 ∪ ∂𝔹`. -/
theorem step_mem_closure (x : Fin d → ℤ) (R : ℝ) {y y' : Fin d → ℤ} (hy : y ∈ zdBallAt d x R) (j : Fin d)
    (h : y' = y ∨ y' = y + Pi.single j 1 ∨ y' = y - Pi.single j 1) :
    y' ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R) := by
  by_cases hm : y' ∈ zdBallAt d x R
  · exact Or.inl hm
  · refine Or.inr ⟨hm, y, hy, ?_⟩
    rcases h with h | h | h
    · exact absurd (h ▸ hy) hm
    · rw [h]; exact adj_add_single y j
    · rw [h]; exact DivisibleScaling.AbelianBall.adj_sub_single y j

theorem finite_zdBallAt (x : Fin d → ℤ) (R : ℝ) : (zdBallAt d x R).Finite := by
  refine ((finite_zdBall (d := d) R).image (fun y => y + x)).subset fun y hy => ⟨y - x, ?_, by simp⟩
  exact hy

/-- The maximum and minimum principles: for `h` harmonic in `𝔹^∙(x, R)`, its values on the closure lie between the minimum and the maximum over `∂𝔹^∙(x, R)`. -/
theorem closure_between (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) {z : Fin d → ℤ}
    (hz : z ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) :
    (⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y) ≤ h z ∧ h z ≤ ⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y := by
  have hne : (zdBallAt d x R).Nonempty := ⟨x, by simp [zdBallAt, zdNorm, hR]⟩
  have hfin := finite_zdBallAt x R
  have hbf : ((zd d).outerBoundary (zdBallAt d x R)).Finite := BallExit.outerBoundary_finite _ hfin
  haveI : Finite ((zd d).outerBoundary (zdBallAt d x R)) := hbf.to_subtype
  obtain ⟨_, h1⟩ := zd_discreteMP d hd _ hfin hne h (fun y hy => (hh y hy).le)
  obtain ⟨_, h2⟩ := zd_discreteMP d hd _ hfin hne (fun w => -h w) (fun y hy => by rw [ExercisesGreenProbe.laplacian_neg, hh y hy]; simp)
  obtain ⟨y1, hy1, hy1le⟩ := h1 z hz
  obtain ⟨y2, hy2, hy2le⟩ := h2 z hz
  constructor
  · exact (ciInf_le (Set.finite_range _).bddBelow ⟨y1, hy1⟩).trans hy1le
  · have : h z ≤ h y2 := by linarith
    exact this.trans (le_ciSup (Set.finite_range (fun y : (zd d).outerBoundary (zdBallAt d x R) => h y)).bddAbove ⟨y2, hy2⟩)

/-- Book lines 1930-1931 (`65beea4`): "By the maximum and minimum principles, the oscillation of `h` on the closure of `𝔹^∙(x, R)` equals its
boundary oscillation." The supremum and the infimum of `h` over the closure `𝔹^∙(x, R) ∪ ∂𝔹^∙(x, R)` are those over `∂𝔹^∙(x, R)`: one
inequality is `closure_between`, the other holds because the boundary is part of the closure. -/
theorem closure_osc_eq (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) :
    (⨆ z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h z) -
        ⨅ z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h z =
      (⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y := by
  have hfin := finite_zdBallAt x R
  have hbf : ((zd d).outerBoundary (zdBallAt d x R)).Finite := BallExit.outerBoundary_finite _ hfin
  have hCf : (zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)).Finite := hfin.union hbf
  haveI : Finite ((zd d).outerBoundary (zdBallAt d x R)) := hbf.to_subtype
  haveI : Finite ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) := hCf.to_subtype
  have hxb : x ∈ zdBallAt d x R := by simp [zdBallAt, zdNorm, hR]
  have hDne := (zd_discreteMP d hd _ hfin ⟨x, hxb⟩ h (fun y hy => (hh y hy).le)).1
  haveI : Nonempty ((zd d).outerBoundary (zdBallAt d x R)) := hDne.to_subtype
  haveI : Nonempty ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) := ⟨⟨x, Or.inl hxb⟩⟩
  have hsup : (⨆ z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h z) =
      ⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y :=
    le_antisymm (ciSup_le fun z => (closure_between hd hR x h hh z.2).2)
      (ciSup_le fun y => le_ciSup (f := fun z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) => h z)
        (Set.finite_range _).bddAbove ⟨y.1, Or.inr y.2⟩)
  have hinf : (⨅ z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h z) =
      ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y :=
    le_antisymm (le_ciInf fun y => ciInf_le (f := fun z : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) => h z)
        (Set.finite_range _).bddBelow ⟨y.1, Or.inr y.2⟩)
      (le_ciInf fun z => (closure_between hd hR x h hh z.2).1)
  rw [hsup, hinf]

/-! ### The first differences bound -/

theorem measurable_pairPath (x : Fin d → ℤ) (i : Fin d) : Measurable fun ω : ℕ → ℝ => fun m : ℕ => reflectPath d x i ω m :=
  measurable_pi_lambda _ fun m => (measurable_reflectPath x i m).mono (walkSM_driverSigma_le m) le_rfl

theorem isStoppingTime_hitTime_pair (x : Fin d → ℤ) (i : Fin d) (A : Set ((Fin d → ℤ) × (Fin d → ℤ))) :
    IsStoppingTime BallExit.driverFiltration (fun ω => Digraph.hitTime A (fun m => reflectPath d x i ω m)) := by
  intro n
  have hset : {ω : ℕ → ℝ | Digraph.hitTime A (fun m => reflectPath d x i ω m) ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1), {ω | reflectPath d x i ω k ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro h
      have hne : Digraph.hitTime A (fun m => reflectPath d x i ω m) ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) h
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain A _ hne
      refine ⟨j, ?_, hj⟩
      rw [hjeq] at h
      have : j ≤ n := by exact_mod_cast h
      omega
    · rintro ⟨k, hk, hkA⟩
      exact (Digraph.hitT_le_of_mem A (fun m => reflectPath d x i ω m) k hkA).trans (by exact_mod_cast Nat.lt_succ_iff.1 hk)
  change MeasurableSet[driverSigma n] {ω : ℕ → ℝ | Digraph.hitTime A (fun m => reflectPath d x i ω m) ≤ (n : ℕ∞)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : MeasurableSet[driverSigma k] {ω : ℕ → ℝ | reflectPath d x i ω k ∈ A} :=
    measurable_reflectPath x i k (Set.to_countable A).measurableSet
  exact Digraph.schr_driverSigma_mono hkn _ this

/-- Lines 1935-1938, stopping both walks at `T = τ_R ∧ T_meet`: if at the time before `m` both walks of the coupling
are in `𝔹^∙(x, R)` (or `m = 0`), then at time `m` both are in its closure `𝔹^∙(x, R) ∪ ∂𝔹^∙(x, R)`, one lazy step
leaving the ball at most to its outer boundary. -/
theorem reflectPath_mem_closure (hd1 : 1 ≤ d) {x : Fin d → ℤ} {R : ℝ} (hxb : x ∈ zdBallAt d x R) (i : Fin d)
    (ω : ℕ → ℝ) (m : ℕ) (hprev : ∀ m', m = m' + 1 →
      (reflectPath d x i ω m').1 ∈ zdBallAt d x R ∧ (reflectPath d x i ω m').2 ∈ zdBallAt d x R) :
    (reflectPath d x i ω m).1 ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R) ∧
      (reflectPath d x i ω m).2 ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R) := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    refine ⟨Or.inl hxb, ?_⟩
    show x + unitVec d i.val ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)
    exact step_mem_closure x R hxb i (Or.inr (Or.inl (by rw [unitVec_eq_single])))
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨h1, h2⟩ := hprev m' rfl
    have hk := kk_lt hd1 (ω m')
    have hj : kk d (ω m') / 4 < d := by omega
    constructor
    · exact step_mem_closure x R h1 ⟨kk d (ω m') / 4, hj⟩ (stepAux_first_mem i _ ⟨kk d (ω m') / 4, hj⟩ (kk d (ω m') % 4))
    · exact step_mem_closure x R h2 ⟨kk d (ω m') / 4, hj⟩ (stepAux_second_mem i _ ⟨kk d (ω m') / 4, hj⟩ (kk d (ω m') % 4))

/-- Book lines 1933-1951 (`l.first-differences`, the case `R > 4d` in `first_differences_aux`): start the reflection
coupling at `x` and `x + 𝐞_i`, stop at `T = τ_R ∧ T_meet`; optional stopping gives `h(x + 𝐞_i) - h(x) = E[h(Y_T) - h(X_T)]`,
the integrand vanishes if the walks meet by `τ_R` and is otherwise at most the boundary oscillation (both walks are in
the closure of the ball up to `T`, `reflectPath_mem_closure`), and `l.reflectioncoupling` bounds `P{τ_R < T_meet} ≤ 4d/R`. -/
theorem first_diff_core (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) (i : Fin d) :
    |h (x + Pi.single i 1) - h x| ≤ 4 * d / R *
      ((⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : 1 ≤ d := by omega
  set cl : Set (Fin d → ℤ) := zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R) with hcl
  set osc : ℝ := (⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y with hosc
  have hxb : x ∈ zdBallAt d x R := by simp [zdBallAt, zdNorm, hR]
  have hosc0 : 0 ≤ osc := by
    have := closure_between hd1 hR x h hh (Or.inl hxb : x ∈ cl)
    rw [hosc]; linarith [this.1, this.2]
  have hoscb : ∀ z ∈ cl, ∀ w ∈ cl, |h z - h w| ≤ osc := fun z hz w hw => by
    have h1 := closure_between hd1 hR x h hh hz
    have h2 := closure_between hd1 hR x h hh hw
    rw [abs_le, hosc]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨M, hM⟩ : ∃ M, ∀ y ∈ cl, |h y| ≤ M := by
    have hfin : cl.Finite := (finite_zdBallAt x R).union (BallExit.outerBoundary_finite _ (finite_zdBallAt x R))
    obtain ⟨M, hM⟩ := (hfin.image fun y => |h y|).bddAbove
    exact ⟨M, fun y hy => hM ⟨y, hy, rfl⟩⟩
  set Pset : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} with hPset
  set Mset : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | p.1 = p.2} with hMset
  set τ : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime Pset (fun m => reflectPath d x i ω m) with hτ
  set Tm : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime Mset (fun m => reflectPath d x i ω m) with hTm
  set T : (ℕ → ℝ) → ℕ∞ := fun ω => min (τ ω) (Tm ω) with hT
  have hTs : IsStoppingTime BallExit.driverFiltration T :=
    (isStoppingTime_hitTime_pair x i Pset).min (isStoppingTime_hitTime_pair x i Mset)
  -- before the time `T` both walks are in the ball
  have hin : ∀ ω (m : ℕ), (m : ℕ∞) < T ω → (reflectPath d x i ω m).1 ∈ zdBallAt d x R ∧ (reflectPath d x i ω m).2 ∈ zdBallAt d x R := by
    intro ω m hm
    have hm' : (m : ℕ∞) < τ ω := lt_of_lt_of_le hm (min_le_left _ _)
    by_contra hc
    have : reflectPath d x i ω m ∈ Pset := by
      rw [hPset, Set.mem_setOf_eq]; by_contra hc2; push Not at hc2; exact hc hc2
    exact absurd (Digraph.hitT_le_of_mem _ _ m this) (not_le.2 hm')
  have hmem : ∀ ω (m : ℕ), (m : ℕ∞) ≤ T ω → (reflectPath d x i ω m).1 ∈ cl ∧ (reflectPath d x i ω m).2 ∈ cl :=
    fun ω m hm => reflectPath_mem_closure hd1 hxb i ω m fun m' hm' => hin ω m' (by
      subst hm'
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m') hm)
  -- the exit time is finite almost surely
  have hfin : ∀ᵐ ω ∂driverLaw, T ω ≠ ⊤ := by
    filter_upwards [lazyX_exit_ae_finite hd1 hR x i] with ω hω
    obtain ⟨t, ht, hteq⟩ := Digraph.hitT_attain _ _ hω
    have : reflectPath d x i ω t ∈ Pset := Or.inl ht
    have h1 : τ ω ≤ (t : ℕ∞) := Digraph.hitT_le_of_mem _ _ t this
    intro hT'
    have h2 : τ ω = ⊤ := by
      rw [hT, min_eq_top] at hT'; exact hT'.1
    rw [h2] at h1
    exact absurd h1 (by simp)
  have hP0 : ∀ y : Fin d → ℤ, ∃ C, BallExit.nsq (Prod.fst (y, y + unitVec d i.val)) ≤ C := fun y => ⟨_, le_rfl⟩
  have hP0' : ∀ y : Fin d → ℤ, ∃ C, BallExit.nsq (Prod.snd (y, y + unitVec d i.val)) ≤ C := fun y => ⟨_, le_rfl⟩
  have E1 := integral_stopG_harmonic (P := Prod.fst) (x := x) (i := i) (g := h) (T := T) hd1 (isLazyComp_fst i) hP0 hTs M
    (fun ω m hm => hM _ (hmem ω m hm).1)
    (fun ω n hn => hh _ (hin ω n hn).1) hfin
  have E2 := integral_stopG_harmonic (P := Prod.snd) (x := x) (i := i) (g := h) (T := T) hd1 (isLazyComp_snd i) hP0' hTs M
    (fun ω m hm => hM _ (hmem ω m hm).2)
    (fun ω n hn => hh _ (hin ω n hn).2) hfin
  -- the event `τ < T_meet`
  set A : Set (ℕ → ℝ) := {ω | τ ω < Tm ω} with hA
  have hτm : Measurable τ := (Digraph.measurable_hitTime _).comp (measurable_pairPath x i)
  have hTmm : Measurable Tm := (Digraph.measurable_hitTime _).comp (measurable_pairPath x i)
  have hAm : MeasurableSet A := (hτm.prodMk hTmm) (Set.to_countable {p : ℕ∞ × ℕ∞ | p.1 < p.2}).measurableSet
  have hpt : ∀ᵐ ω ∂driverLaw, |stopG Prod.snd x i h T ω - stopG Prod.fst x i h T ω| ≤ A.indicator (fun _ => osc) ω := by
    filter_upwards [hfin] with ω hω
    have hTt : T ω = (((T ω).toNat : ℕ) : ℕ∞) := (ENat.coe_toNat hω).symm
    set t := (T ω).toNat with ht
    have hc := hmem ω t (le_of_eq hTt.symm)
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      exact hoscb _ hc.2 _ hc.1
    · rw [Set.indicator_of_notMem hωA]
      have hle : Tm ω ≤ τ ω := not_lt.1 hωA
      have hTeq : T ω = Tm ω := min_eq_right hle
      have hne : Tm ω ≠ ⊤ := by rw [← hTeq]; exact hω
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hne
      have hjt : j = t := by
        have : ((j : ℕ) : ℕ∞) = ((t : ℕ) : ℕ∞) := hjeq.symm.trans (hTeq.symm.trans hTt)
        exact_mod_cast this
      rw [hjt] at hj
      have hjj : (reflectPath d x i ω t).1 = (reflectPath d x i ω t).2 := hj
      show |h (reflectPath d x i ω t).2 - h (reflectPath d x i ω t).1| ≤ 0
      rw [hjj]; simp
  have hindi : Integrable (A.indicator fun _ => osc) driverLaw := (integrable_const _).indicator hAm
  have hdiff : h (x + Pi.single i 1) - h x = ∫ ω, (stopG Prod.snd x i h T ω - stopG Prod.fst x i h T ω) ∂driverLaw := by
    rw [integral_sub E2.1 E1.1, E2.2, E1.2]
    simp [unitVec_eq_single]
  have hbound := reflectioncoupling hd hR x i
  calc |h (x + Pi.single i 1) - h x| = |∫ ω, (stopG Prod.snd x i h T ω - stopG Prod.fst x i h T ω) ∂driverLaw| := by rw [hdiff]
    _ ≤ ∫ ω, |stopG Prod.snd x i h T ω - stopG Prod.fst x i h T ω| ∂driverLaw := abs_integral_le_integral_abs
    _ ≤ ∫ ω, A.indicator (fun _ => osc) ω ∂driverLaw := integral_mono_ae (E2.1.sub E1.1).abs hindi hpt
    _ = osc * (driverLaw A).toReal := by
      rw [integral_indicator_const _ hAm, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ osc * (4 * d / R) := mul_le_mul_of_nonneg_left hbound hosc0
    _ = 4 * d / R * osc := by ring

/-! ### Reflection in the centre -/

/-- The reflection `y ↦ 2x - y` of `ℤ^d` in the point `x`. -/
def refl (x y : Fin d → ℤ) : Fin d → ℤ := (2 : ℤ) • x - y

theorem refl_refl (x y : Fin d → ℤ) : refl x (refl x y) = y := by
  unfold refl; abel

theorem zdNorm_refl_sub (x y : Fin d → ℤ) : zdNorm (refl x y - x) = zdNorm (y - x) := by
  unfold zdNorm
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

theorem refl_mem_ball (x : Fin d → ℤ) (R : ℝ) (y : Fin d → ℤ) : refl x y ∈ zdBallAt d x R ↔ y ∈ zdBallAt d x R := by
  simp only [zdBallAt, Set.mem_setOf_eq, zdNorm_refl_sub]

theorem laplacian_refl (x : Fin d → ℤ) (h : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    (zd d).laplacian (fun w => h (refl x w)) y = (zd d).laplacian h (refl x y) := by
  rw [zd_laplacian_apply, zd_laplacian_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : refl x (y + Pi.single l 1) = refl x y - Pi.single l 1 := by unfold refl; abel
  have e2 : refl x (y - Pi.single l 1) = refl x y + Pi.single l 1 := by unfold refl; abel
  rw [e1, e2]; ring

theorem refl_mem_bdry (x : Fin d → ℤ) (R : ℝ) {y : Fin d → ℤ} (hy : y ∈ (zd d).outerBoundary (zdBallAt d x R)) :
    refl x y ∈ (zd d).outerBoundary (zdBallAt d x R) := by
  obtain ⟨h1, z, hz, hadj⟩ := hy
  refine ⟨fun h => h1 ((refl_mem_ball x R y).1 h), refl x z, (refl_mem_ball x R z).2 hz, ?_⟩
  rw [zd_adj_iff] at hadj ⊢
  rw [← hadj]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_sub_comm]; congr 1; ring

/-! ### The bound -/

/-- Book lines 1930-1932 (`65beea4`): by the maximum and minimum principles the oscillation of `h` on the closure of `𝔹^∙(x, R)`
equals its boundary oscillation (`closure_osc_eq`). This proves the bound when `R ≤ 4d`: for `z` and `x` in the closure,
`|h(z) - h(x)|` is at most the oscillation on the closure, which is the boundary oscillation, and `1 ≤ 4d/R`. -/
theorem first_diff_small (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (hR4 : R ≤ 4 * (d : ℝ)) (x : Fin d → ℤ)
    (h : (Fin d → ℤ) → ℝ) (hh : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) {z : Fin d → ℤ}
    (hz : z ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) :
    |h z - h x| ≤ 4 * d / R *
      ((⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y) := by
  have hxb : x ∈ zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R) := Or.inl (by simp [zdBallAt, zdNorm, hR])
  have hCf : (zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)).Finite :=
    (finite_zdBallAt x R).union (BallExit.outerBoundary_finite _ (finite_zdBallAt x R))
  haveI : Finite ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) := hCf.to_subtype
  have hbdd := Set.finite_range (fun w : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)) => h w)
  have s1 := le_ciSup hbdd.bddAbove ⟨z, hz⟩
  have s2 := le_ciSup hbdd.bddAbove ⟨x, hxb⟩
  have i1 := ciInf_le hbdd.bddBelow ⟨z, hz⟩
  have i2 := ciInf_le hbdd.bddBelow ⟨x, hxb⟩
  -- the oscillation on the closure bounds `|h(z) - h(x)|`, and it equals the boundary oscillation
  have hosc : |h z - h x| ≤
      (⨆ w : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h w) -
        ⨅ w : ↥(zdBallAt d x R ∪ (zd d).outerBoundary (zdBallAt d x R)), h w := by
    rw [abs_le]; constructor <;> linarith
  rw [closure_osc_eq hd hR x h hh] at hosc
  have hosc0 := (abs_nonneg _).trans hosc
  have hq : 1 ≤ 4 * (d : ℝ) / R := (one_le_div hR).2 hR4
  exact hosc.trans (le_mul_of_one_le_left hosc0 hq)

/-- `l.first-differences` (book lines 1915-1953), in the printed order: the case `R ≤ 4d` by the maximum and minimum
principles (`first_diff_small`, lines 1930-1932); for `R > 4d`, by reflection `v = 𝐞_i` (line 1932-1933, `refl`), and
the reflection coupling (`first_diff_core`, lines 1933-1951). -/
theorem first_differences_aux (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) (i : Fin d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    |h (x + σ • Pi.single i 1) - h x| ≤ 4 * d / R *
      ((⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y) := by
  -- lines 1931-1932: the bound when `R ≤ 4d`
  by_cases hR4 : R ≤ 4 * (d : ℝ)
  · have hxb : x ∈ zdBallAt d x R := by simp [zdBallAt, zdNorm, hR]
    refine first_diff_small (by omega) hR hR4 x h hh ?_
    exact step_mem_closure x R hxb i (by rcases hσ with rfl | rfl <;> simp [sub_eq_add_neg])
  -- so suppose `R > 4d`; by reflection we may assume `v = 𝐞_i` (lines 1932-1933)
  rcases hσ with rfl | rfl
  · simpa using first_diff_core hd hR x h hh i
  · set h' : (Fin d → ℤ) → ℝ := fun w => h (refl x w) with hh'
    have hharm : ∀ y ∈ zdBallAt d x R, (zd d).laplacian h' y = 0 := fun y hy => by
      rw [hh', laplacian_refl]; exact hh _ ((refl_mem_ball x R y).2 hy)
    have key := first_diff_core hd hR x h' hharm i
    let e : (zd d).outerBoundary (zdBallAt d x R) ≃ (zd d).outerBoundary (zdBallAt d x R) :=
      ⟨fun y => ⟨refl x y, refl_mem_bdry x R y.2⟩, fun y => ⟨refl x y, refl_mem_bdry x R y.2⟩,
        fun y => Subtype.ext (refl_refl x y), fun y => Subtype.ext (refl_refl x y)⟩
    have hs : (⨆ y : (zd d).outerBoundary (zdBallAt d x R), h' y) = ⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y :=
      Equiv.iSup_comp (g := fun y => h y.1) e
    have hi : (⨅ y : (zd d).outerBoundary (zdBallAt d x R), h' y) = ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y :=
      Equiv.iInf_comp (g := fun y => h y.1) e
    rw [hs, hi] at key
    have e1 : refl x (x + Pi.single i 1) = x + (-1 : ℤ) • Pi.single i 1 := by funext l; simp [refl]; ring
    have e2 : refl x x = x := by funext l; simp [refl]; ring
    simpa [hh', e1, e2] using key

/-! ### Polynomial growth -/

theorem zdToEuc_sub (u v : Fin d → ℤ) : zdToEuc d (u - v) = zdToEuc d u - zdToEuc d v := by
  ext l; simp [zdToEuc]

theorem zdToEuc_add (u v : Fin d → ℤ) : zdToEuc d (u + v) = zdToEuc d u + zdToEuc d v := by
  ext l; simp [zdToEuc]

theorem zdNorm_sub_le' (u v : Fin d → ℤ) : zdNorm (u - v) ≤ zdNorm u + zdNorm v := by
  rw [← norm_zdToEuc, ← norm_zdToEuc, ← norm_zdToEuc, zdToEuc_sub]; exact norm_sub_le _ _

theorem zdNorm_add_le' (u v : Fin d → ℤ) : zdNorm (u + v) ≤ zdNorm u + zdNorm v := by
  rw [← norm_zdToEuc, ← norm_zdToEuc, ← norm_zdToEuc, zdToEuc_add]; exact norm_add_le _ _

theorem zdNorm_single (j : Fin d) : zdNorm (Pi.single j (1 : ℤ) : Fin d → ℤ) = 1 := by
  rw [zdNorm]
  have : ∑ i : Fin d, (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℝ) ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [this]; simp

/-- The points of the boundary of the ball of radius `2|x|` around `x` have norm between `|x|` and `3|x| + 1` (book lines 1972-1973). -/
theorem bdry_norm_bounds (x : Fin d → ℤ) {y : Fin d → ℤ} (hy : y ∈ (zd d).outerBoundary (zdBallAt d x (2 * zdNorm x))) :
    zdNorm x ≤ zdNorm y ∧ zdNorm y ≤ 3 * zdNorm x + 1 := by
  obtain ⟨h1, z, hz, k, hk⟩ := hy
  constructor
  · have h2 : 2 * zdNorm x ≤ zdNorm (y - x) := not_lt.1 h1
    have := zdNorm_sub_le' y x
    linarith
  · obtain ⟨j, hj | hj⟩ := BallExit.head_cases z k
    · rw [hj] at hk
      have := zdNorm_add_le' z (Pi.single j 1)
      have h3 : zdNorm z ≤ zdNorm (z - x) + zdNorm x := by
        have := zdNorm_add_le' (z - x) x; simpa using this
      have h4 : zdNorm (z - x) < 2 * zdNorm x := hz
      rw [← hk]; rw [zdNorm_single] at this; linarith
    · rw [hj] at hk
      have := zdNorm_sub_le' z (Pi.single j 1)
      have h3 : zdNorm z ≤ zdNorm (z - x) + zdNorm x := by
        have := zdNorm_add_le' (z - x) x; simpa using this
      have h4 : zdNorm (z - x) < 2 * zdNorm x := hz
      rw [← hk]; rw [zdNorm_single] at this; linarith

theorem osc_le_two_mul (x : Fin d → ℤ) (R : ℝ) (h : (Fin d → ℤ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y ∈ (zd d).outerBoundary (zdBallAt d x R), |h y| ≤ B) :
    (⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y ≤ 2 * B := by
  have h1 : (⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) ≤ B := Real.iSup_le (fun y => (le_abs_self _).trans (hb y y.2)) hB
  have h2 : -B ≤ ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y :=
    Real.le_iInf (fun y => by have := hb y y.2; rw [abs_le] at this; exact this.1) (by linarith)
  linarith

/-- The growth of the first differences of a discrete harmonic function (book lines 1969-1980). -/
theorem growth_diff (hd : 2 ≤ d) (m : ℕ) (h : (Fin d → ℤ) → ℝ) (hh : ∀ y, (zd d).laplacian h y = 0) (i : Fin d)
    (hg : Tendsto (fun x => |h x| / zdNorm x ^ (m + 1)) cofinite (nhds 0)) :
    Tendsto (fun x => |h (x + Pi.single i 1) - h x| / zdNorm x ^ m) cofinite (nhds 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  set C : ℝ := 4 * d * 4 ^ (m + 1) + 1 with hC
  have hC0 : 0 < C := by positivity
  set ε' : ℝ := ε / C with hε'
  have hε'0 : 0 < ε' := div_pos hε hC0
  have hbad := (eventually_cofinite.1 ((Metric.tendsto_nhds.1 hg) ε' hε'0))
  obtain ⟨K, hK⟩ := (hbad.image zdNorm).bddAbove
  refine (finite_zdBall (d := d) (max K 1 + 1)).subset fun x hx => ?_
  by_contra hxb
  apply hx
  have hr : max K 1 + 1 ≤ zdNorm x := not_lt.1 hxb
  have hK1 : K < zdNorm x := by have := le_max_left K 1; linarith
  have hr1 : 1 < zdNorm x := by have := le_max_right K 1; linarith
  set r := zdNorm x with hr_def
  have hrpos : 0 < r := by linarith
  have hfd := first_differences_aux hd (R := 2 * r) (by linarith) x h (fun y _ => hh y) i 1 (Or.inl rfl)
  rw [one_smul] at hfd
  have hbdy : ∀ y ∈ (zd d).outerBoundary (zdBallAt d x (2 * r)), |h y| ≤ ε' * (4 * r) ^ (m + 1) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := bdry_norm_bounds x hy
    have hyK : y ∉ {y | ¬ dist (|h y| / zdNorm y ^ (m + 1)) 0 < ε'} := fun hmem => by
      have := hK ⟨y, hmem, rfl⟩
      linarith
    simp only [Set.mem_setOf_eq, not_not, Real.dist_eq, sub_zero] at hyK
    have hypos : 0 < zdNorm y := by linarith
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)), div_lt_iff₀ (by positivity)] at hyK
    have : zdNorm y ^ (m + 1) ≤ (4 * r) ^ (m + 1) := pow_le_pow_left₀ hypos.le (by linarith) _
    calc |h y| ≤ ε' * zdNorm y ^ (m + 1) := by linarith
      _ ≤ ε' * (4 * r) ^ (m + 1) := mul_le_mul_of_nonneg_left this hε'0.le
  have hosc := osc_le_two_mul x (2 * r) h (by positivity) hbdy
  have hrR : (0 : ℝ) ≤ 4 * d / (2 * r) := by positivity
  have h1 : |h (x + Pi.single i 1) - h x| ≤ 4 * d / (2 * r) * (2 * (ε' * (4 * r) ^ (m + 1))) :=
    hfd.trans (mul_le_mul_of_nonneg_left hosc hrR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)), div_lt_iff₀ (by positivity)]
  have h2 : 4 * d / (2 * r) * (2 * (ε' * (4 * r) ^ (m + 1))) = 4 * d * 4 ^ (m + 1) * ε' * r ^ m := by
    rw [mul_pow, pow_succ r m]
    field_simp
  have h3 : 4 * d * 4 ^ (m + 1) * ε' < ε := by
    have : 4 * d * 4 ^ (m + 1) * ε' = (C - 1) * (ε / C) := by rw [hε', hC]; ring
    rw [this]
    have : (C - 1) / C < 1 := by rw [div_lt_one hC0]; linarith
    calc (C - 1) * (ε / C) = (C - 1) / C * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right this hε
      _ = ε := one_mul _
  rw [h2] at h1
  calc |h (x + Pi.single i 1) - h x| ≤ 4 * d * 4 ^ (m + 1) * ε' * r ^ m := h1
    _ < ε * r ^ m := mul_lt_mul_of_pos_right h3 (by positivity)

theorem laplacian_D (h : (Fin d → ℤ) → ℝ) (hh : ∀ y, (zd d).laplacian h y = 0) (i : Fin d) (y : Fin d → ℤ) :
    (zd d).laplacian (fun x => h (x + Pi.single i 1) - h x) y = 0 := by
  rw [zd_laplacian_apply]
  have h1 := hh (y + Pi.single i 1)
  have h2 := hh y
  rw [zd_laplacian_apply] at h1 h2
  rw [← sub_eq_zero.2 (h1.trans h2.symm)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e1 : y + Pi.single i 1 + Pi.single l 1 = y + Pi.single l 1 + Pi.single i 1 := by abel
  have e2 : y + Pi.single i 1 - Pi.single l 1 = y - Pi.single l 1 + Pi.single i 1 := by abel
  rw [e1, e2]; ring

/-- `t.polynomialgrowth` (book lines 1961-1984): induction on `n`, the step from `l.first-differences` and `l.finitedif`. -/
theorem polynomialgrowth (hd : 2 ≤ d) (h : (Fin d → ℤ) → ℝ) (hh : ∀ y, (zd d).laplacian h y = 0) (n : ℕ)
    (hg : Tendsto (fun x => |h x| / zdNorm x ^ n) cofinite (nhds 0)) : IsPolyLE d ((n : ℤ) - 1) h := by
  induction n generalizing h with
  | zero =>
    have h0 : Tendsto h cofinite (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]; simpa [Function.comp_def] using hg
    have : h = 0 := funext fun x => zeroboundary (by omega) h hh h0 x
    rw [this]
    exact isPolyLE_of_mem (Submodule.zero_mem _)
  | succ m ih =>
    have := (finitedif m h).2 fun i => ih _ (laplacian_D h hh i) (growth_diff hd m h hh i hg)
    simpa using this

end LaplacianGrowth.PolynomialGrowth
