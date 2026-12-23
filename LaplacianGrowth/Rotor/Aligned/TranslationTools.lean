import LaplacianGrowth.Rotor.Aligned.LocalDefs
import LaplacianGrowth.Rotor.Aligned.Field

/-!
# Tools for the translation lemma

Differences of the kernel, lattice balls and sums, the Poincaré inequality and translations on a lattice square, and the
change of the first differences of `P` under a translation.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory
open scoped Classical

namespace Translation

/-! ### The kernel -/

/-- Size, support, first and second differences of the kernel. -/
lemma psi_facts : ∃ A : ℝ, 1 ≤ A ∧ (∀ y, 0 ≤ psi y) ∧ (∀ y, psi y ≤ A) ∧ (∀ y : ℂ, 1 ≤ ‖y‖ → psi y = 0) ∧
    (∀ y h : ℂ, |psi (y + h) - psi y| ≤ A * ‖h‖) ∧
    (∀ y h k : ℂ, |psi (y + h + k) - psi (y + h) - psi (y + k) + psi y| ≤ A * ‖h‖ * ‖k‖) := by
  set β : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ with hβ
  set g : ℂ → ℝ := β.normed volume with hg
  set Q : Set ℂ := {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3} with hQ
  have hpsi : ∀ y, psi y = 9 / 4 * ∫ t in Q, g (y - t) := fun y => rfl
  have hQn : ∀ t ∈ Q, ‖t‖ ≤ 2 / 3 := fun t ht => by
    have h1 := Complex.norm_le_abs_re_add_abs_im t
    linarith [ht.1, ht.2]
  have hQc : IsCompact Q := by
    refine (isCompact_closedBall (0 : ℂ) (2 / 3)).of_isClosed_subset ?_ fun t ht => ?_
    · exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
        (isClosed_le (Complex.continuous_im.abs) continuous_const)
    · simpa using hQn t ht
  have hQf : volume Q < ⊤ := hQc.measure_lt_top
  have hgc : Continuous g := β.continuous_normed
  have hgs : HasCompactSupport g := β.hasCompactSupport_normed
  have hgd : ContDiff ℝ 2 g := β.contDiff_normed
  have hint : ∀ y, IntegrableOn (fun t => g (y - t)) Q := fun y =>
    (hgc.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hQc
  obtain ⟨M0, hM0⟩ := hgs.exists_bound_of_continuous hgc
  obtain ⟨L1, hL1⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgs hgd two_ne_zero
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hgd.fderiv_right (by norm_num)
  obtain ⟨L2, hL2⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hgs.fderiv ℝ) hg' one_ne_zero
  have hdiff : Differentiable ℝ g := hgd.differentiable two_ne_zero
  have h2 : ∀ a h k : ℂ, |g (a + h + k) - g (a + h) - g (a + k) + g a| ≤ L2 * ‖h‖ * ‖k‖ := by
    intro a h k
    set φ : ℂ → ℝ := fun w => g (w + k) - g w with hφ
    have hφd : ∀ w, HasFDerivAt φ (fderiv ℝ g (w + k) - fderiv ℝ g w) w := fun w =>
      ((hasFDerivAt_comp_add_right k).2 (hdiff (w + k)).hasFDerivAt).sub (hdiff w).hasFDerivAt
    have h3 : ‖φ (a + h) - φ a‖ ≤ (L2 * ‖k‖) * ‖a + h - a‖ := by
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (hφd w).differentiableAt) (fun w _ => ?_)
        (mem_univ _) (mem_univ _)
      rw [(hφd w).fderiv, ← dist_eq_norm]
      have h4 := hL2.dist_le_mul (w + k) w
      rwa [dist_self_add_left] at h4
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h3
    have h5 : g (a + h + k) - g (a + h) - g (a + k) + g a = φ (a + h) - φ a := by simp only [hφ]; ring
    rw [h5]
    linarith [show (L2 : ℝ) * ‖k‖ * ‖h‖ = L2 * ‖h‖ * ‖k‖ by ring]
  set V : ℝ := volume.real Q with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set A : ℝ := 1 + 9 / 4 * V * (|M0| + L1 + L2) with hA
  have hL10 : (0 : ℝ) ≤ L1 := L1.2
  have hL20 : (0 : ℝ) ≤ L2 := L2.2
  have hM00 : 0 ≤ |M0| := abs_nonneg _
  have hle : ∀ c : ℝ, 0 ≤ c → c ≤ |M0| + L1 + L2 → 9 / 4 * (c * V) ≤ A := fun c _ hc => by
    have h1 := mul_le_mul_of_nonneg_right hc hV0
    rw [hA]; nlinarith only [h1]
  have hbound : ∀ (f : ℂ → ℝ) (c : ℝ), (∀ t ∈ Q, |f t| ≤ c) → |∫ t in Q, f t| ≤ c * V := fun f c hf => by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (C := c) hQf hf
    simpa only [Real.norm_eq_abs] using h1
  refine ⟨A, le_add_of_nonneg_right (by positivity), fun y => ?_, fun y => ?_, fun y hy => ?_, fun y h => ?_,
    fun y h k => ?_⟩
  · rw [hpsi]
    exact mul_nonneg (by norm_num) (integral_nonneg fun t => β.nonneg_normed _)
  · rw [hpsi]
    have h1 := hbound (fun t => g (y - t)) |M0| fun t _ => by
      rw [← Real.norm_eq_abs]; exact (hM0 _).trans (le_abs_self _)
    have h2 := (le_abs_self _).trans h1
    have h3 := hle |M0| hM00 (by linarith)
    linarith
  · rw [hpsi, setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_, mul_zero]
    have h1 : y - t ∉ Function.support g := by
      rw [hg, β.support_normed_eq, Metric.mem_ball, dist_zero_right]
      have h2 := hQn t ht
      have h3 := norm_sub_norm_le y t
      have h4 : β.rOut = 1 / 4 := rfl
      rw [h4]; linarith
    simpa using h1
  · rw [hpsi, hpsi, ← mul_sub, ← integral_sub (hint _) (hint _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
    have h1 := hbound (fun t => g (y + h - t) - g (y - t)) (L1 * ‖h‖) fun t _ => by
      have h2 := hL1.dist_le_mul (y + h - t) (y - t)
      rwa [Real.dist_eq, dist_eq_norm, show y + h - t - (y - t) = h by ring] at h2
    have h3 := hle L1 hL10 (by linarith)
    calc 9 / 4 * |∫ t in Q, (g (y + h - t) - g (y - t))| ≤ 9 / 4 * (L1 * ‖h‖ * V) := by gcongr
      _ = 9 / 4 * (L1 * V) * ‖h‖ := by ring
      _ ≤ A * ‖h‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  · have e1 : psi (y + h + k) - psi (y + h) - psi (y + k) + psi y =
        9 / 4 * ∫ t in Q, (g (y + h + k - t) - g (y + h - t) - g (y + k - t) + g (y - t)) := by
      rw [hpsi, hpsi, hpsi, hpsi]
      have i1 : Integrable (fun t => g (y + h + k - t) - g (y + h - t)) (volume.restrict Q) := (hint _).sub (hint _)
      have i2 : Integrable (fun t => g (y + h + k - t) - g (y + h - t) - g (y + k - t)) (volume.restrict Q) :=
        i1.sub (hint _)
      rw [integral_add i2 (hint _), integral_sub i1 (hint _), integral_sub (hint _) (hint _)]
      ring
    rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
    have h1 := hbound (fun t => g (y + h + k - t) - g (y + h - t) - g (y + k - t) + g (y - t)) (L2 * ‖h‖ * ‖k‖)
      fun t _ => by
        have h3 := h2 (y - t) h k
        rwa [show y - t + h + k = y + h + k - t by ring, show y - t + h = y + h - t by ring,
          show y - t + k = y + k - t by ring] at h3
    have h3 := hle L2 hL20 (by linarith)
    calc 9 / 4 * |∫ t in Q, (g (y + h + k - t) - g (y + h - t) - g (y + k - t) + g (y - t))|
        ≤ 9 / 4 * (L2 * ‖h‖ * ‖k‖ * V) := by gcongr
      _ = 9 / 4 * (L2 * V) * ‖h‖ * ‖k‖ := by ring
      _ ≤ A * ‖h‖ * ‖k‖ := by gcongr

/-- The same at scale `T`. -/
lemma psiT_facts : ∃ A : ℝ, 1 ≤ A ∧ ∀ T : ℝ, 0 < T → (∀ y, 0 ≤ psiT T y) ∧ (∀ y, psiT T y ≤ A / T ^ 2) ∧
    (∀ y : ℂ, T ≤ ‖y‖ → psiT T y = 0) ∧ (∀ y h : ℂ, |psiT T (y + h) - psiT T y| ≤ A * ‖h‖ / T ^ 3) ∧
    (∀ y h k : ℂ, |psiT T (y + h + k) - psiT T (y + h) - psiT T (y + k) + psiT T y| ≤ A * ‖h‖ * ‖k‖ / T ^ 4) := by
  obtain ⟨A, hA, h0, hb, hs, h1, h2⟩ := psi_facts
  refine ⟨A, hA, fun T hT => ?_⟩
  have hn : ∀ y : ℂ, ‖y / (T : ℂ)‖ = ‖y‖ / T := fun y => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  refine ⟨fun y => div_nonneg (h0 _) hT2.le, fun y => div_le_div_of_nonneg_right (hb _) hT2.le, fun y hy => ?_,
    fun y h => ?_, fun y h k => ?_⟩
  · unfold psiT
    rw [hs _ (by rw [hn, le_div_iff₀ hT, one_mul]; exact hy), zero_div]
  · have e : psiT T (y + h) - psiT T y = (psi (y / T + h / T) - psi (y / T)) / T ^ 2 := by
      unfold psiT; rw [add_div]; ring
    rw [e, abs_div, abs_of_pos hT2, div_le_div_iff₀ hT2 (by positivity)]
    have h3 := h1 (y / T) (h / T)
    rw [hn] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ T ^ 3 by positivity)
    refine h4.trans_eq ?_
    field_simp
  · have e : psiT T (y + h + k) - psiT T (y + h) - psiT T (y + k) + psiT T y =
        (psi (y / T + h / T + k / T) - psi (y / T + h / T) - psi (y / T + k / T) + psi (y / T)) / T ^ 2 := by
      unfold psiT; rw [add_div, add_div, add_div, add_div]; ring
    rw [e, abs_div, abs_of_pos hT2, div_le_div_iff₀ hT2 (by positivity)]
    have h3 := h2 (y / T) (h / T) (k / T)
    rw [hn, hn] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ T ^ 4 by positivity)
    refine h4.trans_eq ?_
    field_simp

/-! ### Lattice sites -/

lemma toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_neg (x : Z2) : toC (-x) = -toC x := by
  apply Complex.ext <;> simp [toC]

lemma norm_toC (v : Z2) : ‖toC v‖ = zdNorm v := by
  rw [Complex.norm_def]
  unfold zdNorm toC
  simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

lemma norm_toC_unitStep (i : Fin 2) : ‖toC (unitStep i)‖ = 1 := by
  rw [Complex.norm_def]
  fin_cases i <;> simp [toC, unitStep, Complex.normSq_apply]

lemma mem_latBall (z : ℂ) (R : ℝ) (x : Z2) : x ∈ latBall z R ↔ ‖toC x - z‖ ≤ R := by
  unfold latBall
  rw [Finset.mem_filter, and_iff_right_of_imp]
  intro h
  have h1 := (Complex.abs_re_le_norm (toC x - z)).trans h
  have h2 := (Complex.abs_im_le_norm (toC x - z)).trans h
  simp only [toC, Complex.sub_re, Complex.sub_im, abs_le] at h1 h2
  rw [Finset.mem_Icc]
  constructor <;> intro i <;> fin_cases i
  · exact Int.floor_le_iff.2 (by simp; linarith)
  · exact Int.floor_le_iff.2 (by simp; linarith)
  · exact Int.le_ceil_iff.2 (by simp; linarith)
  · exact Int.le_ceil_iff.2 (by simp; linarith)

lemma card_latBall_le (z : ℂ) (R : ℝ) (hR : 0 ≤ R) : ((latBall z R).card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  have h1 : ∀ c : ℝ, ((Finset.Icc ⌊c - R⌋ ⌈c + R⌉).card : ℝ) ≤ 2 * R + 3 := fun c => by
    have h2 := Int.floor_le (c - R)
    have h3 := Int.lt_floor_add_one (c - R)
    have h4 := Int.ceil_lt_add_one (c + R)
    have h5 := Int.le_ceil (c + R)
    have h6 : ⌊c - R⌋ ≤ ⌈c + R⌉ + 1 := by
      have : (⌊c - R⌋ : ℝ) ≤ (⌈c + R⌉ : ℝ) + 1 := by linarith
      exact_mod_cast this
    rw [Int.card_Icc]
    have h7 : (((⌈c + R⌉ + 1 - ⌊c - R⌋).toNat : ℕ) : ℝ) = (⌈c + R⌉ : ℝ) + 1 - ⌊c - R⌋ := by
      have := Int.toNat_of_nonneg (show 0 ≤ ⌈c + R⌉ + 1 - ⌊c - R⌋ by omega)
      exact_mod_cast this
    rw [h7]; linarith
  have h2 : (latBall z R).card ≤ (Finset.Icc ⌊z.re - R⌋ ⌈z.re + R⌉).card * (Finset.Icc ⌊z.im - R⌋ ⌈z.im + R⌉).card := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Pi.card_Icc, Fin.prod_univ_two]
    rfl
  refine (Nat.cast_le.2 h2).trans ?_
  rw [Nat.cast_mul, sq]
  exact mul_le_mul (h1 _) (h1 _) (Nat.cast_nonneg _) (by linarith)

lemma acyclic_mono {u : Z2 → ℤ} {S S' : Set Z2} (h : S ⊆ S') (hS : AcyclicOn u S') : AcyclicOn u S := fun x hx =>
  hS x (Relation.TransGen.mono (fun _ _ hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) _ _ hx)

/-! ### Sums -/

lemma sum_comp_le {α γ : Type*} (s : Finset α) (t : Finset γ) (φ : α → γ) (F : γ → ℝ) (h1 : ∀ x ∈ s, φ x ∈ t)
    (h2 : Set.InjOn φ s) (h3 : ∀ y, 0 ≤ F y) : ∑ x ∈ s, F (φ x) ≤ ∑ y ∈ t, F y := by
  rw [← Finset.sum_image h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 h1) fun y _ _ => h3 y

/-- Change of variables `x ↦ x + v` in a sum over a set which holds both supports. -/
lemma sum_shift (s : Finset Z2) (f : Z2 → ℝ) (v : Z2) (h : ∀ y, f y ≠ 0 → y ∈ s ∧ y - v ∈ s) :
    ∑ x ∈ s, f (x + v) = ∑ x ∈ s, f x := by
  have h1 : ∑ᶠ x, f x = ∑ x ∈ s, f x :=
    finsum_eq_sum_of_support_subset f fun y hy => (h y hy).1
  have h2 : ∑ᶠ x, f (x + v) = ∑ x ∈ s, f (x + v) :=
    finsum_eq_sum_of_support_subset _ fun y hy => by
      have h3 := (h (y + v) hy).2
      rwa [add_sub_cancel_right] at h3
  rw [← h1, ← h2]
  exact finsum_comp_equiv (Equiv.addRight v)

/-- Cauchy–Schwarz with a bounded third factor. -/
lemma cs3 {α : Type*} (s : Finset α) (f g h : α → ℝ) (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hf : ∑ x ∈ s, f x ^ 2 ≤ a ^ 2) (hg : ∑ x ∈ s, g x ^ 2 ≤ b ^ 2) (hh : ∀ x ∈ s, |h x| ≤ m) :
    |∑ x ∈ s, f x * g x * h x| ≤ a * b * m := by
  have h1 : ∑ x ∈ s, |f x| * |g x| ≤ a * b := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => |f x|) (fun x => |g x|)
    simp only [sq_abs] at h2
    have h3 : (∑ x ∈ s, |f x| * |g x|) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow]
      exact h2.trans (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg ha hb)).1 h3
  calc |∑ x ∈ s, f x * g x * h x| ≤ ∑ x ∈ s, |f x * g x * h x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ s, |f x| * |g x| * m := Finset.sum_le_sum fun x hx => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hh x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ x ∈ s, |f x| * |g x|) * m := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b * m := mul_le_mul_of_nonneg_right h1 hm

/-! ### The lattice square -/

/-- The difference of `g` over a displacement `p`, by the unit differences on the way. -/
lemma sq_sub_le_path (g : ℤ → ℝ) (a p : ℤ) :
    (g (a - p) - g a) ^ 2 ≤ (p.natAbs : ℝ) *
      ∑ k ∈ Finset.range p.natAbs, (g (a + min 0 (-p) + k + 1) - g (a + min 0 (-p) + k)) ^ 2 := by
  set c : ℤ := a + min 0 (-p) with hc
  set n := p.natAbs with hn
  have h1 : (g (a - p) - g a) ^ 2 = (g (c + n) - g c) ^ 2 := by
    rcases le_or_gt 0 p with hp | hp
    · have e1 : c = a - p := by rw [hc, min_eq_right (by omega)]; ring
      have e2 : c + n = a := by omega
      rw [e2, e1]; ring
    · have e1 : c = a := by rw [hc, min_eq_left (by omega), add_zero]
      have e2 : c + n = a - p := by omega
      rw [e2, e1]
  have h2 : ∑ k ∈ Finset.range n, (g (c + k + 1) - g (c + k)) = g (c + n) - g c := by
    have h3 := Finset.sum_range_sub (fun k : ℕ => g (c + k)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at h3
    exact h3
  rw [h1, ← h2]
  have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun k : ℕ => g (c + k + 1) - g (c + k))
  rwa [Finset.card_range] at h4

/-- The energy of `G` at `s`. -/
def en (G : ℤ × ℤ → ℝ) (s : ℤ × ℤ) : ℝ := (G (s + (1, 0)) - G s) ^ 2 + (G (s + (0, 1)) - G s) ^ 2

/-- **Translations.** The mean square change under a displacement is at most its square length times the energy. -/
lemma sum_sq_translate (G : ℤ × ℤ → ℝ) (lo hi : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (p q : ℤ) (h1 : S ⊆ Finset.Icc lo hi)
    (h2 : ∀ s ∈ S, s - (p, q) ∈ Finset.Icc lo hi) :
    ∑ s ∈ S, (G (s - (p, q)) - G s) ^ 2 ≤
      2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * ∑ s ∈ Finset.Icc lo hi, en G s := by
  set E := ∑ s ∈ Finset.Icc lo hi, en G s with hE
  have hmem : ∀ s : ℤ × ℤ, s ∈ Finset.Icc lo hi ↔ (lo.1 ≤ s.1 ∧ lo.2 ≤ s.2) ∧ s.1 ≤ hi.1 ∧ s.2 ≤ hi.2 := by
    intro s; rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
  set D1 : ℤ × ℤ → ℝ := fun s => (G (s + (1, 0)) - G s) ^ 2 with hD1
  set D2 : ℤ × ℤ → ℝ := fun s => (G (s + (0, 1)) - G s) ^ 2 with hD2
  have hE12 : ∑ s ∈ Finset.Icc lo hi, D1 s + ∑ s ∈ Finset.Icc lo hi, D2 s = E := by
    rw [hE, ← Finset.sum_add_distrib]; rfl
  set o1 : ℕ → ℤ := fun k => min 0 (-p) + k with ho1
  set o2 : ℕ → ℤ := fun k => min 0 (-q) + k with ho2
  have hstep : ∀ s ∈ S, (G (s - (p, q)) - G s) ^ 2 ≤
      2 * ((p.natAbs : ℝ) * ∑ k ∈ Finset.range p.natAbs, D1 (s.1 + o1 k, s.2 - q)) +
      2 * ((q.natAbs : ℝ) * ∑ k ∈ Finset.range q.natAbs, D2 (s.1, s.2 + o2 k)) := by
    intro s _
    have a1 := sq_sub_le_path (fun t => G (t, s.2 - q)) s.1 p
    have a2 := sq_sub_le_path (fun t => G (s.1, t)) s.2 q
    have e1 : s - (p, q) = (s.1 - p, s.2 - q) := rfl
    have e2 : (G (s - (p, q)) - G s) = (G (s.1 - p, s.2 - q) - G (s.1, s.2 - q)) + (G (s.1, s.2 - q) - G s) := by
      rw [e1]; ring
    have e3 : ∑ k ∈ Finset.range p.natAbs, D1 (s.1 + o1 k, s.2 - q) = ∑ k ∈ Finset.range p.natAbs,
        (G (s.1 + min 0 (-p) + k + 1, s.2 - q) - G (s.1 + min 0 (-p) + k, s.2 - q)) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hD1, ho1, Prod.mk_add_mk, add_zero, ← add_assoc]
    have e4 : ∑ k ∈ Finset.range q.natAbs, D2 (s.1, s.2 + o2 k) = ∑ k ∈ Finset.range q.natAbs,
        (G (s.1, s.2 + min 0 (-q) + k + 1) - G (s.1, s.2 + min 0 (-q) + k)) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hD2, ho2, Prod.mk_add_mk, add_zero, ← add_assoc]
    rw [e2, e3, e4]
    refine (add_sq_le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left a1 (by norm_num)) (mul_le_mul_of_nonneg_left a2 (by norm_num))
  have hP : ∀ k ∈ Finset.range p.natAbs, ∑ s ∈ S, D1 (s.1 + o1 k, s.2 - q) ≤ ∑ s ∈ Finset.Icc lo hi, D1 s := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine sum_comp_le S _ (fun s => (s.1 + o1 k, s.2 - q)) D1 (fun s hs => ?_) (fun a _ b _ hab => ?_)
      (fun _ => sq_nonneg _)
    · have m1 := (hmem _).1 (h1 hs)
      have m2 := (hmem _).1 (h2 s hs)
      simp only [Prod.fst_sub, Prod.snd_sub] at m2
      rw [hmem]
      simp only [ho1]
      omega
    · simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
  have hQ : ∀ k ∈ Finset.range q.natAbs, ∑ s ∈ S, D2 (s.1, s.2 + o2 k) ≤ ∑ s ∈ Finset.Icc lo hi, D2 s := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine sum_comp_le S _ (fun s => (s.1, s.2 + o2 k)) D2 (fun s hs => ?_) (fun a _ b _ hab => ?_)
      (fun _ => sq_nonneg _)
    · have m1 := (hmem _).1 (h1 hs)
      have m2 := (hmem _).1 (h2 s hs)
      simp only [Prod.fst_sub, Prod.snd_sub] at m2
      rw [hmem]
      simp only [ho2]
      omega
    · simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
  have habs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) * (n.natAbs : ℝ) = (n : ℝ) ^ 2 := fun n => by
    rw [Nat.cast_natAbs, Int.cast_abs, ← sq, sq_abs]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm, Finset.sum_comm (s := S) (t := Finset.range q.natAbs)] at hsum
  have b1 := Finset.sum_le_sum hP
  have b2 := Finset.sum_le_sum hQ
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at b1 b2
  have c1 := mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α := ℝ) p.natAbs)
  have c2 := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) q.natAbs)
  rw [← mul_assoc, habs] at c1 c2
  have d1 : 0 ≤ ∑ s ∈ Finset.Icc lo hi, D1 s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d2 : 0 ≤ ∑ s ∈ Finset.Icc lo hi, D2 s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d3 := mul_nonneg (sq_nonneg (p : ℝ)) d2
  have d4 := mul_nonneg (sq_nonneg (q : ℝ)) d1
  rw [← hE12]
  linarith

/-- **Poincaré inequality** on a lattice square with `(2 H + 1)²` sites. -/
lemma poincare_square (G : ℤ × ℤ → ℝ) (m0 m1 H : ℤ) (hH : 0 ≤ H) :
    ∃ c : ℝ, ∑ s ∈ Finset.Icc (m0 - H, m1 - H) (m0 + H, m1 + H), (G s - c) ^ 2 ≤
      16 * (2 * H + 1 : ℝ) ^ 2 * ∑ s ∈ Finset.Icc (m0 - H, m1 - H) (m0 + H, m1 + H), en G s := by
  set lo : ℤ × ℤ := (m0 - H, m1 - H) with hlo
  set hi : ℤ × ℤ := (m0 + H, m1 + H) with hhi
  set B := Finset.Icc lo hi with hB
  set E := ∑ s ∈ B, en G s with hE
  set N : ℝ := 2 * H + 1 with hN
  have hH' : (0 : ℝ) ≤ H := by exact_mod_cast hH
  have hN0 : 0 ≤ N := by positivity
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmem : ∀ s : ℤ × ℤ, s ∈ B ↔ (m0 - H ≤ s.1 ∧ m1 - H ≤ s.2) ∧ s.1 ≤ m0 + H ∧ s.2 ≤ m1 + H := by
    intro s; rw [hB, Finset.mem_Icc, Prod.le_def, Prod.le_def]
  have hcard : ∀ a b c d : ℤ, a ≤ b + 1 → c ≤ d + 1 →
      (((Finset.Icc (a, c) (b, d)).card : ℕ) : ℝ) = ((b : ℝ) + 1 - a) * ((d : ℝ) + 1 - c) := by
    intro a b c d h1 h2
    rw [← Finset.Icc_product_Icc, Finset.card_product, Int.card_Icc, Int.card_Icc, Nat.cast_mul]
    have e1 := Int.toNat_of_nonneg (show 0 ≤ b + 1 - a by omega)
    have e2 := Int.toNat_of_nonneg (show 0 ≤ d + 1 - c by omega)
    congr 1
    · exact_mod_cast e1
    · exact_mod_cast e2
  have hBc : (B.card : ℝ) = N ^ 2 := by
    rw [hB, hlo, hhi, hcard _ _ _ _ (by omega) (by omega), hN]; push_cast; ring
  set D : Finset (ℤ × ℤ) := Finset.Icc (-(2 * H), -(2 * H)) (2 * H, 2 * H) with hD
  have hDm : ∀ v : ℤ × ℤ, v ∈ D ↔ (-(2 * H) ≤ v.1 ∧ -(2 * H) ≤ v.2) ∧ v.1 ≤ 2 * H ∧ v.2 ≤ 2 * H := by
    intro v; rw [hD, Finset.mem_Icc, Prod.le_def, Prod.le_def]
  have hDc : (D.card : ℝ) ≤ 4 * N ^ 2 := by
    rw [hD, hcard _ _ _ _ (by omega) (by omega), hN]; push_cast; nlinarith only [hH']
  set F : ℤ × ℤ → ℤ × ℤ → ℝ := fun v s => if s - v ∈ B then (G (s - v) - G s) ^ 2 else 0 with hF
  have hF0 : ∀ v s, 0 ≤ F v s := fun v s => by
    simp only [hF]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have h1 : ∀ s ∈ B, ∑ y ∈ B, (G y - G s) ^ 2 ≤ ∑ v ∈ D, F v s := by
    intro s hs
    have h2 : ∀ y ∈ B, (G y - G s) ^ 2 = F (s - y) s := by
      intro y hy
      simp only [hF, sub_sub_cancel, if_pos hy]
    rw [Finset.sum_congr rfl h2]
    refine sum_comp_le B D (fun y => s - y) (fun v => F v s) (fun y hy => ?_) (fun a _ b _ hab => ?_) (fun v => hF0 v s)
    · have a1 := (hmem _).1 hs
      have a2 := (hmem _).1 hy
      rw [hDm]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · exact sub_right_injective hab
  have h2 : ∀ v ∈ D, ∑ s ∈ B, F v s ≤ 4 * N ^ 2 * E := by
    intro v hv
    have h3 : ∑ s ∈ B, F v s = ∑ s ∈ B.filter (fun s => s - v ∈ B), (G (s - (v.1, v.2)) - G s) ^ 2 := by
      rw [Finset.sum_filter]
    rw [h3]
    refine (sum_sq_translate G lo hi _ v.1 v.2 (Finset.filter_subset _ _)
      (fun s hs => (Finset.mem_filter.1 hs).2)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hE0
    have a1 := (hDm _).1 hv
    have b1 : |(v.1 : ℝ)| ≤ N := by
      have : |v.1| ≤ 2 * H + 1 := abs_le.2 ⟨by omega, by omega⟩
      rw [hN]; exact_mod_cast this
    have b2 : |(v.2 : ℝ)| ≤ N := by
      have : |v.2| ≤ 2 * H + 1 := abs_le.2 ⟨by omega, by omega⟩
      rw [hN]; exact_mod_cast this
    have c1 := pow_le_pow_left₀ (abs_nonneg _) b1 2
    have c2 := pow_le_pow_left₀ (abs_nonneg _) b2 2
    rw [sq_abs] at c1 c2
    linarith
  have h4 : ∑ y ∈ B, ∑ s ∈ B, (G s - G y) ^ 2 ≤ ∑ _y ∈ B, 16 * N ^ 2 * E := by
    have h5 : ∑ y ∈ B, ∑ s ∈ B, (G s - G y) ^ 2 = ∑ s ∈ B, ∑ y ∈ B, (G y - G s) ^ 2 := by
      rw [Finset.sum_comm]
    rw [h5, Finset.sum_const, nsmul_eq_mul, hBc]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h6 := mul_le_mul_of_nonneg_right hDc (show 0 ≤ 4 * N ^ 2 * E by positivity)
    exact h6.trans_eq (by ring)
  have hne : B.Nonempty := ⟨(m0, m1), by rw [hmem]; dsimp only; omega⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le hne h4
  exact ⟨G y, hy⟩

/-! ### The second difference of `P` -/

/-- The change of a first difference of `P` under a translation by `a`, against the Hessian at `z`. -/
lemma second_difference_bound (P : ℂ → ℝ) (z a e x : ℂ) (T κ : ℝ) (hT : 10 ≤ T) (hκ : 0 ≤ κ)
    (hP : ContDiffOn ℝ 4 P (Metric.ball z (10 * T)))
    (h3 : ∀ y ∈ Metric.ball z (10 * T), ‖iteratedFDeriv ℝ 3 P y‖ ≤ κ) (ha : ‖a‖ ≤ T / 10) (he : ‖e‖ = 1)
    (hx : ‖x - z‖ ≤ 3 * T) :
    |(P (x + e + a) - P (x + a)) - (P (x + e) - P x) - fderiv ℝ (fderiv ℝ P) z a e| ≤ 4 * κ * T * ‖a‖ := by
  have hsub : Metric.closedBall z (4 * T) ⊆ Metric.ball z (10 * T) := Metric.closedBall_subset_ball (by linarith)
  have hat : ∀ y ∈ Metric.closedBall z (4 * T), ContDiffAt ℝ 4 P y := fun y hy =>
    hP.contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hy))
  set g := fderiv ℝ P with hg
  set H := fderiv ℝ g z with hH
  have hg3 : ∀ y ∈ Metric.closedBall z (4 * T), ContDiffAt ℝ 3 g y := fun y hy =>
    (hat y hy).fderiv_right (by norm_num)
  have hg2 : ∀ y ∈ Metric.closedBall z (4 * T), ContDiffAt ℝ 2 (fderiv ℝ g) y := fun y hy =>
    (hg3 y hy).fderiv_right (by norm_num)
  have hzm : z ∈ Metric.closedBall z (4 * T) := Metric.mem_closedBall_self (by linarith)
  -- the second derivative is close to its value at `z`
  have hH' : ∀ y ∈ Metric.closedBall z (4 * T), ‖fderiv ℝ g y - H‖ ≤ 4 * κ * T := by
    intro y hy
    have h1 : ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ κ * ‖y - z‖ := by
      refine (convex_closedBall z (4 * T)).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hg2 w hw).differentiableAt two_ne_zero) (fun w hw => ?_) hzm hy
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv, hg, norm_iteratedFDeriv_fderiv]
      exact h3 w (hsub hw)
    refine h1.trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h2 := mul_le_mul_of_nonneg_left hy hκ
    linarith
  -- the first derivative
  have hg' : ∀ y ∈ Metric.closedBall z (4 * T), ∀ y' ∈ Metric.closedBall z (4 * T),
      ‖(g y' - H y') - (g y - H y)‖ ≤ 4 * κ * T * ‖y' - y‖ := by
    intro y hy y' hy'
    have hd : ∀ w ∈ Metric.closedBall z (4 * T), HasFDerivAt (fun w => g w - H w) (fderiv ℝ g w - H) w := fun w hw =>
      (((hg3 w hw).differentiableAt (by norm_num)).hasFDerivAt).sub H.hasFDerivAt
    refine (convex_closedBall z (4 * T)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hd w hw).differentiableAt) (fun w hw => ?_) hy hy'
    rw [(hd w hw).fderiv]
    exact hH' w hw
  -- along the edge
  have hxm : x ∈ Metric.closedBall z (3 * T + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hxe : x + e ∈ Metric.closedBall z (3 * T + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := norm_add_le (x - z) e
    rw [show x - z + e = x + e - z by ring] at h1
    linarith
  set s := segment ℝ x (x + e) with hs
  have hs1 : ∀ y ∈ s, y ∈ Metric.closedBall z (4 * T) ∧ y + a ∈ Metric.closedBall z (4 * T) := by
    intro y hy
    have h1 := (convex_closedBall z (3 * T + 1)).segment_subset hxm hxe hy
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    constructor
    · rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h2 := norm_add_le (y - z) a
      rw [show y - z + a = y + a - z by ring] at h2
      linarith
  set φ : ℂ → ℝ := fun y => P (y + a) - P y - H a y with hφ
  have hd : ∀ y ∈ s, HasFDerivAt φ (g (y + a) - g y - H a) y := by
    intro y hy
    have m := hs1 y hy
    have d1 : HasFDerivAt P (g (y + a)) (y + a) := ((hat _ m.2).differentiableAt (by norm_num)).hasFDerivAt
    have d2 : HasFDerivAt P (g y) y := ((hat _ m.1).differentiableAt (by norm_num)).hasFDerivAt
    exact (((hasFDerivAt_comp_add_right a).2 d1).sub d2).sub (H a).hasFDerivAt
  have hmvt : ‖φ (x + e) - φ x‖ ≤ (4 * κ * T * ‖a‖) * ‖x + e - x‖ := by
    refine (convex_segment x (x + e)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hd y hy).differentiableAt) (fun y hy => ?_) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [(hd y hy).fderiv]
    have m := hs1 y hy
    have h1 := hg' y m.1 (y + a) m.2
    rw [add_sub_cancel_left] at h1
    have h2 : g (y + a) - g y - H a = g (y + a) - H (y + a) - (g y - H y) := by
      rw [map_add]; abel
    rw [h2]; exact h1
  rw [add_sub_cancel_left, he, mul_one, Real.norm_eq_abs] at hmvt
  have h4 : (P (x + e + a) - P (x + a)) - (P (x + e) - P x) - H a e = φ (x + e) - φ x := by
    simp only [hφ, map_add]; ring
  rw [h4]; exact hmvt

end Translation

end AlignedRotor
