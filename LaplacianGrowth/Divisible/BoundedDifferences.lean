import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded differences (variance bound for Lipschitz functionals of iid masses)

The variance of a functional `F` of independent bounded masses `σ v` (`|σ v| ≤ K` a.e.) which is
Lipschitz in the coordinates of a finite set `T` with weights `w v` is at most
`4 K² ∑_{v ∈ T} (w v)²`.  The book reveals the masses one at a time and sums the (orthogonal)
martingale increments; here the same decomposition is the law of total variance for the split
`(σ 0, rest)` of a product measure, applied inductively. The book lines cited below are lines of
`chapter-divisible-sandpile.tex` (book `65beea4`).
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth.BoundedDifferences

section Helpers

variable {α : Type*} [MeasurableSpace α]

theorem integrable_of_abs_le (m : Measure α) [IsFiniteMeasure m] {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ a, |f a| ≤ M) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hM a)

theorem memLp_two_of_abs_le (m : Measure α) [IsFiniteMeasure m] {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ a, |f a| ≤ M) : MemLp f 2 m :=
  MemLp.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hM a)

theorem abs_integral_le_of_abs_le (m : Measure α) [IsProbabilityMeasure m] {f : α → ℝ} {M : ℝ}
    (hM : ∀ a, |f a| ≤ M) : |∫ a, f a ∂m| ≤ M := by
  have := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := M)
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hM a)
  simpa [Real.norm_eq_abs] using this

end Helpers

section TotalVariance

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Law of total variance for a bounded measurable function on a product of probability
spaces: `Var F = E_y Var_x F(·, y) + Var_y E_x F(·, y)`. -/
theorem variance_prod_eq (μ : Measure X) (ρ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (F : X × Y → ℝ) (hF : Measurable F) {M : ℝ} (hM : ∀ p, |F p| ≤ M) :
    variance F (μ.prod ρ) =
      ∫ y, variance (fun x => F (x, y)) μ ∂ρ + variance (fun y => ∫ x, F (x, y) ∂μ) ρ := by
  have hFy : ∀ y, Measurable fun x => F (x, y) := fun y => hF.comp measurable_prodMk_right
  have hG : Measurable fun y => ∫ x, F (x, y) ∂μ :=
    (hF.stronglyMeasurable.integral_prod_left').measurable
  have hF2 : Measurable fun p => F p ^ 2 := hF.pow_const 2
  have hM2 : ∀ p, |F p ^ 2| ≤ M ^ 2 := fun p => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM p) 2
  have hQ : Measurable fun y => ∫ x, F (x, y) ^ 2 ∂μ :=
    (hF2.stronglyMeasurable.integral_prod_left').measurable
  have hQb : ∀ y, |∫ x, F (x, y) ^ 2 ∂μ| ≤ M ^ 2 := fun y =>
    abs_integral_le_of_abs_le μ fun x => hM2 (x, y)
  have hGb : ∀ y, |∫ x, F (x, y) ∂μ| ≤ M := fun y =>
    abs_integral_le_of_abs_le μ fun x => hM (x, y)
  have hG2b : ∀ y, |(∫ x, F (x, y) ∂μ) ^ 2| ≤ M ^ 2 := fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb y) 2
  have hint1 : Integrable (fun y => ∫ x, F (x, y) ^ 2 ∂μ) ρ := integrable_of_abs_le ρ hQ hQb
  have hint2 : Integrable (fun y => (∫ x, F (x, y) ∂μ) ^ 2) ρ :=
    integrable_of_abs_le ρ (hG.pow_const 2) hG2b
  have hinner : ∀ y, variance (fun x => F (x, y)) μ
      = ∫ x, F (x, y) ^ 2 ∂μ - (∫ x, F (x, y) ∂μ) ^ 2 := fun y => by
    rw [variance_eq_sub (memLp_two_of_abs_le μ (hFy y) fun x => hM (x, y))]
    rfl
  have hFint : Integrable F (μ.prod ρ) := integrable_of_abs_le _ hF hM
  have hF2int : Integrable (fun p => F p ^ 2) (μ.prod ρ) := integrable_of_abs_le _ hF2 hM2
  rw [variance_eq_sub (memLp_two_of_abs_le _ hF hM)]
  rw [variance_eq_sub (memLp_two_of_abs_le ρ hG hGb)]
  simp_rw [hinner]
  rw [integral_sub hint1 hint2]
  have e1 : (μ.prod ρ)[F ^ 2] = ∫ y, ∫ x, F (x, y) ^ 2 ∂μ ∂ρ := by
    have := integral_prod_symm (fun p => F p ^ 2) hF2int
    simpa using this
  have e2 : (μ.prod ρ)[F] = ∫ y, ∫ x, F (x, y) ∂μ ∂ρ := integral_prod_symm F hFint
  rw [e1, e2]
  simp only [Pi.pow_apply]
  ring

end TotalVariance

section Induction

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `e.symm (s, ρ) = Fin.cons s ρ` for the splitting of the first coordinate. -/
theorem piFinSuccAbove_symm_zero {n : ℕ} (s : ℝ) (ρ : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, ρ) = Fin.cons s ρ := by
  simp
  rfl

/-- The first term of the total variance in `variance_pi_le`: revealing the first coordinate, each increment
`F(x, y) - E_x' F(x', y)` is at most `2 K |c₀|` since a mass ranges in an interval of length `2 K` (book lines 1195-1196), so
the conditional variance in the first coordinate is at most `4 K² c₀²`. -/
theorem integral_variance_slice_le {K : ℝ} (hK : ∀ᵐ s ∂ν, |s| ≤ K) {n : ℕ} {F' : ℝ × (Fin n → ℝ) → ℝ}
    (hF'm : Measurable F') {M : ℝ} (hF'M : ∀ p, |F' p| ≤ M) {c₀ : ℝ}
    (hL0 : ∀ x x' y, |F' (x, y) - F' (x', y)| ≤ c₀ * |x - x'|) :
    ∫ y, variance (fun x => F' (x, y)) ν ∂(Measure.pi fun _ : Fin n => ν) ≤ 4 * K ^ 2 * c₀ ^ 2 := by
  have : ∫ y, 4 * K ^ 2 * c₀ ^ 2 ∂(Measure.pi fun _ : Fin n => ν) = 4 * K ^ 2 * c₀ ^ 2 := by simp
  rw [← this]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => variance_nonneg _ _)
    (integrable_const _) (ae_of_all _ fun y => ?_)
  have hy : Measurable fun x => F' (x, y) := hF'm.comp measurable_prodMk_right
  have hi : Integrable (fun x => F' (x, y)) ν := integrable_of_abs_le ν hy fun x => hF'M (x, y)
  have hmM : |∫ x, F' (x, y) ∂ν| ≤ M := abs_integral_le_of_abs_le ν fun x => hF'M (x, y)
  -- the increment `F(x, y) - E_x' F(x', y)` is at most `2 K |c₀|` (book lines 1195-1196)
  have hinc : ∀ᵐ x ∂ν, |F' (x, y) - ∫ x', F' (x', y) ∂ν| ≤ 2 * K * |c₀| := by
    filter_upwards [hK] with x hx
    have e : F' (x, y) - ∫ x', F' (x', y) ∂ν = ∫ x', (F' (x, y) - F' (x', y)) ∂ν := by
      rw [integral_sub (integrable_const _) hi]; simp
    rw [e]
    have hb : ∀ᵐ x' ∂ν, ‖F' (x, y) - F' (x', y)‖ ≤ 2 * K * |c₀| := by
      filter_upwards [hK] with x' hx'
      have h := hL0 x x' y
      rw [Real.norm_eq_abs]
      calc |F' (x, y) - F' (x', y)| ≤ abs (c₀ * |x - x'|) := h.trans (le_abs_self _)
        _ = |c₀| * |x - x'| := by rw [abs_mul, abs_abs]
        _ ≤ |c₀| * (2 * K) := by
            gcongr
            calc |x - x'| ≤ |x| + |x'| := abs_sub _ _
              _ ≤ 2 * K := by linarith
        _ = 2 * K * |c₀| := by ring
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x' => F' (x, y) - F' (x', y)) hb
    simpa [Real.norm_eq_abs] using this
  have hsq : Integrable (fun x => (F' (x, y) - ∫ x', F' (x', y) ∂ν) ^ 2) ν := by
    refine integrable_of_abs_le ν ((hy.sub_const _).pow_const 2) (M := (2 * M) ^ 2) ?_
    intro x
    simp only [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |F' (x, y) - ∫ x', F' (x', y) ∂ν| ≤ |F' (x, y)| + |∫ x', F' (x', y) ∂ν| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hF'M (x, y)]
  calc variance (fun x => F' (x, y)) ν = ∫ x, (F' (x, y) - ∫ x', F' (x', y) ∂ν) ^ 2 ∂ν :=
        variance_eq_integral hy.aemeasurable
    _ ≤ ∫ x, (2 * K * |c₀|) ^ 2 ∂ν := by
        refine integral_mono_ae hsq (integrable_const _) ?_
        filter_upwards [hinc] with x hx
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    _ = 4 * K ^ 2 * c₀ ^ 2 := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul, mul_pow, sq_abs]
        ring

/-- Revealing the coordinates one at a time: the variance of a bounded measurable function of
`n` iid coordinates with `|s| ≤ K` a.e., which is `c`-Lipschitz, is at most `4 K² ∑ c i ^ 2`: each increment
`F(x, y) - E_x F(·, y)` is at most `2 K |c 0|` (a mass ranges in an interval of length `2 K`, book lines 1195-1196). -/
theorem variance_pi_le {K : ℝ} (hK : ∀ᵐ s ∂ν, |s| ≤ K) :
    ∀ (n : ℕ) (c : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ), Measurable F → ∀ {M : ℝ},
      (∀ x, |F x| ≤ M) → (∀ x y, |F x - F y| ≤ ∑ i, c i * |x i - y i|) →
      variance F (Measure.pi fun _ : Fin n => ν) ≤ 4 * K ^ 2 * ∑ i, c i ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro c F hF M hM hL
    have hconst : F = fun _ => F default := funext fun x => by
      have := hL x default
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    rw [hconst]
    simp [variance_eq_integral]
  | succ n ih =>
    intro c F hF M hM hL
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    set F' : ℝ × (Fin n → ℝ) → ℝ := fun p => F (e.symm p) with hF'
    have hF'm : Measurable F' := hF.comp e.symm.measurable
    have hF'M : ∀ p, |F' p| ≤ M := fun p => hM _
    have hFF' : F = fun σ => F' (e σ) := funext fun σ => by simp [hF']
    have hvar : variance F (Measure.pi fun _ : Fin (n + 1) => ν)
        = variance F' (ν.prod (Measure.pi fun _ : Fin n => ν)) := by
      rw [hFF']
      exact hmp.variance_fun_comp hF'm.aemeasurable
    rw [hvar, variance_prod_eq ν _ F' hF'm hF'M]
    have hcons : ∀ s ρ, F' (s, ρ) = F (Fin.cons s ρ) := fun s ρ => by
      show F (e.symm (s, ρ)) = _
      rw [he, piFinSuccAbove_symm_zero]
    -- the first term (`integral_variance_slice_le`)
    have h1 : ∫ y, variance (fun x => F' (x, y)) ν ∂(Measure.pi fun _ : Fin n => ν)
        ≤ 4 * K ^ 2 * c 0 ^ 2 := by
      refine integral_variance_slice_le ν hK hF'm hF'M fun x x' y => ?_
      have h := hL (Fin.cons x y) (Fin.cons x' y)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_self, abs_zero,
        mul_zero, Finset.sum_const_zero, add_zero] at h
      rw [← hcons, ← hcons] at h
      exact h
    -- the second term
    have hGm : Measurable fun y => ∫ x, F' (x, y) ∂ν :=
      (hF'm.stronglyMeasurable.integral_prod_left').measurable
    have hGM : ∀ y, |∫ x, F' (x, y) ∂ν| ≤ M := fun y =>
      abs_integral_le_of_abs_le ν fun x => hF'M (x, y)
    have hGL : ∀ y y', |(∫ x, F' (x, y) ∂ν) - ∫ x, F' (x, y') ∂ν|
        ≤ ∑ i, c i.succ * |y i - y' i| := by
      intro y y'
      have hy : ∀ y, Measurable fun x => F' (x, y) := fun y => hF'm.comp measurable_prodMk_right
      have hi : ∀ y, Integrable (fun x => F' (x, y)) ν := fun y =>
        integrable_of_abs_le ν (hy y) fun x => hF'M (x, y)
      rw [← integral_sub (hi y) (hi y')]
      refine (abs_integral_le_integral_abs).trans ?_
      have : ∫ x, ∑ i, c i.succ * |y i - y' i| ∂ν = ∑ i, c i.succ * |y i - y' i| := by simp
      rw [← this]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun x => ?_)
      have h := hL (Fin.cons x y) (Fin.cons x y')
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_self, abs_zero,
        mul_zero, zero_add] at h
      rw [← hcons, ← hcons] at h
      exact h
    have h2 := ih (fun i => c i.succ) _ hGm hGM hGL
    rw [Fin.sum_univ_succ]
    nlinarith [h1, h2]

end Induction

section Transfer

variable {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Reduction from `V` to the `Fin T.card` coordinates, for a bounded function. -/
theorem variance_le_of_bounded {K : ℝ} (hK : ∀ᵐ s ∂ν, |s| ≤ K) (T : Finset V) (w : V → ℝ)
    (F : (V → ℝ) → ℝ) (hF : Measurable F) {M : ℝ} (hM : ∀ σ, |F σ| ≤ M)
    (hL : ∀ σ σ' : V → ℝ, |F σ - F σ'| ≤ ∑ v ∈ T, w v * |σ v - σ' v|) :
    variance F (Measure.infinitePi fun _ : V => ν) ≤ 4 * K ^ 2 * ∑ v ∈ T, w v ^ 2 := by
  classical
  set e : T ≃ Fin T.card := T.equivFin with he
  let g : (V → ℝ) → (Fin T.card → ℝ) := fun σ i => σ (e.symm i)
  let ext : (Fin T.card → ℝ) → (V → ℝ) := fun y v => if h : v ∈ T then y (e ⟨v, h⟩) else 0
  let F'' : (Fin T.card → ℝ) → ℝ := fun y => F (ext y)
  have hext : Measurable ext := measurable_pi_iff.2 fun v => by
    by_cases h : v ∈ T
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have hF''m : Measurable F'' := hF.comp hext
  have hFg : ∀ σ, F σ = F'' (g σ) := by
    intro σ
    have h := hL σ (ext (g σ))
    have h0 : ∑ v ∈ T, w v * |σ v - ext (g σ) v| = 0 := Finset.sum_eq_zero fun v hv => by
      simp [ext, g, hv]
    rw [h0] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hg : Measurable g := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmap : (Measure.infinitePi fun _ : V => ν).map g
      = Measure.pi fun _ : Fin T.card => ν := by
    have h1 : g = (MeasurableEquiv.piCongrLeft (fun _ : Fin T.card => ℝ) e) ∘ T.restrict := by
      funext σ i
      simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    have hr : Measurable (T.restrict : (V → ℝ) → (T → ℝ)) := Finset.measurable_restrict T
    rw [h1, ← Measure.map_map (MeasurableEquiv.measurable _) hr, Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft e (fun _ : Fin T.card => ν)
  have hfun : F = fun σ => F'' (g σ) := funext hFg
  have hvar : variance F (Measure.infinitePi fun _ : V => ν)
      = variance F'' (Measure.pi fun _ : Fin T.card => ν) := by
    rw [← hmap, variance_map hF''m.aemeasurable hg.aemeasurable]
    exact congrArg (fun f => variance f _) hfun
  rw [hvar]
  have hL'' : ∀ y y', |F'' y - F'' y'| ≤ ∑ i, w (e.symm i) * |y i - y' i| := by
    intro y y'
    refine (hL (ext y) (ext y')).trans (le_of_eq ?_)
    calc ∑ v ∈ T, w v * |ext y v - ext y' v|
        = ∑ v : T, w v * |ext y v - ext y' v| := (Finset.sum_coe_sort T _).symm
      _ = ∑ i : Fin T.card, w (e.symm i) * |ext y (e.symm i) - ext y' (e.symm i)| :=
          (Equiv.sum_comp e.symm (fun v : T => w v * |ext y v - ext y' v|)).symm
      _ = ∑ i, w (e.symm i) * |y i - y' i| := Finset.sum_congr rfl fun i _ => by simp [ext]
  have hsq : ∑ i : Fin T.card, w (e.symm i) ^ 2 = ∑ v ∈ T, w v ^ 2 := by
    rw [Equiv.sum_comp e.symm (fun v : T => w v ^ 2)]
    exact Finset.sum_coe_sort T (fun v => w v ^ 2)
  rw [← hsq]
  exact variance_pi_le ν hK T.card (fun i => w (e.symm i)) F'' hF''m (fun y => hM _) hL''

end Transfer

section Main

variable {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Variance bound for functionals that are Lipschitz in the masses of a finite set `T`
(`4 K² ∑ w²`: the increments of the masses revealed one at a time are at most `2 K w v`).
Book lines 1196-1202, the martingale of revealed masses ("revealing them one at a time defines a martingale with increments
bounded by `2C_0 𝒢_{<n}(o,v)`, and orthogonality of its increments gives `Var U_n^σ(o) ≤ 4C_0² ‖𝒢_{<n}(o,·)‖²`"): its values
are the partial integrals `E_x F` over the unrevealed masses, its squared increments the terms `E_y Var_x F`, the
orthogonality of increments the cross term of the total-variance identity `variance_prod_eq`.
DIFFERENCE OF FORM (E-074): there is no martingale object: on `Measure.pi` the conditional expectation given the
revealed coordinates would first have to be identified with the partial integral, a step the book does not have; the
Lean performs the same revealing, the same increment bound and the same sum of squares. -/
theorem variance_le_of_lipschitz (T : Finset V) (w : V → ℝ)
    (F : (V → ℝ) → ℝ) (hF : Measurable F)
    (hL : ∀ σ σ' : V → ℝ, |F σ - F σ'| ≤ ∑ v ∈ T, w v * |σ v - σ' v|) {K : ℝ}
    (hK : ∀ᵐ s ∂ν, |s| ≤ K) :
    variance F (Measure.infinitePi fun _ : V => ν) ≤ 4 * K ^ 2 * ∑ v ∈ T, w v ^ 2 := by
  classical
  have hK0 : 0 ≤ K := by
    obtain ⟨s, hs⟩ := hK.exists
    exact (abs_nonneg s).trans hs
  have hw : ∀ v ∈ T, 0 ≤ w v := by
    intro v hv
    have h := hL 0 (Function.update 0 v 1)
    have hs : ∑ u ∈ T, w u * |(0 : V → ℝ) u - Function.update (0 : V → ℝ) v 1 u| = w v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hu
        simp [Function.update_of_ne hu]
      · intro h; exact absurd hv h
    rw [hs] at h
    exact (abs_nonneg _).trans h
  let κ : ℝ → ℝ := fun t => max (-K) (min K t)
  have hκm : Measurable κ := measurable_const.max (measurable_const.min measurable_id)
  have hmin : ∀ t t' : ℝ, |min K t - min K t'| ≤ |t - t'| := fun t t' => by
    refine (abs_min_sub_min_le_max K t K t').trans ?_
    simp
  have hκ1 : ∀ t t' : ℝ, |κ t - κ t'| ≤ |t - t'| := fun t t' => by
    refine (abs_max_sub_max_le_max (-K) (min K t) (-K) (min K t')).trans ?_
    simpa using hmin t t'
  have hκb : ∀ t, |κ t| ≤ K := fun t => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hκid : ∀ t : ℝ, |t| ≤ K → κ t = t := fun t ht => by
    rw [abs_le] at ht
    simp only [κ, min_eq_right ht.2, max_eq_right ht.1]
  let F' : (V → ℝ) → ℝ := fun σ => F (fun v => κ (σ v))
  have hF'm : Measurable F' := hF.comp (measurable_pi_iff.2 fun v => hκm.comp (measurable_pi_apply v))
  have hL' : ∀ σ σ' : V → ℝ, |F' σ - F' σ'| ≤ ∑ v ∈ T, w v * |σ v - σ' v| := fun σ σ' =>
    (hL _ _).trans (Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hκ1 _ _) (hw v hv))
  have hb : ∀ σ, |F' σ| ≤ |F' 0| + ∑ v ∈ T, w v * (2 * K) := fun σ => by
    have h1 := hL (fun v => κ (σ v)) (fun v => κ ((0 : V → ℝ) v))
    have h2 : ∑ v ∈ T, w v * |κ (σ v) - κ ((0 : V → ℝ) v)| ≤ ∑ v ∈ T, w v * (2 * K) :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (by
        refine (abs_sub _ _).trans ?_
        linarith [hκb (σ v), hκb ((0 : V → ℝ) v)]) (hw v hv)
    calc |F' σ| = |F' 0 + (F' σ - F' 0)| := by ring_nf
      _ ≤ |F' 0| + |F' σ - F' 0| := abs_add_le _ _
      _ ≤ _ := by
        have : |F' σ - F' 0| ≤ ∑ v ∈ T, w v * (2 * K) := h1.trans h2
        linarith
  have hae : ∀ᵐ σ ∂(Measure.infinitePi fun _ : V => ν), F σ = F' σ := by
    have h : ∀ᵐ σ ∂(Measure.infinitePi fun _ : V => ν), ∀ v ∈ T, |σ v| ≤ K := by
      rw [Finset.eventually_all]
      intro v _
      exact (measurePreserving_eval_infinitePi (fun _ : V => ν) v).quasiMeasurePreserving.ae hK
    filter_upwards [h] with σ hσ
    have h' := hL σ (fun v => κ (σ v))
    have h0 : ∑ v ∈ T, w v * |σ v - κ (σ v)| = 0 := Finset.sum_eq_zero fun v hv => by
      rw [hκid _ (hσ v hv)]; simp
    rw [h0] at h'
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h')
  rw [variance_congr hae]
  exact variance_le_of_bounded ν hK T w F' hF'm hb hL'

end Main

end LaplacianGrowth.BoundedDifferences
