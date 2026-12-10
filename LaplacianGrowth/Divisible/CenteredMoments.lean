import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Moments of weighted sums of centered i.i.d. variables, and a Hölder-type inequality

`chapter-divisible-sandpile.tex`, lines 1171-1188: for `Z = ∑_v a_v (σ_v - 1)` with independent
centered bounded `σ_v - 1`, one has `E Z² = s² ‖a‖₂²`, `E Z⁴ ≤ 3 C₀⁴ ‖a‖₂⁴` and
`E Z² ≤ (E |Z|)^{2/3} (E Z⁴)^{1/3}` (Hölder), used cubed.
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth.CenteredMoments

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_of_bound {g : Ω → ℝ} (hg : Measurable g) {B : ℝ}
    (h : ∀ᵐ ω ∂P, |g ω| ≤ B) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable B (by simpa only [Real.norm_eq_abs] using h)

lemma abs_pow_le_of_abs_le {x B : ℝ} (hx : |x| ≤ B) (n : ℕ) : |x ^ n| ≤ B ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx n

lemma abs_pow_mul_le {x y B C : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ C) (i j : ℕ) :
    |x ^ i * y ^ j| ≤ B ^ i * C ^ j := by
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx i) (pow_le_pow_left₀ (abs_nonneg _) hy j)
    (by positivity) (pow_nonneg ((abs_nonneg x).trans hx) i)

lemma integrable_pow_mul {T Y : Ω → ℝ} (hT : Measurable T) (hY : Measurable Y) {B C : ℝ}
    (hTb : ∀ᵐ ω ∂P, |T ω| ≤ B) (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ C) (i j : ℕ) :
    Integrable (fun ω => T ω ^ i * Y ω ^ j) P :=
  integrable_of_bound (B := B ^ i * C ^ j) (by fun_prop) (by
    filter_upwards [hTb, hYb] with ω h1 h2
    exact abs_pow_mul_le h1 h2 i j)

lemma integrable_pow {T : Ω → ℝ} (hT : Measurable T) {B : ℝ}
    (hTb : ∀ᵐ ω ∂P, |T ω| ≤ B) (i : ℕ) : Integrable (fun ω => T ω ^ i) P :=
  integrable_of_bound (B := B ^ i) (by fun_prop) (by
    filter_upwards [hTb] with ω h1
    exact abs_pow_le_of_abs_le h1 i)

omit [IsProbabilityMeasure P] in
/-- Independence factorizes moments. -/
lemma integral_pow_mul {T Y : Ω → ℝ} (hind : IndepFun T Y P) (hT : Measurable T)
    (hY : Measurable Y) (i j : ℕ) :
    ∫ ω, T ω ^ i * Y ω ^ j ∂P = (∫ ω, T ω ^ i ∂P) * ∫ ω, Y ω ^ j ∂P := by
  have hi : Measurable fun x : ℝ => x ^ i := by fun_prop
  have hj : Measurable fun x : ℝ => x ^ j := by fun_prop
  exact (hind.comp hi hj).integral_fun_mul_eq_mul_integral (hi.comp hT).aestronglyMeasurable
    (hj.comp hY).aestronglyMeasurable

lemma integral_add_sq {T Y : Ω → ℝ} (hT : Measurable T) (hY : Measurable Y) {B C : ℝ}
    (hTb : ∀ᵐ ω ∂P, |T ω| ≤ B) (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ C) (hind : IndepFun T Y P) :
    ∫ ω, (T ω + Y ω) ^ 2 ∂P =
      ∫ ω, T ω ^ 2 ∂P + 2 * ((∫ ω, T ω ∂P) * ∫ ω, Y ω ∂P) + ∫ ω, Y ω ^ 2 ∂P := by
  have e : ∀ ω, (T ω + Y ω) ^ 2 = T ω ^ 2 + 2 * (T ω ^ 1 * Y ω ^ 1) + Y ω ^ 2 := fun ω => by ring
  have a1 := integrable_pow hT hTb 2
  have a2 := (integrable_pow_mul hT hY hTb hYb 1 1).const_mul 2
  have a3 := integrable_pow hY hYb 2
  simp_rw [e]
  rw [integral_add (a1.fun_add a2) a3, integral_add a1 a2, integral_const_mul,
    integral_pow_mul hind hT hY]
  simp only [pow_one]

lemma integral_add_pow_four {T Y : Ω → ℝ} (hT : Measurable T) (hY : Measurable Y) {B C : ℝ}
    (hTb : ∀ᵐ ω ∂P, |T ω| ≤ B) (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ C) (hind : IndepFun T Y P) :
    ∫ ω, (T ω + Y ω) ^ 4 ∂P =
      ∫ ω, T ω ^ 4 ∂P + 4 * ((∫ ω, T ω ^ 3 ∂P) * ∫ ω, Y ω ∂P)
        + 6 * ((∫ ω, T ω ^ 2 ∂P) * ∫ ω, Y ω ^ 2 ∂P)
        + 4 * ((∫ ω, T ω ∂P) * ∫ ω, Y ω ^ 3 ∂P) + ∫ ω, Y ω ^ 4 ∂P := by
  have e : ∀ ω, (T ω + Y ω) ^ 4 = T ω ^ 4 + 4 * (T ω ^ 3 * Y ω ^ 1) + 6 * (T ω ^ 2 * Y ω ^ 2)
      + 4 * (T ω ^ 1 * Y ω ^ 3) + Y ω ^ 4 := fun ω => by ring
  have a1 := integrable_pow hT hTb 4
  have a2 := (integrable_pow_mul hT hY hTb hYb 3 1).const_mul 4
  have a3 := (integrable_pow_mul hT hY hTb hYb 2 2).const_mul 6
  have a4 := (integrable_pow_mul hT hY hTb hYb 1 3).const_mul 4
  have a5 := integrable_pow hY hYb 4
  simp_rw [e]
  rw [integral_add (((a1.fun_add a2).fun_add a3).fun_add a4) a5,
    integral_add ((a1.fun_add a2).fun_add a3) a4, integral_add (a1.fun_add a2) a3,
    integral_add a1 a2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul hind hT hY, integral_pow_mul hind hT hY, integral_pow_mul hind hT hY]
  simp only [pow_one]

/-- The inequality `E Z² ≤ (E|Z|)^{2/3} (E Z⁴)^{1/3}`, "a case of Hölder's inequality" (book lines 1181-1183): Hölder's
inequality (`integral_mul_le_Lp_mul_Lq_of_nonneg`) with the conjugate exponents `3/2` and `3`, applied to `|Z|^{2/3}` and
`|Z|^{4/3}`, whose product is `Z²`. -/
theorem holder_two_four (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z) {B : ℝ}
    (hB : ∀ ω, |Z ω| ≤ B) :
    ∫ ω, Z ω ^ 2 ∂P ≤ (∫ ω, |Z ω| ∂P) ^ (2 / 3 : ℝ) * (∫ ω, Z ω ^ 4 ∂P) ^ (1 / 3 : ℝ) := by
  have hZb : ∀ ω, |Z ω| ≤ |B| := fun ω => (hB ω).trans (le_abs_self B)
  set f : Ω → ℝ := fun ω => |Z ω| ^ (2 / 3 : ℝ) with hfdef
  set g : Ω → ℝ := fun ω => |Z ω| ^ (4 / 3 : ℝ) with hgdef
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hfm : Measurable f := by simp only [hfdef]; fun_prop
  have hgm : Measurable g := by simp only [hgdef]; fun_prop
  have hf : MemLp f (ENNReal.ofReal (3 / 2)) P :=
    MemLp.of_bound hfm.aestronglyMeasurable (|B| ^ (2 / 3 : ℝ)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hZb ω) (by norm_num))
  have hg : MemLp g (ENNReal.ofReal 3) P :=
    MemLp.of_bound hgm.aestronglyMeasurable (|B| ^ (4 / 3 : ℝ)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hZb ω) (by norm_num))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) hpq
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg (Z ω)) _)
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg (Z ω)) _) hf hg
  have e1 : ∀ ω, f ω * g ω = Z ω ^ 2 := fun ω => by
    simp only [hfdef, hgdef]
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), show (2 / 3 : ℝ) + 4 / 3 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  have e2 : ∀ ω, f ω ^ (3 / 2 : ℝ) = |Z ω| := fun ω => by
    simp only [hfdef]
    rw [← Real.rpow_mul (abs_nonneg _), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have e3 : ∀ ω, g ω ^ (3 : ℝ) = Z ω ^ 4 := fun ω => by
    simp only [hgdef]
    rw [← Real.rpow_mul (abs_nonneg _), show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
      _ = Z ω ^ 4 := by rw [sq_abs]; ring
  calc ∫ ω, Z ω ^ 2 ∂P = ∫ ω, f ω * g ω ∂P := (integral_congr_ae (ae_of_all _ e1)).symm
    _ ≤ (∫ ω, f ω ^ (3 / 2 : ℝ) ∂P) ^ (1 / (3 / 2 : ℝ)) * (∫ ω, g ω ^ (3 : ℝ) ∂P) ^ (1 / (3 : ℝ)) := h
    _ = (∫ ω, |Z ω| ∂P) ^ (2 / 3 : ℝ) * (∫ ω, Z ω ^ 4 ∂P) ^ (1 / 3 : ℝ) := by
        rw [integral_congr_ae (ae_of_all _ e2), integral_congr_ae (ae_of_all _ e3),
          show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]

/-- FILL (book lines 1181-1188, arithmetic): the same inequality cubed, `(E Z²)³ ≤ (E|Z|)² E Z⁴`, the form used in `moment_bound`
for the step `½ E|Z| ≥ (E Z²)^{3/2} / (2 (E Z⁴)^{1/2})`. -/
theorem cube_le (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : Measurable Z) {B : ℝ}
    (hB : ∀ ω, |Z ω| ≤ B) :
    (∫ ω, Z ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, |Z ω| ∂P) ^ 2 * ∫ ω, Z ω ^ 4 ∂P := by
  have h := holder_two_four P Z hZ hB
  have hA : 0 ≤ ∫ ω, |Z ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  have hC : 0 ≤ ∫ ω, Z ω ^ 4 ∂P := integral_nonneg fun ω => by positivity
  have hBm : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have k1 : ((∫ ω, |Z ω| ∂P) ^ (2 / 3 : ℝ)) ^ 3 = (∫ ω, |Z ω| ∂P) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA, show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have k2 : ((∫ ω, Z ω ^ 4 ∂P) ^ (1 / 3 : ℝ)) ^ 3 = ∫ ω, Z ω ^ 4 ∂P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC, show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  calc (∫ ω, Z ω ^ 2 ∂P) ^ 3 ≤ ((∫ ω, |Z ω| ∂P) ^ (2 / 3 : ℝ) * (∫ ω, Z ω ^ 4 ∂P) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hBm h 3
    _ = (∫ ω, |Z ω| ∂P) ^ 2 * ∫ ω, Z ω ^ 4 ∂P := by rw [mul_pow, k1, k2]

end Abstract

section Concrete

variable {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]

local notation "iidμ" => Measure.infinitePi (fun _ : V => ν)

lemma indep_coord : iIndepFun (fun (v : V) (σ : V → ℝ) => σ v) iidμ :=
  iIndepFun_infinitePi (P := fun _ : V => ν) (X := fun _ s => s) (fun _ => measurable_id)

variable {ν}

lemma coord_ae {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (v : V) :
    ∀ᵐ σ ∂(iidμ), |σ v - 1| ≤ C0 :=
  ae_of_ae_map (f := fun σ : V → ℝ => σ v) (measurable_pi_apply v).aemeasurable
    (by rw [Measure.infinitePi_map_eval (fun _ : V => ν) v]; exact hb)

lemma integral_coord (f : ℝ → ℝ) (hf : Measurable f) (v : V) :
    ∫ σ, f (σ v) ∂(iidμ) = ∫ s, f s ∂ν := by
  have h := Measure.infinitePi_map_eval (fun _ : V => ν) v
  calc ∫ σ, f (σ v) ∂(iidμ) = ∫ s, f s ∂((iidμ).map (fun σ => σ v)) :=
        (integral_map (measurable_pi_apply v).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ s, f s ∂ν := by rw [h]

lemma integrable_centered {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (k : ℕ) :
    Integrable (fun s : ℝ => (s - 1) ^ k) ν :=
  integrable_pow (B := C0) (by fun_prop) hb k

lemma integral_centered_one {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (hμ : ∫ s, s ∂ν = 1) :
    ∫ s, (s - 1) ∂ν = 0 := by
  have hI : Integrable (fun s : ℝ => s - 1) ν := by
    simpa using integrable_centered hb 1
  have h1 : ∫ s, ((s - 1) + 1) ∂ν = ∫ s, (s - 1) ∂ν + ∫ s, (1 : ℝ) ∂ν :=
    integral_add hI (integrable_const 1)
  simp only [sub_add_cancel, hμ] at h1
  simp at h1
  linarith

lemma centered_le {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (k : ℕ) (hk : Even k) :
    ∫ s, (s - 1) ^ k ∂ν ≤ C0 ^ k := by
  have h := integral_mono_ae (integrable_centered hb k) (integrable_const (C0 ^ k))
    (by
      filter_upwards [hb] with s hs
      calc (s - 1) ^ k = |s - 1| ^ k := (hk.pow_abs _).symm
        _ ≤ C0 ^ k := pow_le_pow_left₀ (abs_nonneg _) hs k)
  simpa using h

lemma coord_moment (a : ℝ) (v : V) (k : ℕ) :
    ∫ σ, (a * (σ v - 1)) ^ k ∂(iidμ) = a ^ k * ∫ s, (s - 1) ^ k ∂ν := by
  rw [integral_coord (fun s => (a * (s - 1)) ^ k) (by fun_prop) v]
  simp_rw [mul_pow]
  rw [integral_const_mul]

lemma sum_meas (S : Finset V) (a : V → ℝ) :
    Measurable (fun σ : V → ℝ => ∑ v ∈ S, a v * (σ v - 1)) := by fun_prop

lemma sum_bound {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (S : Finset V) (a : V → ℝ) :
    ∀ᵐ σ ∂(iidμ), |∑ v ∈ S, a v * (σ v - 1)| ≤ ∑ v ∈ S, |a v| * C0 := by
  have h := (Filter.eventually_all_finset S).2 (fun v _ => coord_ae hb v)
  filter_upwards [h] with σ hσ
  calc |∑ v ∈ S, a v * (σ v - 1)| ≤ ∑ v ∈ S, |a v * (σ v - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ S, |a v| * C0 := Finset.sum_le_sum fun v hv => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσ v hv) (abs_nonneg _)

lemma term_bound {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (a : V → ℝ) (u : V) :
    ∀ᵐ σ ∂(iidμ), |a u * (σ u - 1)| ≤ |a u| * C0 := by
  filter_upwards [coord_ae hb u] with σ hσ
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)

lemma indep_sum_term (S : Finset V) (a : V → ℝ) {u : V} (hu : u ∉ S) :
    IndepFun (fun σ : V → ℝ => ∑ v ∈ S, a v * (σ v - 1)) (fun σ : V → ℝ => a u * (σ u - 1))
      (iidμ) := by
  have h := (indep_coord ν).comp (fun v (x : ℝ) => a v * (x - 1)) (fun v => by fun_prop)
  have h2 := h.indepFun_finsetSum_of_notMem (fun v => by fun_prop) hu
  have e : (∑ j ∈ S, ((fun (v : V) (x : ℝ) => a v * (x - 1)) j ∘ fun σ : V → ℝ => σ j))
      = fun σ : V → ℝ => ∑ v ∈ S, a v * (σ v - 1) := by
    ext σ; simp [Finset.sum_apply]
  rw [e] at h2
  exact h2

/-- The three moment facts (book lines 1171-1180): "The payoff `Z_n(o)` is a weighted sum of the independent centered variables
`σ(v) - 1`, and when we expand its second and fourth powers, the terms in which an index occurs exactly once have mean zero".
The expansion of the powers, one index at a time (induction on `S`, `Z = T + Y`): the terms with a singleton index are
`E T³ · E Y` and `E T · E Y³`, zero since the variables are centered. -/
theorem moments_aux {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (hμ : ∫ s, s ∂ν = 1)
    (a : V → ℝ) (S : Finset V) :
    (∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ∂(iidμ) = 0) ∧
    (∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ^ 2 ∂(iidμ) = (∫ s, (s - 1) ^ 2 ∂ν) * ∑ v ∈ S, a v ^ 2) ∧
    (∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ^ 4 ∂(iidμ) ≤ 3 * C0 ^ 4 * (∑ v ∈ S, a v ^ 2) ^ 2) := by
  classical
  have hm1 := integral_centered_one hb hμ
  have hm2 : ∫ s, (s - 1) ^ 2 ∂ν ≤ C0 ^ 2 := centered_le hb 2 (by decide)
  have hm4 : ∫ s, (s - 1) ^ 4 ∂ν ≤ C0 ^ 4 := centered_le hb 4 (by decide)
  have hm2' : 0 ≤ ∫ s, (s - 1) ^ 2 ∂ν := integral_nonneg fun s => sq_nonneg _
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    obtain ⟨h1, h2, h4⟩ := ih
    have hs : ∀ σ : V → ℝ, ∑ v ∈ insert u S, a v * (σ v - 1)
        = (∑ v ∈ S, a v * (σ v - 1)) + a u * (σ u - 1) := fun σ => by
      rw [Finset.sum_insert hu, add_comm]
    have hTm := sum_meas S a
    have hYm : Measurable (fun σ : V → ℝ => a u * (σ u - 1)) := by fun_prop
    have hTb := sum_bound hb S a
    have hYb := term_bound hb a u
    have hind := indep_sum_term (ν := ν) S a hu
    have hY1 : ∫ σ, a u * (σ u - 1) ∂(iidμ) = 0 := by
      have := coord_moment (ν := ν) (a u) u 1
      simp only [pow_one] at this
      rw [this, hm1, mul_zero]
    have hY2 : ∫ σ, (a u * (σ u - 1)) ^ 2 ∂(iidμ) = a u ^ 2 * ∫ s, (s - 1) ^ 2 ∂ν :=
      coord_moment (a u) u 2
    have hY4 : ∫ σ, (a u * (σ u - 1)) ^ 4 ∂(iidμ) = a u ^ 4 * ∫ s, (s - 1) ^ 4 ∂ν :=
      coord_moment (a u) u 4
    have e1 : ∫ σ, ((∑ v ∈ S, a v * (σ v - 1)) + a u * (σ u - 1)) ∂(iidμ)
        = ∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ∂(iidμ) + ∫ σ, a u * (σ u - 1) ∂(iidμ) :=
      integral_add (integrable_of_bound hTm hTb) (integrable_of_bound hYm hYb)
    have e2 := integral_add_sq hTm hYm hTb hYb hind
    have e4 := integral_add_pow_four hTm hYm hTb hYb hind
    simp_rw [hs, Finset.sum_insert hu]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, h1, hY1, add_zero]
    · rw [e2, h1, hY1, hY2, h2]; ring
    · rw [e4, h1, hY1, hY2, hY4, h2]
      have hA : 0 ≤ ∑ v ∈ S, a v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
      set m2 := ∫ s, (s - 1) ^ 2 ∂ν
      set m4 := ∫ s, (s - 1) ^ 4 ∂ν
      set A := ∑ v ∈ S, a v ^ 2
      have hm22 : m2 ^ 2 ≤ C0 ^ 4 := by
        calc m2 ^ 2 ≤ (C0 ^ 2) ^ 2 := pow_le_pow_left₀ hm2' hm2 2
          _ = C0 ^ 4 := by ring
      have k1 : m2 ^ 2 * (A * a u ^ 2) ≤ C0 ^ 4 * (A * a u ^ 2) :=
        mul_le_mul_of_nonneg_right hm22 (by positivity)
      have k2 : a u ^ 4 * m4 ≤ a u ^ 4 * C0 ^ 4 := mul_le_mul_of_nonneg_left hm4 (by positivity)
      have k3 : 0 ≤ C0 ^ 4 * a u ^ 4 := by positivity
      nlinarith [h4, k1, k2, k3]

theorem second_moment {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset V)
    (a : V → ℝ) {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (hμ : ∫ s, s ∂ν = 1) :
    ∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ^ 2 ∂(Measure.infinitePi fun _ : V => ν)
      = (∫ s, (s - 1) ^ 2 ∂ν) * ∑ v ∈ S, a v ^ 2 :=
  (moments_aux hb hμ a S).2.1

theorem fourth_moment {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset V)
    (a : V → ℝ) {C0 : ℝ} (hb : ∀ᵐ s ∂ν, |s - 1| ≤ C0) (hμ : ∫ s, s ∂ν = 1) :
    ∫ σ, (∑ v ∈ S, a v * (σ v - 1)) ^ 4 ∂(Measure.infinitePi fun _ : V => ν)
      ≤ 3 * C0 ^ 4 * (∑ v ∈ S, a v ^ 2) ^ 2 :=
  (moments_aux hb hμ a S).2.2

end Concrete

end LaplacianGrowth.CenteredMoments
