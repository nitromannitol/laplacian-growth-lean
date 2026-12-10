import LaplacianGrowth.Sandpile.HigherdBoxes
import Mathlib.Probability.ProductMeasure

/-!
# Probability for `p.higherd-exploding`

The i.i.d. background `η` under `Measure.infinitePi` of copies of `ν`. The set of sites with `η = T` is an i.i.d.
Bernoulli(`p`) set (pushforward of the product measure by `decide (· = T)`); restricting to the sites of a layer
(precomposition with an injective map) is again an i.i.d. Bernoulli(`p`) field on `ℤ^n`.
-/

namespace LaplacianGrowth

open MeasureTheory

section Prob

variable {n : ℕ}

theorem map_decide_eq_bernoulli {ν : Measure ℤ} [IsProbabilityMeasure ν] {p : ℝ} (hp0 : 0 ≤ p) {T : ℤ}
    (hT : ν {T} = ENNReal.ofReal p) : ν.map (fun a : ℤ => decide (a = T)) = bernoulliLaw p := by
  have hm : Measurable (fun a : ℤ => decide (a = T)) := measurable_from_top
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  cases b
  · have : (fun a : ℤ => decide (a = T)) ⁻¹' {false} = {T}ᶜ := by
      ext a
      simp
    rw [this, prob_compl_eq_one_sub (measurableSet_singleton T), hT]
    simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    simp only [Measure.dirac_apply' _ (measurableSet_singleton false), Set.indicator_apply, Set.mem_singleton_iff,
      Pi.one_apply, if_true, mul_one]
    rw [ENNReal.ofReal_sub _ hp0]
    simp
  · have : (fun a : ℤ => decide (a = T)) ⁻¹' {true} = {T} := by
      ext a
      simp
    rw [this, hT]
    simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    simp [Measure.dirac_apply' _ (measurableSet_singleton true)]

theorem map_precomp_infinitePi {ι ι' : Type*} [Countable ι] [Countable ι'] (ψ : ι' → ι) (hψ : Function.Injective ψ)
    (μ0 : Measure Bool) [IsProbabilityMeasure μ0] :
    (Measure.infinitePi fun _ : ι => μ0).map (fun ω : ι → Bool => fun y => ω (ψ y)) =
      Measure.infinitePi fun _ : ι' => μ0 := by
  classical
  have hmeas : Measurable (fun ω : ι → Bool => fun y => ω (ψ y)) := by fun_prop
  refine Measure.eq_infinitePi (fun _ : ι' => μ0) fun s t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hpre : (fun ω : ι → Bool => fun y => ω (ψ y)) ⁻¹' ((s : Set ι').pi t) =
      ((s.image ψ : Finset ι) : Set ι).pi (Function.extend ψ t fun _ => Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h x ⟨y, hy, rfl⟩
      rw [hψ.extend_apply]
      exact h y hy
    · intro h y hy
      have := h (ψ y) ⟨y, hy, rfl⟩
      rwa [hψ.extend_apply] at this
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_image (fun a _ b _ hab => hψ hab)]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [hψ.extend_apply]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hψ.extend_apply]
    exact ht y

/-- A layer is not internally spanned with probability at most `exp (-c N)`. -/
theorem measure_bad {ν : Measure ℤ} [IsProbabilityMeasure ν] {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : ℤ}
    (hT : ν {T} = ENNReal.ofReal p)
    (hc : ∀ N : ℕ, 1 ≤ N → ∀ m : Fin n → ℕ, (∀ t, m t = N ∨ m t = N + 1) →
      Measure.infinitePi (fun _ : Fin n → ℤ => bernoulliLaw p)
          {ω : (Fin n → ℤ) → Bool | ¬ IsInternallySpanned n (bpBox m) {x | ω x = true}} ≤
        ENNReal.ofReal (Real.exp (-c * N)))
    (N : ℕ) (hN : 1 ≤ N) (i : Fin (n + 1)) :
    Measure.infinitePi (fun _ : Fin (n + 1) → ℤ => ν)
        {η | ¬ IsInternallySpanned n (bpBox (mF N i)) {y | η (psi i (cF N i) (loF N (i : ℕ)) y) = T}} ≤
      ENNReal.ofReal (Real.exp (-c * N)) := by
  haveI : IsProbabilityMeasure (bernoulliLaw p) := by
    refine ⟨?_⟩
    simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  set ψ := psi i (cF N i) (loF N (i : ℕ)) with hψ
  set μ := Measure.infinitePi (fun _ : Fin (n + 1) → ℤ => ν) with hμ
  set S : Set ((Fin n → ℤ) → Bool) := {ω | ¬ IsInternallySpanned n (bpBox (mF N i)) {x | ω x = true}} with hS
  have hF : Measurable (fun (η : (Fin (n + 1) → ℤ) → ℤ) (x : Fin (n + 1) → ℤ) => decide (η x = T)) :=
    measurable_pi_iff.2 fun x =>
      (measurable_from_top : Measurable (fun a : ℤ => decide (a = T))).comp (measurable_pi_apply x)
  have hG : Measurable (fun (ω : (Fin (n + 1) → ℤ) → Bool) (y : Fin n → ℤ) => ω (ψ y)) := by fun_prop
  have hΦ : Measurable (fun (η : (Fin (n + 1) → ℤ) → ℤ) (y : Fin n → ℤ) => decide (η (ψ y) = T)) :=
    measurable_pi_iff.2 fun y =>
      (measurable_from_top : Measurable (fun a : ℤ => decide (a = T))).comp (measurable_pi_apply (ψ y))
  have hmap : μ.map (fun η (y : Fin n → ℤ) => decide (η (ψ y) = T)) =
      Measure.infinitePi (fun _ : Fin n → ℤ => bernoulliLaw p) := by
    have h1 : μ.map (fun η (x : Fin (n + 1) → ℤ) => decide (η x = T)) =
        Measure.infinitePi (fun _ : Fin (n + 1) → ℤ => bernoulliLaw p) := by
      rw [hμ, Measure.infinitePi_map_pi _ (f := fun _ (a : ℤ) => decide (a = T)) (fun _ => (measurable_from_top : Measurable (fun a : ℤ => decide (a = T))))]
      simp only [map_decide_eq_bernoulli hp0 hT]
    have h2 : (fun η (y : Fin n → ℤ) => decide (η (ψ y) = T)) =
        (fun (ω : (Fin (n + 1) → ℤ) → Bool) (y : Fin n → ℤ) => ω (ψ y)) ∘
          (fun (η : (Fin (n + 1) → ℤ) → ℤ) (x : Fin (n + 1) → ℤ) => decide (η x = T)) := rfl
    rw [h2, ← Measure.map_map hG hF, h1]
    exact map_precomp_infinitePi ψ (psi_injective i _ _) _
  have hset : {η : (Fin (n + 1) → ℤ) → ℤ | ¬ IsInternallySpanned n (bpBox (mF N i)) {y | η (ψ y) = T}} =
      (fun η (y : Fin n → ℤ) => decide (η (ψ y) = T)) ⁻¹' S := by
    ext η
    simp [hS]
  rw [hset]
  calc μ ((fun η (y : Fin n → ℤ) => decide (η (ψ y) = T)) ⁻¹' S)
      ≤ (μ.map (fun η (y : Fin n → ℤ) => decide (η (ψ y) = T))) S :=
        Measure.le_map_apply hΦ.aemeasurable S
    _ ≤ ENNReal.ofReal (Real.exp (-c * N)) := by
        rw [hmap]
        exact hc N hN _ (mF_cases N i)

end Prob

end LaplacianGrowth
