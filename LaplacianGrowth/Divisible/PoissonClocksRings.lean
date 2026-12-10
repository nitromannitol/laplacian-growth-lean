import LaplacianGrowth.Divisible.RandomInitial
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Logic.Function.DependsOn

/-!
# Poisson clocks (`E.poisson2`): the rings of one clock

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 467-505. The clocks are those of `E.poisson` (lines 163-166):
the ring times `t_1^v < t_2^v < ⋯` of the clock at `v` have i.i.d. increments, exponential of mean `1`. The probability
space is `ℝ^{V × ℕ}` with the product law `iidLaw (V × ℕ) ν`, `ν = expMeasure 1`; the coordinate `ω (v, j)` is the
increment `t_{j+1}^v - t_j^v`.

This file holds the step behind the factor `t₀^N / N!` of the display of lines 483-488 (FILL: the book states the
bound without computation): for a clock, the expected number of rings after its `K`-th ring that fall in a set, counted
from the `K`-th ring, is at most the length of the set (`sum_lintegral_ringGap_le`), and the increments used are
independent of the other coordinates (`lintegral_infinitePi_of_dependsOn`).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

variable {V : Type u}

/-- The ring time `t_k^v = ∑_{j < k} ω (v, j)` of the clock at `v` (`E.poisson`, 65beea4 lines 164-166). -/
def ringTime (ω : V × ℕ → ℝ) (v : V) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ω (v, j)

/-- The time `t_{K+m}^v - t_K^v` between the `K`-th and the `(K+m)`-th ring of the clock at `v`. -/
def ringGap (ω : V × ℕ → ℝ) (v : V) (K m : ℕ) : ℝ := ∑ j ∈ Finset.range m, ω (v, K + j)

lemma ringTime_add (ω : V × ℕ → ℝ) (v : V) (K m : ℕ) :
    ringTime ω v (K + m) = ringTime ω v K + ringGap ω v K m :=
  Finset.sum_range_add _ _ _

lemma ringGap_succ' (ω : V × ℕ → ℝ) (v : V) (K m : ℕ) :
    ringGap ω v K (m + 1) = ω (v, K) + ringGap ω v (K + 1) m := by
  unfold ringGap
  rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show K + (j + 1) = K + 1 + j by omega]

lemma measurable_ringTime (v : V) (k : ℕ) : Measurable fun ω : V × ℕ → ℝ => ringTime ω v k :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply (v, j)

lemma measurable_ringGap (v : V) (K m : ℕ) : Measurable fun ω : V × ℕ → ℝ => ringGap ω v K m :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply (v, K + j)

lemma dependsOn_ringTime [DecidableEq V] (v : V) (k : ℕ) :
    DependsOn (fun ω : V × ℕ → ℝ => ringTime ω v k) ((Finset.range k).image fun j => (v, j) : Finset (V × ℕ)) :=
  fun _ _ h => Finset.sum_congr rfl fun _ hj => h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))

lemma dependsOn_ringGap [DecidableEq V] (v : V) (K m : ℕ) :
    DependsOn (fun ω : V × ℕ → ℝ => ringGap ω v K m)
      ((Finset.range m).image fun j => (v, K + j) : Finset (V × ℕ)) :=
  fun _ _ h => Finset.sum_congr rfl fun _ hj => h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))

/-! ### The exponential law -/

/-- FILL (the computation behind `t₀^N / N!`, `E.poisson2`, 65beea4 lines 483-488): for the exponential law of mean `1`, the first
ring and the rings after it are in a set of times with expected number at most the length of the set, given that
this holds for the rings after the first one: `E[g(X) + ∫_0^∞ g(X + s) ds] ≤ ∫_0^∞ g(s) ds`. -/
lemma lintegral_expMeasure_add_lintegral_Ioi_le (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, (g x + ∫⁻ s in Ioi (0 : ℝ), g (x + s)) ∂(expMeasure 1) ≤ ∫⁻ s in Ioi (0 : ℝ), g s := by
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hpdfm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hshift : ∀ x : ℝ, ∫⁻ s in Ioi (0 : ℝ), g (x + s) = ∫⁻ r, (Ioi x).indicator g r := by
    intro x
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self (fun r => (Ioi x).indicator g r) x]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s <;> simp [indicator, hs]
  have hmeas2 : Measurable fun p : ℝ × ℝ => (Ioi p.1).indicator g p.2 := by
    have : (fun p : ℝ × ℝ => (Ioi p.1).indicator g p.2) = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => g p.2) := by
      funext p
      by_cases h : p.1 < p.2 <;> simp [indicator, h]
    rw [this]
    exact (hg.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  have hswap : ∫⁻ x, (∫⁻ r, (Ioi x).indicator g r) ∂(expMeasure 1) = ∫⁻ r, g r * expMeasure 1 (Iio r) := by
    rw [lintegral_lintegral_swap (f := fun x r => (Ioi x).indicator g r) hmeas2.aemeasurable]
    refine lintegral_congr fun r => ?_
    have : (fun x => (Ioi x).indicator g r) = (Iio r).indicator (fun _ => g r) := by
      funext x
      by_cases h : x < r <;> simp [indicator, h]
    rw [this, lintegral_indicator measurableSet_Iio, setLIntegral_const]
  have hdens : ∫⁻ x, g x ∂(expMeasure 1) = ∫⁻ r, exponentialPDF 1 r * g r := by
    have : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    rw [this, lintegral_withDensity_eq_lintegral_mul _ hpdfm hg]
    rfl
  have hpt : ∀ r : ℝ, exponentialPDF 1 r + expMeasure 1 (Iio r) ≤ (Ici (0 : ℝ)).indicator 1 r := by
    intro r
    have hle : expMeasure 1 (Iio r) ≤ ENNReal.ofReal (cdf (expMeasure 1) r) := by
      rw [ofReal_cdf]
      exact measure_mono Iio_subset_Iic_self
    rw [cdf_expMeasure_eq one_pos] at hle
    by_cases hr : 0 ≤ r
    · rw [exponentialPDF_of_nonneg hr, indicator_of_mem (mem_Ici.2 hr)]
      rw [if_pos hr] at hle
      have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(1 * r)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
      calc ENNReal.ofReal (1 * Real.exp (-(1 * r))) + expMeasure 1 (Iio r)
          ≤ ENNReal.ofReal (1 * Real.exp (-(1 * r))) + ENNReal.ofReal (1 - Real.exp (-(1 * r))) := by gcongr
        _ = 1 := by
          rw [← ENNReal.ofReal_add (by positivity) h1,
            show 1 * Real.exp (-(1 * r)) + (1 - Real.exp (-(1 * r))) = 1 by ring, ENNReal.ofReal_one]
    · rw [if_neg hr, ENNReal.ofReal_zero] at hle
      rw [exponentialPDF_of_neg (not_le.1 hr), zero_add]
      exact hle.trans (by simp)
  calc ∫⁻ x, (g x + ∫⁻ s in Ioi (0 : ℝ), g (x + s)) ∂(expMeasure 1)
      = ∫⁻ x, g x ∂(expMeasure 1) + ∫⁻ x, (∫⁻ r, (Ioi x).indicator g r) ∂(expMeasure 1) := by
        simp_rw [hshift]
        exact lintegral_add_left hg _
    _ = ∫⁻ r, (exponentialPDF 1 r * g r + g r * expMeasure 1 (Iio r)) := by
        rw [hdens, hswap, ← lintegral_add_left (show Measurable fun r => exponentialPDF 1 r * g r from hpdfm.mul hg)]
    _ ≤ ∫⁻ r, (Ici (0 : ℝ)).indicator g r := by
        refine lintegral_mono fun r => ?_
        calc exponentialPDF 1 r * g r + g r * expMeasure 1 (Iio r)
            = g r * (exponentialPDF 1 r + expMeasure 1 (Iio r)) := by ring
          _ ≤ g r * (Ici (0 : ℝ)).indicator 1 r := by
            gcongr
            exact hpt r
          _ = (Ici (0 : ℝ)).indicator g r := by
            by_cases h : 0 ≤ r <;> simp [indicator, h]
    _ = ∫⁻ s in Ioi (0 : ℝ), g s := by
        rw [lintegral_indicator measurableSet_Ici]
        exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-! ### Independence of disjoint sets of coordinates -/

/-- For independent `X` and `Y`: `E[φ(X, Y)] = ∫ E[φ(X, y)] dP_Y(y)`, written with both integrals over the
probability space. -/
lemma lintegral_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y μ) {φ : α × β → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, φ (X ω, Y ω) ∂μ = ∫⁻ ω, ∫⁻ ω', φ (X ω', Y ω) ∂μ ∂μ := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h
  calc ∫⁻ ω, φ (X ω, Y ω) ∂μ = ∫⁻ p, φ p ∂(μ.map fun ω => (X ω, Y ω)) :=
        (lintegral_map hφ (hX.prodMk hY)).symm
    _ = ∫⁻ b, ∫⁻ a, φ (a, b) ∂(μ.map X) ∂(μ.map Y) := by
        rw [hmap, lintegral_prod_symm' _ hφ]
    _ = ∫⁻ ω, ∫⁻ ω', φ (X ω', Y ω) ∂μ ∂μ := by
        rw [lintegral_map hφ.lintegral_prod_left' hY]
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (f := fun a => φ (a, Y ω)) (hφ.comp measurable_prodMk_right) hX

/-- A function on a finite set of coordinates, extended by `0`. -/
def extendZero {ι : Type*} [DecidableEq ι] (S : Finset ι) (r : S → ℝ) (i : ι) : ℝ :=
  if h : i ∈ S then r ⟨i, h⟩ else 0

lemma measurable_extendZero {ι : Type*} [DecidableEq ι] (S : Finset ι) : Measurable (extendZero S) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i ∈ S
  · simpa [extendZero, h] using measurable_pi_apply (⟨i, h⟩ : S)
  · simp [extendZero, h]

/-- Under a product law, functions of disjoint finite sets of coordinates are independent. -/
lemma indepFun_of_dependsOn {ι α β : Type*} [DecidableEq ι] [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {X : (ι → ℝ) → α} {Y : (ι → ℝ) → β} (hX : Measurable X)
    (hY : Measurable Y) {S T : Finset ι} (hXS : DependsOn X S) (hYT : DependsOn Y T) (hST : Disjoint S T) :
    IndepFun X Y (Measure.infinitePi fun _ : ι => ν) := by
  have hind : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (Measure.infinitePi fun _ : ι => ν) :=
    iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ s => s) (fun _ => measurable_id)
  have h2 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have h3 := h2.comp (hX.comp (measurable_extendZero S)) (hY.comp (measurable_extendZero T))
  have hXe : X = (X ∘ extendZero S) ∘ fun (ω : ι → ℝ) (i : S) => ω i := by
    funext ω
    exact hXS fun i hi => by simp [extendZero, Finset.mem_coe.1 hi]
  have hYe : Y = (Y ∘ extendZero T) ∘ fun (ω : ι → ℝ) (i : T) => ω i := by
    funext ω
    exact hYT fun i hi => by simp [extendZero, Finset.mem_coe.1 hi]
  rw [hXe, hYe]
  exact h3

/-- Under a product law, if `X` is a function of the coordinates in `S` and `Ψ s` of the coordinates in `T`, with
`S` and `T` disjoint and finite, then `E[Ψ(X, ·)] = ∫ E[Ψ(X, ω)] dP(ω)`. -/
lemma lintegral_infinitePi_of_dependsOn {ι : Type*} [DecidableEq ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {X : (ι → ℝ) → ℝ} (hX : Measurable X) {Ψ : ℝ → (ι → ℝ) → ℝ≥0∞} (hΨ : Measurable (Function.uncurry Ψ))
    {S T : Finset ι} (hXS : DependsOn X S) (hΨT : ∀ s, DependsOn (Ψ s) T) (hST : Disjoint S T) :
    ∫⁻ ω, Ψ (X ω) ω ∂(Measure.infinitePi fun _ : ι => ν) =
      ∫⁻ ω, ∫⁻ ω', Ψ (X ω') ω ∂(Measure.infinitePi fun _ : ι => ν) ∂(Measure.infinitePi fun _ : ι => ν) := by
  set Y : (ι → ℝ) → (ι → ℝ) := fun ω => extendZero T fun i : T => ω i with hYdef
  have hY : Measurable Y :=
    (measurable_extendZero T).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
  have hYT : DependsOn Y T := fun a b hab => by
    simp only [hYdef]
    congr 1
    funext i
    exact hab i (Finset.mem_coe.2 i.2)
  have hΨY : ∀ s ω, Ψ s (Y ω) = Ψ s ω := fun s ω =>
    hΨT s fun i hi => by simp [hYdef, extendZero, Finset.mem_coe.1 hi]
  have h := lintegral_indepFun hX hY (indepFun_of_dependsOn ν hX hY hXS hYT hST) hΨ
  simp only [Function.uncurry_apply_pair, hΨY] at h
  exact h

/-- The law of one coordinate under the product law. -/
lemma lintegral_coord {ι : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ι) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ ω, h (ω i) ∂(Measure.infinitePi fun _ : ι => ν) = ∫⁻ x, h x ∂ν := by
  have hmap := Measure.infinitePi_map_eval (fun _ : ι => ν) i
  rw [← lintegral_map hh (measurable_pi_apply i), hmap]

/-! ### The rings of one clock after its `K`-th ring -/

/-- FILL (the computation behind `t₀^N / N!`, `E.poisson2`, 65beea4 lines 483-488): for a clock with i.i.d. exponential increments
of mean `1`, the expected number of the rings after the `K`-th one whose time, counted from the `K`-th ring, is in a
set is at most the length of the set; with a weight `g`: `∑_{m ≥ 1} E g(t_{K+m}^v - t_K^v) ≤ ∫_0^∞ g(s) ds`. -/
theorem sum_lintegral_ringGap_le [DecidableEq V] (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1)
    (u : V) (n : ℕ) : ∀ (K : ℕ) (g : ℝ → ℝ≥0∞), Measurable g →
      ∑ m ∈ Finset.range n, ∫⁻ ω, g (ringGap ω u K (m + 1)) ∂(iidLaw (V × ℕ) ν) ≤ ∫⁻ s in Ioi (0 : ℝ), g s := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  induction n with
  | zero => intro K g _; simp
  | succ n ih =>
    intro K g hg
    set F : ℕ → ℝ → ℝ≥0∞ := fun m x => ∫⁻ ω', g (x + ringGap ω' u (K + 1) (m + 1)) ∂(iidLaw (V × ℕ) ν) with hF
    have hFm : ∀ m, Measurable (F m) := fun m =>
      Measurable.lintegral_prod_right'
        (f := fun p : ℝ × (V × ℕ → ℝ) => g (p.1 + ringGap p.2 u (K + 1) (m + 1)))
        (hg.comp (measurable_fst.add ((measurable_ringGap u (K + 1) (m + 1)).comp measurable_snd)))
    have hterm : ∀ m, ∫⁻ ω, g (ringGap ω u K (m + 1 + 1)) ∂(iidLaw (V × ℕ) ν) =
        ∫⁻ ω, F m (ω (u, K)) ∂(iidLaw (V × ℕ) ν) := by
      intro m
      simp_rw [ringGap_succ' _ u K (m + 1)]
      refine lintegral_infinitePi_of_dependsOn ν (X := fun ω => ringGap ω u (K + 1) (m + 1))
        (Ψ := fun s ω => g (ω (u, K) + s)) (measurable_ringGap u (K + 1) (m + 1)) ?_
        (S := (Finset.range (m + 1)).image fun j => (u, K + 1 + j)) (T := {(u, K)})
        (dependsOn_ringGap u (K + 1) (m + 1)) ?_ ?_
      · exact hg.comp (((measurable_pi_apply (u, K)).comp measurable_snd).add measurable_fst)
      · intro s a b hab
        simp only [hab (u, K) (by simp)]
      · rw [Finset.disjoint_left]
        intro p hp hp'
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp
        have h2 : K + 1 + j = K := (Prod.ext_iff.1 (Finset.mem_singleton.1 hp')).2
        omega
    have hzero : ∫⁻ ω, g (ringGap ω u K (0 + 1)) ∂(iidLaw (V × ℕ) ν) =
        ∫⁻ ω, g (ω (u, K)) ∂(iidLaw (V × ℕ) ν) := by
      simp [ringGap]
    rw [Finset.sum_range_succ', hzero]
    simp_rw [hterm]
    calc ∑ m ∈ Finset.range n, ∫⁻ ω, F m (ω (u, K)) ∂(iidLaw (V × ℕ) ν) + ∫⁻ ω, g (ω (u, K)) ∂(iidLaw (V × ℕ) ν)
        = ∫⁻ x, (g x + ∑ m ∈ Finset.range n, F m x) ∂ν := by
          rw [lintegral_add_left hg, lintegral_finsetSum _ fun m _ => hFm m, add_comm]
          congr 1
          · exact lintegral_coord ν (u, K) hg
          · exact Finset.sum_congr rfl fun m _ => lintegral_coord ν (u, K) (hFm m)
      _ ≤ ∫⁻ x, (g x + ∫⁻ s in Ioi (0 : ℝ), g (x + s)) ∂ν := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact ih (K + 1) (fun s => g (x + s)) (hg.comp (measurable_const.add measurable_id))
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), g s := by
          rw [hν]
          exact lintegral_expMeasure_add_lintegral_Ioi_le g hg

end LaplacianGrowth.PoissonClocks
