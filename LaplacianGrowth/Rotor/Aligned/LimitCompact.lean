/-
Compactness for the limit at the scale of the radial error: a common subsequence of locally equi-Lipschitz functions and of
densities between 0 and 1.
-/
import LaplacianGrowth.Rotor.Aligned.LimitParts
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
`LimitCompact_holds`.

One subsequence makes the functions converge at a dense sequence of points and the densities converge against a dense
sequence of integrable functions. The limit density is a Radon–Nikodym derivative, taken against the finite measure with
density `(1 + |z|)⁻³`.
-/

namespace AlignedRotor

open Filter Set MeasureTheory Metric Topology
open scoped ENNReal

namespace Compact

lemma integrable_dens {r φ : ℂ → ℝ} (hr : Measurable r) (hb : ∀ z, 0 ≤ r z ∧ r z ≤ 1) (hφ : Integrable φ) :
    Integrable fun z => r z * φ z :=
  hφ.bdd_mul (c := 1) hr.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (hb z).1]; exact (hb z).2)

lemma dens_dist {r φ ψ : ℂ → ℝ} (hr : Measurable r) (hb : ∀ z, 0 ≤ r z ∧ r z ≤ 1) (hφ : Integrable φ)
    (hψ : Integrable ψ) : |(∫ z, r z * φ z) - ∫ z, r z * ψ z| ≤ ∫ z, |φ z - ψ z| := by
  rw [← integral_sub (integrable_dens hr hb hφ) (integrable_dens hr hb hψ)]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
    (hφ.sub hψ).abs (Eventually.of_forall fun z => ?_))
  change |r z * φ z - r z * ψ z| ≤ |φ z - ψ z|
  rw [← mul_sub, abs_mul, abs_of_nonneg (hb z).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb z).2

/-- A common subsequence along which countably many values and countably many averages converge. -/
lemma extract {f ρ : ℕ → ℂ → ℝ} (hm : ∀ k, Measurable (ρ k)) (hb : ∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ 1) (d : ℕ → ℂ)
    (ψ : ℕ → ℂ → ℝ) (hψ : ∀ j, Integrable (ψ j)) (B : ℕ → ℝ) (hB : ∀ j, ∀ᶠ k in atTop, |f k (d j)| ≤ B j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ j, ∃ l, Tendsto (fun k => f (σ k) (d j)) atTop (𝓝 l)) ∧
      ∀ j, ∃ l, Tendsto (fun k => ∫ z, ρ (σ k) z * ψ j z) atTop (𝓝 l) := by
  set x : ℕ → ℕ → ℝ × ℝ := fun k j => (max (-|B j|) (min |B j| (f k (d j))), ∫ z, ρ k z * ψ j z) with hx
  set K : Set (ℕ → ℝ × ℝ) :=
    Set.univ.pi fun j => Icc (-|B j|) |B j| ×ˢ Icc (-(∫ z, |ψ j z|)) (∫ z, |ψ j z|) with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun j => isCompact_Icc.prod isCompact_Icc
  have hxK : ∀ k, x k ∈ K := by
    intro k j _
    refine ⟨⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩, abs_le.1 ?_⟩
    have h := dens_dist (hm k) (hb k) (hψ j) (integrable_zero ℂ ℝ volume)
    simpa using h
  obtain ⟨a, _, σ, hσ, h⟩ := hK.tendsto_subseq hxK
  rw [tendsto_pi_nhds] at h
  refine ⟨σ, hσ, fun j => ⟨(a j).1, ?_⟩, fun j => ⟨(a j).2, (h j).snd_nhds⟩⟩
  refine (h j).fst_nhds.congr' ?_
  filter_upwards [hσ.tendsto_atTop.eventually (hB j)] with k hk
  have := abs_le.1 (hk.trans (le_abs_self _))
  change max (-|B j|) (min |B j| (f (σ k) (d j))) = f (σ k) (d j)
  rw [min_eq_right this.2, max_eq_right this.1]

/-- Locally equi-Lipschitz functions that converge on a dense sequence of points are uniformly Cauchy on every
closed disk. -/
lemma uniform_cauchy {f : ℕ → ℂ → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ) {L M : ℝ → ℝ}
    (h : ∀ R : ℝ, ∀ᶠ k in atTop, (∀ z : ℂ, ‖z‖ ≤ R → |f k z| ≤ M R) ∧
      ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → |f k z - f k z'| ≤ L R * ‖z - z'‖)
    (hfd : ∀ j, ∃ l, Tendsto (fun k => f (σ k) (TopologicalSpace.denseSeq ℂ j)) atTop (𝓝 l)) (R : ℝ) :
    UniformCauchySeqOn (fun k => f (σ k)) atTop (closedBall 0 R) := by
  set d := TopologicalSpace.denseSeq ℂ
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  set L' := |L (R + 1)| + 1 with hL'
  have hL0 : 0 < L' := by positivity
  set δ := min 1 (ε / (4 * L')) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have cover : closedBall (0 : ℂ) R ⊆ ⋃ j, ball (d j) δ := by
    intro z _
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) z δ hδ0
    exact mem_iUnion.2 ⟨j, hj⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover _ (fun _ => isOpen_ball) cover
  have pts : ∀ j, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (f (σ m) (d j)) (f (σ n) (d j)) < ε / 4 := by
    intro j
    obtain ⟨l, hl⟩ := hfd j
    exact Metric.cauchySeq_iff.1 hl.cauchySeq _ (by positivity)
  choose N hN using pts
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually (h (R + 1)))
  refine ⟨max N0 (t.sup N), fun m hm' n hn z hz => ?_⟩
  obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (ht hz)
  rw [mem_ball, dist_eq_norm] at hj
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 hz
  have hz1 : ‖z‖ ≤ R + 1 := by linarith
  have hdj : ‖d j‖ ≤ R + 1 := by
    have := norm_le_norm_add_norm_sub z (d j)
    have : δ ≤ 1 := min_le_left _ _
    linarith
  have near : ∀ k, N0 ≤ k → |f (σ k) z - f (σ k) (d j)| ≤ ε / 4 := by
    intro k hk
    refine ((hN0 k hk).2 z (d j) hz1 hdj).trans ?_
    have h1 : L (R + 1) ≤ L' := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hj.le.trans (min_le_right _ _)) hL0.le).trans_eq ?_
    field_simp
  have hNj : N j ≤ t.sup N := Finset.le_sup hjt
  have a := near m ((le_max_left _ _).trans hm')
  have b := near n ((le_max_left _ _).trans hn)
  have c := hN j m (hNj.trans ((le_max_right _ _).trans hm')) n (hNj.trans ((le_max_right _ _).trans hn))
  rw [Real.dist_eq] at c ⊢
  have t1 := abs_sub_le (f (σ m) z) (f (σ m) (d j)) (f (σ n) z)
  have t2 := abs_sub_le (f (σ m) (d j)) (f (σ n) (d j)) (f (σ n) z)
  rw [abs_sub_comm (f (σ n) (d j)) (f (σ n) z)] at t2
  linarith

/-- Locally equi-Lipschitz functions that converge on a dense sequence of points converge locally uniformly to a
continuous function. -/
lemma limit_fun {f : ℕ → ℂ → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ) {L M : ℝ → ℝ}
    (h : ∀ R : ℝ, ∀ᶠ k in atTop, (∀ z : ℂ, ‖z‖ ≤ R → |f k z| ≤ M R) ∧
      ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → |f k z - f k z'| ≤ L R * ‖z - z'‖)
    (hfd : ∀ j, ∃ l, Tendsto (fun k => f (σ k) (TopologicalSpace.denseSeq ℂ j)) atTop (𝓝 l)) :
    ∃ g : ℂ → ℝ, Continuous g ∧ TendstoLocallyUniformly (fun k => f (σ k)) g atTop := by
  have uc := uniform_cauchy hσ h hfd
  set g : ℂ → ℝ := fun z => limUnder atTop fun k => f (σ k) z
  have pt : ∀ z, Tendsto (fun k => f (σ k) z) atTop (𝓝 (g z)) := by
    intro z
    have c : CauchySeq fun k => f (σ k) z := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (uc ‖z‖) ε hε
      exact ⟨N, fun m hm' n hn => hN m hm' n hn z (mem_closedBall_zero_iff.2 le_rfl)⟩
    exact c.tendsto_limUnder
  have lip : ∀ R : ℝ, ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → |g z - g z'| ≤ |L R| * ‖z - z'‖ := by
    intro R z z' hz hz'
    refine le_of_tendsto ((pt z).sub (pt z')).abs ?_
    filter_upwards [hσ.tendsto_atTop.eventually (h R)] with k hk
    exact (hk.2 z z' hz hz').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have gcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have l : LipschitzOnWith (Real.toNNReal |L (‖z‖ + 1)|) g (closedBall 0 (‖z‖ + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb' => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
      exact lip _ a b (mem_closedBall_zero_iff.1 ha) (mem_closedBall_zero_iff.1 hb')
    refine l.continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall)
    rw [mem_ball_zero_iff]
    exact lt_add_one _
  have unif : TendstoLocallyUniformly (fun k => f (σ k)) g atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ((uc R).tendstoUniformlyOn_of_tendsto fun z _ => pt z).mono hR
  exact ⟨g, gcont, unif⟩

/-- Densities between 0 and 1 whose averages converge against a dense sequence of integrable functions have
convergent averages against every integrable function. -/
lemma dens_conv [Fact ((1 : ℝ≥0∞) ≠ ∞)] {ρ : ℕ → ℂ → ℝ} (hm : ∀ k, Measurable (ρ k))
    (hb : ∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ 1) {σ : ℕ → ℕ}
    (hρd : ∀ j, ∃ l, Tendsto (fun k => ∫ z, ρ (σ k) z *
      (TopologicalSpace.denseSeq (Lp ℝ 1 (volume : Measure ℂ)) j : ℂ → ℝ) z) atTop (𝓝 l))
    (φ : ℂ → ℝ) (hφ : Integrable φ) : ∃ l, Tendsto (fun k => ∫ z, ρ (σ k) z * φ z) atTop (𝓝 l) := by
  set Ψ := TopologicalSpace.denseSeq (Lp ℝ 1 (volume : Measure ℂ))
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  set Φ : Lp ℝ 1 (volume : Measure ℂ) := hφ.toL1 φ with hΦ
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1
    (TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 (volume : Measure ℂ))) Φ (ε / 3) (by positivity)
  obtain ⟨l, hl⟩ := hρd j
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 3) (by positivity)
  have close : ∀ k, |(∫ z, ρ (σ k) z * φ z) - ∫ z, ρ (σ k) z * Ψ j z| < ε / 3 := by
    intro k
    refine lt_of_le_of_lt (dens_dist (hm _) (hb _) hφ (L1.integrable_coeFn (Ψ j))) (lt_of_eq_of_lt ?_ hj)
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toL1] with z hz
    rw [Real.dist_eq, hz]
  refine ⟨N, fun a ha b hb' => ?_⟩
  have c := hN a ha b hb'
  have p := close a
  have q := close b
  rw [Real.dist_eq] at c ⊢
  rw [abs_sub_comm] at q
  have t1 := abs_sub_le (∫ z, ρ (σ a) z * φ z) (∫ z, ρ (σ a) z * Ψ j z) (∫ z, ρ (σ b) z * φ z)
  have t2 := abs_sub_le (∫ z, ρ (σ a) z * Ψ j z) (∫ z, ρ (σ b) z * Ψ j z) (∫ z, ρ (σ b) z * φ z)
  linarith

/-- A nonnegative, finitely additive set function below a finite measure is countably additive. -/
lemma count_additive {T : Set ℂ → ℝ} {m : Measure ℂ} [IsFiniteMeasure m]
    (Tnn : ∀ E, MeasurableSet E → 0 ≤ T E) (Tle : ∀ E, MeasurableSet E → T E ≤ m.real E)
    (Tadd : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → T (E ∪ F) = T E + T F) (T0 : T ∅ = 0) :
    ∀ ⦃E : ℕ → Set ℂ⦄, (∀ i, MeasurableSet (E i)) → Pairwise (Function.onFun Disjoint E) →
      ENNReal.ofReal (T (⋃ i, E i)) = ∑' i, ENNReal.ofReal (T (E i)) := by
  intro E hE hd'
  set S : ℕ → Set ℂ := fun n => ⋃ i ∈ Finset.range n, E i with hS
  have Sm : ∀ n, MeasurableSet (S n) := fun n => Finset.measurableSet_biUnion _ fun i _ => hE i
  have Um : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hE
  have Ssub : ∀ n, S n ⊆ ⋃ i, E i := fun n => iUnion₂_subset fun i _ => subset_iUnion E i
  have Ssum : ∀ n, T (S n) = ∑ i ∈ Finset.range n, T (E i) := by
    intro n
    induction n with
    | zero => simp [hS, T0]
    | succ n ih =>
      have e : S (n + 1) = S n ∪ E n := by
        simp only [hS, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
      have dis : Disjoint (S n) (E n) := by
        refine disjoint_iUnion₂_left.2 fun i hi => hd' ?_
        exact (Finset.mem_range.1 hi).ne
      rw [e, Tadd _ _ (Sm n) (hE n) dis, ih, Finset.sum_range_succ]
  have Smono : Monotone S := fun a b hab =>
    biUnion_subset_biUnion_left fun i hi => Finset.range_mono hab hi
  have SU : ⋃ n, S n = ⋃ i, E i := by
    refine Subset.antisymm (iUnion_subset Ssub) (iUnion_subset fun i => ?_)
    refine Subset.trans ?_ (subset_iUnion S (i + 1))
    exact subset_biUnion_of_mem (u := E) (Finset.self_mem_range_succ i)
  have mS : Tendsto (fun n => m.real (S n)) atTop (𝓝 (m.real (⋃ i, E i))) := by
    have := tendsto_measure_iUnion_atTop (μ := m) Smono
    rw [SU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top m _)).comp this
  have TS : Tendsto (fun n => T (S n)) atTop (𝓝 (T (⋃ i, E i))) := by
    have split : ∀ n, T (⋃ i, E i) = T (S n) + T ((⋃ i, E i) \ S n) := by
      intro n
      rw [← Tadd _ _ (Sm n) (Um.diff (Sm n)) disjoint_sdiff_right, union_sdiff_cancel (Ssub n)]
    have rest : Tendsto (fun n => T ((⋃ i, E i) \ S n)) atTop (𝓝 0) := by
      have up : Tendsto (fun n => m.real (⋃ i, E i) - m.real (S n)) atTop (𝓝 0) := by
        have := mS.const_sub (m.real (⋃ i, E i))
        rwa [sub_self] at this
      refine squeeze_zero (fun n => Tnn _ (Um.diff (Sm n))) (fun n => ?_) up
      refine (Tle _ (Um.diff (Sm n))).trans_eq ?_
      exact measureReal_sdiff (Ssub n) (Sm n)
    have := rest.const_sub (T (⋃ i, E i))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [split n]
    ring
  have hs : HasSum (fun i => T (E i)) (T (⋃ i, E i)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => Tnn _ (hE i)) _).2 (TS.congr Ssum)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => Tnn _ (hE i)) hs.summable]

/-- The averages of the densities against `q w` converge to the integral of `q` against the limit measure `ν`, for
every `q` integrable against the measure `m` with density `w`. -/
lemma tendsto_nu {ρ : ℕ → ℂ → ℝ} (hm : ∀ k, Measurable (ρ k)) (hb : ∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ 1) {σ : ℕ → ℕ}
    {w : ℂ → ℝ} (wpos : ∀ z, 0 < w z) {m ν : Measure ℂ} (im : ∀ q : ℂ → ℝ, ∫ z, q z ∂m = ∫ z, w z * q z)
    (ii : ∀ q : ℂ → ℝ, Integrable q m ↔ Integrable fun z => q z * w z)
    (νle : ν ≤ m) (ac : ν ≪ m) (vm : (volume : Measure ℂ) ≪ m) {T : Set ℂ → ℝ}
    (hT : ∀ E, MeasurableSet E → Tendsto (fun k => ∫ z, ρ (σ k) z * E.indicator w z) atTop (𝓝 (T E)))
    (Tnn : ∀ E, MeasurableSet E → 0 ≤ T E) (νa : ∀ E, MeasurableSet E → ν E = ENNReal.ofReal (T E))
    ⦃q : ℂ → ℝ⦄ (hq : Integrable q m) :
    Tendsto (fun k => ∫ z, ρ (σ k) z * (q z * w z)) atTop (𝓝 (∫ z, q z ∂ν)) := by
  refine Integrable.induction
    (fun q => Tendsto (fun k => ∫ z, ρ (σ k) z * (q z * w z)) atTop (𝓝 (∫ z, q z ∂ν))) ?_ ?_ ?_ ?_ hq
  · intro c s hs _
    have e : ∀ k, c * ∫ z, ρ (σ k) z * s.indicator w z
        = ∫ z, ρ (σ k) z * (s.indicator (fun _ => c) z * w z) := by
      intro k
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ s
      · simp only [indicator_of_mem hz]; ring
      · simp only [indicator_of_notMem hz]; ring
    have val : ∫ z, s.indicator (fun _ => c) z ∂ν = c * T s := by
      rw [integral_indicator_const c hs, measureReal_def, νa s hs, ENNReal.toReal_ofReal (Tnn s hs),
        smul_eq_mul, mul_comm]
    rw [val]
    exact ((hT s hs).const_mul c).congr e
  · intro q₁ q₂ _ h1 h2 P1 P2
    have val : ∫ z, (q₁ + q₂) z ∂ν = (∫ z, q₁ z ∂ν) + ∫ z, q₂ z ∂ν :=
      integral_add (h1.mono_measure νle) (h2.mono_measure νle)
    rw [val]
    refine (P1.add P2).congr fun k => ?_
    rw [← integral_add (integrable_dens (hm _) (hb _) ((ii q₁).1 h1))
      (integrable_dens (hm _) (hb _) ((ii q₂).1 h2))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    ring
  · refine isClosed_of_closure_subset fun F hF => ?_
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 hF (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hG (ε / 3) (by positivity)
    have iF : Integrable F m := L1.integrable_coeFn F
    have iG : Integrable G m := L1.integrable_coeFn G
    have dist_m : ∫ z, |F z - G z| ∂m = dist F G := by
      rw [L1.dist_eq_integral_dist]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Real.dist_eq]
    have d1 : ∫ z, |F z * w z - G z * w z| = dist F G := by
      rw [← dist_m, im]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change |F z * w z - G z * w z| = w z * |F z - G z|
      rw [← sub_mul, abs_mul, abs_of_pos (wpos z), mul_comm]
    have d2 : |(∫ z, F z ∂ν) - ∫ z, G z ∂ν| ≤ dist F G := by
      rw [← integral_sub (iF.mono_measure νle) (iG.mono_measure νle), ← dist_m]
      refine abs_integral_le_integral_abs.trans ?_
      exact integral_mono_measure νle (Eventually.of_forall fun z => abs_nonneg _) (iF.sub iG).abs
    refine ⟨N, fun k hk => ?_⟩
    have c := hN k hk
    have a := dens_dist (hm (σ k)) (hb (σ k)) ((ii _).1 iF) ((ii _).1 iG)
    rw [d1] at a
    rw [Real.dist_eq] at c ⊢
    rw [abs_sub_comm] at d2
    have t1 := abs_sub_le (∫ z, ρ (σ k) z * (F z * w z)) (∫ z, ρ (σ k) z * (G z * w z)) (∫ z, F z ∂ν)
    have t2 := abs_sub_le (∫ z, ρ (σ k) z * (G z * w z)) (∫ z, G z ∂ν) (∫ z, F z ∂ν)
    linarith
  · intro q₁ q₂ h12 _ P1
    have val : ∫ z, q₂ z ∂ν = ∫ z, q₁ z ∂ν := integral_congr_ae (ac.ae_le h12.symm)
    rw [val]
    refine P1.congr fun k => integral_congr_ae ?_
    filter_upwards [vm.ae_le h12] with z hz
    rw [hz]

/-- Densities between 0 and 1 whose averages converge against every integrable function converge weakly to a
measurable density between 0 and 1. -/
lemma limit_density {ρ : ℕ → ℂ → ℝ} (hm : ∀ k, Measurable (ρ k)) (hb : ∀ k z, 0 ≤ ρ k z ∧ ρ k z ≤ 1)
    {σ : ℕ → ℕ}
    (conv : ∀ φ : ℂ → ℝ, Integrable φ → ∃ l, Tendsto (fun k => ∫ z, ρ (σ k) z * φ z) atTop (𝓝 l)) :
    ∃ μ : ℂ → ℝ, Measurable μ ∧ (∀ z, 0 ≤ μ z ∧ μ z ≤ 1) ∧
      ∀ φ : ℂ → ℝ, Integrable φ → Tendsto (fun k => ∫ z, ρ (σ k) z * φ z) atTop (𝓝 (∫ z, μ z * φ z)) := by
  -- the finite measure with density `w`
  set w : ℂ → ℝ := fun z => (1 + ‖z‖) ^ (-(3 : ℝ))
  have wpos : ∀ z, 0 < w z := fun z => Real.rpow_pos_of_pos (by positivity) _
  have wint : Integrable w := integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  have wm : Measurable w := (measurable_const.add measurable_norm).pow_const _
  set W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z) with hW
  have Wm : Measurable W := wm.ennreal_ofReal
  set m : Measure ℂ := volume.withDensity W with hmdef
  haveI : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal wint.2
  have im : ∀ q : ℂ → ℝ, ∫ z, q z ∂m = ∫ z, w z * q z := by
    intro q
    rw [hmdef, integral_withDensity_eq_integral_toReal_smul Wm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hW, ENNReal.toReal_ofReal (wpos z).le, smul_eq_mul]
  have ii : ∀ q : ℂ → ℝ, Integrable q m ↔ Integrable fun z => q z * w z := by
    intro q
    rw [hmdef, integrable_withDensity_iff Wm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hW, ENNReal.toReal_ofReal (wpos _).le]
  -- the limit of the averages over a set
  set T : Set ℂ → ℝ := fun E => limUnder atTop fun k => ∫ z, ρ (σ k) z * E.indicator w z
  have hT : ∀ E, MeasurableSet E →
      Tendsto (fun k => ∫ z, ρ (σ k) z * E.indicator w z) atTop (𝓝 (T E)) := by
    intro E hE
    obtain ⟨l, hl⟩ := conv _ (wint.indicator hE)
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  have mreal : ∀ E, MeasurableSet E → m.real E = ∫ z, E.indicator w z := by
    intro E hE
    rw [← integral_indicator_one hE, im]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ E
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  have Tnn : ∀ E, MeasurableSet E → 0 ≤ T E := fun E hE =>
    ge_of_tendsto' (hT E hE) fun k => integral_nonneg fun z =>
      mul_nonneg (hb _ z).1 (indicator_nonneg (fun a _ => (wpos a).le) z)
  have Tle : ∀ E, MeasurableSet E → T E ≤ m.real E := by
    intro E hE
    rw [mreal E hE]
    refine le_of_tendsto' (hT E hE) fun k => ?_
    refine integral_mono (integrable_dens (hm _) (hb _) (wint.indicator hE)) (wint.indicator hE) fun z => ?_
    exact mul_le_of_le_one_left (indicator_nonneg (fun a _ => (wpos a).le) z) (hb _ z).2
  have Tadd : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → T (E ∪ F) = T E + T F := by
    intro E F hE hF hEF
    refine tendsto_nhds_unique (hT _ (hE.union hF)) (((hT E hE).add (hT F hF)).congr fun k => ?_)
    rw [← integral_add (integrable_dens (hm _) (hb _) (wint.indicator hE))
      (integrable_dens (hm _) (hb _) (wint.indicator hF))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ρ (σ k) z * E.indicator w z + ρ (σ k) z * F.indicator w z = ρ (σ k) z * (E ∪ F).indicator w z
    rw [indicator_union_of_disjoint hEF, mul_add]
  have T0 : T ∅ = 0 := by
    refine le_antisymm ?_ (Tnn _ MeasurableSet.empty)
    simpa using Tle _ MeasurableSet.empty
  -- it is a measure below `m`
  have count := count_additive Tnn Tle Tadd T0
  set ν : Measure ℂ := Measure.ofMeasurable (fun E _ => ENNReal.ofReal (T E)) (by simp [T0]) count
  have νa : ∀ E, MeasurableSet E → ν E = ENNReal.ofReal (T E) := fun E hE => Measure.ofMeasurable_apply E hE
  have νle : ν ≤ m := by
    refine Measure.le_iff.2 fun E hE => ?_
    rw [νa E hE]
    exact (ENNReal.ofReal_le_ofReal (Tle E hE)).trans_eq (ofReal_measureReal (measure_ne_top m E))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le m νle
  have ac : ν ≪ m := Measure.absolutelyContinuous_of_le νle
  have vm : (volume : Measure ℂ) ≪ m :=
    withDensity_absolutelyContinuous' Wm.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.2 (wpos z)).ne')
  have P : ∀ ⦃q : ℂ → ℝ⦄, Integrable q m →
      Tendsto (fun k => ∫ z, ρ (σ k) z * (q z * w z)) atTop (𝓝 (∫ z, q z ∂ν)) :=
    tendsto_nu hm hb wpos im ii νle ac vm hT Tnn νa
  set μ : ℂ → ℝ := fun z => min 1 (ν.rnDeriv m z).toReal with hμ
  have μm : Measurable μ := measurable_const.min (Measure.measurable_rnDeriv ν m).ennreal_toReal
  refine ⟨μ, μm, fun z => ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩, fun φ hφ => ?_⟩
  set q : ℂ → ℝ := fun z => φ z / w z
  have qw : ∀ z, q z * w z = φ z := fun z => div_mul_cancel₀ _ (wpos z).ne'
  have iq : Integrable q m := (ii q).2 (by simpa only [qw] using hφ)
  have lim := P iq
  simp only [qw] at lim
  have val : ∫ z, q z ∂ν = ∫ z, μ z * φ z := by
    have e1 : ∫ z, q z ∂ν = ∫ z, μ z * q z ∂m := by
      rw [← integral_rnDeriv_smul ac]
      refine integral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_le_one_of_le νle] with z hz
      have : (ν.rnDeriv m z).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz
      simp only [hμ, min_eq_right this, smul_eq_mul]
    rw [e1, im]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change w z * (μ z * q z) = μ z * φ z
    rw [← qw z]
    ring
  rwa [val] at lim

end Compact

open Compact in
/-- Locally equi-Lipschitz functions and densities between 0 and 1 have a common convergent subsequence. -/
theorem LimitCompact_holds : LimitCompact := by
  intro f ρ hm hb hL
  haveI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  choose L M h using hL
  set d := TopologicalSpace.denseSeq ℂ
  set Ψ := TopologicalSpace.denseSeq (Lp ℝ 1 (volume : Measure ℂ))
  obtain ⟨σ, hσ, hfd, hρd⟩ := extract (f := f) hm hb d (fun j => Ψ j) (fun j => L1.integrable_coeFn (Ψ j))
    (fun j => M ‖d j‖) (fun j => (h ‖d j‖).mono fun k hk => hk.1 _ le_rfl)
  -- the functions converge locally uniformly
  obtain ⟨g, gcont, unif⟩ := limit_fun hσ h hfd
  -- the densities converge against every integrable function
  obtain ⟨μ, μm, μb, lim⟩ := limit_density hm hb (dens_conv hm hb hρd)
  exact ⟨σ, hσ, g, μ, gcont, μm, μb, unif, lim⟩

end AlignedRotor

