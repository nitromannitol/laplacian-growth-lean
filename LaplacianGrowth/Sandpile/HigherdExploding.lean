import LaplacianGrowth.Sandpile.HigherdProb
import LaplacianGrowth.Sandpile.BootstrapLD

/-!
# I.i.d. backgrounds with values in `{d, …, 2d-1}` on `ℤ^d` are explosive (`p.higherd-exploding`)

`chapter-sandpile.tex` at 65beea4, lines 2314-2375 (statement 2314-2325, proof 2326-2375), from the
large deviation lemma for bootstrap percolation
`l.lemma:large-deviation-bp` (`LD_all`, `BootstrapLD.lean`, used in dimension `d - 1`). The deterministic part is
`isExplosive_of_layers` (`HigherdBoxes.lean`), the probability bound for one layer is `measure_bad`
(`HigherdProb.lean`); here the layers are summed over `N ≥ 1` and Borel-Cantelli gives a random `K` after which all layers
are internally spanned.
-/

namespace LaplacianGrowth

open MeasureTheory

/-- `p.higherd-exploding`: an i.i.d. background on `ℤ^d` (`d ≥ 2`) with values in `{d, …, 2d - 1}` and
`ℙ{η(x) = 2d - 1} = p > 0` is explosive almost surely. -/
theorem zd_higherd_exploding : ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∀ ν : Measure ℤ, IsProbabilityMeasure ν →
      ν (Set.Icc (d : ℤ) (2 * d - 1))ᶜ = 0 → ν {2 * (d : ℤ) - 1} = ENNReal.ofReal p →
        ∀ᵐ η ∂(Measure.infinitePi fun _ : Fin d → ℤ => ν), (zd d).IsExplosive (zdSandpile η) := by
  intro d hd p hp0 hp1 ν hprob hsupp hmass
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨c, hc0, hc⟩ := LD_all hp0 hp1 n hn
  have e : 2 * (((n + 1 : ℕ) : ℤ)) - 1 = 2 * (n : ℤ) + 1 := by push_cast; ring
  rw [e] at hmass hsupp
  set μ := Measure.infinitePi (fun _ : Fin (n + 1) → ℤ => ν) with hμ
  -- almost surely every value lies in `{d, …, 2d - 1}`
  have hrange : ∀ᵐ η ∂μ, ∀ x, ((n + 1 : ℕ) : ℤ) ≤ η x ∧ η x ≤ 2 * (n : ℤ) + 1 := by
    rw [ae_all_iff]
    intro x
    rw [ae_iff]
    have hsub : {η : (Fin (n + 1) → ℤ) → ℤ | ¬ (((n + 1 : ℕ) : ℤ) ≤ η x ∧ η x ≤ 2 * (n : ℤ) + 1)} =
        (fun η : (Fin (n + 1) → ℤ) → ℤ => η x) ⁻¹' (Set.Icc (((n + 1 : ℕ) : ℤ)) (2 * (n : ℤ) + 1))ᶜ := by
      ext η
      simp
    rw [hsub]
    refine nonpos_iff_eq_zero.1 ?_
    calc μ _ ≤ (μ.map (fun η : (Fin (n + 1) → ℤ) → ℤ => η x)) (Set.Icc (((n + 1 : ℕ) : ℤ)) (2 * (n : ℤ) + 1))ᶜ :=
          Measure.le_map_apply (measurable_pi_apply x).aemeasurable _
      _ = 0 := by rw [hμ, Measure.infinitePi_map_eval]; exact hsupp
      _ ≤ 0 := le_rfl
  -- Borel-Cantelli over the layers
  set bad : ℕ → Fin (n + 1) → Set ((Fin (n + 1) → ℤ) → ℤ) := fun N i =>
    {η | ¬ IsInternallySpanned n (bpBox (mF N i)) {y | η (psi i (cF N i) (loF N (i : ℕ)) y) = 2 * (n : ℤ) + 1}}
    with hbad
  set s : ℕ → Set ((Fin (n + 1) → ℤ) → ℤ) := fun k => ⋃ i, bad (k + 1) i with hs
  have hbad_le : ∀ N, 1 ≤ N → ∀ i, μ (bad N i) ≤ ENNReal.ofReal (Real.exp (-c * N)) := fun N hN i =>
    measure_bad hp0.le hp1 hmass hc N hN i
  set q : ENNReal := ENNReal.ofReal (Real.exp (-c)) with hq
  have hq1 : q < 1 := by
    rw [hq, ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ k : ℕ, μ (s k) ≤ ((n : ENNReal) + 1) * q ^ k := by
    intro k
    calc μ (s k) ≤ ∑ i, μ (bad (k + 1) i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (n + 1), q ^ k := by
          refine Finset.sum_le_sum fun i _ => (hbad_le (k + 1) (by omega) i).trans ?_
          rw [hq, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith
      _ = ((n : ENNReal) + 1) * q ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
  have hsum : ∑' k, μ (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (by simp) ?_
    exact ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq1).ne'
  have hBC := ae_eventually_notMem hsum
  filter_upwards [hrange, hBC] with η hr hev
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hev
  refine isExplosive_of_layers η (fun x => by have := (hr x).1; push_cast at this; exact this) (K0 + 1) (by omega) ?_
  intro N hN i
  have h2 := hK0 (N - 1) (by omega)
  simp only [hs, Set.mem_iUnion, not_exists] at h2
  have h3 := h2 i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h3
  have h4 : IsInternallySpanned n (bpBox (mF N i)) {y | η (psi i (cF N i) (loF N (i : ℕ)) y) = 2 * (n : ℤ) + 1} := by
    by_contra h
    exact h3 h
  have heq : {y : Fin n → ℤ | 2 * (n : ℤ) + 1 ≤ η (psi i (cF N i) (loF N (i : ℕ)) y)} =
      {y | η (psi i (cF N i) (loF N (i : ℕ)) y) = 2 * (n : ℤ) + 1} := by
    ext y
    have := (hr (psi i (cF N i) (loF N (i : ℕ)) y)).2
    simp only [Set.mem_setOf_eq]
    omega
  rw [heq]
  exact h4

end LaplacianGrowth
