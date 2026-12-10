import LaplacianGrowth.Divisible.CriticalDensity

/-!
# The phase transition away from mean `1` (`p.notstab`)

`chapter-divisible-sandpile.tex`, lines 1431-1469 (pin `65beea4`): under a `Γ`-invariant ergodic law, stabilization has probability `0` or `1`,
it fails above mean `1` and holds below mean `1`.
-/

open MeasureTheory Filter
open scoped ENNReal

universe u

namespace LaplacianGrowth
namespace NotStabilizing

open Digraph BoundedDegree CriticalDensity

variable {V : Type u} [DecidableEq V] {G : Digraph V} {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)}

/-- (a), book line 1447: the stabilization event is `Γ`-invariant. -/
theorem stabilizes_invariant (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (hΓ : ∀ φ ∈ Γ, G.IsAutomorphism φ) (o : V) {φ : Equiv.Perm V} (hφ : φ ∈ Γ) :
    configAct φ ⁻¹' {σ : V → ℝ | G.DivStabilizes σ} = {σ | G.DivStabilizes σ} := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  ext σ
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [stabilizes_iff_sup G hs hsym hc o, stabilizes_iff_sup G hs hsym hc (φ⁻¹ o) σ]
  have e : ∀ k, G.parallelOdometer (configAct φ σ) k o = G.parallelOdometer σ k (φ⁻¹ o) := fun k =>
    odometer_perm G hs hdeg φ⁻¹ (hΓ φ⁻¹ (Γ.inv_mem hφ)) σ k o
  simp only [e]

omit [DecidableEq V] in
/-- Once the vertex has emitted mass, its mass stays at least `1` (book lines 1463-1465, from `parallel-mass-lower`). -/
theorem one_le_cfg_of_pos (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (o : V) :
    ∀ n, 0 < G.parallelOdometer σ n o → 1 ≤ cfg G σ n o := by
  intro n
  induction n with
  | zero => intro h; simp [parallelOdometer] at h
  | succ n ih =>
    intro hpos
    have hstep : G.parallelOdometer σ (n + 1) o =
        G.parallelOdometer σ n o + max (cfg G σ n o - 1) 0 / G.deg o := rfl
    have h1 : 1 ≤ cfg G σ n o := by
      by_cases h : 0 < G.parallelOdometer σ n o
      · exact ih h
      · by_contra hlt
        have hlt := not_le.1 hlt
        have : max (cfg G σ n o - 1) 0 = 0 := max_eq_right (by linarith)
        rw [hstep, this, zero_div, add_zero] at hpos
        exact h hpos
    have hsucc := G.parallelConfig_succ hs hsym hdeg σ n o
    have hnn : 0 ≤ ∑ i : Fin (G.deg o), max (σ (G.head o i) + G.laplacian (G.parallelOdometer σ n) (G.head o i) - 1) 0 /
        G.deg (G.head o i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
    show 1 ≤ σ o + G.laplacian (G.parallelOdometer σ (n + 1)) o
    rw [hsucc]
    have : min (σ o + G.laplacian (G.parallelOdometer σ n) o) 1 = 1 := min_eq_right h1
    linarith

variable [Nontrivial V] [IsProbabilityMeasure P]

/-- If stabilization has probability `0`, then `E σ(o) ≥ 1` (book lines 1457-1475, Fatou's lemma). -/
theorem _root_.LaplacianGrowth.CriticalDensity.Cd.one_le_of_zero (H : Cd G Γ P) {o : V} (hint : Integrable (fun σ : V → ℝ => σ o) P)
    (h0 : P {σ | G.DivStabilizes σ} = 0) : 1 ≤ ∫ σ, σ o ∂P := by
  have hI := H.integrable_cfg hint
  have hae : ∀ᵐ σ ∂P, ¬ G.DivStabilizes σ := measure_eq_zero_iff_ae_notMem.1 h0
  have hmin : Integrable (fun σ : V → ℝ => min (σ o) 1) P := integrable_min_const (measurable_pi_apply o) hint 1
  have hnn : ∀ n σ, 0 ≤ cfg G σ n o - min (σ o) 1 := fun n σ =>
    sub_nonneg.2 (G.min_le_parallelConfig H.hs H.hsym H.hdeg σ n o)
  let f : ℕ → (V → ℝ) → ℝ≥0∞ := fun n σ => ENNReal.ofReal (cfg G σ n o - min (σ o) 1)
  have hmeas : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_cfg G n o).sub ((measurable_pi_apply o).min measurable_const))
  have hlin : ∀ n, ∫⁻ σ, f n σ ∂P = ENNReal.ofReal (∫ σ, σ o ∂P - ∫ σ, min (σ o) 1 ∂P) := by
    intro n
    rw [← H.part_b hint n, ← integral_sub (hI n o) hmin]
    exact (ofReal_integral_eq_lintegral_ofReal ((hI n o).sub hmin) (ae_of_all _ (hnn n))).symm
  have hlow : ∀ᵐ σ ∂P, ENNReal.ofReal (1 - min (σ o) 1) ≤ liminf (fun n => f n σ) atTop := by
    filter_upwards [hae] with σ hσ
    rw [stabilizes_iff_sup G H.hs H.hsym H.hc o, not_lt, top_le_iff] at hσ
    obtain ⟨N, hN⟩ : ∃ N, 0 < G.parallelOdometer σ N o := by
      by_contra hno
      simp only [not_exists, not_lt] at hno
      have h0' : (⨆ k, ENNReal.ofReal (G.parallelOdometer σ k o)) = 0 :=
        ENNReal.iSup_eq_zero.2 fun k => ENNReal.ofReal_eq_zero.2 (hno k)
      rw [hσ] at h0'
      exact ENNReal.top_ne_zero h0'
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hU : 0 < G.parallelOdometer σ n o :=
      lt_of_lt_of_le hN (Pi.le_def.1 (G.parallelOdometer_mono σ hn) o)
    have := one_le_cfg_of_pos H.hs H.hsym H.hdeg σ o n hU
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : ∫⁻ σ, ENNReal.ofReal (1 - min (σ o) 1) ∂P = ENNReal.ofReal (1 - ∫ σ, min (σ o) 1 ∂P) := by
    have hi1 : Integrable (fun σ : V → ℝ => 1 - min (σ o) 1) P := (integrable_const (1 : ℝ)).sub hmin
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun σ => sub_nonneg.2 (min_le_right _ _)),
      integral_sub (integrable_const 1) hmin]
    simp
  have hEm : 0 ≤ ∫ σ, σ o ∂P - ∫ σ, min (σ o) 1 ∂P :=
    sub_nonneg.2 (integral_mono hmin hint fun σ => min_le_left _ _)
  have h2 : ENNReal.ofReal (1 - ∫ σ, min (σ o) 1 ∂P) ≤ ENNReal.ofReal (∫ σ, σ o ∂P - ∫ σ, min (σ o) 1 ∂P) :=
    calc ENNReal.ofReal (1 - ∫ σ, min (σ o) 1 ∂P) = ∫⁻ σ, ENNReal.ofReal (1 - min (σ o) 1) ∂P := h1.symm
      _ ≤ ∫⁻ σ, liminf (fun n => f n σ) atTop ∂P := lintegral_mono_ae hlow
      _ ≤ liminf (fun n => ∫⁻ σ, f n σ ∂P) atTop := lintegral_liminf_le hmeas
      _ = ENNReal.ofReal (∫ σ, σ o ∂P - ∫ σ, min (σ o) 1 ∂P) := by
        simp only [hlin]; exact Filter.liminf_const _
  rw [ENNReal.ofReal_le_ofReal_iff hEm] at h2
  linarith

omit [IsProbabilityMeasure P] in
/-- `p.notstab` (a). -/
theorem _root_.LaplacianGrowth.CriticalDensity.Cd.notstab_a (H : Cd G Γ P) (herg : IsErgodicLaw Γ P) (o : V) :
    P {σ | G.DivStabilizes σ} = 0 ∨ P {σ | G.DivStabilizes σ} = 1 :=
  herg _ (measurableSet_stabilizes G H.hs H.hsym H.hc o) fun _ hφ =>
    stabilizes_invariant H.hs H.hsym H.hc H.hΓ o hφ

/-- `p.notstab` (b) (book lines 1452-1455). -/
theorem _root_.LaplacianGrowth.CriticalDensity.Cd.notstab_b (H : Cd G Γ P) (herg : IsErgodicLaw Γ P) {o : V} (hint : Integrable (fun σ : V → ℝ => σ o) P)
    (hm : 1 < ∫ σ, σ o ∂P) : P {σ | G.DivStabilizes σ} = 0 := by
  rcases H.notstab_a herg o with h | h
  · exact h
  · exfalso
    have hae := H.ae_stabilizes o h
    have e := H.part_c hint hae
    have hle : ∫ σ, stableFinal G σ o ∂P ≤ ∫ σ, (1 : ℝ) ∂P :=
      integral_mono_ae (H.integrable_stable hint hae) (integrable_const 1)
        (hae.mono fun σ hσ => stableFinal_le_one G H.hs H.hc hσ o)
    simp at hle
    linarith

/-- `p.notstab` (c) (book lines 1457-1475). -/
theorem _root_.LaplacianGrowth.CriticalDensity.Cd.notstab_c (H : Cd G Γ P) (herg : IsErgodicLaw Γ P) {o : V} (hint : Integrable (fun σ : V → ℝ => σ o) P)
    (hm : ∫ σ, σ o ∂P < 1) : P {σ | G.DivStabilizes σ} = 1 := by
  rcases H.notstab_a herg o with h | h
  · exfalso
    have := H.one_le_of_zero hint h
    linarith
  · exact h

end NotStabilizing
end LaplacianGrowth
