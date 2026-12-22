/-
The odometers of the `η_n` decrease to a limit `w`, and `u^σ - w` shows that `1 + (σ - τ)_+` stabilizes.
No probability in this file.
-/
import LaplacianGrowth.Divisible.CriticalExplosion.Defs
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.ExercisesTransience

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth LaplacianGrowth.Digraph MeasureTheory Filter Topology

universe u

/-- `SubtractionStep`. -/
theorem subtractionStep : SubtractionStep.{u} := by
  intro V _ G hG σ τ K hmono hcov hσ hη
  obtain ⟨hsimple, hsym, hc, hinf⟩ := hG
  set η : ℕ → V → ℝ := fun n => (K n).piecewise (fun v => min (σ v) (τ v)) σ with hηdef
  set U : (V → ℝ) → V → ℝ := fun ρ y => (G.divOdometerInf ρ y).toReal with hU
  have hηmem : ∀ n v, v ∈ K n → η n v = min (σ v) (τ v) := fun n v hv =>
    Finset.piecewise_eq_of_mem _ _ _ hv
  have hηnot : ∀ n v, v ∉ K n → η n v = σ v := fun n v hv =>
    Finset.piecewise_eq_of_notMem _ _ _ hv
  have hηle : ∀ n, η n ≤ σ := by
    intro n v
    by_cases hv : v ∈ K n
    · rw [hηmem n v hv]; exact min_le_left _ _
    · rw [hηnot n v hv]
  have hηanti : ∀ m n, m ≤ n → η n ≤ η m := by
    intro m n hmn v
    by_cases hv : v ∈ K m
    · rw [hηmem m v hv, hηmem n v (hmono hmn hv)]
    · rw [hηnot m v hv]; exact hηle n v
  -- monotonicity of the odometer
  have hmon : ∀ ρ ρ' : V → ℝ, ρ ≤ ρ' → G.DivStabilizes ρ' → ∀ v, U ρ v ≤ U ρ' v := by
    intro ρ ρ' h hst v
    exact ENNReal.toReal_mono (ExercisesTransience.divOdometerInf_lt_top_of_divStabilizes G hsimple hc _ hst v).ne
      (G.divOdometerInf_mono ρ ρ' h v)
  have hanti : ∀ v, Antitone fun n => U (η n) v := fun v m n hmn =>
    hmon _ _ (hηanti m n hmn) (hη m).1 v
  have hbdd : ∀ v, BddBelow (Set.range fun n => U (η n) v) := fun v =>
    ⟨0, by rintro _ ⟨n, rfl⟩; exact ENNReal.toReal_nonneg⟩
  set w : V → ℝ := fun v => ⨅ n, U (η n) v with hw
  have hlim : ∀ v, Tendsto (fun n => U (η n) v) atTop (𝓝 (w v)) := fun v =>
    tendsto_atTop_ciInf (hanti v) (hbdd v)
  -- the Laplacian of the limit
  have hΔw : ∀ v, G.laplacian w v = 1 - min (σ v) (τ v) := by
    intro v
    have h1 : Tendsto (fun n => G.laplacian (U (η n)) v) atTop (𝓝 (G.laplacian w v)) := by
      unfold Digraph.laplacian
      exact tendsto_finsetSum _ fun i _ => (hlim _).sub (hlim v)
    have h2 : Tendsto (fun n => G.laplacian (U (η n)) v) atTop (𝓝 (1 - min (σ v) (τ v))) := by
      obtain ⟨N, hN⟩ := hcov v
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h : G.laplacian (U (η n)) v = 1 - η n v := congrFun (hη n).2 v
      rw [h, hηmem n v (hmono hn hN)]
    exact tendsto_nhds_unique h1 h2
  have hΔσ : ∀ v, G.laplacian (U σ) v = 1 - σ v := fun v => by
    have h := congrFun hσ.2 v
    rwa [Pi.sub_apply, Pi.one_apply] at h
  -- least action
  refine (G.divStabilizes_iff_nonempty hsimple hc _).2 ⟨U σ - w, ?_, ?_⟩
  · intro v
    have h : w v ≤ U σ v := (ciInf_le (hbdd v) 0).trans (hmon _ _ (hηle 0) hσ.1 v)
    simpa using h
  · intro v
    have hlin : G.laplacian (U σ - w) v = G.laplacian (U σ) v - G.laplacian w v := by
      unfold Digraph.laplacian
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [Pi.add_apply, Pi.one_apply, hlin, hΔσ, hΔw]
    rcases le_total (σ v) (τ v) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h)]; linarith
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]; linarith

end LaplacianGrowth.CriticalExplosion
