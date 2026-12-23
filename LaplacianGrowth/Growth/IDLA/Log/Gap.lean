import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.DivisibleScaling.PointSourceObstacle
import LaplacianGrowth.Potential.KilledGreen

/-!
# Internal DLA: the gap lemma

For `r = (n / ω_d)^(1/d)`, `B = zdBall d r` and `y ∈ B` one has `n 𝒢_B(0, y) - ∑_x 𝒢_B(x, y) ≥ (r - |y|)² / (8d) - C`
(`logGap_holds`). The difference between the left side and the obstacle of a point source, measured from its
reference level, is harmonic in `B`, so the estimates of the obstacle and the minimum principle give the bound.
-/

namespace LaplacianGrowth.IDLALog

namespace Gap

/-- The discrete Laplacian of `a f - ∑ g + h - c`. -/
theorem laplacian_comb {d : ℕ} {ι : Type*} (s : Finset ι) (a c : ℝ) (f h : (Fin d → ℤ) → ℝ)
    (g : ι → (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    (zd d).laplacian (fun z => a * f z - ∑ x ∈ s, g x z + h z - c) y =
      a * (zd d).laplacian f y - ∑ x ∈ s, (zd d).laplacian (g x) y + (zd d).laplacian h y := by
  unfold Digraph.laplacian
  rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

end Gap

open Gap

/-- The gap lemma: `n 𝒢_B(0, y) - ∑_x 𝒢_B(x, y)` is at least `(r - |y|)² / (8d)` minus a constant. -/
theorem logGap_holds : LogGapStatement := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₀, -, hring, hgap⟩ := DivisibleScaling.pointsourceobstacle hd
  obtain ⟨C₁, hC₁⟩ := hring 1 one_pos
  refine ⟨C₀ + C₁, fun n hn y hy => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < pointSourceRadius d (n : ℝ) := pointSourceRadius_pos d hn0
  set r := pointSourceRadius d (n : ℝ) with hr
  have hfin : (zdBall d r).Finite := PolynomialGrowth.finite_zdBall r
  have hmem : ∀ x, x ∈ bF d r ↔ x ∈ zdBall d r := fun x => Set.Finite.mem_toFinset _
  set G : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun x z => (zdKilledGreen d (zdBall d r) x z).toReal with hG
  set H : (Fin d → ℤ) → ℝ := fun z => (n : ℝ) * G 0 z - ∑ x ∈ bF d r, G x z + pointSourceObstacle d (n : ℝ) z
    - pointSourceReference d (n : ℝ) with hH
  have hlap : ∀ z ∈ zdBall d r, (zd d).laplacian H z ≤ 0 := by
    intro z hz
    have hP : ∀ x, (zd d).laplacian (G x) z = -(if z = x then 1 else 0) := fun x =>
      KilledGreen.killedGreen_poisson hd1 _ hfin x z hz
    refine le_of_eq ?_
    rw [hH, laplacian_comb, laplacian_pointSourceObstacle hd, hP 0]
    simp_rw [hP]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq, if_pos ((hmem z).2 hz)]
    ring
  have hbdry : ∀ w ∈ (zd d).outerBoundary (zdBall d r), -C₁ ≤ H w := by
    intro w hw
    obtain ⟨hwB, x, hx, hadj⟩ := hw
    have hG0 : ∀ x, G x w = 0 := fun x => by
      simp only [hG]
      rw [KilledGreen.killedGreen_symm hd1, KilledGreen.killedGreen_of_not_mem _ w x hwB, ENNReal.toReal_zero]
    have hwr : r ≤ zdNorm w := not_lt.1 hwB
    have hxr : zdNorm x < r := hx
    have hwr1 : zdNorm w < r + 1 := (DiscreteHarnack.zdNorm_le_of_adj hadj).trans_lt (by linarith)
    have h := hC₁ (n : ℝ) hn0 w ⟨show zdNorm w < r + 1 from hwr1, fun h => by
      have : zdNorm w < r - 1 := h
      linarith⟩
    have h2 := (abs_le.1 h).2
    simp only [hH, hG0, Finset.sum_const_zero, mul_zero, sub_zero, zero_add]
    linarith
  obtain ⟨-, hmin⟩ := zd_discreteMP d hd1 _ hfin ⟨y, hy⟩ H hlap
  obtain ⟨w, hw, hle⟩ := hmin y (Or.inl hy)
  have h1 := (hbdry w hw).trans hle
  have h2 := hgap (n : ℝ) hn0 y
  rw [← hr] at h2
  simp only [hH] at h1
  change (r - zdNorm y) ^ 2 / (8 * d) - (C₀ + C₁) ≤ (n : ℝ) * G 0 y - ∑ x ∈ bF d r, G x y
  linarith

end LaplacianGrowth.IDLALog
