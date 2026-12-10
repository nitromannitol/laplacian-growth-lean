import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# Uniqueness for the Dirichlet problem on a ball

Book: `chapter-continuous-potential-theory.tex` ("CP") line 440, "By the minimum principle, the Dirichlet problem has at most one
solution", and `chapter-discrete-potential-theory.tex` ("DP") line 1392 ("so it is the function `h_η` of the statement": the
harmonic function in a ball with given continuous boundary values is unique).

Let `u, v` be continuous on the closed ball `𝔹̄(c, ρ)` and harmonic (`C²` with vanishing Laplacian, `IsHarmonicR`, or in the mean
value sense, `IsMVHarmonicOn`) in `𝔹(c, ρ)`. If `u = v` on `∂𝔹(c, ρ)`, then `u = v` on `𝔹̄(c, ρ)`.

The proof is the book's, "by the minimum principle" (`l.minimumprinciple` (b), here `minimumPrinciple_majorize`): the function
`u - v` is harmonic in `𝔹(c, ρ)` (`isHarmonicR_sub`, and the bridge of CP line 375, `isMVHarmonicOn_iff_isHarmonicR`, turns
`IsHarmonicR` into the mean value property that the minimum principle uses), continuous on the closed ball, and `u - v = 0 = h`
on the boundary sphere, where `h = 0`; so `u - v ≥ h = 0` on the closed ball. The same for `v - u`.

Book-line map:
* `euclLaplacian_sub`, `isHarmonicR_sub` (FILL, linearity of the Laplacian): `u - v` is harmonic, the step "`u - v` is harmonic"
  that the book leaves implicit in "by the minimum principle".
* `le_on_closedBall_of_isHarmonicR`: `v ≤ u` on the sphere gives `v ≤ u` on the closed ball (the minimum principle for `u - v`
  against `h = 0`).
* `eq_of_isHarmonicR_of_eq_on_sphere`, `eq_of_isMVHarmonicOn_of_eq_on_sphere`: the Dirichlet problem has at most one solution
  (CP 440; DP 1392). FILL: the degenerate radii `ρ ≤ 0` (the closed ball is empty or the sphere).
-/

open Metric Set

namespace LaplacianGrowth.Continuum

variable {d : ℕ}

/-- `Δ(u - v) = Δu - Δv` at a point where `u` and `v` are `C²` (FILL, linearity of the Laplacian). -/
theorem euclLaplacian_sub {u v : EucSpace d → ℝ} {x : EucSpace d} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    euclLaplacian d (fun y => u y - v y) x = euclLaplacian d u x - euclLaplacian d v x := by
  have h : (fun y => u y - v y) = u - v := rfl
  simp only [euclLaplacian, h]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_sub_apply hu hv]
  rfl

/-- The difference of two harmonic functions on an open set is harmonic (FILL, for the step "`u - v` is harmonic" of the
uniqueness for the Dirichlet problem, CP 440). -/
theorem isHarmonicR_sub {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u v : EucSpace d → ℝ} (hu : IsHarmonicR d Ω u)
    (hv : IsHarmonicR d Ω v) : IsHarmonicR d Ω (fun x => u x - v x) :=
  ⟨hu.1.sub hv.1, fun x hx => by
    rw [euclLaplacian_sub (hu.1.contDiffAt (hΩ.mem_nhds hx)) (hv.1.contDiffAt (hΩ.mem_nhds hx)), hu.2 x hx, hv.2 x hx,
      sub_zero]⟩

/-- The minimum principle on a ball, for `u - v` against `h = 0` (CP 440 and `l.minimumprinciple` (b)): if `u` and `v` are continuous
on the closed ball `𝔹̄(c, ρ)`, harmonic in `𝔹(c, ρ)`, and `v ≤ u` on the sphere `∂𝔹(c, ρ)`, then `v ≤ u` on `𝔹̄(c, ρ)`. -/
theorem le_on_closedBall_of_isHarmonicR (hd : 1 ≤ d) {c : EucSpace d} {ρ : ℝ} (hρ : 0 < ρ) {u v : EucSpace d → ℝ}
    (hu : IsHarmonicR d (ball c ρ) u) (hv : IsHarmonicR d (ball c ρ) v) (huc : ContinuousOn u (closedBall c ρ))
    (hvc : ContinuousOn v (closedBall c ρ)) (hb : ∀ x ∈ sphere c ρ, v x ≤ u x) :
    ∀ x ∈ closedBall c ρ, v x ≤ u x := by
  have hw : IsMVHarmonicOn (ball c ρ) (fun x => u x - v x) :=
    (isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).2 (isHarmonicR_sub isOpen_ball hu hv)
  have hclos : closure (ball c ρ) = closedBall c ρ := closure_ball c hρ.ne'
  have hlsc : LowerSemicontinuousOn (fun x => (((u x - v x : ℝ)) : EReal)) (closure (ball c ρ)) := by
    rw [hclos]
    exact (continuous_coe_real_ereal.comp_continuousOn (huc.sub hvc)).lowerSemicontinuousOn
  have hzero : IsMVHarmonicOn (ball c ρ) (fun _ : EucSpace d => (0 : ℝ)) := fun x hx =>
    isMVHarmonicOn_const d 0 x (mem_univ x)
  have hmin := minimumPrinciple_majorize hd isBounded_ball isOpen_ball
    (u := fun x => (((u x - v x : ℝ)) : EReal)) (fun x _ => EReal.coe_ne_bot _) hlsc hw.isSuperharmonicOn hzero
    continuousOn_const (fun x hx => by
      rw [frontier_ball c hρ.ne'] at hx
      exact EReal.coe_le_coe_iff.2 (sub_nonneg.2 (hb x hx)))
  intro x hx
  have h := hmin x (by rw [hclos]; exact hx)
  exact sub_nonneg.1 (EReal.coe_le_coe_iff.1 h)

/-- Uniqueness for the Dirichlet problem on a ball (CP 440, "By the minimum principle, the Dirichlet problem has at most one
solution"; DP 1392): if `u` and `v` are continuous on the closed ball `𝔹̄(c, ρ)`, harmonic (`C²` with vanishing Laplacian) in
`𝔹(c, ρ)`, and equal on the sphere `∂𝔹(c, ρ)`, then they are equal on `𝔹̄(c, ρ)`. -/
theorem eq_of_isHarmonicR_of_eq_on_sphere (hd : 1 ≤ d) {c : EucSpace d} {ρ : ℝ} {u v : EucSpace d → ℝ}
    (hu : IsHarmonicR d (ball c ρ) u) (hv : IsHarmonicR d (ball c ρ) v) (huc : ContinuousOn u (closedBall c ρ))
    (hvc : ContinuousOn v (closedBall c ρ)) (hb : ∀ x ∈ sphere c ρ, u x = v x) :
    ∀ x ∈ closedBall c ρ, u x = v x := by
  rcases lt_trichotomy ρ 0 with h | h | h
  · intro x hx
    exact absurd hx (by rw [closedBall_eq_empty.2 h]; exact notMem_empty x)
  · subst h
    intro x hx
    exact hb x (by rw [sphere_zero]; simpa using hx)
  · intro x hx
    exact le_antisymm
      (le_on_closedBall_of_isHarmonicR hd h hv hu hvc huc (fun y hy => (hb y hy).le) x hx)
      (le_on_closedBall_of_isHarmonicR hd h hu hv huc hvc (fun y hy => (hb y hy).ge) x hx)

/-- The mean value form of the uniqueness for the Dirichlet problem on a ball (CP 440): harmonic in the sense of
`d.harmonic` (`IsMVHarmonicOn`), by the bridge of CP line 375 (`isMVHarmonicOn_iff_isHarmonicR`). -/
theorem eq_of_isMVHarmonicOn_of_eq_on_sphere (hd : 1 ≤ d) {c : EucSpace d} {ρ : ℝ} {u v : EucSpace d → ℝ}
    (hu : IsMVHarmonicOn (ball c ρ) u) (hv : IsMVHarmonicOn (ball c ρ) v) (huc : ContinuousOn u (closedBall c ρ))
    (hvc : ContinuousOn v (closedBall c ρ)) (hb : ∀ x ∈ sphere c ρ, u x = v x) :
    ∀ x ∈ closedBall c ρ, u x = v x :=
  eq_of_isHarmonicR_of_eq_on_sphere hd ((isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).1 hu)
    ((isMVHarmonicOn_iff_isHarmonicR hd isOpen_ball).1 hv) huc hvc hb

end LaplacianGrowth.Continuum

/-! Moved from `Continuum/ExercisesConformalMuHarmonic.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.MuHarmonic

noncomputable section

open MeasureTheory Filter Topology
open LaplacianGrowth LaplacianGrowth.Continuum
variable {d : ℕ}

theorem continuous_coord (i : Fin d) : Continuous fun x : EucSpace d => x i :=
  (EuclideanSpace.proj i : EucSpace d →L[ℝ] ℝ).continuous

end

end LaplacianGrowth.Continuum.MuHarmonic
