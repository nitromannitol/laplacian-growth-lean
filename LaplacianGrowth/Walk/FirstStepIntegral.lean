import LaplacianGrowth.Walk.FirstStep

/-!
# The first-step identity for expectations

`E_x[F(X)] = (1/deg x) ∑_i E_{head x i}[F(x, X)]` for bounded measurable path functionals `F`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V) [MeasurableSpace V]

/-- The path from `stepTo x u`, driven by the instructions after `u`, is measurable in `(u, ω)`. -/
theorem walk1i_measurable_walkPath_stepTo (x : V) :
    Measurable fun p : ℝ × (ℕ → ℝ) => G.walkPath (G.stepTo x p.1) p.2 := by
  refine measurable_pi_lambda _ fun n => ?_
  have hfun : (fun p : ℝ × (ℕ → ℝ) => G.walkPath (G.stepTo x p.1) p.2 n) =
      fun p => G.walkPath x (seqCons p.1 p.2) (n + 1) := by
    funext p
    rw [walkPath_seqCons]
    rfl
  rw [hfun]
  exact (measurable_walkPath_apply G x (n + 1)).comp measurable_seqCons_real

theorem measurable_walkPath (x : V) : Measurable (G.walkPath x) :=
  measurable_pi_lambda _ fun n => measurable_walkPath_apply G x n

theorem measurable_seqCons_path (x : V) : Measurable (seqCons x : (ℕ → V) → ℕ → V) := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

/-- The first-step identity for expectations. -/
theorem walkExp_firstStep (x : V) (h : 0 < G.deg x) (F : (ℕ → V) → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ p, |F p| ≤ C) :
    G.walkExp x F = (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), G.walkExp (G.head x i) (fun p => F (seqCons x p)) := by
  -- the integrand after the first instruction is bounded and measurable
  have hmeasF : Measurable fun p : ℝ × (ℕ → ℝ) => F (seqCons x (G.walkPath (G.stepTo x p.1) p.2)) :=
    hF.comp ((measurable_seqCons_path x).comp (walk1i_measurable_walkPath_stepTo G x))
  have hint : Integrable (fun p : ℝ × (ℕ → ℝ) => F (seqCons x (G.walkPath (G.stepTo x p.1) p.2)))
      (stepLaw.prod driverLaw) :=
    Integrable.of_bound hmeasF.aestronglyMeasurable C (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC _)
  -- the driver law is the image of `stepLaw × driverLaw` under `seqCons`; then Fubini in the first instruction
  have key : G.walkExp x F = ∫ u, G.walkExp (G.stepTo x u) (fun p => F (seqCons x p)) ∂stepLaw := by
    unfold walkExp
    conv_lhs => rw [driverLaw_eq_map_seqCons]
    have hfm : Measurable fun ω : ℕ → ℝ => F (G.walkPath x ω) := hF.comp (measurable_walkPath G x)
    rw [integral_map measurable_seqCons_real.aemeasurable hfm.aestronglyMeasurable]
    simp only [walkPath_seqCons]
    exact integral_prod _ hint
  rw [key]
  have hcell : ∀ i : Fin (G.deg x), MeasurableSet {u : ℝ | G.stepIndex x h u = i} := fun i =>
    walk1_measurable_stepIndex G x h (measurableSet_singleton i)
  -- the integrand depends only on the out-edge selected by the first instruction
  have hfun : ∀ u : ℝ, G.walkExp (G.stepTo x u) (fun p => F (seqCons x p)) =
      ∑ i : Fin (G.deg x), Set.indicator {v : ℝ | G.stepIndex x h v = i}
        (fun _ : ℝ => G.walkExp (G.head x i) (fun p => F (seqCons x p))) u := by
    intro u
    rw [walk1_stepTo_eq G x h u, Finset.sum_eq_single (G.stepIndex x h u)]
    · exact (Set.indicator_of_mem
        (show u ∈ {v : ℝ | G.stepIndex x h v = G.stepIndex x h u} from rfl)
        (fun _ : ℝ => G.walkExp (G.head x (G.stepIndex x h u)) (fun p => F (seqCons x p)))).symm
    · intro b _ hb
      exact Set.indicator_of_notMem
        (show u ∉ {v : ℝ | G.stepIndex x h v = b} from fun h' => hb h'.symm) _
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  simp only [hfun]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (hcell i), measureReal_def, stepLaw_stepIndex_eq G x h i,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  · intro i _
    exact (integrable_const _).indicator (hcell i)

end LaplacianGrowth.Digraph
