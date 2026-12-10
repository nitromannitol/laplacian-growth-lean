import LaplacianGrowth.Divisible.CriticalDensity

/-!
# `E.parallel`: parallel toppling preserves the invariance of the law

`chapter-divisible-sandpile.tex` (book pin `65beea4`), `E.parallel`, lines 154-158: parallel toppling "preserves
symmetry: if the initial configuration is random and its law is invariant under a group of automorphisms of `G`, then
the law of the configuration at time `n` is also invariant."

The book states this without proof. FILL, the minimal argument: the configuration at time `n` is a measurable function
of the initial configuration (`measurable_parallelConfig`) which commutes with the action of every automorphism
(`parallelConfig_configAct`, from `CriticalDensity.cfg_perm`), so the image of an invariant law is invariant
(`isInvariantLaw_map_parallelConfig`).
-/

open MeasureTheory

universe u

namespace LaplacianGrowth
namespace ParallelInvariantLaw

open Digraph BoundedDegree CriticalDensity

variable {V : Type u} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- FILL (`E.parallel`, `chapter-divisible-sandpile.tex` 65beea4 lines 154-158, "the law of the configuration at time
`n`"): the configuration at time `n` of parallel toppling, `σ + ΔU_n`, is a measurable function of the initial
configuration `σ` (`CriticalDensity.measurable_cfg`). -/
theorem measurable_parallelConfig (n : ℕ) :
    Measurable fun σ : V → ℝ => σ + G.laplacian (G.parallelOdometer σ n) :=
  measurable_pi_lambda _ fun v => measurable_cfg G n v

/-- FILL (`E.parallel`, `chapter-divisible-sandpile.tex` 65beea4 lines 154-158, "preserves symmetry"): parallel
toppling commutes with the automorphisms of `G`. For `φ` with `φ⁻¹` an automorphism, the configuration at time `n`
started from `(σ(φ⁻¹ v))_v` is the image under `φ` of the configuration at time `n` started from `σ`
(`CriticalDensity.cfg_perm`). -/
theorem parallelConfig_configAct (hs : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (φ : Equiv.Perm V)
    (hφ : G.IsAutomorphism φ⁻¹) (σ : V → ℝ) (n : ℕ) :
    configAct φ σ + G.laplacian (G.parallelOdometer (configAct φ σ) n) =
      configAct φ (σ + G.laplacian (G.parallelOdometer σ n)) :=
  funext fun v => cfg_perm G hs hdeg φ⁻¹ hφ σ n v

/-- `E.parallel` (`chapter-divisible-sandpile.tex`, 65beea4 lines 154-158): parallel toppling "preserves symmetry: if
the initial configuration is random and its law is invariant under a group of automorphisms of `G`, then the law of
the configuration at time `n` is also invariant." FILL (the book gives no argument): for `φ ∈ Γ` the map
`σ ↦ σ + ΔU_n^σ` commutes with the action of `φ` (`parallelConfig_configAct`; `φ⁻¹ ∈ Γ` is an automorphism), so the
image under `φ` of the law of the configuration at time `n` is the law of the configuration at time `n` started from
the image of `P` under `φ`, which is `P`. -/
theorem isInvariantLaw_map_parallelConfig [Nontrivial V] (hs : G.IsSimple) (hc : G.IsStronglyConnected)
    {Γ : Subgroup (Equiv.Perm V)} (hΓ : ∀ φ ∈ Γ, G.IsAutomorphism φ) {P : Measure (V → ℝ)}
    (hP : IsInvariantLaw Γ P) (n : ℕ) :
    IsInvariantLaw Γ (P.map fun σ : V → ℝ => σ + G.laplacian (G.parallelOdometer σ n)) := by
  intro φ hφ
  have hdeg : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G hc
  have hF := measurable_parallelConfig G n
  have hA := measurable_configAct φ
  have hcomm : configAct φ ∘ (fun σ : V → ℝ => σ + G.laplacian (G.parallelOdometer σ n)) =
      (fun σ : V → ℝ => σ + G.laplacian (G.parallelOdometer σ n)) ∘ configAct φ :=
    funext fun σ => (parallelConfig_configAct G hs hdeg φ (hΓ _ (Γ.inv_mem hφ)) σ n).symm
  rw [Measure.map_map hA hF, hcomm, ← Measure.map_map hF hA, hP φ hφ]

end ParallelInvariantLaw
end LaplacianGrowth
