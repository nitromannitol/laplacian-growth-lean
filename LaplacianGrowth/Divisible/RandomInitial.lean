import LaplacianGrowth.Walk.Basic

/-!
# Random initial configurations for the divisible sandpile: definitions

Book definitions from `chapter-divisible-sandpile.tex` (pin `65beea4`): payoff of a stopped walk (lines 671-681), the configuration
`1 + β δ_o` (line 589), i.i.d. configurations (line 979), and invariance and ergodicity of the law of a random configuration (lines 1322, 1325).
-/

open MeasureTheory

universe u

namespace LaplacianGrowth

/-- The payoff `B_T = ∑_{k < T} ζ(X_k)` of the walk `p` stopped at `T`, with `ζ = (σ - 1)/deg` (65beea4 `chapter-divisible-sandpile.tex` lines 671-681). -/
noncomputable def Digraph.payoff {V : Type u} (G : Digraph V) (σ : V → ℝ) (T : (ℕ → V) → ℕ) (p : ℕ → V) : ℝ :=
  ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)

/-- The configuration `σ = 1 + β δ_o` of `p.diracplusone` (65beea4 `chapter-divisible-sandpile.tex` line 589). -/
def diracPlusOne {V : Type u} [DecidableEq V] (o : V) (β : ℝ) : V → ℝ := fun v => 1 + if v = o then β else 0

/-- The law of i.i.d. masses with common law `ν` (`t.divsand-bounded-degree`, 65beea4 `chapter-divisible-sandpile.tex` line 979): the coordinate process
under the product measure. -/
noncomputable def iidLaw (V : Type u) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure (V → ℝ) :=
  Measure.infinitePi fun _ : V => ν

/-- The action of a vertex permutation on configurations, `σ ↦ (σ(φ⁻¹ v))_v` (65beea4 `chapter-divisible-sandpile.tex` line 1322). -/
def configAct {V : Type u} (φ : Equiv.Perm V) (σ : V → ℝ) : V → ℝ := fun v => σ (φ⁻¹ v)

/-- The law `P` of a configuration is `Γ`-invariant: `(σ(φ⁻¹ v))_v` has law `P` for every `φ ∈ Γ` (65beea4 `chapter-divisible-sandpile.tex` line 1322). -/
def IsInvariantLaw {V : Type u} (Γ : Subgroup (Equiv.Perm V)) (P : Measure (V → ℝ)) : Prop :=
  ∀ φ ∈ Γ, P.map (configAct φ) = P

/-- The law `P` is `Γ`-ergodic: every measurable `Γ`-invariant event has probability `0` or `1` (65beea4 `chapter-divisible-sandpile.tex` line 1329). -/
def IsErgodicLaw {V : Type u} (Γ : Subgroup (Equiv.Perm V)) (P : Measure (V → ℝ)) : Prop :=
  ∀ E : Set (V → ℝ), MeasurableSet E → (∀ φ ∈ Γ, configAct φ ⁻¹' E = E) → P E = 0 ∨ P E = 1

/-- Sanity: the payoff of the stopping time `0` is `0` (`B_0 = 0`). -/
example {V : Type u} (G : Digraph V) (σ : V → ℝ) (p : ℕ → V) : G.payoff σ (fun _ => 0) p = 0 := by
  simp [Digraph.payoff]

/-- Sanity: i.i.d. masses have a `Γ`-invariant law for the full group `Γ = ⊤` of permutations (the action `configAct` is the coordinate permutation `piCongrLeft`). -/
example {V : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsInvariantLaw ⊤ (iidLaw V ν) := by
  intro φ _
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : V => ℝ) (fun _ : V => ν) φ
  have hf : configAct φ = ⇑(MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) φ) := by
    funext σ v
    simp [configAct, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [hf]
  exact h

end LaplacianGrowth

/-! Moved from `Divisible/BoundedDegree.lean` (shared by several modules). -/

namespace LaplacianGrowth.BoundedDegree

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Digraph
variable {V : Type u} [DecidableEq V] (G : Digraph V)
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

instance iidLaw_isProbabilityMeasure : IsProbabilityMeasure (iidLaw V ν) := by
  unfold iidLaw; infer_instance

end

end LaplacianGrowth.BoundedDegree
