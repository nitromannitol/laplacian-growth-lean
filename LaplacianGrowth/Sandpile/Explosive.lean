import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.Probability.ProductMeasure

/-!
# Locally finite digraphs, explosive sandpiles, the i.i.d. three-two background

Book `chapter-sandpile.tex` at `65beea4`, lines 1570-2163: Propositions `p.compact-growth-sandpile`,
`p.cubic-limitshape-redig`, Lemmas `l.lemma:robust-test`, `l.robust-low-background`, `l.lemma:iid-exploding-2d`,
`l.lemma:robust-criteria`, `l.lemma:toppling-inf-often-criteria`: the definitions their statements use.

Conventions: `ℤ^d` is `zd d` with vertices `Fin d → ℤ`; a sandpile on `ℤ^d` is a plain function
`η : (Fin d → ℤ) → ℤ`, viewed as a `(zd d).Sandpile` by `zdSandpile`; `n δ_0` is `Pi.single 0 n`.
-/

namespace LaplacianGrowth

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A locally finite digraph: out-degrees are finite by construction (`deg`), and every vertex has finitely many incoming
edges (`chapter-sandpile.tex` lines 1854, 1873, 2127; `IsEulerianLF` is the Eulerian case). -/
def IsLocallyFinite : Prop := ∀ v : V, Finite {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v}

/-- Sanity: every finite digraph is locally finite. -/
example [Finite V] : G.IsLocallyFinite := fun _ => inferInstance

/-- A sandpile on `G` as a height function on all of `V`, zero at the sinks (the book's `σ : V → ℤ`, extended by zero at the
sinks, as needed to run the parallel toppling procedure of `chapter-sandpile.tex` lines 1367-1378 on a sandpile). -/
def toHeights (σ : G.Sandpile) : V → ℤ := fun v => if h : G.deg v ≠ 0 then σ ⟨v, h⟩ else 0

/-- Sanity: on `ℤ^d`, `d ≥ 1`, a sandpile `σ₀ : ℤ^d → ℤ` and its sandpile `zdSandpile σ₀` have the same heights. -/
example {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) : (zd d).toHeights (zdSandpile σ₀) = σ₀ := by
  funext x
  have h : (zd d).deg x ≠ 0 := by show 2 * d ≠ 0; omega
  simp [toHeights, zdSandpile, h]

/-- A sandpile `η` on `G` is *explosive* if there is a finitely supported `ξ ≥ 0` such that parallel toppling of `η + ξ`
(every unstable vertex topples once in each round) makes every vertex of `G` topple eventually
(`chapter-sandpile.tex` lines 1856-1861). Sinks never topple, so a digraph with a sink has no explosive sandpile. -/
def IsExplosive (η : G.Sandpile) : Prop :=
  ∃ ξ : G.Sandpile, 0 ≤ ξ ∧ (Function.support ξ).Finite ∧
    ∀ v : V, ∃ t : ℕ, 0 < G.parallelToppleOdometer (G.toHeights (η + ξ)) t v

/-- The directed 2-cycle on `Fin 2`: `0 → 1 → 0`. -/
def cycle2 : Digraph (Fin 2) where
  deg _ := 1
  head v _ := v + 1

/-- Sanity: on the 2-cycle, the sandpile with `deg - 1 = 0` grains at every vertex is explosive: one extra grain at `0` makes
`0` topple in round one and `1` in round two (`chapter-sandpile.tex` lines 1864-1868: on a strongly connected digraph the
background `deg - 1` is explosive). -/
example : cycle2.IsExplosive 0 := by
  refine ⟨Pi.single ⟨0, by decide⟩ 1, ?_, Set.toFinite _, ?_⟩
  · intro v
    by_cases h : v = ⟨0, by decide⟩ <;> simp [h]
  · intro v
    fin_cases v
    · refine ⟨1, ?_⟩
      simp only [parallelToppleOdometer, parallelToppling, parallelStep, finsum_eq_sum_of_fintype]
      decide
    · refine ⟨2, ?_⟩
      simp only [parallelToppleOdometer, parallelToppling, parallelStep, finsum_eq_sum_of_fintype]
      decide

end Digraph

/-- The law of the book's i.i.d. background value (`chapter-sandpile.tex` line 2030): `3` with probability `p`, `2` with
probability `1 - p`. -/
noncomputable def threeTwoLaw (p : ℝ) : MeasureTheory.Measure ℤ :=
  ENNReal.ofReal p • MeasureTheory.Measure.dirac 3 + ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac 2

/-- Sanity: for `p ∈ [0, 1]`, `threeTwoLaw p` is a probability measure, gives mass `p` to `3` and mass `1 - p` to `2`. -/
example (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (threeTwoLaw p) ∧ threeTwoLaw p {3} = ENNReal.ofReal p ∧
      threeTwoLaw p {2} = ENNReal.ofReal (1 - p) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [threeTwoLaw, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp (by linarith)]
    simp
  · simp [threeTwoLaw]
  · simp [threeTwoLaw]

end LaplacianGrowth
