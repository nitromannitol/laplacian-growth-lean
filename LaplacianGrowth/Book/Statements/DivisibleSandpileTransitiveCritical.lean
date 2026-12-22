import LaplacianGrowth.Divisible.CriticalExplosion.Defs

/-!
# Statements: the theorem `t.divsand-transitive-critical` of `chapter-divisible-sandpile.tex`

Proposed addition of December 2026. Explosion at mean one on vertex-transitive graphs. The graph is read as in
`Book/Statements/DivisibleFoundations.lean`. `Standing`, `VertexTransitive` and `CriticalLaw` are defined in
`LaplacianGrowth/Divisible/CriticalExplosion/Defs.lean`. The last two statements are checks.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory CriticalExplosion

/-- `t.divsand-transitive-critical`: on an infinite connected locally finite vertex-transitive graph, i.i.d. integrable masses
of mean `1` that are not almost surely constant do not stabilize: `P{σ stabilizes} = 0`.

(reading: the measure is that of the set of stabilizing configurations, which the library proves measurable.) -/
def t_divsand_transitive_critical : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G → VertexTransitive G →
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], CriticalLaw ν → iidLaw V ν {σ | G.DivStabilizes σ} = 0

/-- The step of `t.divsand-transitive-critical` before `p.cden`: an i.i.d. law is invariant and ergodic for every group of
automorphisms that acts transitively on an infinite graph. -/
def t_divsand_transitive_critical_invariant_ergodic : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) → (∀ x y : V, ∃ φ ∈ Γ, φ x = y) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], IsInvariantLaw Γ (iidLaw V ν) ∧ IsErgodicLaw Γ (iidLaw V ν)

/-- Check for `t.divsand-transitive-critical`: its hypotheses can be met, on `ℤ^d` for every `d ≥ 1`. -/
def t_divsand_transitive_critical_satisfiable : Prop :=
  ∀ d : ℕ, 1 ≤ d → Standing (zd d) ∧ VertexTransitive (zd d) ∧
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ CriticalLaw ν

/-- Check for `t.divsand-transitive-critical`: the constant configuration `1` stabilizes, so a constant law is excluded. -/
def t_divsand_transitive_critical_constant_one : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G → G.DivStabilizes (fun _ => 1)

end LaplacianGrowth.Book.Statement
