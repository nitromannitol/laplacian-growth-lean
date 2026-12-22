/-
Explosion at mean one on transitive graphs: the definitions, and the claims in the form that the library proves.

`Digraph V` is a locally finite graph (each vertex has a finite list of out-neighbors `head v i`, `i < deg v`);
`IsSimple` (no loops, no multiple edges), `IsSymmetric` (undirected), `IsStronglyConnected` (connected);
`IsAutomorphism φ` (φ preserves adjacency); `iidLaw V ν` is the product law on `V → ℝ`;
`DivStabilizes σ` (some toppling sequence in which every vertex occurs infinitely often has a finite odometer);
`IsInvariantLaw Γ P`, `IsErgodicLaw Γ P`: `P` is invariant under `Γ`, and invariant events have probability zero or one.
-/
import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Lattice.Basic

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth LaplacianGrowth.Digraph MeasureTheory

universe u

variable {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V)

/-- The standing assumptions: an undirected, simple, connected, locally finite graph with infinitely many vertices.
It follows that `V` is countable; this is not assumed separately. -/
def Standing : Prop := G.IsSimple ∧ G.IsSymmetric ∧ G.IsStronglyConnected ∧ Infinite V

/-- Vertex-transitive: the automorphisms move any vertex to any other. -/
def VertexTransitive : Prop := ∀ x y : V, ∃ φ : Equiv.Perm V, G.IsAutomorphism φ ∧ φ x = y

/-- The mass law: integrable, mean one, not almost surely constant. -/
def CriticalLaw (ν : Measure ℝ) : Prop :=
  Integrable (fun s : ℝ => s) ν ∧ ∫ s, s ∂ν = 1 ∧ ¬ ∃ c : ℝ, ∀ᵐ s ∂ν, s = c

/-! ## The theorem -/

/-- **Explosion at mean one.** `P{σ stabilizes} = 0`. Lean writes the measure of the set of stabilizing
configurations; the library proves this set measurable (`measurableSet_stabilizes`). -/
def ExplosionAtMeanOne : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G → VertexTransitive G →
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], CriticalLaw ν → iidLaw V ν {σ | G.DivStabilizes σ} = 0

/-! ## Independent masses are invariant and ergodic -/

/-- An i.i.d. law on an infinite vertex-transitive graph is invariant and ergodic for the full automorphism group,
written here for any group `Γ` of automorphisms that is transitive. -/
def IidInvariantErgodic : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) → (∀ x y : V, ∃ φ ∈ Γ, φ x = y) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], IsInvariantLaw Γ (iidLaw V ν) ∧ IsErgodicLaw Γ (iidLaw V ν)

/-! ## The steps of the proof

Below, `σ` is the first copy and `τ` the independent copy. -/

/-- The configuration equal to `τ` on the finite set `S` and to `σ` outside `S` has the law of
`σ`. No graph is needed. -/
def MixtureLaw : Prop :=
  ∀ {V : Type u} [DecidableEq V] (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset V),
    MeasurePreserving (fun p : (V → ℝ) × (V → ℝ) => S.piecewise p.2 p.1)
      ((iidLaw V ν).prod (iidLaw V ν)) (iidLaw V ν)

/-- `ρ` stabilizes with final mass `1` everywhere, in the form `Δ u_∞ = 1 - ρ`.
`divOdometerInf ρ` is the least odometer in `[0, ∞]`; it is finite when `ρ` stabilizes, so `toReal` loses nothing. -/
def FinalMassOne (ρ : V → ℝ) : Prop :=
  G.DivStabilizes ρ ∧ G.laplacian (fun y => (G.divOdometerInf ρ y).toReal) = 1 - ρ

/-- No probability here: if `σ` and every `η_n` (equal to `min σ τ` on `K n` and to `σ` outside)
stabilize with final mass `1`, then `1 + (σ - τ)_+` stabilizes. The sets `K n` increase and cover `V`. -/
def SubtractionStep : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G →
    ∀ (σ τ : V → ℝ) (K : ℕ → Finset V), Monotone K → (∀ v, ∃ n, v ∈ K n) →
      FinalMassOne G σ → (∀ n, FinalMassOne G ((K n).piecewise (fun v => min (σ v) (τ v)) σ)) →
        G.DivStabilizes (fun v => 1 + max (σ v - τ v) 0)

/-- The one-site law of `1 + (a - b)_+` for independent `a`, `b` with law `ν`. -/
noncomputable def zetaLaw (ν : Measure ℝ) : Measure ℝ :=
  (ν.prod ν).map (fun q : ℝ × ℝ => 1 + max (q.1 - q.2) 0)

/-- The masses `1 + (σ - τ)_+` are i.i.d. with law `zetaLaw ν`, and under the hypotheses
of the theorem that law is integrable with mean above `1`. -/
def ZetaLawAndMean : Prop :=
  ∀ {V : Type u} (ν : Measure ℝ) [IsProbabilityMeasure ν],
    IsProbabilityMeasure (zetaLaw ν) ∧ ∀ [IsProbabilityMeasure (zetaLaw ν)],
      MeasurePreserving (fun p : (V → ℝ) × (V → ℝ) => fun v => 1 + max (p.1 v - p.2 v) 0)
        ((iidLaw V ν).prod (iidLaw V ν)) (iidLaw V (zetaLaw ν)) ∧
      (CriticalLaw ν → Integrable (fun s : ℝ => s) (zetaLaw ν) ∧ 1 < ∫ s, s ∂(zetaLaw ν))

/-! ## Checks that the theorem is not empty and needs its hypothesis -/

/-- The hypotheses can be met: the lattice `ℤ^d`, `d ≥ 1`, with masses `0` or `2` with probability `1/2`. -/
def HypothesesSatisfiable : Prop :=
  ∀ d : ℕ, 1 ≤ d → Standing (zd d) ∧ VertexTransitive (zd d) ∧
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ CriticalLaw ν

/-- The constant configuration `1` stabilizes, so the theorem fails for constant masses. -/
def ConstantOneStabilizes : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : LaplacianGrowth.Digraph V), Standing G → G.DivStabilizes (fun _ => 1)

end LaplacianGrowth.CriticalExplosion
