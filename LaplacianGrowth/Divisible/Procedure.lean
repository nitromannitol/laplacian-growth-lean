import LaplacianGrowth.Divisible.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Order.LeftRightLim

/-!
# General toppling procedures (`chapter-divisible-sandpile.tex`, lines 125-443)

A toppling procedure `U t v σ` (the book's `U_t^σ(v)`) is the mass emitted by `v` to each neighbour during `[0, t]`. The
book asks for a Borel function on `[0,∞) × V × ℝ^V`; since `V` is countable (connected, locally finite) and carries the
discrete σ-algebra, this is measurability in `(t, σ)` for each fixed `v`.
-/

open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A toppling procedure (book `d.toppling`). -/
structure IsTopplingProcedure (U : ℝ≥0 → V → (V → ℝ) → ℝ) : Prop where
  measurable : ∀ v, Measurable fun p : ℝ≥0 × (V → ℝ) => U p.1 v p.2
  nonneg : ∀ t v σ, 0 ≤ U t v σ
  zero : ∀ v σ, U 0 v σ = 0
  mono : ∀ v σ, Monotone fun t => U t v σ
  rightCont : ∀ v σ t, ContinuousWithinAt (fun t => U t v σ) (Set.Ici t) t
  jump : ∀ v σ (s r : ℝ≥0), s < r → U s v σ < U r v σ → ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (fun t => U t v σ) t
  noBackwardChain : ∀ σ, ¬ ∃ (w : ℕ → V) (τ : ℕ → ℝ≥0), StrictAnti τ ∧
    (∀ i, ¬ ContinuousAt (fun t => U t (w i) σ) (τ i)) ∧ ∀ i, w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1))

/-- The odometer `U_∞^σ(v) = lim_t U_t^σ(v) ∈ [0, ∞]` of a procedure (book line 239). -/
noncomputable def procOdometer (U : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) (v : V) : ℝ≥0∞ :=
  ⨆ t, ENNReal.ofReal (U t v σ)

/-- `U` is stabilizing for `σ` (book `d.defstab`): finite odometer and `σ + ΔU_∞ ≤ 1`. -/
def IsStabilizing (U : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) : Prop :=
  (∀ v, procOdometer U σ v < ⊤) ∧ σ + G.laplacian (fun v => (procOdometer U σ v).toReal) ≤ 1

/-- `U` is legal for `σ` (book `d.legal-toppling`): at every time `t > 0`, the jump of `U(v)` is at most
`(σ^U_{t-}(v) - 1)_+ / deg v`, with `σ^U_{t-} = σ + ΔU_{t-}`. -/
def IsLegalProc (U : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ) : Prop :=
  ∀ v (t : ℝ≥0), 0 < t →
    U t v σ - Function.leftLim (fun s => U s v σ) t ≤
      max (σ v + G.laplacian (fun w => Function.leftLim (fun s => U s w σ) t) v - 1) 0 / G.deg v

/-- The odometer `u_∞^σ = inf 𝓕_σ` (book eq. `LAP`, with `inf ∅ = ∞`). -/
noncomputable def divOdometerInf (σ : V → ℝ) (v : V) : ℝ≥0∞ := ⨅ f ∈ G.divF σ, ENNReal.ofReal (f v)

/-- Parallel toppling (book `E.parallel.formal`): the odometer after `k` rounds,
`P_{k+1}(v) = P_k(v) + (σ^P_k(v) - 1)_+ / deg v` with `σ^P_k = σ + ΔP_k`. -/
noncomputable def parallelOdometer (σ : V → ℝ) : ℕ → V → ℝ
  | 0 => 0
  | k + 1 => fun v => parallelOdometer σ k v + max (σ v + G.laplacian (parallelOdometer σ k) v - 1) 0 / G.deg v

/-- Parallel toppling as a toppling procedure: `U_t = P_{⌊t⌋}`. -/
noncomputable def parallelProc : ℝ≥0 → V → (V → ℝ) → ℝ := fun t v σ => G.parallelOdometer σ ⌊t⌋₊ v

end LaplacianGrowth.Digraph
