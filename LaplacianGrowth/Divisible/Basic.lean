import LaplacianGrowth.Graph.Laplacian
import Mathlib.Data.ENNReal.Basic

/-!
# The divisible sandpile: toppling sequences and odometers

`divisible-foundations.tex` (book pin `65beea4`), lines 1-126. A configuration is `σ : V → ℝ`. Toppling `x` removes the excess `(σ(x) - 1)_+`
and divides it equally among the neighbours. A toppling sequence `v 0, v 1, …` (the book's `v_1, v_2, …`) gives the
configurations `σ_k` and the odometers `u_k`, which increase to `u_∞ ∈ [0, ∞]`.
-/

open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling `x` (book line 16): `σ + ((σ(x) - 1)_+ / deg x) Δ δ_x`. -/
noncomputable def divTopple (σ : V → ℝ) (x : V) : V → ℝ :=
  σ + (max (σ x - 1) 0 / G.deg x) • G.laplacian (Pi.single x 1)

/-- The configurations `σ_k` of the toppling sequence `v` (book eq. `defsigmak`). -/
noncomputable def divConfig (σ : V → ℝ) (v : ℕ → V) : ℕ → V → ℝ
  | 0 => σ
  | k + 1 => G.divTopple (divConfig σ v k) (v k)

/-- The odometer `u_k = ∑_{j < k} ((σ_j(v_j) - 1)_+ / deg(v_j)) δ_{v_j}` after `k` topplings (book line 39). -/
noncomputable def divOdometer (σ : V → ℝ) (v : ℕ → V) (k : ℕ) : V → ℝ :=
  ∑ j ∈ Finset.range k, (max (G.divConfig σ v j (v j) - 1) 0 / G.deg (v j)) • Pi.single (v j) 1

/-- The odometer `u_∞ = lim_k u_k ∈ [0, ∞]` of `σ` for the toppling sequence `v` (book lines 72-74). -/
noncomputable def divOdometerLim (σ : V → ℝ) (v : ℕ → V) (x : V) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (G.divOdometer σ v k x)

/-- A toppling sequence is thorough if every vertex occurs in it infinitely often (book lines 79-81). -/
def IsThorough {W : Type*} (v : ℕ → W) : Prop := ∀ x, {k | v k = x}.Infinite

/-- `σ` stabilizes (book `d.def:stabilizable`): some thorough toppling sequence has a finite odometer. -/
def DivStabilizes (σ : V → ℝ) : Prop := ∃ v, IsThorough v ∧ ∀ x, G.divOdometerLim σ v x < ⊤

/-- The final configuration `σ_∞ = σ + Δu_∞` (book lines 116-117). -/
noncomputable def divFinal (σ : V → ℝ) (v : ℕ → V) : V → ℝ :=
  σ + G.laplacian (fun x => (G.divOdometerLim σ v x).toReal)

/-- `𝓕_σ` (book `t.LAP`): the functions `f ≥ 0` with `σ + Δf ≤ 1`. -/
def divF (σ : V → ℝ) : Set (V → ℝ) := {f | 0 ≤ f ∧ σ + G.laplacian f ≤ 1}

/-- `𝓢_γ` (book lines 329-330): the superharmonic functions `φ ≥ γ`. -/
def superMajorants (γ : V → ℝ) : Set (V → ℝ) := {φ | γ ≤ φ ∧ G.laplacian φ ≤ 0}

end LaplacianGrowth.Digraph
