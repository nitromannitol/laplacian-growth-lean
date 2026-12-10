import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Recurrence

/-!
# Frozen statements: `divisible-foundations.tex`

One `Prop` per book `\label`. Book pin `65beea4` (re-pinned from `202e94f` through `e62dbdb` and `2b6269b`; docstring line numbers refer to `65beea4`). Standing assumptions (line 4): `G` undirected (simple and symmetric),
locally finite (built into `Digraph`), connected, with at least two vertices.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph
open scoped ENNReal

/-- `l.dichot-odometer` (65beea4 line 84): for a thorough toppling sequence, the odometer is finite everywhere or infinite
everywhere. -/
def l_dichot_odometer : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (v : ℕ → V), IsThorough v →
      (∀ x, G.divOdometerLim σ v x < ⊤) ∨ ∀ x, G.divOdometerLim σ v x = ⊤

/-- `t.LAP` (65beea4 line 131), the least action principle: (i) every `f ∈ 𝓕_σ` bounds the odometer of every toppling sequence;
(ii) if `σ` stabilizes, the odometer of every thorough sequence is finite, lies in `𝓕_σ`, and is its pointwise minimum;
(iii) `σ` stabilizes iff `𝓕_σ` is nonempty. -/
def t_LAP : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ,
      (∀ f ∈ G.divF σ, ∀ (v : ℕ → V) (x : V), G.divOdometerLim σ v x ≤ ENNReal.ofReal (f x)) ∧
      (G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v →
        (∀ x, G.divOdometerLim σ v x < ⊤) ∧ (fun x => (G.divOdometerLim σ v x).toReal) ∈ G.divF σ ∧
          ∀ f ∈ G.divF σ, ∀ x, (G.divOdometerLim σ v x).toReal ≤ f x) ∧
      (G.DivStabilizes σ ↔ (G.divF σ).Nonempty)

/-- `l.odom-support` (65beea4 line 223), on an infinite graph: (i) if `σ` stabilizes, every vertex with positive odometer ends with
mass `1`; (ii) a finitely supported `σ` stabilizes, and its odometer has finite support. -/
def l_odom_support : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    Infinite V → ∀ σ : V → ℝ,
      (G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v → ∀ x, 0 < G.divOdometerLim σ v x → G.divFinal σ v x = 1) ∧
      ((Function.support σ).Finite →
        G.DivStabilizes σ ∧ ∀ v : ℕ → V, IsThorough v → {x | 0 < G.divOdometerLim σ v x}.Finite)

/-- `l.divsand-harmonic-mass` as frozen at book pin `202e94f` (superseded at `e62dbdb` by `l_divsand_harmonic_mass_v2`, which
drops the finite-support hypothesis on the odometer): if `σ` has finite support, stabilizes, and its odometer has finite support, then
`∑_v (σ_∞(v) - σ(v)) h(v) = 0` for every `h` harmonic on `{u_∞ > 0}`. -/
def l_divsand_harmonic_mass : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, (Function.support σ).Finite → G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v →
      {x | 0 < G.divOdometerLim σ v x}.Finite → ∀ h : V → ℝ, (∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x = 0) →
        ∑ᶠ x, (G.divFinal σ v x - σ x) * h x = 0

/-- `l.divsand-harmonic-mass` (65beea4 line 291). Successor of `l_divsand_harmonic_mass` at book pin `e62dbdb`, which
drops the hypothesis that the odometer has finite support: if `σ` has finite support and stabilizes, then
`∑_v (σ_∞(v) - σ(v)) h(v) = 0` for every `h` harmonic on `{u_∞ > 0}`. -/
def l_divsand_harmonic_mass_v2 : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, (Function.support σ).Finite → G.DivStabilizes σ → ∀ v : ℕ → V, IsThorough v →
      ∀ h : V → ℝ, (∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x = 0) →
        ∑ᶠ x, (G.divFinal σ v x - σ x) * h x = 0

/-- `l.twofamilies` (65beea4 line 342): if `Δγ = σ - 1`, then `𝓕_σ = 𝓢_γ - γ`. -/
def l_twofamilies : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), ∀ σ γ : V → ℝ, G.laplacian γ = σ - 1 →
    G.divF σ = (fun φ => φ - γ) '' G.superMajorants γ

end LaplacianGrowth.Book.Statement
