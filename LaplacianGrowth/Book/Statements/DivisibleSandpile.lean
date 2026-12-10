import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Divisible.RandomInitial

/-!
# Frozen statements: `chapter-divisible-sandpile.tex`

One `Prop` per book `\label`. Book pin `65beea4` (re-pinned from `202e94f` through `e62dbdb`; docstring line numbers refer to `65beea4`). Standing assumptions as in `divisible-foundations.tex`: `G` undirected
(simple and symmetric), locally finite, connected, with at least two vertices.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph
open scoped ENNReal

/-- `t.divsandquadrature` (65beea4 line 50): on an infinite graph, for finitely supported `σ`, the final configuration `σ_∞` is
the unique `η ≤ 1` such that `η - σ` has finite support and `⟨η - σ, h⟩ ≤ 0` for every `h` with `Δh ≤ 0` on `{η = 1}`. -/
def t_divsandquadrature : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    ∀ σ : V → ℝ, (Function.support σ).Finite → ∀ v : ℕ → V, IsThorough v →
      (G.divFinal σ v ≤ 1 ∧ (Function.support (G.divFinal σ v - σ)).Finite ∧
        ∀ h : V → ℝ, (∀ x, G.divFinal σ v x = 1 → G.laplacian h x ≤ 0) →
          ∑ᶠ x, (G.divFinal σ v x - σ x) * h x ≤ 0) ∧
      ∀ η : V → ℝ, η ≤ 1 → (Function.support (η - σ)).Finite →
        (∀ h : V → ℝ, (∀ x, η x = 1 → G.laplacian h x ≤ 0) → ∑ᶠ x, (η x - σ x) * h x ≤ 0) → η = G.divFinal σ v

/-- `p.generalcond` (65beea4 line 265): `σ` is stabilizable iff some toppling procedure is stabilizing for `σ`. -/
def p_generalcond : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, G.DivStabilizes σ ↔ ∃ U, G.IsTopplingProcedure U ∧ G.IsStabilizing U σ

/-- `p.generalLAP` (65beea4 line 305): for a legal toppling procedure `L` for `σ`, (i) `L_∞^σ ≤ f` for every `f ∈ 𝓕_σ`, and
(ii) if `L` is stabilizing, then `L_∞^σ = u_∞^σ`. -/
def p_generalLAP : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (L : NNReal → V → (V → ℝ) → ℝ), G.IsTopplingProcedure L → G.IsLegalProc L σ →
      (∀ f ∈ G.divF σ, ∀ v, procOdometer L σ v ≤ ENNReal.ofReal (f v)) ∧
      (G.IsStabilizing L σ → ∀ v, procOdometer L σ v = G.divOdometerInf σ v)

/-- `l.monotonicity` (65beea4 line 366): `σ ≤ η` implies `u_∞^σ ≤ u_∞^η`. -/
def l_monotonicity : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ η : V → ℝ, σ ≤ η → ∀ v, G.divOdometerInf σ v ≤ G.divOdometerInf η v

/-- `E.parallel.formal` (65beea4 line 387): parallel toppling is a legal toppling procedure; it satisfies the update rule
`U_{k+1}(x) = max {U_k(x), (1/deg x) ∑_{y∼x} U_k(y) + ζ(x)}`; if `σ` stabilizes its odometer is finite; a finite odometer
makes it stabilizing; and `σ^U_{k+1} = min {σ^U_k, 1} + (mass received) ≥ min {σ^U_k, 1}`, so `σ^U_k ≥ min {σ, 1}`. -/
def E_parallel_formal : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    G.IsTopplingProcedure G.parallelProc ∧ ∀ σ : V → ℝ, G.IsLegalProc G.parallelProc σ ∧
      (∀ k x, G.parallelOdometer σ (k + 1) x = max (G.parallelOdometer σ k x)
        ((∑ i : Fin (G.deg x), G.parallelOdometer σ k (G.head x i)) / G.deg x + (σ x - 1) / G.deg x)) ∧
      (G.DivStabilizes σ → ∀ v, procOdometer G.parallelProc σ v < ⊤) ∧
      ((∀ v, procOdometer G.parallelProc σ v < ⊤) → G.IsStabilizing G.parallelProc σ) ∧
      (∀ k v, σ v + G.laplacian (G.parallelOdometer σ (k + 1)) v =
        min (σ v + G.laplacian (G.parallelOdometer σ k) v) 1 +
          ∑ i : Fin (G.deg v), max (σ (G.head v i) + G.laplacian (G.parallelOdometer σ k) (G.head v i) - 1) 0 /
            G.deg (G.head v i)) ∧
      ∀ k v, min (σ v) 1 ≤ σ v + G.laplacian (G.parallelOdometer σ k) v

/-- `l.odometer-sup` (65beea4 line 525): (i) `u_∞^σ` is finite everywhere or `≡ ∞`; (ii) parallel toppling has odometer `u_∞^σ`. -/
def l_odometer_sup : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, ((∀ v, G.divOdometerInf σ v < ⊤) ∨ ∀ v, G.divOdometerInf σ v = ⊤) ∧
      ∀ v, procOdometer G.parallelProc σ v = G.divOdometerInf σ v

/-- `l.recursion` (65beea4 line 687): the parallel toppling odometers satisfy
`U_{n+1}(x) = ((1/deg x) ∑_{y∼x} U_n(y) + ζ(x))_+`. -/
def l_recursion : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (n : ℕ) (x : V), G.parallelOdometer σ (n + 1) x =
      max ((∑ i : Fin (G.deg x), G.parallelOdometer σ n (G.head x i)) / G.deg x + (σ x - 1) / G.deg x) 0

/-- `t.rwrep` (65beea4 line 719), the random walk representation: `U_n^σ(x) = max_{T ≤ n} E_x[B_T]`, the maximum over stopping
times (for the natural filtration of the walk) bounded by `n`, where `B_T = ∑_{k<T} ζ(X_k)`, `ζ = (σ - 1)/deg`. -/
def t_rwrep : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (x : V) (n : ℕ),
      (∃ T : (ℕ → V) → ℕ, IsPathStoppingTime T ∧ (∀ p, T p ≤ n) ∧
        G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) = G.parallelOdometer σ n x) ∧
      ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
        G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) ≤ G.parallelOdometer σ n x

/-- `c.rwrep-infinite` (65beea4 line 767): `u_∞^σ(x) = sup_T E_x[B_T]`, the supremum over bounded stopping times. -/
def c_rwrep_infinite : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (x : V), G.divOdometerInf σ x =
      ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T) (_ : ∃ n, ∀ p, T p ≤ n),
        ENNReal.ofReal (G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)))

-- Batch 6 (frozen)

section Batch6

open MeasureTheory

/-! ### Statements of Batch 6; definitions are in `LaplacianGrowth/Walk/Green.lean` and `LaplacianGrowth/Divisible/RandomInitial.lean` -/

/-- `p.diracplusone` (65beea4 line 589): let `o ∈ V`, `β > 0`, `σ = 1 + β δ_o`. (a) If simple random walk is transient, then `σ` stabilizes and
`u_∞^σ(v) = β 𝒢(o, v)`. (b) If it is recurrent, then `σ` does not stabilize. Recurrence is read at the vertex `o` (on a connected graph it does not depend
on the starting vertex). -/
def p_diracplusone : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (o : V) (β : ℝ), 0 < β →
      (¬ G.IsRecurrentAt o → G.DivStabilizes (diracPlusOne o β) ∧
        ∀ v, G.divOdometerInf (diracPlusOne o β) v = ENNReal.ofReal β * G.green o v) ∧
      (G.IsRecurrentAt o → ¬ G.DivStabilizes (diracPlusOne o β))

/-- `p.finvol` (65beea4 line 825): let `σ : V → ℝ`, `o ∈ V`, and `K ⊂ V` a finite proper subset containing `o`. Let
`w_K(x) = sup_{T ≤ τ_{K^c}} E_x[B_T]`. Then `w_K(x) < ∞` for every `x`, and
`w_K(o) = max {0, sup_{A ⊆ K, o ∈ A, A connected} ∑_{v ∈ A} 𝒢_A(o, v)(σ(v) - 1)}`. The suprema are in `EReal`; stopping times are `ℕ`-valued
for the natural filtration of the walk (`IsPathStoppingTime`), with `T ≤ τ_{K^c}` on every path. -/
def p_finvol : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (o : V) (K : Set V), K.Finite → K ≠ Set.univ → o ∈ K →
      ∀ w : V → EReal, (∀ x, w x = ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T) (_ : ∀ p, (T p : ℕ∞) ≤ Digraph.hitTime Kᶜ p),
          ((G.walkExp x (G.payoff σ T) : ℝ) : EReal)) →
        (∀ x, w x < ⊤) ∧
        w o = max 0 (⨆ (A : Set V) (_ : A ⊆ K ∧ o ∈ A ∧ G.IsConnectedSet A),
          ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal))

/-- `t.nestedvol` (65beea4 line 904): on an infinite graph, for `σ : V → ℝ` and `o ∈ V`,
`u_∞^σ(o) = max {0, sup_{A ⊂ V finite, o ∈ A, A connected} ∑_{v ∈ A} 𝒢_A(o, v)(σ(v) - 1)}`, an identity in `EReal` (both sides may be `∞`). -/
def t_nestedvol : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    ∀ (σ : V → ℝ) (o : V),
      ((G.divOdometerInf σ o : ℝ≥0∞) : EReal) =
        max 0 (⨆ (A : Set V) (_ : A.Finite ∧ o ∈ A ∧ G.IsConnectedSet A),
          ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal))

/-- `t.divsand-bounded-degree` (65beea4 line 979), phase transition on bounded-degree graphs: let `G` be infinite and connected with degrees at most `D`, and let
`(σ(v))_{v ∈ V}` be i.i.d. with law `ν` (a probability measure on `ℝ`, almost surely bounded) and mean `μ`. (a) If `μ > 1` the sandpile explodes (does
not stabilize) almost surely. (b) If `μ = 1` and `ν` is not a point mass, it explodes almost surely. (c) If `μ < 1` it stabilizes almost surely. -/
def t_divsand_bounded_degree : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    ∀ D : ℕ, (∀ v, G.deg v ≤ D) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∃ C : ℝ, ∀ᵐ s ∂ν, |s| ≤ C) → ∀ μ : ℝ, ∫ s, s ∂ν = μ →
        (1 < μ → ∀ᵐ σ ∂(iidLaw V ν), ¬ G.DivStabilizes σ) ∧
        (μ = 1 → (¬ ∃ c : ℝ, ∀ᵐ s ∂ν, s = c) → ∀ᵐ σ ∂(iidLaw V ν), ¬ G.DivStabilizes σ) ∧
        (μ < 1 → ∀ᵐ σ ∂(iidLaw V ν), G.DivStabilizes σ)

/-- `l.divsand-universal-return` (65beea4 line 1036): let `G` be infinite and connected with degrees at most `D`, `x ∈ V`, `n ≥ 1`, and
`M_n(x) = max_v 𝒢_{<n}(x, v)`. Then `M_n(x)³ ≤ 4 ‖𝒢_{<n}(x, ·)‖₂² ≤ 4 n M_n(x)`; in particular `M_n(x) ≤ 2 √n` and the expected number of visits
to `x` before time `n` by the walk started at `x` is at most `2 D √n`. -/
def l_divsand_universal_return : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    ∀ D : ℕ, (∀ v, G.deg v ≤ D) → ∀ (x : V) (n : ℕ), 1 ≤ n →
      ∀ M : ℝ, M = ⨆ v, G.greenLt n x v →
        (M ^ 3 ≤ 4 * ∑' v, G.greenLt n x v ^ 2 ∧ 4 * ∑' v, G.greenLt n x v ^ 2 ≤ 4 * n * M) ∧
        M ≤ 2 * Real.sqrt n ∧
        ∑ k ∈ Finset.range n, (driverLaw {ω | G.walkPath x ω k = x}).toReal ≤ 2 * D * Real.sqrt n

/-- `p.cden` (65beea4 line 1341), conservation of expected mass: let `Γ` be a transitive group of automorphisms of `G`, `o ∈ V`, and `σ` a random
configuration with `Γ`-invariant law `P` and `E|σ(o)| < ∞`. With `U_k` and `σ^U_k = σ + Δ U_k` the odometers and configurations of parallel toppling:
(a) `E U_k(v)` does not depend on `v`; (b) `E σ^U_k(o) = E σ(o)`; (c) if `P{σ stabilizes} = 1` then `E σ_∞(o) = E σ(o)`;
(d) if moreover `E σ(o) = 1` then almost surely `σ_∞ ≡ 1` and `Δ u_∞^σ = 1 - σ`. The final configuration `σ_∞` is `divFinal σ v` for any thorough `v`. -/
def p_cden : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) → (∀ x y : V, ∃ φ ∈ Γ, φ x = y) → ∀ o : V,
      ∀ (P : Measure (V → ℝ)) [IsProbabilityMeasure P], IsInvariantLaw Γ P → Integrable (fun σ : V → ℝ => σ o) P →
        (∀ (k : ℕ) (v w : V), ∫ σ, G.parallelOdometer σ k v ∂P = ∫ σ, G.parallelOdometer σ k w ∂P) ∧
        (∀ k : ℕ, ∫ σ, (σ o + G.laplacian (G.parallelOdometer σ k) o) ∂P = ∫ σ, σ o ∂P) ∧
        (P {σ | G.DivStabilizes σ} = 1 → ∀ v : ℕ → V, IsThorough v → ∫ σ, G.divFinal σ v o ∂P = ∫ σ, σ o ∂P) ∧
        (∫ σ, σ o ∂P = 1 → P {σ | G.DivStabilizes σ} = 1 → ∀ v : ℕ → V, IsThorough v →
          ∀ᵐ σ ∂P, (∀ x, G.divFinal σ v x = 1) ∧
            G.laplacian (fun y => (G.divOdometerInf σ y).toReal) = 1 - σ)

/-- `p.notstab` (65beea4 line 1431): let `Γ` be a transitive group of automorphisms of `G`, `o ∈ V`, and `σ` a random configuration whose law `P` is
`Γ`-invariant and `Γ`-ergodic with `E|σ(o)| < ∞`. (a) `P{σ stabilizes}` is `0` or `1`; (b) if `E σ(o) > 1` it is `0`; (c) if `E σ(o) < 1` it is `1`. -/
def p_notstab : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) → (∀ x y : V, ∃ φ ∈ Γ, φ x = y) → ∀ o : V,
      ∀ (P : Measure (V → ℝ)) [IsProbabilityMeasure P], IsInvariantLaw Γ P → IsErgodicLaw Γ P → Integrable (fun σ : V → ℝ => σ o) P →
        (P {σ | G.DivStabilizes σ} = 0 ∨ P {σ | G.DivStabilizes σ} = 1) ∧
        (1 < ∫ σ, σ o ∂P → P {σ | G.DivStabilizes σ} = 0) ∧
        (∫ σ, σ o ∂P < 1 → P {σ | G.DivStabilizes σ} = 1)

end Batch6

end LaplacianGrowth.Book.Statement
