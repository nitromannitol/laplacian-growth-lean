import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.NestProc
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Divisible.RandomInitial
import Mathlib.Probability.Distributions.Exponential

/-!
# Statements: examples and a remark of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

`E.parallel` (line 151), `E.nest` (436), `E.poisson2` (466), `E.steps` (506) and `r.one-sided-integrability` (1473).
Standing assumptions as in `Book/Statements/DivisibleSandpile.lean`: `G` undirected (simple and symmetric), locally
finite, connected, with at least two vertices.

`E.nest` defines a toppling procedure by a displayed formula; it is written as `Nest.insideOdometer`,
`Nest.stageOdometer` and `Nest.nestProc` in the library file `LaplacianGrowth/Divisible/NestProc.lean` (namespace
`LaplacianGrowth.Digraph.Nest`). No other object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Statements -/

/-- `E.parallel` (65beea4 lines 154-158): parallel toppling "preserves symmetry: if the initial configuration is random
and its law is invariant under a group of automorphisms of `G`, then the law of the configuration at time `n` is also
invariant." The rest of the example (line 153) describes the procedure, whose formal content is `E.parallel.formal`.
Readings: the law is a probability measure `P` on `ℝ^V`, invariant in the sense of line 1322 (`IsInvariantLaw`); the
configuration at time `n` is `σ^U_n = σ + ΔU_n` for the parallel odometers `U_n` (`parallelOdometer`), and its law is
the image of `P` (the map is measurable); every `n ≥ 0`. -/
def E_parallel : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) →
      ∀ (P : Measure (V → ℝ)) [IsProbabilityMeasure P], IsInvariantLaw Γ P →
        ∀ n : ℕ, IsInvariantLaw Γ (P.map fun σ : V → ℝ => σ + G.laplacian (G.parallelOdometer σ n))

/-- `E.nest` (65beea4 lines 439-464), toppling in nested volumes: let `G` be infinite and `∅ ≠ V_1 ⊂ V_2 ⊂ ⋯` finite
subsets of `V` with union `V`. The procedure of lines 444-451 (`Nest.nestProc`) is a toppling procedure, it is legal
(line 451) and `V_n` is stable at time `n` (line 453). Moreover (lines 453-463) for a nonempty finite `A ⊂ V` and a
configuration `η`, the odometers of parallel toppling inside `A` converge and the limit configuration is stable on `A`.
Readings: `V_n = Vn n` for `n ≥ 1`; `⊂` is `⊆`; "proper" is not written (a finite subset of an infinite `V` is proper);
legal is for every `σ`; "stable at time `n`" is `σ^U_n ≤ 1` on `V_n` with `σ^U_n = σ + ΔU_n`; the odometers inside `A`
start from `0`, "converge" is boundedness of the increasing sequence and the limit is its supremum. -/
def E_nest : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Infinite V →
    (∀ Vn : ℕ → Set V, (∀ n, 1 ≤ n → (Vn n).Finite ∧ (Vn n).Nonempty ∧ Vn n ⊆ Vn (n + 1)) →
      (∀ v, ∃ n, 1 ≤ n ∧ v ∈ Vn n) →
        G.IsTopplingProcedure (Nest.nestProc G Vn) ∧
        ∀ σ : V → ℝ, G.IsLegalProc (Nest.nestProc G Vn) σ ∧
          ∀ n : ℕ, 1 ≤ n → ∀ v ∈ Vn n, σ v + G.laplacian (fun x => Nest.nestProc G Vn (n : ℝ≥0) x σ) v ≤ 1) ∧
    ∀ A : Set V, A.Finite → A.Nonempty → ∀ η : V → ℝ,
      (∀ v, BddAbove (Set.range fun k => Nest.insideOdometer G A η 0 k v)) ∧
      ∀ v ∈ A, η v + G.laplacian (fun x => ⨆ k, Nest.insideOdometer G A η 0 k x) v ≤ 1

/-- `E.poisson2` (65beea4 lines 469-503), Poisson clocks as a toppling procedure: suppose every degree is at most an
integer `deg_max ≥ 1`. With the independent rate-`1` Poisson clocks of `E.poisson` (lines 163-166: the ring times
`t_1^v < t_2^v < ⋯` have i.i.d. increments, exponential of mean `1`, `t_0^v = 0`): (1) for `v₀ ∈ V`, `t₀ > 0`, `N ≥ 1`,
the event `A_N(v₀, t₀)` that there are rings `t₀ > t_1 > ⋯ > t_N > 0` at vertices `v_1, …, v_N` with `v_j = v_{j-1}` or
`v_j ∼ v_{j-1}` has probability at most `(deg_max + 1)^N t₀^N / N!` (lines 479-487); (2) almost surely the formula
`U_t^σ(v) = (1/deg v) ∑_{k ≥ 1} (σ^U_{(t_k^v)^-}(v) - 1)_+ 1{t_k^v ≤ t}` defines a toppling procedure (lines 472-477
and 502-503).
Readings: the probability space is the product space `ℝ^{V × ℕ}` with the product `iidLaw (V × ℕ) ν` of the
exponential law `ν` of rate `1`; the coordinate `ω (v, j)` is the increment `t_{j+1}^v - t_j^v`, so
`t_k^v = T ω v k = ∑_{j < k} ω (v, j)`. In (1) the bound is for the outer measure of the event. In (2) "defines" is
existence and uniqueness, among toppling procedures, of `U` satisfying the formula for every `σ`, `v` and `t ≥ 0`
(at `t = 0` both sides vanish almost surely); `σ^U_{s^-} = σ + ΔU_{s^-}` with the left limit of `U` at the ring time
`s`, as in `IsLegalProc`; the sum over `k ≥ 1` is a `tsum` over `k + 1` (almost surely only finitely many terms are
nonzero); a ring time enters the left limit through `Real.toNNReal` (ring times are almost surely positive). -/
def E_poisson2 : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ D : ℕ, 1 ≤ D → (∀ v, G.deg v ≤ D) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν = expMeasure 1 →
        ∀ T : (V × ℕ → ℝ) → V → ℕ → ℝ, (∀ ω v k, T ω v k = ∑ j ∈ Finset.range k, ω (v, j)) →
          (∀ (v₀ : V) (t₀ : ℝ) (N : ℕ), 0 < t₀ → 1 ≤ N →
            iidLaw (V × ℕ) ν {ω | ∃ (w : Fin (N + 1) → V) (τ : Fin (N + 1) → ℝ), w 0 = v₀ ∧ τ 0 = t₀ ∧ StrictAnti τ ∧
                0 < τ (Fin.last N) ∧ ∀ j : Fin N, (∃ k : ℕ, 1 ≤ k ∧ τ j.succ = T ω (w j.succ) k) ∧
                  (w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ))} ≤
              ENNReal.ofReal (((D : ℝ) + 1) ^ N * t₀ ^ N / (N.factorial : ℝ))) ∧
          ∀ᵐ ω ∂iidLaw (V × ℕ) ν, ∃! U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ∧
            ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
              (∑' k : ℕ, if T ω v (k + 1) ≤ t then
                max (σ v + G.laplacian
                  (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ) (Real.toNNReal (T ω v (k + 1)))) v - 1) 0
                else 0) / G.deg v

/-- `E.steps` (65beea4 lines 509-518), toppling in two stages: let `σ = η + ξ` where `η` stabilizes and `ξ ≥ 0`.
The first stage is parallel toppling of `η`, which reaches `η + Δu_∞^η + ξ`; "all topplings that are legal for `η` are
also legal for `σ`" (lines 513-515); the second stage is parallel toppling of `η + Δu_∞^η + ξ`, and "if this second
stage stabilizes, then the combined odometer is `u_∞^σ`" (lines 516-518).
Readings: the example fixes one decomposition, so the two stages are not written as one function of `σ`; the first
stage has the parallel odometers `U_k^η` (`parallelOdometer η k`), with limit `u_∞^η` by `l.odometer-sup`, and its
legality for `σ` is: the mass emitted in each round is at most `(σ + ΔU_k^η - 1)_+ / deg`. "The second stage stabilizes"
is `IsStabilizing parallelProc`; the combined odometer is the sum of the odometers of the two stages, an identity in
`[0, ∞]`. `u_∞^η` is `(divOdometerInf η ·).toReal`, finite since `η` stabilizes. -/
def E_steps : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ η ξ : V → ℝ, G.DivStabilizes η → 0 ≤ ξ →
      (∀ k v, G.parallelOdometer η (k + 1) v - G.parallelOdometer η k v ≤
        max (η v + ξ v + G.laplacian (G.parallelOdometer η k) v - 1) 0 / G.deg v) ∧
      (G.IsStabilizing G.parallelProc (η + G.laplacian (fun x => (G.divOdometerInf η x).toReal) + ξ) →
        ∀ v, G.divOdometerInf (η + ξ) v = G.divOdometerInf η v +
          procOdometer G.parallelProc (η + G.laplacian (fun x => (G.divOdometerInf η x).toReal) + ξ) v)

/-- `r.one-sided-integrability` (65beea4 lines 1478-1487): parts (b) and (c) of `p.notstab` for laws integrable on one
side only. Let `Γ` be a transitive group of automorphisms of `G`, `o ∈ V`, and let the law `P` of `σ` be `Γ`-invariant
and `Γ`-ergodic. If `E[σ(o)_-] < ∞` and `E σ(o) ∈ (1, ∞]`, then `σ` explodes almost surely; if `E[σ(o)_+] < ∞` and
`E σ(o) ∈ [-∞, 1)`, then `σ` stabilizes almost surely.
Readings: `E[σ(o)_±]` are integrals in `[0, ∞]`; `E σ(o) = E[σ(o)_+] - E[σ(o)_-]`, so `E σ(o) > 1` is
`1 + E[σ(o)_-] < E[σ(o)_+]` and `E σ(o) < 1` is `E[σ(o)_+] < 1 + E[σ(o)_-]` (the finite one of the two is subtracted);
"explodes almost surely" is `P{σ stabilizes} = 0` and "stabilizes almost surely" is `P{σ stabilizes} = 1`, as in
`p_notstab`. The last sentence of the remark (lines 1490-1491) refers to exercise `x.comb` and is not stated. -/
def r_one_sided_integrability : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ Γ : Subgroup (Equiv.Perm V), (∀ φ ∈ Γ, G.IsAutomorphism φ) → (∀ x y : V, ∃ φ ∈ Γ, φ x = y) → ∀ o : V,
      ∀ (P : Measure (V → ℝ)) [IsProbabilityMeasure P], IsInvariantLaw Γ P → IsErgodicLaw Γ P →
        (∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ⊤ →
          1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ∫⁻ σ, ENNReal.ofReal (σ o) ∂P →
            P {σ | G.DivStabilizes σ} = 0) ∧
        (∫⁻ σ, ENNReal.ofReal (σ o) ∂P < ⊤ →
          ∫⁻ σ, ENNReal.ofReal (σ o) ∂P < 1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P →
            P {σ | G.DivStabilizes σ} = 1)

end LaplacianGrowth.Book.Statement
