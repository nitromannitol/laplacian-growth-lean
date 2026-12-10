import LaplacianGrowth.Divisible.ExercisesThoroughRounds
import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Divisible.NestProc
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Graph.Eulerian
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Statements: two exercises of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

`x.subset-thorough` (lines 1624-1639) and `x.jump` (line 1641). Standing assumptions as in
`Book/Statements/DivisibleSandpile.lean`: `G` undirected (simple and symmetric), locally finite (built into `Digraph`),
connected, with at least two vertices (line 10 of the chapter).

The rounds of parallel toppling of sets of vertices of `x.subset-thorough` (a) are `Rounds.roundOdometer` in the library
file `LaplacianGrowth/Divisible/ExercisesThoroughRounds.lean`; parallel toppling on `V_*` in (b) is
`Nest.insideOdometer` (the rounds of parallel toppling inside a set, `E.nest`). No other object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph
open scoped ENNReal NNReal

/-- `x.subset-thorough` (65beea4 lines 1624-1639): let `σ_0 : V → ℝ` and let `(v_i)` be a toppling sequence as in eq.
`defsigmak`, such that the set `V_*` of vertices that occur infinitely often is finite and is not all of `V`.
(a) The odometer `u_∞` is finite on `V`; the same holds when each round topples a set of vertices in parallel and `V_*`
is the set of vertices toppled in infinitely many rounds. (b) If only vertices of `V_*` are toppled, then `u_∞` does not
depend on their order and agrees with the odometer from parallel toppling on `V_*`.
Readings: the toppling sequence is `v : ℕ → V` with the odometer `divOdometerLim` in `[0, ∞]`, and `V_*` is
`{x | {k | v k = x}.Infinite}`; in the second claim of (a) the round `k` topples an arbitrary set `A k` of vertices
(`Rounds.roundOdometer`), `V_*` is `{x | {k | x ∈ A k}.Infinite}`, and the odometer is the supremum in `[0, ∞]` of the
odometers after `k` rounds; in (b) "only vertices in `V_*` are toppled" is: every `v k` occurs infinitely often;
"does not depend on their order" is: every sequence `v'` with the same set `V_*` that also topples only vertices of
`V_*` has the same odometer; parallel toppling on `V_*` topples all of `V_*` in every round (`Nest.insideOdometer`
from the odometer `0`), and its odometer is the supremum in `[0, ∞]` of the odometers after `k` rounds. -/
def x_subset_thorough : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ,
      (∀ v : ℕ → V, {x | {k | v k = x}.Infinite}.Finite → {x | {k | v k = x}.Infinite} ≠ Set.univ →
        ∀ x, G.divOdometerLim σ v x < ⊤) ∧
      (∀ A : ℕ → Set V, {x | {k | x ∈ A k}.Infinite}.Finite → {x | {k | x ∈ A k}.Infinite} ≠ Set.univ →
        ∀ x, ⨆ k, ENNReal.ofReal (Rounds.roundOdometer G σ A k x) < ⊤) ∧
      (∀ v : ℕ → V, {x | {k | v k = x}.Infinite}.Finite → {x | {k | v k = x}.Infinite} ≠ Set.univ →
        (∀ k, {j | v j = v k}.Infinite) →
          (∀ v' : ℕ → V, (∀ x, {k | v' k = x}.Infinite ↔ {k | v k = x}.Infinite) → (∀ k, {j | v' j = v' k}.Infinite) →
            ∀ x, G.divOdometerLim σ v' x = G.divOdometerLim σ v x) ∧
          ∀ x, G.divOdometerLim σ v x =
            ⨆ k, ENNReal.ofReal (Nest.insideOdometer G {y | {k | v k = y}.Infinite} σ 0 k x))

/-- `x.jump` (65beea4 line 1641): let `U` be a toppling procedure (`d.toppling`). For every `σ ∈ ℝ^V` and `v ∈ V` the
function `t ↦ U_t^σ(v)` is a pure-jump function: there are a countable set `J ⊂ (0, ∞)` of jump times and positive jump
sizes `(a_s)_{s ∈ J}` such that `U_t^σ(v) = ∑_{s ∈ J} a_s 1{s ≤ t}` for `t > 0`.
Readings: times are `ℝ≥0` as in `IsTopplingProcedure`; the jump sizes are a function `a` on `ℝ≥0`, of which only the
values on `J` are used; the sum over the countable set `J` is an unconditional sum of nonnegative terms (`HasSum` over
the subtype `J`), so that its convergence is part of the statement. -/
def x_jump : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U → ∀ (σ : V → ℝ) (v : V),
      ∃ (J : Set ℝ≥0) (a : ℝ≥0 → ℝ), J.Countable ∧ (∀ s ∈ J, 0 < s ∧ 0 < a s) ∧
        ∀ t : ℝ≥0, 0 < t → HasSum (fun s : J => if (s : ℝ≥0) ≤ t then a s else 0) (U t v σ)

end LaplacianGrowth.Book.Statement
