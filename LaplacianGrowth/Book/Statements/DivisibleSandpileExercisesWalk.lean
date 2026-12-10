import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements: exercises on simple random walk of `chapter-divisible-sandpile.tex` (book pin `65beea4`)

`x.rwrep-optimalstopping` (line 1701) and `x.dipole-function-bounded` (line 1733). Standing assumptions as in
`Book/Statements/DivisibleSandpile.lean`: `G` undirected (simple and symmetric), locally finite, connected, with at
least two vertices. The walk, its stopping times and expectations are read as in the frozen statement `t_rwrep`
(`walkPath x ω` under `driverLaw`, `IsPathStoppingTime`, `walkExp`); `U_n^σ` is `parallelOdometer σ n`; hitting times
are `hitTime`, the first positive hitting time is `returnTime` (`Growth/ExternalDLA/HighDimDefs.lean`), recurrence is
`IsRecurrentAt` (`Walk/Green.lean`), and the Laplacian is `G.laplacian`. No object is new.
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory
open scoped ENNReal

/-- `x.rwrep-optimalstopping` (65beea4 line 1701): let `σ : V → ℝ`, `x ∈ V`, `n ≥ 0`, `(X_k)` simple random walk from
`x`, `U_n^σ` the odometer after `n` rounds of parallel toppling, and `B_k = ∑_{j < k} (σ(X_j) - 1) / deg(X_j)`. Then
`max_{T ≤ n} E_x[B_T]` is attained by `T_n^* = min {0 ≤ k ≤ n : U_{n-k}^σ(X_k) = 0}`, the maximum over stopping times
for the natural filtration of the walk bounded by `n`. Reading: `T_n^*` is the minimum (`sInf`) of the set of such `k`
along a path; the first conjunct says this set is nonempty on every path, so the minimum is well defined; then `T_n^*`
is a stopping time (`IsPathStoppingTime`), bounded by `n`, and `E_x[B_T] ≤ E_x[B_{T_n^*}]` for every stopping time
`T ≤ n` ("the maximum is attained by `T_n^*`"). Paths are all of `ℕ → V`, as in `t_rwrep`. -/
def x_rwrep_optimalstopping : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ (σ : V → ℝ) (x : V) (n : ℕ),
      let Tstar : (ℕ → V) → ℕ := fun p => sInf {k | k ≤ n ∧ G.parallelOdometer σ (n - k) (p k) = 0}
      (∀ p : ℕ → V, ∃ k ≤ n, G.parallelOdometer σ (n - k) (p k) = 0) ∧
      IsPathStoppingTime Tstar ∧ (∀ p, Tstar p ≤ n) ∧
      ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
        G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) ≤
          G.walkExp x (fun p => ∑ k ∈ Finset.range (Tstar p), (σ (p k) - 1) / G.deg (p k))

/-- `x.dipole-function-bounded` (65beea4 line 1733): let `G` be locally finite, connected and recurrent, `y ≠ z`,
`P_x` the law of simple random walk from `x`, `τ_v` the hitting time of `v` and `τ_v^+` its first positive hitting
time, and `f(x) = P_x{τ_y < τ_z} / (deg(y) P_y{τ_z < τ_y^+})`. Then (a) `f(x) = deg(y)⁻¹ ∑_{j ≥ 0} P_x{X_j = y and
τ_z > j}` and (b) `Δf = δ_z - δ_y`. Reading: recurrence of the graph is `IsRecurrentAt v` for every vertex `v` (the
walk returns to its starting point almost surely, whatever it is); probabilities are `driverLaw` of events of the
path `walkPath x ω`, as real numbers; `τ_v = hitTime {v}` and `τ_v^+ = returnTime {v}`, in `ℕ∞` (`⊤` if never), so
`τ_y < τ_z` fails when neither is hit. The denominator is positive by connectedness; the first conjunct states it, so
that `f` does not rest on a value of division by zero. The series in (a) is stated with `HasSum` (it converges, to
`f(x)`). `δ_v` is `Pi.single v 1`. -/
def x_dipole_function_bounded : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    (∀ v, G.IsRecurrentAt v) → ∀ y z : V, y ≠ z →
      let f : V → ℝ := fun x =>
        (driverLaw {ω | hitTime {y} (G.walkPath x ω) < hitTime {z} (G.walkPath x ω)}).toReal /
          (G.deg y * (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal)
      0 < (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal ∧
      (∀ x, HasSum (fun j : ℕ => (G.deg y : ℝ)⁻¹ *
        (driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)}).toReal) (f x)) ∧
      G.laplacian f = Pi.single z 1 - Pi.single y 1

end LaplacianGrowth.Book.Statement
