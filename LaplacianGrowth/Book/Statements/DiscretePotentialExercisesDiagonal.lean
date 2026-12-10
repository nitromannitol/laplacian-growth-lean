import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements: three exercises of `chapter-discrete-potential-theory.tex` (book pin `65beea4`)

The exercises `x.diagonal-reflection` (line 2740), `x.2dreturn` (line 2903) and `x.greedy-descent-can-fail` (line 3285),
in the objects of `LaplacianGrowth.Book.Statements.DiscretePotential`: simple random walk on `ℤ^d` is
`(zd d).walkPath x` under `driverLaw`, `P_x{…}` is `driverLaw {ω | …}`, `τ_A` is `Digraph.hitTime A`, the potential kernel
`a` is `potentialKernel 2`, the killed Green function is `zdKilledGreen`, `𝔹^∙(0, r)` is `zdBall 2 r`, and
`P_y{X_{τ_K} = z}` is `zdHitProb 2 K y z`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MeasureTheory Filter Topology
open scoped ENNReal

/-- `x.diagonal-reflection` (65beea4 line 2740, statement lines 2742-2762): "Give a second proof of
`l.diagonal-potential` by reflection. Let `n ≥ 1`, let `U` and `V` be the independent one-dimensional walks of
`eq:rotated-walks`, and let `τ_b` be the first time `U` reaches `b := 2n - 1`. (a) Show that
`P{U_{2m} = b - 1} - P{U_{2m} = b + 1} = 2 P{τ_b = 2m + 1}` (`m ≥ 0`). (b) Show that
`∑_{m ≥ 0} P{V_{2m} = 0} P{τ_b = 2m + 1} = 2/(π b)`, and deduce that `a(n, n) - a(n - 1, n - 1) = 1/(π b)`."

Reading choices. `U_k = X_k · (𝐞_1 + 𝐞_2)` and `V_k = X_k · (𝐞_1 - 𝐞_2)` for the simple random walk `X` on `ℤ²` from the
origin (`eq:rotated-walks`), so `U_k = X_k(0) + X_k(1)` and `V_k = X_k(0) - X_k(1)`; `τ_b`, the first time `U` reaches `b`,
is the hitting time by `X` of the line `{x : x_0 + x_1 = b}`. The series of (b) is a `HasSum`. The hints (the figure, the
integral for `P{V_{2m} = 0}`, the substitution) are not part of the statement. -/
def x_diagonal_reflection : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ,
      (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 = (2 * (n : ℤ) - 1) - 1}).toReal -
          (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 = (2 * (n : ℤ) - 1) + 1}).toReal =
        2 * (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = 2 * (n : ℤ) - 1} ((zd 2).walkPath 0 ω) =
          ((2 * m + 1 : ℕ) : ℕ∞)}).toReal) ∧
    HasSum (fun m : ℕ =>
        (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 - (zd 2).walkPath 0 ω (2 * m) 1 = 0}).toReal *
          (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = 2 * (n : ℤ) - 1} ((zd 2).walkPath 0 ω) =
            ((2 * m + 1 : ℕ) : ℕ∞)}).toReal)
      (2 / (Real.pi * (2 * (n : ℝ) - 1))) ∧
    potentialKernel 2 ![(n : ℤ), (n : ℤ)] - potentialKernel 2 ![(n : ℤ) - 1, (n : ℤ) - 1] =
      1 / (Real.pi * (2 * (n : ℝ) - 1))

/-- `x.2dreturn` (65beea4 line 2903, statement lines 2905-2957), for simple random walk `X` on `ℤ²` from the origin.
(a) "for `k ≥ 1`, `P_0{X_{2k} = 0} = 1/(π k) + O(k^{-2})`". (b) "`∑_{k=0}^{2n} P_0{X_k = 0} = (1/π) log n + O(1)`".
(c) "Let `τ_r := inf{n ≥ 0 : |X_n| ≥ r}`. … for every `ε > 0`, `P_0{r^{2-ε} ≤ τ_r ≤ r^{2+ε}} → 1` as `r → ∞`. … the expected
number of visits to `0` before time `τ_r` is `(2/π + o(1)) log r`. … we obtain
`𝒢_{𝔹^∙(0, r)}(0, 0) = (1/(2π) + o(1)) log r`."

Reading choices. The `O` terms are written with a constant `C`, for all `k ≥ 1` in (a) and all `n ≥ 1` in (b) (at `n = 0`
the logarithm is not defined). `τ_r` is the hitting time of the complement of `𝔹^∙(0, r) = {|x| < r}`, with values in
`ℕ ∪ {∞}`, compared with the real numbers `r^{2±ε}` in `[0, ∞]`; `r` is real, `r → ∞` is `atTop`. The expected number of
visits to `0` before `τ_r` is `E_0 ∑_{j < τ_r} 1{X_j = 0}`, an integral with values in `[0, ∞]`. "`= (c + o(1)) log r`" is:
the quotient by `log r` tends to `c`. The hint is not part of the statement. -/
def x_2dreturn : Prop :=
  (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    |(driverLaw {ω | (zd 2).walkPath 0 ω (2 * k) = 0}).toReal - 1 / (Real.pi * k)| ≤ C / (k : ℝ) ^ 2) ∧
  (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |∑ k ∈ Finset.range (2 * n + 1), (driverLaw {ω | (zd 2).walkPath 0 ω k = 0}).toReal -
      1 / Real.pi * Real.log n| ≤ C) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun r : ℝ => (driverLaw {ω |
      ENNReal.ofReal (r ^ (2 - ε)) ≤ ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ∧
        ((Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (2 + ε))}).toReal)
      atTop (𝓝 1)) ∧
  Tendsto (fun r : ℝ => (∫⁻ ω, ∑' j : ℕ, Set.indicator
      {ω' | (zd 2).walkPath 0 ω' j = 0 ∧ (j : ℕ∞) < Digraph.hitTime (zdBall 2 r)ᶜ ((zd 2).walkPath 0 ω')}
      (fun _ => (1 : ℝ≥0∞)) ω ∂driverLaw).toReal / Real.log r) atTop (𝓝 (2 / Real.pi)) ∧
  Tendsto (fun r : ℝ => (zdKilledGreen 2 (zdBall 2 r) 0 0).toReal / Real.log r) atTop (𝓝 (1 / (2 * Real.pi)))

/-- `x.greedy-descent-can-fail` (65beea4 line 3285, statement lines 3286-3303): "Let `K = {0, 𝐞_1} ⊂ ℤ²`, and for
`y ∈ ℤ²` let `h(y) := P_y{X_{τ_K} = 0}`. Show that every neighbor of `2𝐞_1` outside `K` has `h`-value strictly larger
than `h(2𝐞_1)`: `h(2𝐞_1) < h(3𝐞_1)` and `h(2𝐞_1) < h(2𝐞_1 + 𝐞_2) = h(2𝐞_1 - 𝐞_2)`. The only neighbor of `2𝐞_1` with
smaller `h`-value is `𝐞_1 ∈ K`, so the restriction of `h` to `ℤ² ∖ K` has a strict local minimum at `2𝐞_1`."

Reading choices. `P_y{X_{τ_K} = z}` is `zdHitProb 2 K y z` (the object of the section on the external harmonic measure).
The four neighbours of `2𝐞_1` are `𝐞_1`, `3𝐞_1`, `2𝐞_1 ± 𝐞_2`; the statement is the displayed inequalities and equality,
and `h(𝐞_1) < h(2𝐞_1)` for the last sentence (the strict local minimum of the restriction to `ℤ² ∖ K` is the first two
inequalities with the equality). The hint is not part of the statement. -/
def x_greedy_descent_can_fail : Prop :=
  ∀ h : (Fin 2 → ℤ) → ℝ, (∀ y, h y = zdHitProb 2 {0, ![1, 0]} y 0) →
    h ![2, 0] < h ![3, 0] ∧ h ![2, 0] < h ![2, 1] ∧ h ![2, 1] = h ![2, -1] ∧ h ![1, 0] < h ![2, 0]

end LaplacianGrowth.Book.Statement
