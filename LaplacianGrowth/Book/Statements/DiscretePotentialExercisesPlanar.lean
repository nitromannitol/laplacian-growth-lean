import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Potential.ExercisesPlanarAvoidanceDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Statements: exercises of `chapter-discrete-potential-theory.tex` (the half-plane kernel, planar avoidance, summability of powers of the Green function)

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; docstring
line numbers refer to `chapter-discrete-potential-theory.tex` at that pin. The proofs are the theorems of the same names in
`LaplacianGrowth.Book`. The objects are those of `LaplacianGrowth/Book/Statements/DiscretePotential.lean`: simple random
walk `(zd d).walkPath x` on the driver space `driverLaw`, hitting times `Digraph.hitTime`, the potential kernel
`potentialKernel 2`, the Green function `zdGreen d`, the hitting distribution `zdHitProb`, the discrete ball `zdBall`;
the `h`-transform of `x.planar-avoidance` is `potentialTransformProb` (`LaplacianGrowth/Potential/ExercisesPlanarAvoidanceDefs.lean`).
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth MeasureTheory Filter Topology
open scoped ENNReal

/-- `x.harmonic.halfplane` (65beea4 line 3062): for simple random walk in `ℤ²` let `τ = inf {n ≥ 0 : X_n · 𝐞_2 = 0}` (the
hitting time of the horizontal axis `{z : z 1 = 0}`; coordinates `z 0`, `z 1` are `z · 𝐞_1`, `z · 𝐞_2`) and
`p(z) = P_z{X_τ · 𝐞_1 = 0}` for `z · 𝐞_2 > 0`, read as `P_z{τ < ∞, (X_τ) 0 = 0}`.
(a) The formula asked for is the one of the solution (65beea4 `chapter-solutions.tex` lines 2391-2396):
`p(x, y) = a(x, y + 1) - a(x, y - 1)` for `y ≥ 1`, `a` the potential kernel `eq:potentialkerneldef`.
(b) `p(0, 1) = 1 - 2/π` (the solution's value).
(c) for every compact `K ⊂ ℝ × (0, ∞)` there are `C` and `N` with
`|P_{(0, ny)}{X_τ = (nx, 0)} - y/(π n (x² + y²))| ≤ C n^{-2}` for all `n ≥ N` and `(x, y) ∈ K ∩ n^{-1}ℤ²`; the points of
`n^{-1}ℤ²` are written `(k/n, m/n)` with `k, m ∈ ℤ`, and `P_{(0, m)}{X_τ = (k, 0)}` is `zdHitProb` of the axis.
(d) for `w` in the upper half-plane (`w : ℂ`, `0 < Im w`), points `w_n = (k_n + i m_n)/n ∈ n^{-1}ℤ²` converging to `w`, and
an interval `[t₁, t₂]` (`t₁ ≤ t₂`) of the real axis, the probability that simple random walk on `n^{-1}ℤ²` from `w_n`,
stopped on first hitting the real axis, lands in `[t₁, t₂]` tends to `∠ t₁ w t₂ / π`. The walk on `n^{-1}ℤ²` from `w_n` is
`n^{-1}` times simple random walk on `ℤ²` from `(k_n, m_n)`, so the event is `τ < ∞` and `t₁ ≤ (X_τ) 0 / n ≤ t₂`; the
angle is `EuclideanGeometry.angle t₁ w t₂` in `ℂ`. -/
def x_harmonic_halfplane : Prop :=
  (∀ z : Fin 2 → ℤ, 0 < z 1 →
    (driverLaw {ω | Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath z ω) ≠ ⊤ ∧
      (zd 2).walkPath z ω (Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath z ω)).toNat 0 = 0}).toReal =
      potentialKernel 2 ![z 0, z 1 + 1] - potentialKernel 2 ![z 0, z 1 - 1]) ∧
  (driverLaw {ω | Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath ![0, 1] ω) ≠ ⊤ ∧
      (zd 2).walkPath ![0, 1] ω (Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath ![0, 1] ω)).toNat 0 = 0}).toReal =
    1 - 2 / Real.pi ∧
  (∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, 0 < p.2) → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n → ∀ k m : ℤ,
    ((k : ℝ) / n, (m : ℝ) / n) ∈ K →
      |zdHitProb 2 {u : Fin 2 → ℤ | u 1 = 0} ![0, m] ![k, 0] -
          ((m : ℝ) / n) / (Real.pi * n * (((k : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2))| ≤ C * (n : ℝ) ^ (-(2 : ℝ))) ∧
  ∀ w : ℂ, 0 < w.im → ∀ k m : ℕ → ℤ,
    Tendsto (fun n : ℕ => (((k n : ℝ) / n : ℝ) : ℂ) + (((m n : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop (𝓝 w) →
    ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      Tendsto (fun n : ℕ => (driverLaw {ω |
          Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath ![k n, m n] ω) ≠ ⊤ ∧
          t₁ ≤ ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ∧
          ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime {u : Fin 2 → ℤ | u 1 = 0} ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ≤ t₂}).toReal)
        atTop (𝓝 (EuclideanGeometry.angle (t₁ : ℂ) w (t₂ : ℂ) / Real.pi))

/-- `x.planar-avoidance` (65beea4 line 3098): the Doob `h`-transform `eq:h-transform` with `h = a`, the potential kernel,
`p^a(x, y) = a(y)/(4 a(x))` for `x ≠ 0`, `y ∼ x` (`potentialTransformProb`).
(i) It defines a walk on `ℤ² ∖ {0}`: from every `x ≠ 0` the four probabilities `p^a(x, y)`, `y ∼ x`, are nonnegative and
sum to one, and `p^a(x, 0) = 0`.
(ii) Its expected number of visits to its starting point `x ≠ 0`, `∑_{n ≥ 0} p_n(x, x)` (`potentialTransformPow`), is
`8 a(x)` (a convergent series with that sum).
(iii) It is transient: from every `x ≠ 0` its probability of returning to `x` (`potentialTransformReturn`, a convergent
series) is less than one.
(iv) On every finite nearest-neighbour path `x_0, …, x_n` avoiding `0`, it is the limit as `R → ∞` of simple random walk
conditioned to leave `𝔹^∙_R` before hitting `0`: `P_{x_0}{X_j = x_j for j ≤ n | τ_{∂𝔹^∙_R} < τ_0} → ∏_{j=1}^n p^a(x_{j-1}, x_j)`
as `R → ∞` (`R` real; the conditional probability is the ratio of the two probabilities, `τ_{∂𝔹^∙_R}` the hitting time
of the outer boundary of `zdBall 2 R`, `τ_0` that of `{0}`, times in `ℕ∞`). -/
def x_planar_avoidance : Prop :=
  (∀ x : Fin 2 → ℤ, x ≠ 0 → (∀ i : Fin ((zd 2).deg x), 0 ≤ potentialTransformProb x ((zd 2).head x i)) ∧
    ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) = 1 ∧ potentialTransformProb x 0 = 0) ∧
  (∀ x : Fin 2 → ℤ, x ≠ 0 → HasSum (fun n : ℕ => potentialTransformPow n x x) (8 * potentialKernel 2 x)) ∧
  (∀ x : Fin 2 → ℤ, x ≠ 0 →
    Summable (fun n : ℕ => ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
      potentialTransformFirstVisit x n ((zd 2).head x i)) ∧ potentialTransformReturn x < 1) ∧
  ∀ n : ℕ, ∀ γ : Fin (n + 1) → Fin 2 → ℤ, (∀ j, γ j ≠ 0) → (∀ j : Fin n, (zd 2).Adj (γ j.castSucc) (γ j.succ)) →
    Tendsto (fun R : ℝ =>
        (driverLaw {ω | (∀ j : Fin (n + 1), (zd 2).walkPath (γ 0) ω j = γ j) ∧
            Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal /
          (driverLaw {ω | Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal)
      atTop (𝓝 (∏ j : Fin n, potentialTransformProb (γ j.castSucc) (γ j.succ)))

/-- `x.alpha-green-summability` (65beea4 line 3109): for `d ≥ 3` and `α > 0`, `∑_{x ∈ ℤ^d} 𝒢(x)^α = ∞` if and only if
`α ≤ d/(d - 2)` (the sum of the nonnegative terms `𝒢(x)^α`, `𝒢 > 0` by `l.crude-potential`, taken in `[0, ∞]`); and the
conclusion: the sum is infinite on `ℤ⁵` when `0 < α ≤ 5/3` and on `ℤ⁶` when `0 < α ≤ 3/2`. -/
def x_alpha_green_summability : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∀ α : ℝ, 0 < α →
    ((∑' x : Fin d → ℤ, ENNReal.ofReal (zdGreen d x ^ α)) = ⊤ ↔ α ≤ (d : ℝ) / ((d : ℝ) - 2))) ∧
  (∀ α : ℝ, 0 < α → α ≤ 5 / 3 → (∑' x : Fin 5 → ℤ, ENNReal.ofReal (zdGreen 5 x ^ α)) = ⊤) ∧
  (∀ α : ℝ, 0 < α → α ≤ 3 / 2 → (∑' x : Fin 6 → ℤ, ENNReal.ofReal (zdGreen 6 x ^ α)) = ⊤)

end LaplacianGrowth.Book.Statement
