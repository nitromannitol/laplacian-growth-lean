import LaplacianGrowth.Growth.DivisibleScaling.ExercisesOdometerDefs
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Divisible.Basic

/-!
# Statements: three exercises of `chapter-divisible-zd-scaling.tex` (book pin `65beea4`)

`x.interval-odometer` (line 648), `x.discreteminimumprinciple` (line 669) and `x.sampled-continuum-odometer`
(line 690). Readings as in `Book/Statements/DivisibleScaling.lean`: `ℤ^d` is `Fin d → ℤ` with the lattice digraph
`zd d` (`ℤ` is `Fin 1 → ℤ`, the site `x ∈ ℤ` being the function with value `x`); `Δ` is `(zd d).laplacian` (no `1/2d`);
the odometer of the divisible sandpile from `σ` is `(zd d).divOdometerLim σ v` in `[0, ∞]`, for every thorough
toppling sequence `v` (as in the frozen `t_LAP` and `t_divsandcirc`), the mass sent from each site to each of its
neighbours; real-valued claims read it through `.toReal` together with its finiteness.

The functions `ν_a` and `ν_{n,a}` of `x.sampled-continuum-odometer` are `sampledNu` and `sampledNuScaled`, defined in
the library file `LaplacianGrowth/Growth/DivisibleScaling/ExercisesOdometerDefs.lean`. No other object is new.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `x.interval-odometer` (65beea4 line 648): for an integer `n ≥ 1`, the odometer of the divisible sandpile on `ℤ`
with initial mass `σ = 2·1_{[-n,n]}` is `u(x) = (n² + (n+1)² - x²)/2` for `|x| ≤ n`, `(2n + 1 - |x|)²/2` for
`n < |x| ≤ 2n + 1`, and `0` for `|x| > 2n + 1`. Readings: the exercise says "find the odometer"; the statement is the
formula of the book's solution; the odometer is finite and its real value is the formula, for every thorough toppling
sequence. -/
def x_interval_odometer : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ v : ℕ → (Fin 1 → ℤ), IsThorough v → ∀ x : Fin 1 → ℤ,
    (zd 1).divOdometerLim (fun y => if |y 0| ≤ (n : ℤ) then 2 else 0) v x < ⊤ ∧
    ((zd 1).divOdometerLim (fun y => if |y 0| ≤ (n : ℤ) then 2 else 0) v x).toReal =
      if |x 0| ≤ (n : ℤ) then ((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 - ((x 0 : ℤ) : ℝ) ^ 2) / 2
      else if |x 0| ≤ 2 * (n : ℤ) + 1 then (2 * (n : ℝ) + 1 - ((|x 0| : ℤ) : ℝ)) ^ 2 / 2 else 0

/-- `x.discreteminimumprinciple` (65beea4 line 669): let `σ : ℤ^d → ℝ` be finitely supported and nonnegative. Its
divisible sandpile odometer is the only finitely supported `u : ℤ^d → ℝ` with `u ≥ 0`, `σ + Δu ≤ 1`, and
`σ(x) + Δu(x) = 1` if `u(x) > 0` (eq. `odometerinequalities`). Readings: every `d ≥ 1` (as in `l_discreteMP`); "the
only function that satisfies" is both halves: the odometer (finite, read through `.toReal`) has finite support and
satisfies the three conditions, and every finitely supported `u` that satisfies them is the odometer; for every
thorough toppling sequence. -/
def x_discreteminimumprinciple : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ σ : (Fin d → ℤ) → ℝ, (Function.support σ).Finite → 0 ≤ σ →
    ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      ((∀ x, (zd d).divOdometerLim σ v x < ⊤) ∧
        (Function.support fun x => ((zd d).divOdometerLim σ v x).toReal).Finite ∧
        (0 ≤ fun x => ((zd d).divOdometerLim σ v x).toReal) ∧
        σ + (zd d).laplacian (fun x => ((zd d).divOdometerLim σ v x).toReal) ≤ 1 ∧
        ∀ x, 0 < ((zd d).divOdometerLim σ v x).toReal →
          σ x + (zd d).laplacian (fun y => ((zd d).divOdometerLim σ v y).toReal) x = 1) ∧
      ∀ u : (Fin d → ℤ) → ℝ, (Function.support u).Finite → 0 ≤ u → σ + (zd d).laplacian u ≤ 1 →
        (∀ x, 0 < u x → σ x + (zd d).laplacian u x = 1) → u = fun x => ((zd d).divOdometerLim σ v x).toReal

/-- `x.sampled-continuum-odometer` (65beea4 line 690): for `a ≥ 0` let `ν_a` be the function of eq.
`piecewisequadratic` (`sampledNu`), and for an integer `n ≥ 1` let `σ = 2·1_{[-n+1,n-1]} + 1_{{-n,n}}` and
`ν_{n,a}(x) = n² ν_a(x/n)` for `x ∈ ℤ` (`sampledNuScaled`). (a) `ν_{n,0}` is the divisible sandpile odometer for the
initial mass `σ`. (b) For `0 < a ≤ 1/(2n)`: `ν_{n,a} ≥ 0` and `σ + Δν_{n,a} ≤ 1`, but `ν_{n,a}(n) > 0` and
`σ(n) + Δν_{n,a}(n) = 1 - an < 1`; and `ν_{n,a}` is not the odometer. Readings: in (a) the odometer is finite and its
real value is `ν_{n,0}`, for every thorough toppling sequence; in (b) "is not the odometer" is: for every thorough
toppling sequence the real-valued odometer is not the function `ν_{n,a}`. The opening remark of the exercise about
`1_{{0}}` and `σ = 0` is commentary and is not stated. -/
def x_sampled_continuum_odometer : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ v : ℕ → (Fin 1 → ℤ), IsThorough v → ∀ x : Fin 1 → ℤ,
    (zd 1).divOdometerLim
      (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0)) v x < ⊤ ∧
    ((zd 1).divOdometerLim
      (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0)) v x).toReal
        = sampledNuScaled n 0 (x 0)) ∧
  ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ, 0 < a → a ≤ 1 / (2 * n) →
    (∀ x : Fin 1 → ℤ, 0 ≤ sampledNuScaled n a (x 0)) ∧
    (∀ x : Fin 1 → ℤ,
      (if |x 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |x 0| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) x ≤ 1) ∧
    0 < sampledNuScaled n a n ∧
    (if |(n : ℤ)| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |(n : ℤ)| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) (fun _ => (n : ℤ)) = 1 - a * n ∧
    1 - a * n < 1 ∧
    ∀ v : ℕ → (Fin 1 → ℤ), IsThorough v →
      (fun x => ((zd 1).divOdometerLim
        (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0))
          v x).toReal) ≠ fun x => sampledNuScaled n a (x 0)

end LaplacianGrowth.Book.Statement
