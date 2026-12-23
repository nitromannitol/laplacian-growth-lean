import LaplacianGrowth.Rotor.Aligned.Statements

/-!
# Signed stacks, the radial error and the chart

Definitions used by all parts of the proof, and the statements about signed counts of departures.
Signed counts `u : ℤ² → ℤ` are allowed to be negative; the order of the four directions is continued periodically.
-/

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-- The sites of the lattice. -/
abbrev Z2 := Fin 2 → ℤ

/-! ### Signed counts -/

/-- The four unit steps in the numbering of `zd 2`: 0 east, 1 north, 2 west, 3 south. -/
def step (d : Fin 4) : Z2 := (![![1, 0], ![0, 1], ![-1, 0], ![0, -1]] : Fin 4 → Z2) d

/-- Departures in direction `d` among the first `m` (signed): `q + [s ≥ i(d)]` for `m = 4 q + s`, `0 ≤ s < 4`, with the
order `i = 1, 2, 3, 4` of east, south, west, north. The quotient is the floor. -/
def dep (d : Fin 4) (m : ℤ) : ℤ := (m + (![3, 0, 1, 2] : Fin 4 → ℤ) d) / 4

/-- Incoming counts minus `u`. -/
def inflow (u : Z2 → ℤ) (x : Z2) : ℤ := ∑ d : Fin 4, dep d (u (x - step d)) - u x

/-- The direction of the last departure at count `m`: north, east, south, west for `m ≡ 0, 1, 2, 3 (mod 4)`. -/
def topDir (m : ℤ) : Fin 4 := (![1, 0, 3, 2] : Fin 4 → Fin 4) ⟨(m % 4).toNat, by omega⟩

/-- The site to which the top arrow at `x` points. -/
def topSite (u : Z2 → ℤ) (x : Z2) : Z2 := x + step (topDir (u x))

/-- The top arrows of `u` have no directed cycle inside `S`. -/
def AcyclicOn (u : Z2 → ℤ) (S : Set Z2) : Prop :=
  ∀ x, ¬ Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧ b = topSite u a) x x

/-- The lattice Laplacian `∑ (f (x + e) - f x)` over the four unit steps. -/
def lap (f : Z2 → ℝ) (x : Z2) : ℝ := ∑ d : Fin 4, (f (x + step d) - f x)

/-- The two positive unit steps. -/
def unitStep (i : Fin 2) : Z2 := Pi.single i 1

/-- The current `j_i(x) = N_{e_i}(u(x)) - N_{-e_i}(u(x + e_i))`. -/
def cur (u : Z2 → ℤ) (i : Fin 2) (x : Z2) : ℤ :=
  dep (![0, 1] i) (u x) - dep (![2, 3] i) (u (x + unitStep i))

/-- `b = j + ∇(u/4) - c` with `c = (1/2, -1/2)`. -/
noncomputable def errField (u : Z2 → ℤ) (i : Fin 2) (x : Z2) : ℝ :=
  cur u i x + ((u (x + unitStep i) : ℝ) / 4 - (u x : ℝ) / 4) - (![1 / 2, -1 / 2] : Fin 2 → ℝ) i

/-- The lattice divergence of an edge field. -/
def divg (F : Fin 2 → Z2 → ℝ) (x : Z2) : ℝ := ∑ i, (F i x - F i (x - unitStep i))

/-- `div j = -inflow`, the field `b` is bounded, and `Δ (u/4) = inflow + div b`. -/
def StackField : Prop :=
  ∀ u : Z2 → ℤ, (∀ x, divg (fun i x => (cur u i x : ℝ)) x = -(inflow u x : ℝ)) ∧ (∀ i x, |errField u i x| ≤ 1) ∧
    ∀ x, lap (fun y => (u y : ℝ) / 4) x = inflow u x + divg (errField u) x

/-- `lap` is the Laplacian of the library. -/
def LapEq : Prop := ∀ (f : Z2 → ℝ) (x : Z2), lap f x = (zd 2).laplacian f x

/-- Adding four departures everywhere changes neither the inflow nor the top arrows. -/
def ShiftFour : Prop :=
  ∀ (u : Z2 → ℤ) (k : ℤ), (∀ x, inflow (fun y => u y + 4 * k) x = inflow u x) ∧
    ∀ x, topSite (fun y => u y + 4 * k) x = topSite u x

/-- For the aggregate from `n` particles at the origin, `inflow v = 1_A - n δ₀`. -/
def AggregateInflow : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (v : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
    ∀ x, inflow (fun y => (v y : ℤ)) x = A.indicator (fun _ => (1 : ℤ)) x - if x = 0 then (n : ℤ) else 0

/-- For the aggregate, the top arrows of the sites that fired have no directed cycle. -/
def AggregateAcyclic : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (v : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
    AcyclicOn (fun y => (v y : ℤ)) {x | 0 < v x}

/-- **Comparison.** Two signed counts with the same inflow on a finite set `R`, the first without a cycle of top arrows
there: no nonempty `S ⊆ R` on which `u > v + 4k` has `u ≤ v + 4k` at all its outside neighbours. With `S` a component of
`{u > v + 4k}` this says that no component is contained in `R`. -/
def Comparison : Prop :=
  ∀ (R : Finset Z2) (u v : Z2 → ℤ), (∀ x ∈ R, inflow u x = inflow v x) → AcyclicOn u R → ∀ (k : ℤ) (S : Finset Z2),
    S.Nonempty → S ⊆ R → (∀ x ∈ S, v x + 4 * k < u x) →
      (∀ x ∈ S, ∀ d, x + step d ∉ S → u (x + step d) ≤ v (x + step d) + 4 * k) → False

/-! ### The lattice in the plane -/

/-- A lattice site as a point of the plane. -/
def toC (x : Z2) : ℂ := ⟨x 0, x 1⟩

/-- The bilinear interpolant of a function on the lattice. -/
noncomputable def interp (f : Z2 → ℝ) (z : ℂ) : ℝ :=
  (1 - Int.fract z.re) * (1 - Int.fract z.im) * f ![⌊z.re⌋, ⌊z.im⌋] +
    Int.fract z.re * (1 - Int.fract z.im) * f ![⌊z.re⌋ + 1, ⌊z.im⌋] +
    (1 - Int.fract z.re) * Int.fract z.im * f ![⌊z.re⌋, ⌊z.im⌋ + 1] +
    Int.fract z.re * Int.fract z.im * f ![⌊z.re⌋ + 1, ⌊z.im⌋ + 1]

/-- The radial solution `P(z) = (|z|² - r²)/4 + (r²/2) log (r/|z|)`. -/
noncomputable def radial (r : ℝ) (z : ℂ) : ℝ := (‖z‖ ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * Real.log (r / ‖z‖)

/-- The conformal chart `X(t,h) = y exp ((i t - h)/a)` at a point `y` of the circle `|y| = a`. -/
noncomputable def chart (a : ℝ) (y : ℂ) (t h : ℝ) : ℂ := y * Complex.exp ((Complex.I * t - h) / a)

/-! ### One aggregate and its radial error -/

/-- An aggregate from `n ≥ 1` particles at the origin. -/
structure Agg where
  /-- the number of particles -/
  n : ℕ
  one_le : 1 ≤ n
  /-- the occupied sites -/
  A : Set Z2
  /-- the number of departures from each site -/
  v : Z2 → ℕ
  isAgg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v

namespace Agg

variable (G : Agg)

/-- `r = √(n/π)`. -/
noncomputable def r : ℝ := Real.sqrt (G.n / Real.pi)

/-- `U = v/4`. -/
noncomputable def U (x : Z2) : ℝ := (G.v x : ℝ) / 4

/-- The radial error with a buffer of 100: the largest of `0`, of `|x| - r` over occupied sites and of `r - |x|` over
sites that never fired, plus 100. -/
noncomputable def D : ℝ :=
  100 + max 0 (max (sSup ((fun x => zdNorm x - G.r) '' G.A)) (G.r - sInf (zdNorm '' {x | G.v x = 0})))

/-- The radius of the inner circle, `a = r - 2 D`. -/
noncomputable def a : ℝ := G.r - 2 * G.D

/-- `w(t,h) = (I U - P)(X(t,h))` in the chart at `y`. -/
noncomputable def w (y : ℂ) (t h : ℝ) : ℝ := interp G.U (chart G.a y t h) - radial G.r (chart G.a y t h)

/-- The slope `A(t,h) = w(t,h)/h`; at `t = 0` it is `A_y(h)`. -/
noncomputable def slope (y : ℂ) (t h : ℝ) : ℝ := G.w y t h / h

end Agg

/-! ### How nearly a direction is rational -/

/-- `ν νᵀ v`, the projection of `v` to the unit vector `ν`. -/
noncomputable def proj (ν : ℂ) (v : ℂ) : ℂ := ((starRingEnd ℂ ν * v).re : ℂ) * ν

/-- The distance to `ℤ²`. -/
noncomputable def distZ (z : ℂ) : ℝ := ⨅ k : Z2, ‖z - toC k‖

/-- `N(s) = s²/r + min over v ≠ 0 of |v| + s ‖ν νᵀ v‖_{ℤ²}`. -/
noncomputable def cost (r : ℝ) (ν : ℂ) (s : ℝ) : ℝ :=
  s ^ 2 / r + ⨅ v : {v : Z2 // v ≠ 0}, (zdNorm v.1 + s * distZ (proj ν (toC v.1)))

/-- `min (N(s), s/D^k, r/s)`; `k = 2` in the one-scale estimates and `k = 6` in the comparison over many scales. -/
noncomputable def gain (k : ℕ) (r D : ℝ) (ν : ℂ) (s : ℝ) : ℝ := min (cost r ν s) (min (s / D ^ k) (r / s))

end AlignedRotor
