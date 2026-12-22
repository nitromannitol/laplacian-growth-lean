/-
Point sources with no partially filled sites: the definitions, and the claims in the form that the library proves.

The graph is `zd d`, the lattice with `2d` neighbors; `(zd d).laplacian f x = ∑ over neighbors y of (f y - f x)`;
`divOdometerLim σ v x ∈ [0, ∞]` is the limit odometer of the toppling sequence `v`, the mass that `x` sends to EACH
neighbor; `divFinal σ v = σ + Δ (odometer).toReal`; `IsThorough v` says that every vertex occurs infinitely often.
-/
import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Lattice.Basic

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph

variable (d : ℕ)

abbrev Site := Fin d → ℤ

/-- Mass `m` at the origin and zero elsewhere. -/
noncomputable def source (m : ℝ) : Site d → ℝ := Pi.single 0 m

/-- The final masses along the toppling sequence `v`. -/
noncomputable def finalMass (m : ℝ) (v : ℕ → Site d) : Site d → ℝ := (zd d).divFinal (source d m) v

/-- `u(x)`, the total mass sent by `x` to each neighbor. -/
noncomputable def odom (m : ℝ) (v : ℕ → Site d) (x : Site d) : ℝ := ((zd d).divOdometerLim (source d m) v x).toReal

/-- Partially filled: `0 < σ_∞(x) < 1`. -/
def partialSites (m : ℝ) (v : ℕ → Site d) : Set (Site d) := {x | 0 < finalMass d m v x ∧ finalMass d m v x < 1}

/-! ## Non-vacuity and stabilization -/

/-- There is a thorough toppling sequence, so the statements below are not empty. -/
def ThoroughExists : Prop := 1 ≤ d → ∃ v : ℕ → Site d, IsThorough v

/-- The odometer is finite and finitely supported. Needed because `odom` reads `∞` as `0`. -/
def Stabilizes : Prop :=
  1 ≤ d → ∀ m : ℝ, ∀ v : ℕ → Site d, IsThorough v →
    (∀ x, (zd d).divOdometerLim (source d m) v x < ⊤) ∧ {x | 0 < odom d m v x}.Finite

/-! ## The theorem -/

/-- No site is partially filled exactly for the two exceptional masses. The mass `m` is any positive real.
It holds for
every toppling sequence in which each site occurs infinitely often. -/
def Classification : Prop :=
  2 ≤ d → ∀ m : ℝ, 0 < m → ∀ v : ℕ → Site d, IsThorough v →
    ((∀ x, finalMass d m v x = 0 ∨ finalMass d m v x = 1) ↔ m = 1 ∨ m = 2 * d + 1)

/-- A lower bound for the number of partially filled sites above the larger exceptional mass. Finiteness is stated too, because `Set.ncard`
of an infinite set is `0`. -/
def AtLeast : Prop :=
  2 ≤ d → ∀ m : ℝ, 2 * d + 1 < m → ∀ v : ℕ → Site d, IsThorough v →
    (partialSites d m v).Finite ∧ 2 * d ≤ (partialSites d m v).ncard

/-- The lower bound is attained. -/
def Equality : Prop :=
  2 ≤ d → ∀ v : ℕ → Site d, IsThorough v → (partialSites d (2 * d ^ 2 + d + 1) v).ncard = 2 * d

/-! ## The small masses, and the case of equality in full -/

/-- For `m < 2d+1`, `m ≠ 1`, there is a partially filled site. -/
def SmallMass : Prop :=
  2 ≤ d → ∀ m : ℝ, 0 < m → m < 2 * d + 1 → m ≠ 1 → ∀ v : ℕ → Site d, IsThorough v → (partialSites d m v).Nonempty

/-- The partially filled sites at `m = 2d²+d+1` are exactly `±2 e_i`. Implies `Equality`. -/
def EqualitySites : Prop :=
  2 ≤ d → ∀ v : ℕ → Site d, IsThorough v →
    partialSites d (2 * d ^ 2 + d + 1) v = {x | ∃ i : Fin d, x = Pi.single i 2 ∨ x = Pi.single i (-2)}

/-- At `m = 2d²+d+1` the odometer is `(d+1) δ_0 + ½ 1_N`, `N` the neighbors of `0`. -/
def EqualityOdometer : Prop :=
  2 ≤ d → ∀ v : ℕ → Site d, IsThorough v → ∀ x : Site d,
    odom d (2 * d ^ 2 + d + 1) v x =
      if x = 0 then (d : ℝ) + 1 else if ∃ i : Fin d, x = Pi.single i 1 ∨ x = Pi.single i (-1) then 1 / 2 else 0

/-! ## The principal step -/

/-- Choose `x` in `T = {u > 0}` with `s·x_i` largest and then `x_j` largest (`j ≠ i`, `s = ±1`). Then `x + s e_i` is
partially filled. -/
def ExtremalSite : Prop :=
  2 ≤ d → ∀ m : ℝ, 2 * d + 1 < m → ∀ v : ℕ → Site d, IsThorough v →
    ∀ (i j : Fin d), i ≠ j → ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ x : Site d, 0 < odom d m v x →
      (∀ y, 0 < odom d m v y → s * y i ≤ s * x i) →
      (∀ y, 0 < odom d m v y → s * y i = s * x i → y j ≤ x j) →
      x + Pi.single i s ∈ partialSites d m v

end LaplacianGrowth.PartialSites
