import LaplacianGrowth.Divisible.PartialSites.Defs

/-!
# Statements: the exercise `x.no-partial-sites-new` of `chapter-divisible-zd-scaling.tex`

Proposed addition of December 2026. Point sources with no partially filled sites, in the setting of
`x.supportofdivisiblesandpile`: `ℤ^d` with the lattice digraph `zd d`, mass `m` at the origin, and every thorough toppling
sequence `v`. `source`, `finalMass`, `odom` (the odometer `u_∞` as a real number) and `partialSites` are defined in
`LaplacianGrowth/Divisible/PartialSites/Defs.lean`. One `Prop` per claim; the last two are checks.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph PartialSites

/-- `x.no-partial-sites-new` (a), first claim, with its converse: for `d ≥ 2` and `m > 0`, every final mass of the point source
divisible sandpile is `0` or `1` exactly when `m = 1` or `m = 2d+1`.

(reading: the converse is more than part (a) asks; it follows from (b).) -/
def x_no_partial_sites_new_a : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ m : ℝ, 0 < m → ∀ v : ℕ → Site d, IsThorough v →
      ((∀ x, finalMass d m v x = 0 ∨ finalMass d m v x = 1) ↔ m = 1 ∨ m = 2 * d + 1)

/-- `x.no-partial-sites-new` (a), second claim: if `0 < m < 2d+1` and `m ≠ 1`, some site is partially filled. -/
def x_no_partial_sites_new_a_small : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ m : ℝ, 0 < m → m < 2 * d + 1 → m ≠ 1 → ∀ v : ℕ → Site d, IsThorough v → (partialSites d m v).Nonempty

/-- `x.no-partial-sites-new` (b), the extremal site: for `m > 2d+1`, among the sites with positive odometer take one with the
largest `s x_i` and then the largest `x_j`; the next site `x + s e_i` is partially filled.

(reading: any two coordinates `i ≠ j` and either sign `s`; part (b) is the case of the first two coordinates and `s = 1`.) -/
def x_no_partial_sites_new_b : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ m : ℝ, 2 * d + 1 < m → ∀ v : ℕ → Site d, IsThorough v →
      ∀ (i j : Fin d), i ≠ j → ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ x : Site d, 0 < odom d m v x →
        (∀ y, 0 < odom d m v y → s * y i ≤ s * x i) →
        (∀ y, 0 < odom d m v y → s * y i = s * x i → y j ≤ x j) →
        x + Pi.single i s ∈ partialSites d m v

/-- `x.no-partial-sites-new` (b), the conclusion: for `m > 2d+1` there are at least `2d` partially filled sites.

(reading: finiteness is stated too, because `Set.ncard` of an infinite set is `0`.) -/
def x_no_partial_sites_new_b_count : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ m : ℝ, 2 * d + 1 < m → ∀ v : ℕ → Site d, IsThorough v →
      (partialSites d m v).Finite ∧ 2 * d ≤ (partialSites d m v).ncard

/-- `x.no-partial-sites-new` (c): for `m = 2d²+d+1` the partially filled sites are exactly the `2d` sites `±2 e_i`. -/
def x_no_partial_sites_new_c : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ v : ℕ → Site d, IsThorough v →
      partialSites d (2 * d ^ 2 + d + 1) v = {x | ∃ i : Fin d, x = Pi.single i 2 ∨ x = Pi.single i (-2)}

/-- `x.no-partial-sites-new` (c), the number: for `m = 2d²+d+1` there are exactly `2d` partially filled sites. -/
def x_no_partial_sites_new_c_count : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ v : ℕ → Site d, IsThorough v → (partialSites d (2 * d ^ 2 + d + 1) v).ncard = 2 * d

/-- `x.no-partial-sites-new` (c), the odometer at `m = 2d²+d+1`: `d+1` at the origin, `1/2` at its neighbors, `0` elsewhere. -/
def x_no_partial_sites_new_c_odometer : Prop :=
  ∀ d : ℕ,
    2 ≤ d → ∀ v : ℕ → Site d, IsThorough v → ∀ x : Site d,
      odom d (2 * d ^ 2 + d + 1) v x =
        if x = 0 then (d : ℝ) + 1 else if ∃ i : Fin d, x = Pi.single i 1 ∨ x = Pi.single i (-1) then 1 / 2 else 0

/-- Check for `x.no-partial-sites-new`: thorough toppling sequences exist, so the parts are not empty. -/
def x_no_partial_sites_new_sequences : Prop :=
  ∀ d : ℕ,
    1 ≤ d → ∃ v : ℕ → Site d, IsThorough v

/-- Check for `x.no-partial-sites-new`: the point source stabilizes, with a finitely supported odometer. The parts use
`odom`, which would read an infinite value as `0`. -/
def x_no_partial_sites_new_finite : Prop :=
  ∀ d : ℕ,
    1 ≤ d → ∀ m : ℝ, ∀ v : ℕ → Site d, IsThorough v →
      (∀ x, (zd d).divOdometerLim (source d m) v x < ⊤) ∧ {x | 0 < odom d m v x}.Finite

end LaplacianGrowth.Book.Statement
