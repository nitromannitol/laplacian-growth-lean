import LaplacianGrowth.Growth.ExternalDLA.LogError
import LaplacianGrowth.Growth.ExternalDLA.DiameterBound
import LaplacianGrowth.Growth.ExternalDLA.Beurling
import LaplacianGrowth.Growth.ExternalDLA.Existence
import LaplacianGrowth.Growth.ExternalDLA.Radius
import LaplacianGrowth.Growth.ExternalDLA.Sharpness
import LaplacianGrowth.Book.Statements.ExternalDLA

/-!
# External DLA (`chapter-external-dla.tex`, book pin `65beea4`)

Book statements of the chapter, proved from the library (`LaplacianGrowth/Growth/ExternalDLA/`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

universe u

/-- `l.arcsine-log-error` (book lines 308-317, proof 319-336): the arcsine law of `[0, n]` integrates
`log(1 + 1/|s - t|)` to at most `4/√n`. Library: `ExternalDLA.arcsine_log_error`. -/
theorem l_arcsine_log_error : Statement.l_arcsine_log_error :=
  fun _n hn s => ExternalDLA.arcsine_log_error hn s

/-- `l.kernel-log-error` (book lines 341-354, proof 356-365): the potential kernel against `log r / (2π) + κ` with an
error `C₁ log(1 + 1/r)`. Library: `ExternalDLA.kernel_log_error`. -/
theorem l_kernel_log_error : Statement.l_kernel_log_error :=
  ExternalDLA.kernel_log_error

/-- `p.dla-diameter-from-boundary-bound` (book lines 151-172, proof 178-247): for a growth process whose attachment
probabilities given `𝓕_n` are at most `J (1 + rad(X_n))^(-β)`, the cluster `X_n` leaves the ball of radius
`R ≥ C₀ n^(1/(1+β))` with probability at most `C exp(-cR)`. Library: `ExternalDLA.dla_diameter_from_boundary_bound`. -/
theorem p_dla_diameter_from_boundary_bound : Statement.p_dla_diameter_from_boundary_bound.{u} :=
  fun _ _ _ hβ _ hJ => ExternalDLA.dla_diameter_from_boundary_bound hβ hJ

/-- `t.beurling` (book lines 370-382, proof 388-439, Beurling's estimate): if a finite set `K ∋ x`
contains, for every integer `1 ≤ j ≤ n`, a point at distance in `[j - 1, j)` from `x`, then its harmonic measure from
infinity at `x` is at most `C/√n`. Library: `ExternalDLA.beurling`. -/
theorem t_beurling : Statement.t_beurling :=
  ExternalDLA.beurling

/-- `c.beurling-connected` (book lines 458-468, proof 470-482): for a finite connected set `K ∋ x`, the external
harmonic measure at `x` is at most `C (1 + diam K)^(-1/2)`. Library: `ExternalDLA.beurling_connected`. -/
theorem c_beurling_connected : Statement.c_beurling_connected :=
  ExternalDLA.beurling_connected

/-- `d.external-dla` (book lines 132-145): planar external DLA exists, and any two
processes have the same finite-dimensional laws. The book defines the process by its transition laws; existence is by
Ionescu-Tulcea. Library: `ExternalDLA.external_dla_exists_unique`. -/
theorem d_external_dla : Statement.d_external_dla.{u} :=
  ExternalDLA.external_dla_exists_unique

/-- `t.external-dla-radius` (book lines 631-641, proof 643-660): planar external DLA leaves the ball of radius
`R ≥ C₀ n^(2/3)` with probability at most `C exp(-cR)`, with the constants chosen before the process (the reading of the statement).
The proof is the book's: `eq:dla-attachment-bound` from `c.beurling-connected`, then
`p.dla-diameter-from-boundary-bound` with `β = 1/2`. Library: `ExternalDLA.external_dla_radius`. -/
theorem t_external_dla_radius : Statement.t_external_dla_radius.{u} :=
  ExternalDLA.external_dla_radius c_beurling_connected p_dla_diameter_from_boundary_bound

/-- `p.horizontal-beurling-sharpness` (book lines 493-507, proof 509-564): for the horizontal segment `𝒥_n`, the harmonic
measure from infinity at either end is between `c/√n` and `C/√n`, so the exponent of `t.beurling` is sharp. Library:
`ExternalDLA.horizontal_beurling_sharpness`. -/
theorem p_horizontal_beurling_sharpness : Statement.p_horizontal_beurling_sharpness :=
  ExternalDLA.horizontal_beurling_sharpness

end LaplacianGrowth.Book
