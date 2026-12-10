import LaplacianGrowth.Growth.ExternalDLA.HighDimAncestral
import LaplacianGrowth.Growth.ExternalDLA.HighDimBudget
import LaplacianGrowth.Growth.ExternalDLA.HighDimLawler
import LaplacianGrowth.Growth.ExternalDLA.HighDimCapacity
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic
import LaplacianGrowth.Growth.ExternalDLA.HighDimKesten
import LaplacianGrowth.Growth.ExternalDLA.HighDimSkeletonPotential
import LaplacianGrowth.Book.Statements.ExternalDLAHighDim

/-!
# External DLA in dimension at least three (`chapter-external-dla.tex`, `s.external-dla-highdim`, book pin `65beea4`)

Book statements of the starred section, proved from the library (`LaplacianGrowth/Growth/ExternalDLA/HighDim*.lean`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

universe u

/-- `p.hd-harmonic` (book lines 726-742, proof 744-773): for `d ≥ 3` and a finite nonempty `K ⊂ ℤ^d`, (a) the
last-exit formula `P_y{τ_K < ∞} = 2d ∑_{x ∈ K} 𝒢(x - y) esc_K(x)` and `cap(K) ≥ 1/(2d 𝒢(0))`; (b) the hitting
distribution from `y` converges, as `|y| → ∞`, to `esc_K/cap(K)`. Library: `ExternalDLA.hd_harmonic`. -/
theorem p_hd_harmonic : Statement.p_hd_harmonic := ExternalDLA.hd_harmonic

/-- `p.hd-capacity-diameter` (book lines 817-827, proof 829-848): for `d ≥ 3`, a finite connected `K ⊂ ℤ^d` with at
least two sites has `cap(K) ≥ c diam(K)/log(diam(K) + 2)` if `d = 3` and `cap(K) ≥ c diam(K)` if `d ≥ 4`. The proof
applies `eq:hd-last-exit` of `p.hd-harmonic` and `eq:hd-green-bounds` (lines 709-714). Library:
`ExternalDLA.hd_capacity_diameter`. -/
theorem p_hd_capacity_diameter : Statement.p_hd_capacity_diameter :=
  ExternalDLA.hd_capacity_diameter ExternalDLA.hd_harmonic ExternalDLA.hd_green_bounds

/-- `l.hd-ancestral` (book lines 888-896, proof 898-909): for every growth process on `ℤ^d`, `d ≥ 3`, and `r ≥ 1`,
there is a nearest-neighbour path `v_0, …, v_r` with `|v_0|_∞ = r`, `|v_i|_∞ > r`, whose sites are added in order
between `T_r` and `T_{2r}`; and at most `C r^{d-1} (2d)^r` such paths start on the sphere. Library:
`ExternalDLA.hd_ancestral`. -/
theorem l_hd_ancestral : Statement.l_hd_ancestral.{u} := ExternalDLA.hd_ancestral

/-- `l.hd-skeleton` (book lines 1025-1035, proof 1037-1063): for `d ≥ 4` and `c_0 > 0` there are `c > 0` and `r_0`
such that, for `r ≥ r_0`, sites `x_0, …, x_r` with first coordinates `(x_i)_1 = i` and a finite `F` with
`2d ∑_i ∑_{y ∈ F} 𝒢(x_i - y) ≥ c_0 r (r + 1)`, we have `|F| ≥ c r^{(d+1)/2}`. The proof applies `eq:hd-green-bounds`
(lines 709-714). Library: `ExternalDLA.hd_skeleton`. -/
theorem l_hd_skeleton : Statement.l_hd_skeleton := ExternalDLA.hd_skeleton ExternalDLA.hd_green_bounds

/-- `p.hd-skeleton-potential` (book lines 946-957, proof 963-1019): for external DLA on `ℤ^d`, `d ≥ 4`, there are
`c_0 > 0` and `C` with `P{Ψ_{T_{2r}} < c_0 r (r + 1) | 𝓕_{T_r}} ≤ C r^{d-1} e^{-r}` for every `r ≥ 1`; consequently,
almost surely `Ψ_{T_{2r}} ≥ c_0 r (r + 1)` for all sufficiently large `r`. The proof applies `l.hd-ancestral`,
`p.hd-harmonic` and `eq:hd-green-bounds`. Library: `ExternalDLA.hd_skeleton_potential`. -/
theorem p_hd_skeleton_potential : Statement.p_hd_skeleton_potential.{u} := ExternalDLA.hd_skeleton_potential

/-- `t.hd-kesten` (book lines 1080-1084, proof 1086-1096): for external DLA on `ℤ^d`, `d ≥ 4`, there is a constant `C`
such that, almost surely, `rad(𝒳_n) ≤ C n^{2/(d+1)}` for all sufficiently large `n`. The proof applies
`p.hd-skeleton-potential`, `l.hd-skeleton` and `eq:hd-green-bounds`. Library: `ExternalDLA.hd_kesten`. -/
theorem t_hd_kesten : Statement.t_hd_kesten.{u} :=
  ExternalDLA.hd_kesten ExternalDLA.hd_green_bounds ExternalDLA.hd_skeleton_potential

/-- `l.hd-budget` (book lines 1109-1123, proof 1125-1150): for `d ≥ 3` and finite nonempty `A ⊂ E ⊂ ℤ^d`,
`cap(E) - cap(A) = ∑_{z ∈ E ∖ A} esc_E(z) P_z{τ_A = ∞} ≥ 0`, and if `E = A ∪ {z}` with `z ∉ A`, then
`1/cap(A) - 1/cap(E) ≥ ℋ_E(z)^2`. The proof applies `eq:hd-last-exit` of `p.hd-harmonic`. Library:
`ExternalDLA.hd_budget`. -/
theorem l_hd_budget : Statement.l_hd_budget := ExternalDLA.hd_budget

/-- `t.hd-lawler` (book lines 1168-1173, proof 1175-1222): for external DLA on `ℤ^3` there is a constant `C` such
that, almost surely, `rad(𝒳_n) ≤ C n^{1/2} (log n)^{1/4}` for all sufficiently large `n`. The proof applies
`l.hd-ancestral`, `l.hd-budget` (through `eq:hd-telescoping`) and `p.hd-capacity-diameter`. Library:
`ExternalDLA.hd_lawler`. -/
theorem t_hd_lawler : Statement.t_hd_lawler.{u} := ExternalDLA.hd_lawler

end LaplacianGrowth.Book
