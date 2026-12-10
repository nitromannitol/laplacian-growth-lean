import LaplacianGrowth.Stack.Abelian
import LaplacianGrowth.Growth.IDLA.FnQuadratic
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.InnerBound
import LaplacianGrowth.Growth.IDLA.BoxShells
import LaplacianGrowth.Growth.IDLA.Trenches
import LaplacianGrowth.Growth.IDLA.CubeDeath
import LaplacianGrowth.Growth.IDLA.Hausdorff
import LaplacianGrowth.Growth.IDLA.Weak
import LaplacianGrowth.Book.Statements.IDLA

/-!
# Internal DLA (`chapter-idla-single-source.tex`, book pin `65beea4`)

Book statements of the chapter, proved from the library (`LaplacianGrowth/Stack/`, `LaplacianGrowth/Growth/IDLA/`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.abelianproperty` (book lines 84-90, proof 92-106): a complete sequence of legal moves uses each stack at least
as many times as any sequence of legal moves. Library: `Stack.odometer_le_of_isLegalSeq`. -/
theorem l_abelianproperty : Statement.l_abelianproperty :=
  fun _ _ ρ _ _ _ _ _ hc hm x => Stack.odometer_le_of_isLegalSeq ρ _ hc hm x

/-- `c.abelianproperty` (book lines 110-117, proof 119-127, Abelian Property): two complete sequences of legal moves
use each stack the same number of times and end in the same configuration. Library:
`Stack.odometer_eq_of_isCompleteSeq`, `Stack.moveList_eq_of_isCompleteSeq`. -/
theorem c_abelianproperty : Statement.c_abelianproperty := fun _ _ ρ _ _ _ _ h₁ c₁ h₂ c₂ =>
  ⟨Stack.odometer_eq_of_isCompleteSeq ρ _ h₁ c₁ h₂ c₂, by rw [Stack.moveList_eq_of_isCompleteSeq ρ _ h₁ c₁ h₂ c₂]⟩

/-- `l.idla-fn-quadratic` (book lines 179-197, proof 199-211): a solution of `Δf = 1 - n δ₀` on the ball of radius
`r - η` vanishing outside is at least `(r - |z|)²/(8d) - C`. Library: `IDLA.idla_fn_quadratic`. -/
theorem l_idla_fn_quadratic : Statement.l_idla_fn_quadratic :=
  fun _d hd _η hη => IDLA.idla_fn_quadratic hd hη

/-- `l.idla-product` (book lines 220-234, proof 236-289): the probability that the paused process from `N` particles
leaves `z` unoccupied is at most `exp(-λ(Σ_i 𝒢_B(s_i, z) - Σ_{y∈B} 𝒢_B(y, z)) + λ² L Σ_{y∈B} 𝒢_B(y, z))`. Library:
`IDLA.idla_product` (which needs only `d ≥ 1`). -/
theorem l_idla_product : Statement.l_idla_product :=
  fun _ hd N _ B z _ s _ L hL hzL _ hlam hlamL => IDLA.idla_product (by omega) N B z s hL hzL hlam hlamL

/-- `t.IDLAinner` (book lines 303-321, proof 336-410, IDLA Inner Bound): with `r = (n/ω_d)^{1/d} ≥ 4` and
`B = 𝔹_{r-2}`, the paused process from `n` particles at `0` misses a site of `𝔹_{r-ρ}` with probability at most
`C r^d exp(-c ρ³/(r ℓ(r)))`. The proof applies `l.idla-fn-quadratic` and `l.idla-product`. Library:
`IDLA.idla_inner_bound`. -/
theorem t_IDLAinner : Statement.t_IDLAinner :=
  fun _ hd => IDLA.idla_inner_bound l_idla_fn_quadratic l_idla_product hd

/-- `l.boxshells` (book lines 440-450, proof 464-530): for `y` with `y_1 = h` and `Π = {x_1 = 0}`, the walk from `y`
first hits `Π` at each `z ∈ Π ∩ 𝒬(y, h)` with probability at least `c h^{1-d}`. Library: `IDLA.boxshells`. -/
theorem l_boxshells : Statement.l_boxshells := fun d hd => IDLA.boxshells d hd

/-- `l.thetrenches` (book lines 540-553, proof 566-603): if `O` has at most `2^{-2d-4} h^d` sites in `𝒬(0, ρ + h)`,
then from every `x ∉ 𝒬(0, ρ + h)` the walk reaches `𝒬(0, ρ)` before leaving `O` with probability at most `p < 1`. The
proof applies `l.boxshells`. Library: `IDLA.thetrenches`. -/
theorem l_thetrenches : Statement.l_thetrenches := IDLA.thetrenches l_boxshells

/-- `l.cubedeath` (book lines 608-621, proof 623-717): with settled particles on `O ⊂ ℤ^d ∖ 𝒬(0, 3ρ)` and `k ≤ b ρ^d`
additional particles released from sites outside `𝒬(0, 3ρ)`, the probability that an additional particle visits
`𝒬(0, ρ)` by its settling time is at most `c₀ e^{-c₁ρ}`. The proof applies `l.thetrenches`. Library:
`IDLA.cubedeath`. -/
theorem l_cubedeath : Statement.l_cubedeath := IDLA.cubedeath l_thetrenches

/-- `t.idlaweak` (book lines 722-745, proof 757-817): for `d ≥ 2` there are positive constants `c`, `C` such that,
with `n ≥ 1` particles and `r` the radius of the ball of volume `n`, the probability that
`𝔹_{r-ρ} ⊂ A_n ⊂ 𝔹_{r+m}` fails is at most `exp(-c ρ³/(r ℓ(r))) + C (r + m)^{d-1} e^{-cm}`, for `ρ`, `m` in the
ranges of the statement. The proof applies `t.IDLAinner` and `l.cubedeath`. Library: `IDLA.idla_weak`. -/
theorem t_idlaweak : Statement.t_idlaweak := IDLA.idla_weak t_IDLAinner l_cubedeath

/-- `c.idla-hausdorff` (book lines 822-836, proof 838-866): the shape theorem for internal DLA in the Hausdorff
sense, from `t.idlaweak` by the Borel-Cantelli lemma. Library: `IDLA.idla_hausdorff`. -/
theorem c_idla_hausdorff : Statement.c_idla_hausdorff := IDLA.idla_hausdorff t_idlaweak

end LaplacianGrowth.Book
