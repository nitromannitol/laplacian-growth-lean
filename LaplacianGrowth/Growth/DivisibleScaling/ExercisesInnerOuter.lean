import LaplacianGrowth.Growth.DivisibleScaling.ExercisesInnerOuterDefs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Connected.Clopen

/-!
# Inner and outer neighbourhoods, the Hausdorff distance and the inner-outer Hausdorff metric

Exercises `x.innerouter-neighborhoods` and `x.innerouter` of `chapter-divisible-zd-scaling.tex`; the solutions are in
`chapter-solutions.tex`, lines 3138-3149 and 3151-3213 (book pin `65beea4`). The example `x.innerouter-example` is in
`ExercisesInnerOuterExample.lean`.

The formula `eq:hausdorff-distance-formula` of the solution,
`max {sup_{x ∈ K} dist(x, L), sup_{y ∈ L} dist(y, K)}`, is `hausdorffSup K L` (suprema of real numbers);
`hausdorffDistInf_eq_hausdorffSup` is the equivalence of the definition by an infimum with it. The properties of
`d_H` and `d_io` are then proved from the formula by the steps of the solution.
-/

open Metric

namespace LaplacianGrowth

/-! ### `x.innerouter-neighborhoods` -/

section Neighborhoods

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- `x.innerouter-neighborhoods` (solution lines 3142-3146): if `A` is open and `A ≠` the whole space, then
`A_r = {x : dist(x, Aᶜ) > r}`. -/
theorem innerNeighborhood_eq_infDist {A : Set X} (hA : IsOpen A) (hne : Aᶜ.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    innerNeighborhood A r = {x | r < infDist x Aᶜ} := by
  ext x
  constructor
  · rintro ⟨-, hball⟩
    obtain ⟨z, hz, hzd⟩ := hA.isClosed_compl.exists_infDist_eq_dist hne x
    show r < infDist x Aᶜ
    rw [hzd]
    by_contra hle
    exact hz (hball (mem_closedBall.2 (by rw [dist_comm]; exact not_lt.1 hle)))
  · intro hx
    have hx' : r < infDist x Aᶜ := hx
    have key : ∀ y, dist x y ≤ r → y ∈ A := by
      intro y hy
      by_contra hyA
      have hle : infDist x Aᶜ ≤ dist x y := infDist_le_dist_of_mem hyA
      linarith
    exact ⟨key x (by rw [dist_self]; exact hr),
      fun y hy => key y (by rw [dist_comm]; exact mem_closedBall.1 hy)⟩

/-- `x.innerouter-neighborhoods` (solution lines 3139-3148): if `A` is open, then `A_r` is open: it is empty if `A`
is empty, the whole space if `A` is, and otherwise it is `{dist(·, Aᶜ) > r}`, open because the distance to a fixed
set is continuous. -/
theorem isOpen_innerNeighborhood {A : Set X} (hA : IsOpen A) {r : ℝ} (hr : 0 ≤ r) :
    IsOpen (innerNeighborhood A r) := by
  rcases Set.eq_empty_or_nonempty A with he | -
  · have hsub : innerNeighborhood A r ⊆ A := innerNeighborhood_subset A r
    rw [he] at hsub
    rw [he, Set.subset_empty_iff.1 hsub]
    exact isOpen_empty
  rcases Set.eq_empty_or_nonempty Aᶜ with hc | hc
  · have hAu : A = Set.univ := Set.compl_empty_iff.1 hc
    have hall : innerNeighborhood A r = Set.univ := by
      rw [hAu]
      exact Set.eq_univ_of_forall fun x => ⟨Set.mem_univ x, Set.subset_univ _⟩
    rw [hall]
    exact isOpen_univ
  · rw [innerNeighborhood_eq_infDist hA hc hr]
    exact isOpen_lt continuous_const (continuous_infDist_pt _)

omit [ProperSpace X] in
/-- `x.innerouter-neighborhoods` (solution lines 3139-3148): `A^r` is open: it is empty if `A` is empty, and otherwise
it is `{x : dist(x, A) < r}`, open because the distance to a fixed set is continuous. -/
theorem isOpen_outerNeighborhood (A : Set X) (r : ℝ) : IsOpen (outerNeighborhood A r) := by
  rcases Set.eq_empty_or_nonempty A with he | hne
  · have hempty : outerNeighborhood A r = ∅ := by
      rw [he]
      refine Set.subset_empty_iff.1 fun x hx => ?_
      obtain ⟨z, -, hz⟩ := hx
      exact ((Set.mem_empty_iff_false z).1 hz).elim
    rw [hempty]
    exact isOpen_empty
  · have hform : outerNeighborhood A r = {x | infDist x A < r} := by
      ext x
      rw [Set.mem_setOf_eq, outerNeighborhood_eq_thickening]
      exact mem_thickening_iff_infDist_lt hne
    rw [hform]
    exact isOpen_lt (continuous_infDist_pt A) continuous_const

end Neighborhoods

/-! ### `x.innerouter`: the Hausdorff distance -/

section Hausdorff

/-- An infimum of an upper set of reals: if every element of `S` is `≥ a` and every `s > a` is in `S`, then
`inf S = a`. -/
theorem exIO_sInf_eq {S : Set ℝ} {a : ℝ} (h1 : ∀ r ∈ S, a ≤ r) (h2 : ∀ s, a < s → s ∈ S) : sInf S = a := by
  have hne : S.Nonempty := ⟨a + 1, h2 _ (by linarith)⟩
  refine le_antisymm (not_lt.1 fun hlt => ?_) (le_csInf hne h1)
  have hmem : (a + sInf S) / 2 ∈ S := h2 _ (by linarith)
  have hle : sInf S ≤ (a + sInf S) / 2 := csInf_le ⟨a, fun r hr => h1 r hr⟩ hmem
  linarith

variable {X : Type*} [PseudoMetricSpace X]

/-- The expression `eq:hausdorff-distance-formula` of the solution (lines 3153-3158):
`max {sup_{x ∈ K} dist(x, L), sup_{y ∈ L} dist(y, K)}`, with suprema of real numbers. -/
noncomputable def hausdorffSup (K L : Set X) : ℝ :=
  max (⨆ x : K, infDist (x : X) L) (⨆ y : L, infDist (y : X) K)

/-- Solution line 3160: the expression `eq:hausdorff-distance-formula` is nonnegative. -/
theorem hausdorffSup_nonneg (K L : Set X) : 0 ≤ hausdorffSup K L := by
  unfold hausdorffSup
  exact le_max_of_le_left (Real.iSup_nonneg fun _ => infDist_nonneg)

/-- Solution lines 3160-3161: the expression `eq:hausdorff-distance-formula` is symmetric in `K` and `L`. -/
theorem hausdorffSup_comm (K L : Set X) : hausdorffSup K L = hausdorffSup L K := by
  unfold hausdorffSup
  exact max_comm _ _

/-- FILL: for bounded `K` and nonempty `L`, the distances `dist(x, L)`, `x ∈ K`, are bounded above, so the supremum
in `eq:hausdorff-distance-formula` is a supremum of a bounded set of reals. -/
theorem exIO_bddAbove_infDist {K L : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty) :
    BddAbove (Set.range fun x : K => infDist (x : X) L) := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall l).1 bK
  refine ⟨r, mem_upperBounds.2 (Set.forall_mem_range.2 fun x => ?_)⟩
  exact (infDist_le_dist_of_mem hl).trans (mem_closedBall.1 (hr x.2))

/-- `dist(x, L) ≤ sup_{x ∈ K} dist(x, L)` for `x ∈ K`. -/
theorem exIO_infDist_le_iSup {K L : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty) {x : X} (hx : x ∈ K) :
    infDist x L ≤ ⨆ x : K, infDist (x : X) L :=
  le_ciSup (exIO_bddAbove_infDist bK hL) (⟨x, hx⟩ : K)

/-- `dist(x, L)` is at most the expression `eq:hausdorff-distance-formula` for `x ∈ K`. -/
theorem exIO_infDist_le_hausdorffSup {K L : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty) {x : X}
    (hx : x ∈ K) : infDist x L ≤ hausdorffSup K L := by
  unfold hausdorffSup
  exact (exIO_infDist_le_iSup bK hL hx).trans (le_max_left _ _)

/-- The expression `eq:hausdorff-distance-formula` is at most `r ≥ 0` if every `dist(x, L)`, `x ∈ K`, and every
`dist(y, K)`, `y ∈ L`, is. -/
theorem exIO_hausdorffSup_le {K L : Set X} {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ x ∈ K, infDist x L ≤ r)
    (h2 : ∀ y ∈ L, infDist y K ≤ r) : hausdorffSup K L ≤ r := by
  unfold hausdorffSup
  exact max_le (Real.iSup_le (fun x => h1 x x.2) hr) (Real.iSup_le (fun y => h2 y y.2) hr)

/-- Solution lines 3152-3158 and 3174-3175: if `K ⊆ L^r` and `L ⊆ K^r`, then `sup_{x ∈ K} dist(x, L) ≤ r` and
`sup_{y ∈ L} dist(y, K) ≤ r`. -/
theorem exIO_hausdorffSup_le_of_subset {K L : Set X} (hK : K.Nonempty) (hL : L.Nonempty) {r : ℝ} (hr : 0 < r)
    (h1 : K ⊆ outerNeighborhood L r) (h2 : L ⊆ outerNeighborhood K r) : hausdorffSup K L ≤ r := by
  rw [outerNeighborhood_eq_thickening] at h1 h2
  exact exIO_hausdorffSup_le hr.le
    (fun x hx => ((mem_thickening_iff_infDist_lt hL).1 (h1 hx)).le)
    (fun y hy => ((mem_thickening_iff_infDist_lt hK).1 (h2 hy)).le)

/-- Solution lines 3152-3158 and 3175-3176: conversely `K ⊆ L^s` whenever `s` is strictly larger than the
supremum. -/
theorem exIO_subset_outerNeighborhood {K L : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty) {s : ℝ}
    (hs : hausdorffSup K L < s) : K ⊆ outerNeighborhood L s := by
  intro x hx
  rw [outerNeighborhood_eq_thickening, mem_thickening_iff_infDist_lt hL]
  exact lt_of_le_of_lt (exIO_infDist_le_hausdorffSup bK hL hx) hs

/-- Solution lines 3152-3158 (`eq:hausdorff-distance-formula`): for nonempty bounded (in particular nonempty compact)
sets, the definition of `d_H(K, L)` by the infimum is equivalent to
`max {sup_{x ∈ K} dist(x, L), sup_{y ∈ L} dist(y, K)}`. -/
theorem hausdorffDistInf_eq_hausdorffSup {K L : Set X} (hK : K.Nonempty) (hL : L.Nonempty)
    (bK : Bornology.IsBounded K) (bL : Bornology.IsBounded L) : hausdorffDistInf K L = hausdorffSup K L := by
  unfold hausdorffDistInf
  refine exIO_sInf_eq (fun r hr => exIO_hausdorffSup_le_of_subset hK hL hr.1 hr.2.1 hr.2.2) (fun s hs => ?_)
  have hs' : hausdorffSup L K < s := by
    rw [hausdorffSup_comm]
    exact hs
  exact ⟨lt_of_le_of_lt (hausdorffSup_nonneg K L) hs, exIO_subset_outerNeighborhood bK hL hs,
    exIO_subset_outerNeighborhood bL hK hs'⟩

/-- Solution line 3160: `d_H ≥ 0`, since the expression `eq:hausdorff-distance-formula` is nonnegative. -/
theorem hausdorffDistInf_nonneg {K L : Set X} (hK : K.Nonempty) (hL : L.Nonempty)
    (bK : Bornology.IsBounded K) (bL : Bornology.IsBounded L) : 0 ≤ hausdorffDistInf K L := by
  rw [hausdorffDistInf_eq_hausdorffSup hK hL bK bL]
  exact hausdorffSup_nonneg K L

/-- Solution lines 3160-3161: `d_H` is symmetric, since the expression `eq:hausdorff-distance-formula` is. -/
theorem hausdorffDistInf_comm {K L : Set X} (hK : K.Nonempty) (hL : L.Nonempty)
    (bK : Bornology.IsBounded K) (bL : Bornology.IsBounded L) : hausdorffDistInf K L = hausdorffDistInf L K := by
  rw [hausdorffDistInf_eq_hausdorffSup hK hL bK bL, hausdorffDistInf_eq_hausdorffSup hL hK bL bK]
  exact hausdorffSup_comm K L

/-- Solution lines 3161-3162: if the expression `eq:hausdorff-distance-formula` is `0`, then `K ⊆ L`, since `L` is
closed (every `x ∈ K` has `dist(x, L) = 0`). -/
theorem exIO_subset_of_hausdorffSup_eq_zero {K L : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty)
    (cL : IsClosed L) (h0 : hausdorffSup K L = 0) : K ⊆ L := by
  intro x hx
  have h1 : infDist x L ≤ 0 := (exIO_infDist_le_hausdorffSup bK hL hx).trans h0.le
  exact (cL.mem_iff_infDist_zero hL).2 (le_antisymm h1 infDist_nonneg)

/-- Solution lines 3161-3162: if `d_H(K, L) = 0`, then `K ⊆ L` and `L ⊆ K` since both sets are closed. FILL: the
converse `d_H(K, K) = 0` (`hausdorffDistInf_self`). -/
theorem hausdorffDistInf_eq_zero_iff {Y : Type*} [MetricSpace Y] {K L : Set Y} (hK : K.Nonempty)
    (cK : IsCompact K) (hL : L.Nonempty) (cL : IsCompact L) : hausdorffDistInf K L = 0 ↔ K = L := by
  constructor
  · intro h0
    rw [hausdorffDistInf_eq_hausdorffSup hK hL cK.isBounded cL.isBounded] at h0
    have h0' : hausdorffSup L K = 0 := by
      rw [hausdorffSup_comm]
      exact h0
    exact Set.Subset.antisymm (exIO_subset_of_hausdorffSup_eq_zero cK.isBounded hL cL.isClosed h0)
      (exIO_subset_of_hausdorffSup_eq_zero cL.isBounded hK cK.isClosed h0')
  · intro h
    rw [h]
    exact hausdorffDistInf_self L

/-- Solution lines 3163-3164: for a point `x` and nonempty compact `L`, `M`,
`dist(x, M) ≤ dist(x, L) + d_H(L, M)`. FILL: take a nearest point `y` of `L` to `x`; then
`dist(x, M) ≤ dist(x, y) + dist(y, M)` and `dist(y, M) ≤ d_H(L, M)`. -/
theorem exIO_infDist_le_add {L M : Set X} (hL : L.Nonempty) (cL : IsCompact L) (hM : M.Nonempty) (x : X) :
    infDist x M ≤ infDist x L + hausdorffSup L M := by
  obtain ⟨y, hy, hxy⟩ := cL.exists_infDist_eq_dist hL x
  have h1 : infDist x M ≤ infDist y M + dist x y := infDist_le_infDist_add_dist
  have h2 : infDist y M ≤ hausdorffSup L M := exIO_infDist_le_hausdorffSup cL.isBounded hM hy
  rw [hxy]
  linarith

/-- Solution lines 3164-3169: taking the supremum over `x ∈ K`,
`sup_{x ∈ K} dist(x, M) ≤ d_H(K, L) + d_H(L, M)`. -/
theorem exIO_iSup_le_add {K L M : Set X} (bK : Bornology.IsBounded K) (hL : L.Nonempty) (cL : IsCompact L)
    (hM : M.Nonempty) : ⨆ x : K, infDist (x : X) M ≤ hausdorffSup K L + hausdorffSup L M := by
  refine Real.iSup_le (fun x => ?_) (add_nonneg (hausdorffSup_nonneg K L) (hausdorffSup_nonneg L M))
  exact (exIO_infDist_le_add hL cL hM x).trans
    (add_le_add (exIO_infDist_le_hausdorffSup bK hL x.2) le_rfl)

/-- Solution lines 3162-3171: the triangle inequality for `d_H` on nonempty compact sets: the bound on
`sup_{x ∈ K} dist(x, M)`, and the same bound with `K` and `M` interchanged for the other supremum of
`eq:hausdorff-distance-formula`. -/
theorem hausdorffDistInf_triangle {K L M : Set X} (hK : K.Nonempty) (cK : IsCompact K) (hL : L.Nonempty)
    (cL : IsCompact L) (hM : M.Nonempty) (cM : IsCompact M) :
    hausdorffDistInf K M ≤ hausdorffDistInf K L + hausdorffDistInf L M := by
  rw [hausdorffDistInf_eq_hausdorffSup hK hM cK.isBounded cM.isBounded,
    hausdorffDistInf_eq_hausdorffSup hK hL cK.isBounded cL.isBounded,
    hausdorffDistInf_eq_hausdorffSup hL hM cL.isBounded cM.isBounded]
  have h1 : ⨆ x : K, infDist (x : X) M ≤ hausdorffSup K L + hausdorffSup L M :=
    exIO_iSup_le_add cK.isBounded hL cL hM
  have h2 : ⨆ z : M, infDist (z : X) K ≤ hausdorffSup M L + hausdorffSup L K :=
    exIO_iSup_le_add cM.isBounded hL cL hK
  rw [hausdorffSup_comm M L, hausdorffSup_comm L K] at h2
  have h3 : ⨆ z : M, infDist (z : X) K ≤ hausdorffSup K L + hausdorffSup L M := by linarith
  show max (⨆ x : K, infDist (x : X) M) (⨆ z : M, infDist (z : X) K) ≤ hausdorffSup K L + hausdorffSup L M
  exact max_le h1 h3

/-- Solution lines 3176-3178: the distance to a set equals the distance to its closure, and by continuity the
supremum is unchanged when `B` is replaced by its closure:
`sup_{x ∈ closure B} dist(x, closure A) = sup_{x ∈ B} dist(x, A)`. -/
theorem exIO_iSup_closure {A B : Set X} (hA : A.Nonempty) (bB : Bornology.IsBounded B) :
    ⨆ x : closure B, infDist (x : X) (closure A) = ⨆ x : B, infDist (x : X) A := by
  refine le_antisymm (Real.iSup_le (fun x => ?_) (Real.iSup_nonneg fun _ => infDist_nonneg))
    (Real.iSup_le (fun x => ?_) (Real.iSup_nonneg fun _ => infDist_nonneg))
  · rw [infDist_closure]
    have hcl : IsClosed {y : X | infDist y A ≤ ⨆ x : B, infDist (x : X) A} :=
      isClosed_le (continuous_infDist_pt A) continuous_const
    exact closure_minimal (fun y hy => exIO_infDist_le_iSup bB hA hy) hcl x.2
  · have h : infDist (x : X) (closure A) ≤ ⨆ x : closure B, infDist (x : X) (closure A) :=
      exIO_infDist_le_iSup bB.closure hA.closure (subset_closure x.2)
    calc infDist (x : X) A = infDist (x : X) (closure A) := infDist_closure.symm
      _ ≤ _ := h

/-- Solution lines 3176-3180: the expression `eq:hausdorff-distance-formula` for `closure A`, `closure B` is the
one for `A`, `B`. -/
theorem exIO_hausdorffSup_closure {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B) :
    hausdorffSup (closure A) (closure B) = hausdorffSup A B := by
  unfold hausdorffSup
  rw [exIO_iSup_closure hB bA, exIO_iSup_closure hA bB]

end Hausdorff

/-! ### `x.innerouter`: the inner-outer Hausdorff metric -/

section InnerOuter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Solution lines 3182-3192: for `x ∈ F` outside `A_r`, `dist(x, F ∖ A) ≤ r`. If `x ∉ A` the distance is `0`; if
`x ∈ A` it is `dist(x, Aᶜ)`, because a nearest point `z` of `Aᶜ` lies in the closure of `A` (the open ball of radius
`dist(x, z)` about `x` is inside `A`), hence in `F ∖ A` (the solution's `∂A ⊂ F ∖ A`), and `dist(x, Aᶜ) ≤ r` since the
closed ball of radius `r` about `x` leaves `A`. -/
theorem exIO_infDist_diff_le {A F : Set E} (hA : IsOpen A) (hF : IsClosed F) (hAF : A ⊆ F) {x : E} (hx : x ∈ F)
    {r : ℝ} (hxr : x ∉ innerNeighborhood A r) (hr : 0 ≤ r) : infDist x (F \ A) ≤ r := by
  by_cases hxA : x ∈ A
  · have hnot : ¬ closedBall x r ⊆ A := fun h => hxr ⟨hxA, h⟩
    obtain ⟨y, hy, hyA⟩ := Set.not_subset.1 hnot
    obtain ⟨z, hzA, hz⟩ := hA.isClosed_compl.exists_infDist_eq_dist ⟨y, hyA⟩ x
    have hxy : dist x y ≤ r := by
      rw [dist_comm]
      exact mem_closedBall.1 hy
    have hzr : dist x z ≤ r := by
      have hyA' : y ∈ Aᶜ := hyA
      rw [← hz]
      exact (infDist_le_dist_of_mem hyA').trans hxy
    have hpos : dist x z ≠ 0 := by
      intro h0
      have hxz : x = z := dist_eq_zero.1 h0
      exact hzA (by rw [← hxz]; exact hxA)
    have hball : ball x (dist x z) ⊆ A := by
      intro w hw
      by_contra hwA
      have h1 : infDist x Aᶜ ≤ dist x w := infDist_le_dist_of_mem hwA
      have h2 : dist w x < dist x z := mem_ball.1 hw
      rw [hz, dist_comm x w] at h1
      linarith
    have hzcl : z ∈ closure (ball x (dist x z)) := by
      rw [closure_ball x hpos]
      exact mem_closedBall.2 (le_of_eq (dist_comm z x))
    have hzF : z ∈ F := closure_minimal (hball.trans hAF) hF hzcl
    have hzFA : z ∈ F \ A := ⟨hzF, hzA⟩
    exact (infDist_le_dist_of_mem hzFA).trans hzr
  · have hxFA : x ∈ F \ A := ⟨hx, hxA⟩
    rw [infDist_zero_of_mem hxFA]
    exact hr

omit [NormedSpace ℝ E] in
/-- Solution lines 3192-3197: if `dist(x, F ∖ A) ≤ s` for every `x ∈ F ∖ B`, then `A_s ⊆ B`: a point `x` of `A_s`
outside `B` is in `F ∖ B`, and a nearest point of the closed set `F ∖ A` would lie in the closed ball of radius `s`
about `x`, which is inside `A`. -/
theorem exIO_innerNeighborhood_subset {A B F : Set E} (hA : IsOpen A) (hF : IsClosed F) (hAF : A ⊆ F) {s : ℝ}
    (h : ∀ x ∈ F \ B, infDist x (F \ A) ≤ s) (hne : (F \ A).Nonempty) : innerNeighborhood A s ⊆ B := by
  intro x hx
  by_contra hxB
  obtain ⟨z, hz, hzd⟩ := (hF.sdiff hA).exists_infDist_eq_dist hne x
  have hzs : dist z x ≤ s := by
    rw [dist_comm, ← hzd]
    exact h x ⟨hAF hx.1, hxB⟩
  exact hz.2 (hx.2 (mem_closedBall.2 hzs))

omit [ProperSpace E] in
/-- FILL (the solution uses `d_H(F ∖ A, F ∖ B)` for nonempty sets): in a nontrivial normed space, `F ∖ A` is nonempty
for a nonempty bounded open `A` inside a closed `F`; otherwise `A = F` would be open and closed, hence the whole
space, which is not bounded. -/
theorem exIO_diff_nonempty [Nontrivial E] {A F : Set E} (hA : IsOpen A) (hne : A.Nonempty)
    (hb : Bornology.IsBounded A) (hF : IsClosed F) (hAF : A ⊆ F) : (F \ A).Nonempty := by
  by_contra hempty
  have hFA : F ⊆ A := by
    intro x hx
    by_contra hxA
    exact hempty ⟨x, hx, hxA⟩
  have hAeq : A = F := Set.Subset.antisymm hAF hFA
  have hcl : IsClosed A := by
    rw [hAeq]
    exact hF
  have huniv : A = Set.univ := IsClopen.eq_univ ⟨hcl, hA⟩ hne
  have hbu : Bornology.IsBounded (Set.univ : Set E) := by
    rw [← huniv]
    exact hb
  exact NormedSpace.unbounded_univ ℝ E hbu

/-- Solution lines 3173-3208: for nonempty bounded open `A`, `B` and a compact `F ⊇ A ∪ B` in a nontrivial space,
`d_io(A, B)` is the maximum of the expressions `eq:hausdorff-distance-formula` for `A`, `B` and for `F ∖ A`, `F ∖ B`.
An admissible `r` bounds both (`B ⊆ A^r`, `A ⊆ B^r` bound the first, lines 3174-3175; `A_r ⊆ B`, `B_r ⊆ A` bound the
second, lines 3192-3202), and every `s` larger than both is admissible (lines 3175-3176 and 3192-3202). -/
theorem exIO_innerOuterDist_eq_max [Nontrivial E] {A B F : Set E} (hA : IsOpen A) (hAne : A.Nonempty)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBne : B.Nonempty) (hBb : Bornology.IsBounded B)
    (hF : IsCompact F) (hAF : A ⊆ F) (hBF : B ⊆ F) :
    innerOuterDist A B = max (hausdorffSup A B) (hausdorffSup (F \ A) (F \ B)) := by
  have hFc : IsClosed F := hF.isClosed
  have hFA : (F \ A).Nonempty := exIO_diff_nonempty hA hAne hAb hFc hAF
  have hFB : (F \ B).Nonempty := exIO_diff_nonempty hB hBne hBb hFc hBF
  have bFA : Bornology.IsBounded (F \ A) := hF.isBounded.subset Set.sdiff_subset
  have bFB : Bornology.IsBounded (F \ B) := hF.isBounded.subset Set.sdiff_subset
  unfold innerOuterDist
  refine exIO_sInf_eq (fun r hr => ?_) (fun s hs => ?_)
  · obtain ⟨hr0, ⟨hAB, hBA'⟩, ⟨hBA, hAB'⟩⟩ := hr
    refine max_le (exIO_hausdorffSup_le_of_subset hAne hBne hr0 hAB' hBA') ?_
    refine exIO_hausdorffSup_le hr0.le (fun x hx => ?_) (fun x hx => ?_)
    · exact exIO_infDist_diff_le hB hFc hBF hx.1 (fun h => hx.2 (hBA h)) hr0.le
    · exact exIO_infDist_diff_le hA hFc hAF hx.1 (fun h => hx.2 (hAB h)) hr0.le
  · have hs1 : hausdorffSup A B < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : hausdorffSup (F \ A) (F \ B) < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hs1' : hausdorffSup B A < s := by
      rw [hausdorffSup_comm]
      exact hs1
    have hs2' : hausdorffSup (F \ B) (F \ A) < s := by
      rw [hausdorffSup_comm]
      exact hs2
    refine ⟨lt_of_le_of_lt (hausdorffSup_nonneg A B) hs1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact exIO_innerNeighborhood_subset hA hFc hAF
        (fun x hx => (exIO_infDist_le_hausdorffSup bFB hFA hx).trans hs2'.le) hFA
    · exact exIO_subset_outerNeighborhood hBb hAne hs1'
    · exact exIO_innerNeighborhood_subset hB hFc hBF
        (fun x hx => (exIO_infDist_le_hausdorffSup bFA hFB hx).trans hs2.le) hFB
    · exact exIO_subset_outerNeighborhood hAb hBne hs1

/-- `x.innerouter`, the identity (solution lines 3173-3208): for nonempty bounded open `A`, `B` and every compact `F`
containing `A ∪ B`, `d_io(A, B) = max {d_H(closure A, closure B), d_H(F ∖ A, F ∖ B)}`, by
`eq:hausdorff-distance-formula` for the two pairs of sets and the passage to the closures (lines 3176-3180). FILL: in
the space with one point all the sets are the whole space and both sides are `0`. -/
theorem innerOuterDist_eq_max {A B F : Set E} (hA : IsOpen A) (hAne : A.Nonempty)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBne : B.Nonempty) (hBb : Bornology.IsBounded B)
    (hF : IsCompact F) (hAF : A ⊆ F) (hBF : B ⊆ F) :
    innerOuterDist A B
      = max (hausdorffDistInf (closure A) (closure B)) (hausdorffDistInf (F \ A) (F \ B)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hAu : A = Set.univ := hAne.eq_univ
    have hBu : B = Set.univ := hBne.eq_univ
    rw [hAu, hBu, innerOuterDist_self, hausdorffDistInf_self, hausdorffDistInf_self, max_self]
  · have hFc : IsClosed F := hF.isClosed
    have hFA : (F \ A).Nonempty := exIO_diff_nonempty hA hAne hAb hFc hAF
    have hFB : (F \ B).Nonempty := exIO_diff_nonempty hB hBne hBb hFc hBF
    have bFA : Bornology.IsBounded (F \ A) := hF.isBounded.subset Set.sdiff_subset
    have bFB : Bornology.IsBounded (F \ B) := hF.isBounded.subset Set.sdiff_subset
    rw [hausdorffDistInf_eq_hausdorffSup hAne.closure hBne.closure hAb.closure hBb.closure,
      exIO_hausdorffSup_closure hAne hBne hAb hBb, hausdorffDistInf_eq_hausdorffSup hFA hFB bFA bFB]
    exact exIO_innerOuterDist_eq_max hA hAne hAb hB hBne hBb hF hAF hBF

omit [NormedSpace ℝ E] in
/-- Solution lines 3209-3210: three bounded sets lie in one compact set. -/
theorem exIO_exists_compact {A B C : Set E} (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B)
    (hCb : Bornology.IsBounded C) : ∃ F : Set E, IsCompact F ∧ A ⊆ F ∧ B ⊆ F ∧ C ⊆ F := by
  refine ⟨closure (A ∪ B ∪ C),
    isCompact_of_isClosed_isBounded isClosed_closure ((hAb.union hBb).union hCb).closure, ?_, ?_, ?_⟩
  · exact (Set.subset_union_left.trans Set.subset_union_left).trans subset_closure
  · exact (Set.subset_union_right.trans Set.subset_union_left).trans subset_closure
  · exact Set.subset_union_right.trans subset_closure

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- FILL (the solution does not mention it): `d_io ≥ 0`, an infimum of positive numbers. -/
theorem innerOuterDist_nonneg (A B : Set E) : 0 ≤ innerOuterDist A B :=
  Real.sInf_nonneg fun _ hr => hr.1.le

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- FILL (the solution does not mention it): `d_io` is symmetric, the definition being symmetric in `A` and `B`. -/
theorem innerOuterDist_comm (A B : Set E) : innerOuterDist A B = innerOuterDist B A := by
  unfold innerOuterDist
  congr 1
  ext r
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- Solution lines 3209-3211: for three nonempty bounded open sets, choose one compact set `F` containing all three;
the triangle inequality for `d_H` (for the closures and for the complements in `F`) and the formula give the triangle
inequality for `d_io`. FILL: the space with one point. -/
theorem innerOuterDist_triangle {A B C : Set E} (hA : IsOpen A) (hAne : A.Nonempty)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBne : B.Nonempty) (hBb : Bornology.IsBounded B)
    (hC : IsOpen C) (hCne : C.Nonempty) (hCb : Bornology.IsBounded C) :
    innerOuterDist A C ≤ innerOuterDist A B + innerOuterDist B C := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hAu : A = Set.univ := hAne.eq_univ
    have hBu : B = Set.univ := hBne.eq_univ
    have hCu : C = Set.univ := hCne.eq_univ
    rw [hAu, hBu, hCu, innerOuterDist_self]
    norm_num
  · obtain ⟨F, hF, hAF, hBF, hCF⟩ := exIO_exists_compact hAb hBb hCb
    have hFc : IsClosed F := hF.isClosed
    have cA : IsCompact (closure A) := isCompact_of_isClosed_isBounded isClosed_closure hAb.closure
    have cB : IsCompact (closure B) := isCompact_of_isClosed_isBounded isClosed_closure hBb.closure
    have cC : IsCompact (closure C) := isCompact_of_isClosed_isBounded isClosed_closure hCb.closure
    have t1 : hausdorffDistInf (closure A) (closure C)
        ≤ hausdorffDistInf (closure A) (closure B) + hausdorffDistInf (closure B) (closure C) :=
      hausdorffDistInf_triangle hAne.closure cA hBne.closure cB hCne.closure cC
    have t2 : hausdorffDistInf (F \ A) (F \ C)
        ≤ hausdorffDistInf (F \ A) (F \ B) + hausdorffDistInf (F \ B) (F \ C) :=
      hausdorffDistInf_triangle (exIO_diff_nonempty hA hAne hAb hFc hAF) (hF.diff hA)
        (exIO_diff_nonempty hB hBne hBb hFc hBF) (hF.diff hB)
        (exIO_diff_nonempty hC hCne hCb hFc hCF) (hF.diff hC)
    rw [innerOuterDist_eq_max hA hAne hAb hC hCne hCb hF hAF hCF,
      innerOuterDist_eq_max hA hAne hAb hB hBne hBb hF hAF hBF,
      innerOuterDist_eq_max hB hBne hBb hC hCne hCb hF hBF hCF]
    exact max_le (t1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (t2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Solution lines 3211-3212: if `d_io(A, B) = 0`, then by the formula `d_H(F ∖ A, F ∖ B) = 0`, so
`F ∖ A = F ∖ B` and `A = B`. FILL: the converse `d_io(A, A) = 0` (`innerOuterDist_self`) and the space with one
point. -/
theorem innerOuterDist_eq_zero_iff {A B : Set E} (hA : IsOpen A) (hAne : A.Nonempty)
    (hAb : Bornology.IsBounded A) (hB : IsOpen B) (hBne : B.Nonempty) (hBb : Bornology.IsBounded B) :
    innerOuterDist A B = 0 ↔ A = B := by
  constructor
  · intro h0
    rcases subsingleton_or_nontrivial E with hE | hE
    · rw [hAne.eq_univ, hBne.eq_univ]
    · obtain ⟨F, hF, hAF, hBF, -⟩ := exIO_exists_compact hAb hBb hBb
      have hFc : IsClosed F := hF.isClosed
      have hFA : (F \ A).Nonempty := exIO_diff_nonempty hA hAne hAb hFc hAF
      have hFB : (F \ B).Nonempty := exIO_diff_nonempty hB hBne hBb hFc hBF
      rw [innerOuterDist_eq_max hA hAne hAb hB hBne hBb hF hAF hBF] at h0
      have hle : hausdorffDistInf (F \ A) (F \ B) ≤ 0 := (le_max_right _ _).trans h0.le
      have hz : hausdorffDistInf (F \ A) (F \ B) = 0 :=
        le_antisymm hle (hausdorffDistInf_nonneg hFA hFB (hF.diff hA).isBounded (hF.diff hB).isBounded)
      have heq : F \ A = F \ B := (hausdorffDistInf_eq_zero_iff hFA (hF.diff hA) hFB (hF.diff hB)).1 hz
      ext x
      constructor
      · intro hx
        by_contra hxB
        have hmem : x ∈ F \ A := by
          rw [heq]
          exact ⟨hAF hx, hxB⟩
        exact hmem.2 hx
      · intro hx
        by_contra hxA
        have hmem : x ∈ F \ B := by
          rw [← heq]
          exact ⟨hBF hx, hxA⟩
        exact hmem.2 hx
  · intro h
    rw [h]
    exact innerOuterDist_self B

end InnerOuter

end LaplacianGrowth
