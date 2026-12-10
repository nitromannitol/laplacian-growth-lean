import LaplacianGrowth.Growth.DivisibleScaling.ExercisesInnerOuterDefs
import LaplacianGrowth.Potential.GreenZd

/-!
# Statements: exercises of `chapter-divisible-zd-scaling.tex` on inner and outer neighbourhoods

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers refer to `chapter-divisible-zd-scaling.tex` at
that pin. Readings common to the three statements: `ℝ^d` is `EucSpace d`; `A_r` is `innerNeighborhood A r`, `A^r` is
`outerNeighborhood A r`, `d_H` is `hausdorffDistInf` and `d_io` is `innerOuterDist`, the definitions of
`LaplacianGrowth/Growth/DivisibleScaling/ExercisesInnerOuterDefs.lean`, which are the displays of the book (the infima
are infima of sets of real numbers); "bounded" is `Bornology.IsBounded`, `\overline A` is `closure A`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.innerouter-neighborhoods` (65beea4 line 847): for `r > 0` and `A ⊂ ℝ^d` open, the inner `r`-neighborhood `A_r`
and the outer `r`-neighborhood `A^r` are open. -/
def x_innerouter_neighborhoods : Prop :=
  ∀ (d : ℕ) (A : Set (EucSpace d)) (r : ℝ), 0 < r → IsOpen A →
    IsOpen (innerNeighborhood A r) ∧ IsOpen (outerNeighborhood A r)

/-- `x.innerouter` (65beea4 line 874). (1) `d_H` is a metric on the nonempty compact sets of `ℝ^d`: `d_H ≥ 0`,
`d_H(K, L) = d_H(L, K)`, `d_H(K, L) = 0` iff `K = L`, and the triangle inequality. (2) For nonempty bounded open sets
`A`, `B` and every compact set `F` containing `A ∪ B`,
`d_io(A, B) = max {d_H(closure A, closure B), d_H(F ∖ A, F ∖ B)}`. (3) `d_io` is a metric on the nonempty bounded open
sets of `ℝ^d` (the same four properties). "Is a metric" is read as these four properties on the stated class of sets;
the values are real numbers by definition. -/
def x_innerouter : Prop :=
  ∀ d : ℕ,
    (∀ K L : Set (EucSpace d), K.Nonempty → IsCompact K → L.Nonempty → IsCompact L →
      0 ≤ hausdorffDistInf K L ∧ hausdorffDistInf K L = hausdorffDistInf L K ∧
        (hausdorffDistInf K L = 0 ↔ K = L)) ∧
    (∀ K L M : Set (EucSpace d), K.Nonempty → IsCompact K → L.Nonempty → IsCompact L → M.Nonempty → IsCompact M →
      hausdorffDistInf K M ≤ hausdorffDistInf K L + hausdorffDistInf L M) ∧
    (∀ A B F : Set (EucSpace d), A.Nonempty → Bornology.IsBounded A → IsOpen A →
      B.Nonempty → Bornology.IsBounded B → IsOpen B → IsCompact F → A ∪ B ⊆ F →
      innerOuterDist A B = max (hausdorffDistInf (closure A) (closure B)) (hausdorffDistInf (F \ A) (F \ B))) ∧
    (∀ A B : Set (EucSpace d), A.Nonempty → Bornology.IsBounded A → IsOpen A →
      B.Nonempty → Bornology.IsBounded B → IsOpen B →
      0 ≤ innerOuterDist A B ∧ innerOuterDist A B = innerOuterDist B A ∧ (innerOuterDist A B = 0 ↔ A = B)) ∧
    (∀ A B C : Set (EucSpace d), A.Nonempty → Bornology.IsBounded A → IsOpen A →
      B.Nonempty → Bornology.IsBounded B → IsOpen B → C.Nonempty → Bornology.IsBounded C → IsOpen C →
      innerOuterDist A C ≤ innerOuterDist A B + innerOuterDist B C)

/-- `x.innerouter-example` (65beea4 line 903): in every dimension `d ≥ 1` there are nonempty bounded open sets
`A, B ⊂ ℝ^d` with `d_H(closure A, closure B) = 0` and `d_io(A, B) = 1`. (The exercise says "find"; it is read as the
existence of such sets, in every dimension `d ≥ 1`, where the sets of the solution live; in `ℝ^0` the only nonempty
set is the whole space and there is no such pair.) -/
def x_innerouter_example : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ A B : Set (EucSpace d),
    A.Nonempty ∧ Bornology.IsBounded A ∧ IsOpen A ∧ B.Nonempty ∧ Bornology.IsBounded B ∧ IsOpen B ∧
      hausdorffDistInf (closure A) (closure B) = 0 ∧ innerOuterDist A B = 1

end LaplacianGrowth.Book.Statement
