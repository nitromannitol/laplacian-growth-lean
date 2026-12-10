import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Int.GCD

/-!
# The lattice `Λ = ℤ x_1 + ⋯ + ℤ x_d` meets every coordinate hyperplane near the axis (`x.exploding.sandpile.det.condition`)

`chapter-solutions.tex` (pin `65beea4`), lines 4408-4417, the first paragraph of the solution: with `M = |det(x_{ij})|`,
which is positive since the `x_i` are linearly independent (`det_ne_zero`), Bézout's identity gives a vector of `Λ`
whose `j`-th coordinate is one (`exists_coord_one`), the adjugate identity gives `M 𝐞_k ∈ Λ` (`natAbs_det_smul_mem`),
and together they give, in every coordinate hyperplane `{x_j = r}`, a point of `Λ` whose other coordinates have
absolute value at most `M/2` (`exists_mem_hyperplane`).
-/

namespace LaplacianGrowth

namespace ExplosiveLattice

variable {d : ℕ}

/-- Solution line 4409: `det(x_{ij}) ≠ 0`, since the vectors `x_1, …, x_d` are linearly independent. -/
theorem det_ne_zero (x : Fin d → Fin d → ℤ) (hx : LinearIndependent ℤ x) : (Matrix.of x).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := Matrix.of x)).2 h
  apply hv0
  have hsum : ∑ i, v i • x i = 0 := by
    funext j
    have := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact this
  funext i
  exact Fintype.linearIndependent_iff.1 hx v hsum i

/-- Solution lines 4410-4412 (FILL: the book cites Bézout's identity; here it is proved for a finite family, by
induction from the two-term case): the gcd is an integer combination. -/
theorem exists_sum_mul_eq_gcd {ι : Type*} [DecidableEq ι] (f : ι → ℤ) (s : Finset ι) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * f i = s.gcd f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨Function.update (fun i => Int.gcdB (f b) (s.gcd f) * c i) b (Int.gcdA (f b) (s.gcd f)), ?_⟩
    rw [Finset.sum_insert hb, Finset.gcd_insert, Function.update_self]
    have h : ∑ i ∈ s, Function.update (fun i => Int.gcdB (f b) (s.gcd f) * c i) b (Int.gcdA (f b) (s.gcd f)) i * f i =
        Int.gcdB (f b) (s.gcd f) * ∑ i ∈ s, c i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (fun h => hb (h ▸ hi) : i ≠ b)]
      ring
    rw [h, hc, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
    ring

/-- The lattice `Λ = ℤ x_1 + ⋯ + ℤ x_d` contains every integer combination of the `x_i`. -/
theorem sum_smul_mem (x : Fin d → Fin d → ℤ) (c : Fin d → ℤ) :
    ∑ i, c i • x i ∈ AddSubgroup.closure (Set.range x) :=
  AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

/-- Solution lines 4410-4411: by Bézout's identity there is a vector of `Λ` whose `j`-th coordinate is one. -/
theorem exists_coord_one (x : Fin d → Fin d → ℤ) (hgcd : ∀ j : Fin d, Finset.univ.gcd (fun i => x i j) = 1)
    (j : Fin d) : ∃ w ∈ AddSubgroup.closure (Set.range x), w j = 1 := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_gcd (fun i => x i j) Finset.univ
  have hc' : ∑ i, c i * x i j = 1 := by rw [← hgcd j]; exact hc
  refine ⟨∑ i, c i • x i, sum_smul_mem x c, ?_⟩
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hc'

/-- Solution lines 4411-4412: by the adjugate identity `adj(X) X = det(X) I`, the vector `det(X) 𝐞_k` lies in `Λ`. -/
theorem det_smul_mem (x : Fin d → Fin d → ℤ) (k : Fin d) :
    (Matrix.of x).det • (Pi.single k 1 : Fin d → ℤ) ∈ AddSubgroup.closure (Set.range x) := by
  have h : (Matrix.of x).det • (Pi.single k 1 : Fin d → ℤ) = ∑ i, (Matrix.of x).adjugate k i • x i := by
    funext l
    have := congrFun (congrFun (Matrix.adjugate_mul (Matrix.of x)) k) l
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [this]
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl, Ne.symm hl]
  rw [h]
  exact sum_smul_mem x _

/-- Solution lines 4411-4412, with `M = |det(x_{ij})|`: `M 𝐞_k ∈ Λ`. -/
theorem natAbs_det_smul_mem (x : Fin d → Fin d → ℤ) (k : Fin d) :
    ((Matrix.of x).det.natAbs : ℤ) • (Pi.single k 1 : Fin d → ℤ) ∈ AddSubgroup.closure (Set.range x) := by
  rcases Int.natAbs_eq (Matrix.of x).det with h | h
  · rw [← h]; exact det_smul_mem x k
  · have : ((Matrix.of x).det.natAbs : ℤ) = -(Matrix.of x).det := by omega
    rw [this, neg_smul]
    exact AddSubgroup.neg_mem _ (det_smul_mem x k)

/-- Reduction modulo `N > 0` into `[-N/2, N/2]`: for every integer `a` there is `q` with `2 |a - q N| ≤ N`. -/
theorem exists_near_multiple (a : ℤ) {N : ℤ} (hN : 0 < N) : ∃ q : ℤ, 2 * |a - q * N| ≤ N := by
  refine ⟨(2 * a + N) / (2 * N), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * a + N) (2 * N)
  have h2 := Int.emod_nonneg (2 * a + N) (by omega : 2 * N ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * a + N) (by omega : 0 < 2 * N)
  set q := (2 * a + N) / (2 * N)
  set r := (2 * a + N) % (2 * N)
  have e : 2 * (a - q * N) = r - N := by linarith
  rcases abs_cases (a - q * N) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-- Solution lines 4413-4417: every coordinate hyperplane `{x_j = r}` contains a point of `Λ` whose remaining coordinates
have absolute value at most `M/2`: multiply a vector with `j`-th coordinate one by `r` and add multiples of `M 𝐞_k` for
`k ≠ j`. -/
theorem exists_mem_hyperplane (x : Fin d → Fin d → ℤ) (hx : LinearIndependent ℤ x)
    (hgcd : ∀ j : Fin d, Finset.univ.gcd (fun i => x i j) = 1) (j : Fin d) (r : ℤ) :
    ∃ y ∈ AddSubgroup.closure (Set.range x), y j = r ∧
      ∀ k, k ≠ j → 2 * |y k| ≤ ((Matrix.of x).det.natAbs : ℤ) := by
  set N : ℤ := ((Matrix.of x).det.natAbs : ℤ) with hNdef
  have hN : 0 < N := by
    have := det_ne_zero x hx
    rw [hNdef]
    exact_mod_cast Int.natAbs_pos.2 this
  obtain ⟨w, hwΛ, hwj⟩ := exists_coord_one x hgcd j
  choose q hq using fun k : Fin d => exists_near_multiple (r * w k) hN
  set s : Fin d → ℤ := fun k => if k = j then 0 else -q k with hs
  set y : Fin d → ℤ := r • w + ∑ k, s k • (N • (Pi.single k 1 : Fin d → ℤ)) with hy
  have hcoord : ∀ m, y m = r * w m + s m * N := by
    intro m
    rw [hy, Pi.add_apply, Finset.sum_apply]
    simp [Pi.single_apply]
  refine ⟨y, ?_, ?_, fun k hk => ?_⟩
  · refine AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hwΛ r) ?_
    exact AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ (natAbs_det_smul_mem x k) _
  · rw [hcoord, hwj]
    simp [hs]
  · rw [hcoord]
    have : s k = -q k := by simp [hs, hk]
    rw [this]
    have h := hq k
    rwa [show r * w k + -q k * N = r * w k - q k * N by ring]

end ExplosiveLattice

end LaplacianGrowth
