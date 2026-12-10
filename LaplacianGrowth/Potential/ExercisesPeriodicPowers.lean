import LaplacianGrowth.Potential.PolynomialDimension
import LaplacianGrowth.Potential.ExercisesPeriodicFiniteGraph
import LaplacianGrowth.Potential.ExercisesPeriodicPowersDefs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# `x.powersofz`: `1`, `Ξ(Re (x + iy)^k)` and `Ξ(Im (x + iy)^k)`, `k ≥ 1`, form a basis of the discrete harmonic polynomials on `ℤ²`

`chapter-discrete-potential-theory.tex` (65beea4), line 3185; solution `chapter-solutions.tex`, lines 2546-2555:
* by `l.discretepolynomial` (a), every polynomial in the list is discrete harmonic (`zXiFam_harmonic`; FILL: `Re (x + iy)^k` and `Im (x + iy)^k` are harmonic,
  `mvLaplacian_zPowRe`, `mvLaplacian_zPowIm`);
* by part (b) of that lemma, for each `k ≥ 1` the highest-degree homogeneous terms of the two polynomials are the real and imaginary parts of `(x + iy)^k`
  (`homogeneousComponent_discXi`), so the list is linearly independent over `ℝ`: look at the highest degree in a linear relation (`zXi_relation`);
* for degree at most `n` the list has `2n + 1` elements, and by `l.dimension` the space of discrete harmonic polynomials on `ℤ²` of degree at most `n` has
  dimension `2n + 1`, so they form a basis (`span_zXiFam_level`).
-/

namespace LaplacianGrowth.ExercisesPeriodic

open MvPolynomial LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.DiscretePolynomial LaplacianGrowth.PolynomialDimension

/-! ### The polynomials `Re (x + iy)^k` and `Im (x + iy)^k` -/

theorem zPowRe_one : zPowRe (0 + 1) = X 0 := by
  rw [zPowRe_succ, zPowRe_zero, zPowIm_zero, mul_one, mul_zero, sub_zero]

theorem zPowIm_one : zPowIm (0 + 1) = X 1 := by
  rw [zPowIm_succ, zPowRe_zero, zPowIm_zero, mul_one, mul_zero, zero_add]

/-- The derivatives of `(x + iy)^{k+1}`: `∂_x z^{k+1} = (k + 1) z^k` and `∂_y z^{k+1} = i (k + 1) z^k`, in real and imaginary parts. -/
theorem pderiv_zPow_succ (k : ℕ) :
    pderiv 0 (zPowRe (k + 1)) = ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * zPowRe k ∧
      pderiv 0 (zPowIm (k + 1)) = ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * zPowIm k ∧
      pderiv 1 (zPowRe (k + 1)) = -(((k + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * zPowIm k) ∧
      pderiv 1 (zPowIm (k + 1)) = ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * zPowRe k := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  induction k with
  | zero =>
    rw [zPowRe_one, zPowIm_one, zPowRe_zero, zPowIm_zero]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pderiv_X_of_ne h01, pderiv_X_of_ne h01.symm]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [zPowRe_succ (k + 1)]
      simp only [map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne h01.symm, h1, h2]
      simp only [zPowRe_succ k, zPowIm_succ k]
      push_cast
      ring
    · rw [zPowIm_succ (k + 1)]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne h01.symm, h1, h2]
      simp only [zPowRe_succ k, zPowIm_succ k]
      push_cast
      ring
    · rw [zPowRe_succ (k + 1)]
      simp only [map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne h01, h3, h4]
      simp only [zPowRe_succ k, zPowIm_succ k]
      push_cast
      ring
    · rw [zPowIm_succ (k + 1)]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne h01, h3, h4]
      simp only [zPowRe_succ k, zPowIm_succ k]
      push_cast
      ring

/-- The derivatives of `(x + iy)^k` for every `k ≥ 0` (for `k = 0` both sides are zero). -/
theorem pderiv_zPow (k : ℕ) :
    pderiv 0 (zPowRe k) = (k : MvPolynomial (Fin 2) ℝ) * zPowRe (k - 1) ∧
      pderiv 0 (zPowIm k) = (k : MvPolynomial (Fin 2) ℝ) * zPowIm (k - 1) ∧
      pderiv 1 (zPowRe k) = -((k : MvPolynomial (Fin 2) ℝ) * zPowIm (k - 1)) ∧
      pderiv 1 (zPowIm k) = (k : MvPolynomial (Fin 2) ℝ) * zPowRe (k - 1) := by
  cases k with
  | zero => simp [zPowRe_zero, zPowIm_zero]
  | succ k =>
    rw [Nat.add_sub_cancel]
    exact pderiv_zPow_succ k

theorem pderiv_natCast_mul (i : Fin 2) (n : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    pderiv i ((n : MvPolynomial (Fin 2) ℝ) * p) = (n : MvPolynomial (Fin 2) ℝ) * pderiv i p := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

/-- `Re (x + iy)^k` is harmonic (FILL for solution line 2547: the polynomials to which `l.discretepolynomial` (a) is applied are harmonic). -/
theorem mvLaplacian_zPowRe (k : ℕ) : mvLaplacian 2 (zPowRe k) = 0 := by
  obtain ⟨h1, -, h3, -⟩ := pderiv_zPow k
  obtain ⟨g1, -, -, g4⟩ := pderiv_zPow (k - 1)
  rw [mvLaplacian, Fin.sum_univ_two, h1, h3, map_neg, pderiv_natCast_mul, pderiv_natCast_mul, g1, g4]
  ring

/-- `Im (x + iy)^k` is harmonic (FILL, as for `mvLaplacian_zPowRe`). -/
theorem mvLaplacian_zPowIm (k : ℕ) : mvLaplacian 2 (zPowIm k) = 0 := by
  obtain ⟨-, h2, -, h4⟩ := pderiv_zPow k
  obtain ⟨-, g2, g3, -⟩ := pderiv_zPow (k - 1)
  rw [mvLaplacian, Fin.sum_univ_two, h2, h4, pderiv_natCast_mul, pderiv_natCast_mul, g2, g3]
  ring

/-- `Re (x + iy)^k` and `Im (x + iy)^k` are homogeneous of degree `k`. -/
theorem isHomogeneous_zPow (k : ℕ) : (zPowRe k).IsHomogeneous k ∧ (zPowIm k).IsHomogeneous k := by
  induction k with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih
    have hx : ∀ (i : Fin 2) {p : MvPolynomial (Fin 2) ℝ}, p.IsHomogeneous k → (X i * p).IsHomogeneous (k + 1) := by
      intro i p hp
      have h := (isHomogeneous_X ℝ i).mul hp
      rwa [add_comm] at h
    exact ⟨(hx 0 ha).sub (hx 1 hb), (hx 0 hb).add (hx 1 ha)⟩

theorem eval_one_zero_zPow (k : ℕ) : eval ![1, 0] (zPowRe k) = 1 ∧ eval ![1, 0] (zPowIm k) = 0 := by
  have h := eval_zPow k ![1, 0]
  simpa using h

/-- For `k ≥ 1`, the real and imaginary parts of `(x + iy)^k` are linearly independent (FILL for solution line 2550: the highest-degree terms of a linear
relation give `α Re z^k + β Im z^k = 0`; at `(1, 0)` the value is `α`, and the `y`-derivative at `(1, 0)` is `β k`). -/
theorem zPow_pair_independent (k : ℕ) (hk : 1 ≤ k) (α β : ℝ) (h : α • zPowRe k + β • zPowIm k = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨e1, e2⟩ := eval_one_zero_zPow k
  have hα : α = 0 := by
    have h' := congrArg (eval ![1, 0]) h
    simpa [e1, e2] using h'
  subst hα
  rw [zero_smul, zero_add] at h
  have h' := congrArg (fun p => eval ![1, 0] (pderiv 1 p)) h
  obtain ⟨e3, -⟩ := eval_one_zero_zPow (k - 1)
  simp only [Derivation.map_smul, (pderiv_zPow k).2.2.2, map_zero, smul_eval, map_mul, map_natCast, e3, mul_one] at h'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact ⟨rfl, (mul_eq_zero.1 h').resolve_right hk'⟩

/-! ### The highest-degree terms of `Ξ` (`l.discretepolynomial` (b)) -/

theorem totalDegree_discXi_le {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hp : p.totalDegree ≤ k) : (discXi 2 p).totalDegree ≤ k :=
  totalDegree_le_of_mvDegLE (XiLin_mem_degSpace k (mvDegLE_of_totalDegree_le hp))

/-- Solution lines 2548-2550: by `l.discretepolynomial` (b) (`discXi_sub_deg`), the highest-degree homogeneous term of `Ξ(p)`, for `p` homogeneous of degree
`k`, is `p`. -/
theorem homogeneousComponent_discXi {p : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hp : p.IsHomogeneous k) :
    homogeneousComponent k (discXi 2 p) = p := by
  have h := discXi_sub_deg p k hp.totalDegree_le
  have h0 : homogeneousComponent k (discXi 2 p - p) = 0 := by
    rcases h with h | ⟨h1, h2⟩
    · rw [h, map_zero]
    · exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [map_sub, homogeneousComponent_eq_self hp, sub_eq_zero] at h0
  exact h0

/-- Solution lines 2550-2551, "look at the highest degree in a linear relation": in a linear relation among `1` and `Ξ(Re z^k)`, `Ξ(Im z^k)`, `1 ≤ k ≤ N`, the
terms of degree `N` give `α Re z^N + β Im z^N = 0`, so the two coefficients of the highest degree vanish; induction on `N`. -/
theorem zXi_relation (N : ℕ) (g₀ : ℝ) (α β : ℕ → ℝ)
    (h : g₀ • (1 : MvPolynomial (Fin 2) ℝ) +
      ∑ k ∈ Finset.range N, (α k • discXi 2 (zPowRe (k + 1)) + β k • discXi 2 (zPowIm (k + 1))) = 0) :
    g₀ = 0 ∧ ∀ k < N, α k = 0 ∧ β k = 0 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right one_ne_zero, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    rw [Finset.sum_range_succ] at h
    have h1 : homogeneousComponent (N + 1) (1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      homogeneousComponent_eq_zero _ _ (by rw [totalDegree_one]; omega)
    have hz : ∀ k ∈ Finset.range N, α k • homogeneousComponent (N + 1) (discXi 2 (zPowRe (k + 1))) +
        β k • homogeneousComponent (N + 1) (discXi 2 (zPowIm (k + 1))) = 0 := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt (totalDegree_discXi_le (isHomogeneous_zPow (k + 1)).1.totalDegree_le) (by omega)),
        homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt (totalDegree_discXi_le (isHomogeneous_zPow (k + 1)).2.totalDegree_le) (by omega)),
        smul_zero, smul_zero, add_zero]
    have h' := congrArg (homogeneousComponent (N + 1)) h
    simp only [map_add, map_smul, map_sum, map_zero] at h'
    rw [Finset.sum_eq_zero hz, h1, smul_zero, zero_add, zero_add, homogeneousComponent_discXi (isHomogeneous_zPow (N + 1)).1,
      homogeneousComponent_discXi (isHomogeneous_zPow (N + 1)).2] at h'
    obtain ⟨hα, hβ⟩ := zPow_pair_independent (N + 1) (by omega) (α N) (β N) h'
    rw [hα, hβ, zero_smul, zero_smul, add_zero, add_zero] at h
    obtain ⟨h0, hrest⟩ := ih h
    refine ⟨h0, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact hrest k hk
    · exact ⟨hα, hβ⟩

/-! ### The list and its finite parts -/

/-- The list of `x.powersofz`: `1` (index `inl ()`), `Ξ(Re (x + iy)^{k+1})` (index `inr (inl k)`) and `Ξ(Im (x + iy)^{k+1})` (index `inr (inr k)`). -/
noncomputable def zXiFam : Unit ⊕ ℕ ⊕ ℕ → MvPolynomial (Fin 2) ℝ :=
  Sum.elim (fun _ : Unit => (1 : MvPolynomial (Fin 2) ℝ))
    (Sum.elim (fun k : ℕ => discXi 2 (zPowRe (k + 1))) (fun k : ℕ => discXi 2 (zPowIm (k + 1))))

/-- The degree of the polynomial of the list with a given index. -/
def zLevel : Unit ⊕ ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ : Unit => 0) (Sum.elim (fun k : ℕ => k + 1) (fun k : ℕ => k + 1))

/-- The indices of the part of the list of degree at most `N`: it has `2N + 1` elements. -/
def zEmb (N : ℕ) : Unit ⊕ Fin N ⊕ Fin N → Unit ⊕ ℕ ⊕ ℕ := Sum.map id (Sum.map Fin.val Fin.val)

theorem zEmb_injective (N : ℕ) : Function.Injective (zEmb N) :=
  Function.injective_id.sumMap (Fin.val_injective.sumMap Fin.val_injective)

theorem range_zEmb (N : ℕ) : Set.range (zEmb N) = {i | zLevel i ≤ N} := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with u | j | j
    · exact Nat.zero_le N
    · exact j.isLt
    · exact j.isLt
  · intro h
    rcases i with u | k | k
    · exact ⟨Sum.inl u, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨k, h⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨k, h⟩), rfl⟩

/-- Solution line 2547: by `l.discretepolynomial` (a) (`DiscretePolynomial.lap_discXi`, `Δ^∙ Ξ(p) = Ξ(Δ p)`), `Ξ(p)` is discrete harmonic when `p` is
harmonic. -/
theorem laplacian_discXi_eq_zero {p : MvPolynomial (Fin 2) ℝ} (hp : mvLaplacian 2 p = 0) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (mvPolyFun 2 (discXi 2 p)) x = 0 := by
  rw [lap_discXi, hp, discXi_zero]
  simp [mvPolyFun]

/-- Solution line 2547, the member `1` of the list: by `l.discretepolynomial` (b) with `k = 0` (`discXi_sub_deg`), `Ξ(1) - 1`
has degree at most `-2`, so `Ξ(1) = 1`. -/
theorem discXi_one_eq_one : discXi 2 (1 : MvPolynomial (Fin 2) ℝ) = 1 := by
  rcases discXi_sub_deg (d := 2) (1 : MvPolynomial (Fin 2) ℝ) 0 (by rw [totalDegree_one]) with h | ⟨h, _⟩
  · exact sub_eq_zero.1 h
  · norm_num at h

/-- Solution line 2547: by `l.discretepolynomial` (a), every polynomial in the list is discrete harmonic
(`laplacian_discXi_eq_zero`; for the member `1 = Ξ(1)`, `discXi_one_eq_one`, and `Δ 1 = 0`). -/
theorem zXiFam_harmonic (i : Unit ⊕ ℕ ⊕ ℕ) (x : Fin 2 → ℤ) : (zd 2).laplacian (mvPolyFun 2 (zXiFam i)) x = 0 := by
  rcases i with u | k | k
  · show (zd 2).laplacian (mvPolyFun 2 1) x = 0
    rw [← discXi_one_eq_one]
    exact laplacian_discXi_eq_zero (by simp [mvLaplacian]) x
  · exact laplacian_discXi_eq_zero (mvLaplacian_zPowRe (k + 1)) x
  · exact laplacian_discXi_eq_zero (mvLaplacian_zPowIm (k + 1)) x

/-- The polynomials of the list of degree at most `n` are discrete harmonic polynomials of degree at most `n` (`zXiFam_harmonic`; the degree by
`l.discretepolynomial` (b), `totalDegree_discXi_le`). -/
theorem zXiFam_mem_discHarmPolySet (n : ℕ) (i : Unit ⊕ ℕ ⊕ ℕ) (hi : zLevel i ≤ n) : zXiFam i ∈ discHarmPolySet 2 n := by
  refine ⟨?_, zXiFam_harmonic i⟩
  rcases i with u | k | k
  · show (1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ n
    rw [totalDegree_one]
    exact Nat.zero_le n
  · exact totalDegree_discXi_le ((isHomogeneous_zPow (k + 1)).1.totalDegree_le.trans hi)
  · exact totalDegree_discXi_le ((isHomogeneous_zPow (k + 1)).2.totalDegree_le.trans hi)

/-- The part of the list of degree at most `N` is linearly independent (`zXi_relation`). -/
theorem linearIndependent_zXiFam_level (N : ℕ) : LinearIndependent ℝ (zXiFam ∘ zEmb N) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, ∀ j : Fin N, α j.val = g (Sum.inr (Sum.inl j)) :=
    ⟨fun k => if h : k < N then g (Sum.inr (Sum.inl ⟨k, h⟩)) else 0, fun j => dif_pos j.isLt⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, ∀ j : Fin N, β j.val = g (Sum.inr (Sum.inr j)) :=
    ⟨fun k => if h : k < N then g (Sum.inr (Sum.inr ⟨k, h⟩)) else 0, fun j => dif_pos j.isLt⟩
  have hg' : g (Sum.inl ()) • (1 : MvPolynomial (Fin 2) ℝ) +
      (∑ j : Fin N, g (Sum.inr (Sum.inl j)) • discXi 2 (zPowRe (j.val + 1)) +
        ∑ j : Fin N, g (Sum.inr (Sum.inr j)) • discXi 2 (zPowIm (j.val + 1))) = 0 := by
    rw [← hg, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rfl
  have e1 : ∑ j : Fin N, g (Sum.inr (Sum.inl j)) • discXi 2 (zPowRe (j.val + 1)) =
      ∑ k ∈ Finset.range N, α k • discXi 2 (zPowRe (k + 1)) :=
    (Finset.sum_congr rfl fun j _ => by rw [← hα]).trans
      (Fin.sum_univ_eq_sum_range (fun k => α k • discXi 2 (zPowRe (k + 1))) N)
  have e2 : ∑ j : Fin N, g (Sum.inr (Sum.inr j)) • discXi 2 (zPowIm (j.val + 1)) =
      ∑ k ∈ Finset.range N, β k • discXi 2 (zPowIm (k + 1)) :=
    (Finset.sum_congr rfl fun j _ => by rw [← hβ]).trans
      (Fin.sum_univ_eq_sum_range (fun k => β k • discXi 2 (zPowIm (k + 1))) N)
  rw [e1, e2, ← Finset.sum_add_distrib] at hg'
  have key := zXi_relation N (g (Sum.inl ())) α β hg'
  intro i
  rcases i with u | j | j
  · exact key.1
  · rw [← hα]; exact (key.2 j.val j.isLt).1
  · rw [← hβ]; exact (key.2 j.val j.isLt).2

/-- Solution lines 2550-2551: the list is linearly independent over `ℝ` (every finite part of the list is in the part of degree at most `N` for some `N`). -/
theorem linearIndependent_zXiFam : LinearIndependent ℝ zXiFam := by
  have hN : ∀ N : ℕ, LinearIndepOn ℝ zXiFam {i | zLevel i ≤ N} := fun N => by
    rw [← range_zEmb N]
    exact (linearIndepOn_range_iff (zEmb_injective N) zXiFam).2 (linearIndependent_zXiFam_level N)
  have hmono : Monotone fun N : ℕ => {i : Unit ⊕ ℕ ⊕ ℕ | zLevel i ≤ N} := fun N N' hNN' i (hi : zLevel i ≤ N) => le_trans hi hNN'
  have h : LinearIndepOn ℝ zXiFam (⋃ N : ℕ, {i : Unit ⊕ ℕ ⊕ ℕ | zLevel i ≤ N}) :=
    linearIndepOn_iUnion_of_directed hmono.directed_le hN
  have hU : (⋃ N : ℕ, {i : Unit ⊕ ℕ ⊕ ℕ | zLevel i ≤ N}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun i => ⟨zLevel i, (le_rfl : zLevel i ≤ zLevel i)⟩
  rw [hU] at h
  exact linearIndepOn_univ_iff.1 h

theorem choose_two_sub (n : ℕ) : (n + 2).choose 2 - (if n < 2 then 0 else (n + 2 - 2).choose 2) = 2 * n + 1 := by
  have e1 : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := Nat.choose_succ_succ' (n + 1) 1
  have e2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  have e3 : (n + 1).choose 1 = n + 1 := by simp
  have e4 : n.choose 1 = n := by simp
  split_ifs with h
  · have e5 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt h
    omega
  · rw [Nat.add_sub_cancel]
    omega

/-- Solution lines 2551-2554: for degree at most `n` the list has `2n + 1` elements, and by `l.dimension` (`PolynomialDimension.dimension`) the space of
discrete harmonic polynomials on `ℤ²` of degree at most `n` has dimension `2n + 1`, so they form a basis: the span of the part of the list of degree at most
`n` is that space, the space `span (discHarmPolySet 2 n)` of the statement of `l.dimension`. -/
theorem span_zXiFam_level (n : ℕ) :
    Submodule.span ℝ (Set.range (zXiFam ∘ zEmb n)) = Submodule.span ℝ (discHarmPolySet 2 n) := by
  have hle : Submodule.span ℝ (Set.range (zXiFam ∘ zEmb n)) ≤ Submodule.span ℝ (discHarmPolySet 2 n) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : zEmb n j ∈ Set.range (zEmb n) := ⟨j, rfl⟩
    rw [range_zEmb] at hj
    exact Submodule.subset_span (zXiFam_mem_discHarmPolySet n (zEmb n j) hj)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (discHarmPolySet 2 n)) = 2 * n + 1 := by
    have h := dimension (d := 2) (by norm_num) n
    rw [choose_two_sub] at h
    exact h
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range (zXiFam ∘ zEmb n))) = 2 * n + 1 := by
    rw [finrank_span_eq_card (linearIndependent_zXiFam_level n)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  haveI : Module.Finite ℝ (Submodule.span ℝ (discHarmPolySet 2 n)) := Module.finite_of_finrank_pos (by rw [hdim]; omega)
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hcard, hdim])

/-! ### `x.powersofz` -/

theorem mvPolyFun_smul (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) : mvPolyFun 2 (c • p) = c • mvPolyFun 2 p := by
  funext x
  simp [mvPolyFun, smul_eval]

/-- `x.powersofz`, the span (solution lines 2547 and 2551-2554): a polynomial is in the linear span of the list if and only if it is discrete harmonic on
`ℤ²`. A discrete harmonic polynomial of degree `n` is in the span of the part of the list of degree at most `n` (`span_zXiFam_level`); the polynomials of
the list are discrete harmonic (`zXiFam_harmonic`) and the discrete harmonic polynomials are a vector space. -/
theorem mem_span_zXiFam_iff (p : MvPolynomial (Fin 2) ℝ) :
    p ∈ Submodule.span ℝ (Set.range zXiFam) ↔ ∀ x : Fin 2 → ℤ, (zd 2).laplacian (mvPolyFun 2 p) x = 0 := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i, rfl⟩ := hq
      exact zXiFam_harmonic i
    | zero =>
      intro x
      simp [mvPolyFun, Digraph.laplacian]
    | add q r _ _ hq hr =>
      intro x
      have e : mvPolyFun 2 (q + r) = mvPolyFun 2 q + mvPolyFun 2 r := funext fun y => mvPolyFun_add q r y
      have h := congrFun ((lapLin (zd 2)).map_add (mvPolyFun 2 q) (mvPolyFun 2 r)) x
      rw [e]
      rw [lapLin_apply, Pi.add_apply, lapLin_apply, lapLin_apply, hq x, hr x, add_zero] at h
      exact h
    | smul c q _ hq =>
      intro x
      have h := congrFun ((lapLin (zd 2)).map_smul c (mvPolyFun 2 q)) x
      rw [mvPolyFun_smul]
      rw [lapLin_apply, Pi.smul_apply, lapLin_apply, hq x, smul_zero] at h
      exact h
  · intro hp
    have h : p ∈ Submodule.span ℝ (discHarmPolySet 2 p.totalDegree) := Submodule.subset_span ⟨le_rfl, hp⟩
    rw [← span_zXiFam_level] at h
    exact Submodule.span_mono (Set.range_comp_subset_range (zEmb p.totalDegree) zXiFam) h

end LaplacianGrowth.ExercisesPeriodic
