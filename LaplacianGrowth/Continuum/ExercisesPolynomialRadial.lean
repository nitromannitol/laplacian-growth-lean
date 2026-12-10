import LaplacianGrowth.Continuum.ExercisesPolynomialPlanar
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Card

/-!
# `x.radial-factor-not-harmonic` and `x.harmonic-polynomial-decomposition` (pin `65beea4`)

Exercises `x.radial-factor-not-harmonic` (chapter line 2419) and `x.harmonic-polynomial-decomposition` (chapter
line 2425) of `chapter-continuous-potential-theory.tex`. The proofs are the book's (`chapter-solutions.tex`,
lines 683-692 and 694-731; the lines cited below are lines of that file). `𝒫_m(d)` is Mathlib's
`homogeneousSubmodule (Fin d) ℝ m` for a natural number `m`, `Harm_m(d)` its intersection with the kernel of the
Laplacian `mvLapLin d`, and `|x|²` the polynomial `normSqPoly d`.

`x.radial-factor-not-harmonic`:
* Lines 684-686 (`p = (1 - |x|²) g + h`, `h` harmonic of degree at most `deg p`, equal to `p` on the unit sphere): the
  library's `harmonicextensionofpolynomial`.
* Lines 686-690 (if `|x|² p` were harmonic, it would be another harmonic extension of `p` from the unit sphere; by
  uniqueness for the Dirichlet problem in the unit ball, `|x|² p = h` there, hence everywhere since both sides are
  polynomials): `eq_of_isHarmonicR_of_eq_on_sphere`, `eq_zero_of_polyEval_eq_zero_on_ball`, in
  `mvLaplacian_normSqPoly_mul_ne_zero`.
* Lines 690-691 (the left side has degree `deg p + 2`, the right side at most `deg p`): `totalDegree_normSqPoly_mul`.
* `not_isMVHarmonicOn_mul_normSq`: the same for the function `x ↦ p(x)|x|²` (`d.harmonic`).

`x.harmonic-polynomial-decomposition`:
* Line 695 (`m < 2`: every polynomial of `𝒫_m(d)` is harmonic): `harm_eq_of_lt_two`.
* Lines 696-702 (the linear map `q ↦ Δ(|x|² q)` on `𝒫_{m-2}(d)` is injective by `x.radial-factor-not-harmonic`, hence
  bijective since `𝒫_{m-2}(d)` is finite-dimensional): `lapMul`, `lapMul_injective`, `lapMul_surjective`.
* Lines 702-706 (given `p ∈ 𝒫_m(d)` choose `q` with `Δ(|x|² q) = Δp`, so `p - |x|² q ∈ Harm_m(d)`; the intersection
  is zero by the same exercise): `harm_sup_map_eq`, `harm_inf_map_eq_bot`.
* Lines 708-712 (taking dimensions): `finrank_harm`. FILL: `dim |x|² 𝒫_{m-2}(d) = dim 𝒫_{m-2}(d)`, multiplication by
  `|x|²` being injective.
* Lines 714-719 (the monomials of degree `m` correspond to the solutions of `k_1 + ⋯ + k_d = m`; stars and bars):
  `finrank_homogeneousSubmodule` (Mathlib's monomial basis `basisRestrictSupport` and count
  `Finset.card_finsuppAntidiag_nat_eq_choose`).
* Lines 721-727 (`dim Harm_m(2) = 2` for `m ≥ 1`; `Re (x + iy)^m` and `Im (x + iy)^m` are harmonic, homogeneous of
  degree `m` and linearly independent, so they form a basis): `finrank_harm_two`, `span_pair`, with
  `PlanarPoly.linearIndependent_pair`.
-/

open MvPolynomial Metric

namespace LaplacianGrowth.Continuum.RadialPoly

open LaplacianGrowth LaplacianGrowth.DiscretePolynomial LaplacianGrowth.Continuum

variable {d : ℕ}

/-! ### The polynomial `|x|²` -/

/-- The polynomial `|x|² = ∑ x_i²`. -/
noncomputable def normSqPoly (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2

theorem polyEval_normSqPoly (x : EucSpace d) : polyEval d (normSqPoly d) x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [polyEval, normSqPoly]

theorem isHomogeneous_normSqPoly : (normSqPoly d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).pow 2

theorem normSqPoly_ne_zero (hd : 1 ≤ d) : normSqPoly d ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => polyEval d q (eucBasis d ⟨0, hd⟩)) h
  simp [polyEval_normSqPoly, polyEval_zero, eucBasis] at h1

theorem isHomogeneous_normSqPoly_mul {n : ℕ} {q : MvPolynomial (Fin d) ℝ} (hq : q.IsHomogeneous n) :
    (normSqPoly d * q).IsHomogeneous (n + 2) := by
  have h := isHomogeneous_normSqPoly.mul hq
  rwa [add_comm] at h

/-- Lines 690-691: for `p ≠ 0`, `|x|² p` has degree `deg p + 2`. -/
theorem totalDegree_normSqPoly_mul (hd : 1 ≤ d) {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    (normSqPoly d * p).totalDegree = 2 + p.totalDegree := by
  rw [totalDegree_mul_of_isDomain (normSqPoly_ne_zero hd) hp,
    isHomogeneous_normSqPoly.totalDegree (normSqPoly_ne_zero hd)]

/-! ### `x.radial-factor-not-harmonic` -/

/-- `x.radial-factor-not-harmonic` (lines 683-692), for the formal Laplacian: if `p ≠ 0`, then `Δ(|x|² p) ≠ 0`.
By `l.harmonicextensionofpolynomial`, `p = (1 - |x|²) g + h` with `h` harmonic of degree at most `deg p`, equal to
`p` on the unit sphere. If `|x|² p` were harmonic, it would be another harmonic extension of `p` from the unit
sphere, so `|x|² p = h` in the unit ball by uniqueness for the Dirichlet problem, hence everywhere since both sides
are polynomials; but the left side has degree `deg p + 2` and the right side degree at most `deg p`. -/
theorem mvLaplacian_normSqPoly_mul_ne_zero (hd : 1 ≤ d) {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    mvLaplacian d (normSqPoly d * p) ≠ 0 := by
  intro hharm
  obtain ⟨h, g, hdeg, hΔ, hsph, -, -⟩ := harmonicextensionofpolynomial hd p
  have hu := isHarmonicR_polyEval hharm (ball (0 : EucSpace d) 1)
  have hv := isHarmonicR_polyEval hΔ (ball (0 : EucSpace d) 1)
  have heq := eq_of_isHarmonicR_of_eq_on_sphere hd hu hv (contDiff_polyEval _ 0).continuous.continuousOn
    (contDiff_polyEval _ 0).continuous.continuousOn (fun x hx => by
      rw [polyEval_mul, polyEval_normSqPoly, mem_sphere_zero_iff_norm.1 hx, one_pow, one_mul]
      exact (hsph x hx).symm)
  have hq : normSqPoly d * p - h = 0 :=
    eq_zero_of_polyEval_eq_zero_on_ball hd _ fun x hx => by
      rw [polyEval_sub, heq x (ball_subset_closedBall hx), sub_self]
  have hEq : normSqPoly d * p = h := sub_eq_zero.1 hq
  have hdeg2 := totalDegree_normSqPoly_mul hd hp
  rw [hEq] at hdeg2
  omega

/-- `x.radial-factor-not-harmonic` (lines 683-692): for `p ≠ 0`, the function `x ↦ p(x)|x|²` is not harmonic on
`ℝ^d`. FILL: a polynomial whose function is harmonic has formal Laplacian `0`
(`ExPoly.mvLaplacian_eq_zero_of_isMVHarmonicOn`). -/
theorem not_isMVHarmonicOn_mul_normSq (hd : 1 ≤ d) {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    ¬ IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => eval (fun i => x i) p * ‖x‖ ^ 2) := by
  intro h
  have hfun : (fun x : EucSpace d => eval (fun i => x i) p * ‖x‖ ^ 2) = polyEval d (normSqPoly d * p) := by
    funext x
    rw [polyEval_mul, polyEval_normSqPoly, mul_comm]
    rfl
  rw [hfun] at h
  exact mvLaplacian_normSqPoly_mul_ne_zero hd hp (ExPoly.mvLaplacian_eq_zero_of_isMVHarmonicOn hd h)

/-! ### `x.harmonic-polynomial-decomposition` (a) -/

instance finite_homogeneousSubmodule (n : ℕ) : Module.Finite ℝ (homogeneousSubmodule (Fin d) ℝ n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin d) ℝ n)

/-- Line 695: if `m < 2`, every polynomial in `𝒫_m(d)` is harmonic, so `Harm_m(d) = 𝒫_m(d)`. -/
theorem harm_eq_of_lt_two {m : ℕ} (hm : m < 2) :
    homogeneousSubmodule (Fin d) ℝ m ⊓ LinearMap.ker (mvLapLin d) = homogeneousSubmodule (Fin d) ℝ m :=
  inf_eq_left.2 fun p hp =>
    LinearMap.mem_ker.2 ((mvLapLin_apply p).trans (ExPoly.mvLaplacian_eq_zero_of_isHomogeneous_of_lt_two hp hm))

theorem lapMul_mem {n : ℕ} {q : MvPolynomial (Fin d) ℝ} (hq : q.IsHomogeneous n) :
    (mvLaplacian d (normSqPoly d * q)).IsHomogeneous n := by
  have h := ExPoly.isHomogeneous_mvLaplacian (isHomogeneous_normSqPoly_mul hq)
  rwa [Nat.add_sub_cancel] at h

/-- The linear map `q ↦ Δ(|x|² q)` on `𝒫_n(d)` (lines 696-700, with `n = m - 2`). -/
noncomputable def lapMul (d n : ℕ) :
    homogeneousSubmodule (Fin d) ℝ n →ₗ[ℝ] homogeneousSubmodule (Fin d) ℝ n :=
  (mvLapLin d ∘ₗ LinearMap.mulLeft ℝ (normSqPoly d)).restrict fun q hq => by
    show (mvLapLin d (normSqPoly d * q)).IsHomogeneous n
    rw [mvLapLin_apply]
    exact lapMul_mem hq

theorem lapMul_apply {n : ℕ} (q : homogeneousSubmodule (Fin d) ℝ n) :
    (lapMul d n q : MvPolynomial (Fin d) ℝ) = mvLaplacian d (normSqPoly d * q.1) :=
  mvLapLin_apply _

/-- Lines 700-701: the map `q ↦ Δ(|x|² q)` is injective by `x.radial-factor-not-harmonic`. -/
theorem lapMul_injective (hd : 1 ≤ d) (n : ℕ) : Function.Injective (lapMul d n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  by_contra hne
  have hq0 : q.1 ≠ 0 := fun h => hne (Subtype.ext h)
  exact mvLaplacian_normSqPoly_mul_ne_zero hd hq0 ((lapMul_apply q).symm.trans (congrArg Subtype.val hq))

/-- Lines 701-702: "hence bijective since `𝒫_{m-2}(d)` is finite-dimensional". -/
theorem lapMul_surjective (hd : 1 ≤ d) (n : ℕ) : Function.Surjective (lapMul d n) :=
  LinearMap.injective_iff_surjective.1 (lapMul_injective hd n)

theorem map_mulLeft_le (n : ℕ) :
    (homogeneousSubmodule (Fin d) ℝ n).map (LinearMap.mulLeft ℝ (normSqPoly d)) ≤
      homogeneousSubmodule (Fin d) ℝ (n + 2) := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hr
  exact isHomogeneous_normSqPoly_mul hq

/-- Lines 705-706: "their intersection is zero by the same exercise": a harmonic polynomial of the form `|x|² q` is
zero. -/
theorem harm_inf_map_eq_bot (hd : 1 ≤ d) (S T : Submodule ℝ (MvPolynomial (Fin d) ℝ)) :
    (S ⊓ LinearMap.ker (mvLapLin d)) ⊓ T.map (LinearMap.mulLeft ℝ (normSqPoly d)) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  obtain ⟨hr1, hr2⟩ := Submodule.mem_inf.1 hr
  obtain ⟨-, hker⟩ := Submodule.mem_inf.1 hr1
  obtain ⟨q, -, rfl⟩ := Submodule.mem_map.1 hr2
  rw [Submodule.mem_bot]
  by_contra hne
  have hq : q ≠ 0 := fun h => hne (by rw [h, map_zero])
  exact mvLaplacian_normSqPoly_mul_ne_zero hd hq ((mvLapLin_apply _).symm.trans (LinearMap.mem_ker.1 hker))

/-- Lines 702-705: `𝒫_m(d) = Harm_m(d) + |x|² 𝒫_{m-2}(d)` for `m = n + 2`: given `p ∈ 𝒫_m(d)`, choose
`q ∈ 𝒫_{m-2}(d)` with `Δ(|x|² q) = Δp`, so that `p - |x|² q ∈ Harm_m(d)`. -/
theorem harm_sup_map_eq (hd : 1 ≤ d) (n : ℕ) :
    (homogeneousSubmodule (Fin d) ℝ (n + 2) ⊓ LinearMap.ker (mvLapLin d)) ⊔
        (homogeneousSubmodule (Fin d) ℝ n).map (LinearMap.mulLeft ℝ (normSqPoly d)) =
      homogeneousSubmodule (Fin d) ℝ (n + 2) := by
  apply le_antisymm
  · exact sup_le inf_le_left (map_mulLeft_le n)
  · intro p hp
    have hΔp : (mvLaplacian d p).IsHomogeneous n := by
      have h := ExPoly.isHomogeneous_mvLaplacian (d := d) hp
      rwa [Nat.add_sub_cancel] at h
    obtain ⟨q, hq⟩ := lapMul_surjective hd n ⟨mvLaplacian d p, hΔp⟩
    have hq' : mvLaplacian d (normSqPoly d * q.1) = mvLaplacian d p :=
      (lapMul_apply q).symm.trans (congrArg Subtype.val hq)
    have hmul : normSqPoly d * q.1 ∈ homogeneousSubmodule (Fin d) ℝ (n + 2) :=
      isHomogeneous_normSqPoly_mul q.2
    have hsplit : p = (p - normSqPoly d * q.1) + normSqPoly d * q.1 := by ring
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hp hmul, ?_⟩)
      (Submodule.mem_map.2 ⟨q.1, q.2, rfl⟩)
    rw [LinearMap.mem_ker, map_sub, mvLapLin_apply, mvLapLin_apply, hq', sub_self]

/-! ### (b) and (c): dimensions -/

/-- Lines 708-712: taking dimensions in part (a), `dim Harm_m(d) + dim 𝒫_{m-2}(d) = dim 𝒫_m(d)` for `m = n + 2`.
FILL: `dim |x|² 𝒫_{m-2}(d) = dim 𝒫_{m-2}(d)`, multiplication by `|x|² ≠ 0` being injective. -/
theorem finrank_harm (hd : 1 ≤ d) (n : ℕ) :
    Module.finrank ℝ ↥(homogeneousSubmodule (Fin d) ℝ (n + 2) ⊓ LinearMap.ker (mvLapLin d)) +
        Module.finrank ℝ ↥(homogeneousSubmodule (Fin d) ℝ n) =
      Module.finrank ℝ ↥(homogeneousSubmodule (Fin d) ℝ (n + 2)) := by
  haveI : FiniteDimensional ℝ ↥(homogeneousSubmodule (Fin d) ℝ (n + 2) ⊓ LinearMap.ker (mvLapLin d)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  haveI : FiniteDimensional ℝ
      ↥((homogeneousSubmodule (Fin d) ℝ n).map (LinearMap.mulLeft ℝ (normSqPoly d))) :=
    Submodule.finiteDimensional_of_le (map_mulLeft_le n)
  have hinj : Function.Injective (LinearMap.mulLeft ℝ (normSqPoly d)) := fun a b hab =>
    mul_left_cancel₀ (normSqPoly_ne_zero hd) hab
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (homogeneousSubmodule (Fin d) ℝ (n + 2) ⊓ LinearMap.ker (mvLapLin d))
    ((homogeneousSubmodule (Fin d) ℝ n).map (LinearMap.mulLeft ℝ (normSqPoly d)))
  rw [harm_sup_map_eq hd n, harm_inf_map_eq_bot hd _ _, finrank_bot, add_zero] at h
  rw [h, (Submodule.equivMapOfInjective _ hinj (homogeneousSubmodule (Fin d) ℝ n)).finrank_eq]

/-- Lines 714-719: the monomials of degree `m` correspond to the solutions of `k_1 + ⋯ + k_d = m` in nonnegative
integers, so by counting stars and bars `dim 𝒫_m(d) = binom(d + m - 1, m)` (which is `binom(d + m - 1, d - 1)` for
`d ≥ 1`). The monomials of degree `m` are a basis of `𝒫_m(d)` (Mathlib's `basisRestrictSupport`), and the count is
Mathlib's `Finset.card_finsuppAntidiag_nat_eq_choose`.
DIFFERENCE OF FORM (E-055): line 715, 'by counting stars and bars': the
standard count, cited as Mathlib's `Finset.card_finsuppAntidiag_nat_eq_choose` (the number of solutions of
`k_1 + ⋯ + k_d = m` in nonnegative integers, that is of multisets of size `m` from `d` elements); the book prints no
argument for it. FILL (in `harmonic_polynomial_decomposition`, `ExercisesPolynomialDecomposition.lean`): the symmetry
`binom(d + m - 1, m) = binom(d + m - 1, d - 1)`, `Nat.choose_symm_of_eq_add`. -/
theorem finrank_homogeneousSubmodule (d m : ℕ) :
    Module.finrank ℝ ↥(homogeneousSubmodule (Fin d) ℝ m) = (d + m - 1).choose m := by
  have hset : {e : Fin d →₀ ℕ | e.degree = m} = ↑((Finset.univ : Finset (Fin d)).finsuppAntidiag m) := by
    ext e
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi]
  rw [homogeneousSubmodule_eq_finsupp_supported]
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ {e : Fin d →₀ ℕ | e.degree = m})).trans ?_
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin]

/-! ### (d): `Harm_m(2)` -/

/-- Line 721: by parts (b) and (c), `dim Harm_m(2) = 2` for `m ≥ 1`. -/
theorem finrank_harm_two {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ ↥(homogeneousSubmodule (Fin 2) ℝ m ⊓ LinearMap.ker (mvLapLin 2)) = 2 := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · obtain rfl : m = 1 := by omega
    rw [harm_eq_of_lt_two (by norm_num), finrank_homogeneousSubmodule]
    rfl
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have h := finrank_harm (d := 2) (by norm_num) n
    rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule] at h
    have e1 : 2 + n - 1 = n + 1 := by omega
    have e2 : 2 + (n + 2) - 1 = (n + 2) + 1 := by omega
    rw [e1, e2, Nat.choose_succ_self_right, Nat.choose_succ_self_right] at h
    omega

/-- Lines 721-727: for `m ≥ 1`, `Re (x + iy)^m` and `Im (x + iy)^m` span `Harm_m(2)`: they are harmonic, homogeneous
of degree `m` and linearly independent, and `dim Harm_m(2) = 2`. -/
theorem span_pair {m : ℕ} (hm : 1 ≤ m) :
    Submodule.span ℝ (Set.range ![PlanarPoly.rePow m, PlanarPoly.imPow m]) =
      homogeneousSubmodule (Fin 2) ℝ m ⊓ LinearMap.ker (mvLapLin 2) := by
  have hle : Submodule.span ℝ (Set.range ![PlanarPoly.rePow m, PlanarPoly.imPow m]) ≤
      homogeneousSubmodule (Fin 2) ℝ m ⊓ LinearMap.ker (mvLapLin 2) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · show PlanarPoly.rePow m ∈ _
      exact Submodule.mem_inf.2 ⟨(PlanarPoly.isHomogeneous_rePow_imPow m).1,
        LinearMap.mem_ker.2 ((mvLapLin_apply _).trans (PlanarPoly.mvLaplacian_rePow m))⟩
    · show PlanarPoly.imPow m ∈ _
      exact Submodule.mem_inf.2 ⟨(PlanarPoly.isHomogeneous_rePow_imPow m).2,
        LinearMap.mem_ker.2 ((mvLapLin_apply _).trans (PlanarPoly.mvLaplacian_imPow m))⟩
  haveI : FiniteDimensional ℝ ↥(homogeneousSubmodule (Fin 2) ℝ m ⊓ LinearMap.ker (mvLapLin 2)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hspan : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range ![PlanarPoly.rePow m, PlanarPoly.imPow m])) = 2 := by
    rw [finrank_span_eq_card (PlanarPoly.linearIndependent_pair hm), Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle (hspan.trans (finrank_harm_two hm).symm)

end LaplacianGrowth.Continuum.RadialPoly
