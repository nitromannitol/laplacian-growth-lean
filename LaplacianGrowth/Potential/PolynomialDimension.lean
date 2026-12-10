import LaplacianGrowth.Continuum.HarmonicPolynomial
import LaplacianGrowth.Potential.DiscreteHarmonicPoly
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# `l.dimension`: the dimension of the space of discrete harmonic polynomials of bounded degree

Book: `chapter-discrete-potential-theory.tex` ("DP") lines 2108-2140 (pin `65beea4`). Let `k ≥ 0`. The vector space of discrete harmonic polynomials of degree at most `k` in
`x_1, …, x_d` has dimension `C(k + d, d) - C(k + d - 2, d)`, the second binomial coefficient being zero when `k < 2`.

The proof is the book's (DP 2121-2140). `𝒫_j^d` is the space of polynomials of degree at most `j` (`LaplacianGrowth.Continuum.degSpace`, `{0}` for `j < 0`), `Harm_{≤k}` and
`Harm^∙_{≤k}` the harmonic and the discrete harmonic polynomials in `𝒫_k^d` (`harmSpace`, `LaplacianGrowth.discHarmPolySet`). By `l.harmonicextensionofpolynomial` every `F ∈ 𝒫_k^d`
is `(1 - |x|²) g + h` with `g ∈ 𝒫_{k-2}^d` and `h ∈ Harm_{≤k}`, and the decomposition is unique since a harmonic `(1 - |x|²) g` vanishes on `B`, by the minimum principle, so that `g = 0`
(`degSpace_le_sup`, `ballMulSpace_inf_harmSpace`). Hence `dim Harm_{≤k} = dim 𝒫_k^d - dim 𝒫_{k-2}^d` (`finrank_harmSpace`), and `dim 𝒫_j^d = C(j + d, d)` (`finrank_restrictTotalDegree`).
`Ξ` is a bijection of `𝒫_k^d` to itself with `Δ^∙ Ξ = Ξ Δ` (`l.discretepolynomial` (a), `lap_discXi`), so `Ξ(Harm_{≤k}) = Harm^∙_{≤k}` (`discHarmPolySet_eq_map`), which proves the formula
(`dimension`).

Book-line map:
* DP 2122-2126 (`𝒫_j^d`, `Harm_{≤k}`, `Harm^∙_{≤k}`): `degSpace` (in `LaplacianGrowth.Continuum`), `harmSpace`, `discHarmPolySet`.
* DP 2126-2132 (decomposition `F = (1 - |x|²) g + h`, uniqueness by the minimum principle): `degSpace_le_sup`, `ballMulSpace_inf_harmSpace`.
* DP 2132-2135 (`dim Harm_{≤k} = C(k + d, d) - C(k + d - 2, d)`): `finrank_harmSpace`, `finrank_degSpace_sub_two`, with the count `finrank_restrictTotalDegree`.
* DP 2135-2139 (`Ξ` bijection of `𝒫_j^d`, `Δ^∙ Ξ = Ξ Δ`, `Ξ(Harm_{≤k}) = Harm^∙_{≤k}`): `XiLin`, `XiRestrict_surjective`, `discHarmPolySet_eq_map`; the formula: `dimension`.

FILLs (steps the book omits):
* `monomialBinsEquiv`, `finrank_restrictTotalDegree`: `dim 𝒫_j^d = C(j + d, d)`, counting monomials (the book's parenthetical, "the number of ways of allocating `j` indistinguishable balls to `d + 1` bins",
  made into a bijection of the monomials of degree at most `j` with the allocations; the count of allocations is Mathlib's `Finset.card_finsuppAntidiag_nat_eq_choose`).
* `XiLin`, `discXi_smul`: `Ξ` as a linear map; `XiLin_mem_degSpace`, `XiRestrict_surjective`: `Ξ` is a bijection of `𝒫_k^d` (injective by `discXi_eq_zero`, i.e. triangular with leading term
  the identity, `P_k` monic of degree `k`; then surjective since `𝒫_k^d` is finite-dimensional).
* `discHarmPolySet_eq_map`: the identification of the span of `discHarmPolySet d k` (the set is the image `Ξ(Harm_{≤k})`, a subspace, so it equals its span).
-/

open MvPolynomial

namespace LaplacianGrowth.PolynomialDimension

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.DiscretePolynomial

variable {d : ℕ}

/-! ### `dim 𝒫_j^d = C(j + d, d)` -/

/-- The monomials of degree at most `j` in `d` variables correspond to the allocations of `j` indistinguishable balls to `d + 1` bins: the exponents of the `d` variables and a last bin
for the balls left over (65beea4 lines 2133-2135, "the number of ways of allocating `j` indistinguishable balls to `d + 1` bins"). -/
noncomputable def monomialBinsEquiv (d j : ℕ) :
    {m : Fin d →₀ ℕ // (m.sum fun _ e => e) ≤ j} ≃ ↥((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag j) where
  toFun m := ⟨Finsupp.cons (j - m.1.sum fun _ e => e) m.1, by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    rw [Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    rw [← Finsupp.sum_fintype m.1 (fun _ e => e) (fun _ => rfl)]
    have := m.2
    omega⟩
  invFun n := ⟨(n.1 : Fin (d + 1) →₀ ℕ).tail, by
    have h := (Finset.mem_finsuppAntidiag.1 n.2).1
    rw [Fin.sum_univ_succ] at h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.tail_apply]
    omega⟩
  left_inv m := by
    apply Subtype.ext
    exact Finsupp.tail_cons _ _
  right_inv n := by
    apply Subtype.ext
    have h := (Finset.mem_finsuppAntidiag.1 n.2).1
    rw [Fin.sum_univ_succ] at h
    simp only
    have h0 : (n.1 : Fin (d + 1) →₀ ℕ) 0 = j - ((n.1 : Fin (d + 1) →₀ ℕ).tail.sum fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.tail_apply]
      omega
    rw [← h0]
    exact Finsupp.cons_tail _

/-- `dim 𝒫_j^d = C(j + d, d)` (65beea4 lines 2133-2135; FILL: counting monomials): the monomials of degree at most `j` form a basis of the polynomials of total degree at
most `j`, and they correspond to the allocations of `j` balls to `d + 1` bins (`monomialBinsEquiv`). -/
theorem finrank_restrictTotalDegree (N : ℕ) : Module.finrank ℝ (restrictTotalDegree (Fin d) ℝ N) = (N + d).choose d := by
  have e : restrictTotalDegree (Fin d) ℝ N = restrictSupport ℝ {n : Fin d →₀ ℕ | (n.sum fun _ e => e) ≤ N} := rfl
  rw [e, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  rw [show Nat.card ↥{n : Fin d →₀ ℕ | (n.sum fun _ e => e) ≤ N} = Nat.card {m : Fin d →₀ ℕ // (m.sum fun _ e => e) ≤ N} from rfl,
    Nat.card_congr (monomialBinsEquiv d N), Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show d + 1 + N - 1 = d + N by omega, add_comm d N, Nat.choose_symm_add]

theorem finrank_degSpace_natCast (k : ℕ) : Module.finrank ℝ (degSpace d (k : ℤ)) = (k + d).choose d := by
  rw [degSpace_natCast]; exact finrank_restrictTotalDegree k


/-! ### The decomposition `𝒫_k = (1 - |x|²) 𝒫_{k-2} ⊕ Harm_{≤k}` (65beea4 lines 2126-2135) -/

/-- `Harm_{≤k}`, the harmonic polynomials in `𝒫_k^d`: `Δ h = 0` (as a polynomial) and total degree at most `k` (65beea4 lines 2125-2126). -/
noncomputable def harmSpace (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) := degSpace d (k : ℤ) ⊓ LinearMap.ker (mvLapLin d)

theorem mem_harmSpace {k : ℕ} {p : MvPolynomial (Fin d) ℝ} : p ∈ harmSpace d k ↔ p.totalDegree ≤ k ∧ mvLaplacian d p = 0 := by
  unfold harmSpace
  rw [Submodule.mem_inf, LinearMap.mem_ker, mvLapLin_apply, mem_degSpace]
  exact and_congr ⟨totalDegree_le_of_mvDegLE, mvDegLE_of_totalDegree_le⟩ Iff.rfl

/-- The image of `𝒫_{k-2}^d` under multiplication by `1 - |x|²` (65beea4 line 2128). -/
noncomputable def ballMulSpace (d : ℕ) (k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  (degSpace d ((k : ℤ) - 2)).map (LinearMap.mulLeft ℝ (ballPoly d))

theorem mulLeft_ballPoly_injective : Function.Injective (LinearMap.mulLeft ℝ (ballPoly d)) :=
  mul_right_injective₀ ballPoly_ne_zero

theorem ballMulSpace_le (k : ℕ) : ballMulSpace d k ≤ degSpace d (k : ℤ) := by
  rintro _ ⟨g, hg, rfl⟩
  exact mvDegLE_cast (mvDegLE_ballPoly_mul hg) (by ring)

theorem harmSpace_le (k : ℕ) : harmSpace d k ≤ degSpace d (k : ℤ) := inf_le_left

/-- Every `F ∈ 𝒫_k^d` can be written as `F = (1 - |x|²) g + h` with `g ∈ 𝒫_{k-2}^d` and `h ∈ Harm_{≤k}` (65beea4 lines 2126-2129, by
`l.harmonicextensionofpolynomial`, `LaplacianGrowth.Continuum.harmonicextensionofpolynomial`). -/
theorem degSpace_le_sup (hd : 1 ≤ d) (k : ℕ) : degSpace d (k : ℤ) ≤ ballMulSpace d k ⊔ harmSpace d k := by
  intro F hF
  obtain ⟨h, g, hdeg, hΔ, -, hFe, hg⟩ := harmonicextensionofpolynomial hd F
  have hFk : F.totalDegree ≤ k := totalDegree_le_of_mvDegLE hF
  have hFk' : (F.totalDegree : ℤ) ≤ k := by exact_mod_cast hFk
  have hg' : g ∈ degSpace d ((k : ℤ) - 2) := mvDegLE_mono hg (by omega)
  have h1 : (1 - ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2) * g ∈ ballMulSpace d k := ⟨g, hg', rfl⟩
  have h2 : h ∈ harmSpace d k := mem_harmSpace.2 ⟨hdeg.trans hFk, hΔ⟩
  rw [hFe]
  exact Submodule.add_mem_sup h1 h2

/-- The decomposition is unique: a harmonic polynomial `(1 - |x|²) g` is zero, since `g = 0` by the minimum principle (65beea4 lines 2129-2132). -/
theorem ballMulSpace_inf_harmSpace (hd : 1 ≤ d) (k : ℕ) : ballMulSpace d k ⊓ harmSpace d k = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨g, -, rfl⟩, hh⟩
  have hΔ := (mem_harmSpace.1 hh).2
  have : g = 0 := eq_zero_of_mvLaplacian_ballPoly_mul hd hΔ
  rw [Submodule.mem_bot]
  simp [this]

theorem finrank_degSpace_sub_two (k : ℕ) :
    Module.finrank ℝ (degSpace d ((k : ℤ) - 2)) = if k < 2 then 0 else (k + d - 2).choose d := by
  split_ifs with hk
  · rw [degSpace_neg (by omega)]; exact finrank_bot ℝ _
  · have e : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
    rw [e, finrank_degSpace_natCast]
    congr 1
    omega

/-- `dim Harm_{≤k} = C(k + d, d) - C(k + d - 2, d)` (65beea4 lines 2132-2133). -/
theorem finrank_harmSpace (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (harmSpace d k) = (k + d).choose d - (if k < 2 then 0 else (k + d - 2).choose d) := by
  have hfin : FiniteDimensional ℝ (degSpace d (k : ℤ)) := inferInstance
  have h1 : FiniteDimensional ℝ (ballMulSpace d k) := Submodule.finiteDimensional_of_le (ballMulSpace_le k)
  have h2 : FiniteDimensional ℝ (harmSpace d k) := Submodule.finiteDimensional_of_le (harmSpace_le k)
  have hsup : ballMulSpace d k ⊔ harmSpace d k = degSpace d (k : ℤ) :=
    le_antisymm (sup_le (ballMulSpace_le k) (harmSpace_le k)) (degSpace_le_sup hd k)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (ballMulSpace d k) (harmSpace d k)
  rw [hsup, ballMulSpace_inf_harmSpace hd k, finrank_bot, finrank_degSpace_natCast] at hdim
  have hball : Module.finrank ℝ (ballMulSpace d k) = Module.finrank ℝ (degSpace d ((k : ℤ) - 2)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ mulLeft_ballPoly_injective (degSpace d ((k : ℤ) - 2)))).symm
  rw [hball, finrank_degSpace_sub_two] at hdim
  omega

/-! ### The map `Ξ` as a linear map and `Ξ(Harm_{≤k}) = Harm^∙_{≤k}` (65beea4 lines 2135-2139) -/

theorem discXi_smul (c : ℝ) (f : MvPolynomial (Fin d) ℝ) : discXi d (c • f) = c • discXi d f := by
  rw [discXi_eq_sum (c • f) f.support MvPolynomial.support_smul, discXi_eq_sum f f.support subset_rfl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_C_mul, smul_eq_mul, C_mul, mul_assoc]

/-- `Ξ` as an `ℝ`-linear map `ℝ[x_1, …, x_d] → ℝ[x_1, …, x_d]` (65beea4 lines 2052-2059). -/
noncomputable def XiLin (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun := discXi d
  map_add' := discXi_add
  map_smul' := discXi_smul

theorem XiLin_apply (f : MvPolynomial (Fin d) ℝ) : XiLin d f = discXi d f := rfl

theorem XiLin_injective : Function.Injective (XiLin d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun g hg => discXi_eq_zero g hg

/-- `Ξ` maps `𝒫_k^d` to itself (65beea4 lines 2135-2136: `Ξ` is a map from `𝒫_j^d` to itself; `Ξ(f) - f` has degree at most `k - 2` by `l.discretepolynomial` (b)). -/
theorem XiLin_mem_degSpace (k : ℕ) {f : MvPolynomial (Fin d) ℝ} (hf : f ∈ degSpace d (k : ℤ)) : XiLin d f ∈ degSpace d (k : ℤ) := by
  have h := discXi_sub_deg f k (totalDegree_le_of_mvDegLE hf)
  have h2 : MvDegLE (k : ℤ) (discXi d f - f) := mvDegLE_mono h (by omega)
  have h3 := mvDegLE_add h2 hf
  rwa [sub_add_cancel] at h3

/-- `Ξ` restricted to `𝒫_k^d`. -/
noncomputable def XiRestrict (d k : ℕ) : degSpace d (k : ℤ) →ₗ[ℝ] degSpace d (k : ℤ) :=
  (XiLin d).restrict fun _ hf => XiLin_mem_degSpace k hf

/-- `Ξ` is a bijection from `𝒫_k^d` to itself (65beea4 lines 2135-2136; FILL: injective by `discXi_eq_zero` -- triangular with leading term the identity, `P_k` monic of
degree `k` -- and `𝒫_k^d` is finite-dimensional). -/
theorem XiRestrict_surjective (k : ℕ) : Function.Surjective (XiRestrict d k) := by
  refine LinearMap.injective_iff_surjective.1 ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  exact Subtype.ext (discXi_eq_zero g.1 (congrArg Subtype.val hg))

/-- `Ξ(Harm_{≤k}) = Harm^∙_{≤k}` (65beea4 lines 2136-2138): the discrete harmonic polynomials of degree at most `k` are the image of the harmonic ones under `Ξ`, since
`Ξ` is a bijection of `𝒫_k^d` and `Δ^∙ Ξ = Ξ Δ` (`l.discretepolynomial` (a), `lap_discXi`). -/
theorem discHarmPolySet_eq_map (k : ℕ) : discHarmPolySet d k = ((harmSpace d k).map (XiLin d) : Set (MvPolynomial (Fin d) ℝ)) := by
  ext p
  constructor
  · rintro ⟨hdeg, hlap⟩
    have hp : p ∈ degSpace d (k : ℤ) := mvDegLE_of_totalDegree_le hdeg
    obtain ⟨h, hh⟩ := XiRestrict_surjective k ⟨p, hp⟩
    have hhp : discXi d h.1 = p := congrArg Subtype.val hh
    refine ⟨h.1, mem_harmSpace.2 ⟨totalDegree_le_of_mvDegLE h.2, ?_⟩, hhp⟩
    refine discXi_eq_zero _ (eq_zero_of_mvPolyFun_eq_zero _ fun x => ?_)
    rw [← lap_discXi, hhp, hlap x]
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hdeg, hΔ⟩ := mem_harmSpace.1 hh
    refine ⟨totalDegree_le_of_mvDegLE (XiLin_mem_degSpace k (mvDegLE_of_totalDegree_le hdeg)), fun x => ?_⟩
    rw [XiLin_apply, lap_discXi, hΔ, discXi_zero]
    simp [mvPolyFun]

/-! ### `l.dimension` -/

/-- `l.dimension` (65beea4 lines 2109-2140): for `d ≥ 1` and `k ≥ 0`, the space of discrete harmonic polynomials of degree at most `k` in `x_1, …, x_d` has dimension
`C(k + d, d) - C(k + d - 2, d)`, the second binomial coefficient being zero for `k < 2`. -/
theorem dimension (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (discHarmPolySet d k)) = (k + d).choose d - (if k < 2 then 0 else (k + d - 2).choose d) := by
  rw [discHarmPolySet_eq_map, Submodule.span_eq,
    ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (XiLin d) XiLin_injective (harmSpace d k)), finrank_harmSpace hd]

end LaplacianGrowth.PolynomialDimension
