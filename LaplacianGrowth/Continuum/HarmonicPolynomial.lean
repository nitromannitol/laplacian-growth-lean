import LaplacianGrowth.Continuum.DirichletUniqueness
import LaplacianGrowth.Potential.DiscreteHarmonicPoly
import LaplacianGrowth.Potential.Taylor

/-!
# `l.harmonicextensionofpolynomial`: the harmonic extension of a polynomial from the unit sphere

Book: `chapter-continuous-potential-theory.tex` ("CP") lines 459-471 (pin `65beea4`). Let `B = 𝔹(0, 1) ⊂ ℝ^d` and `F ∈ ℝ[x_1, …, x_d]` of total degree `m`. There is a polynomial `h`
of total degree at most `m` with `Δh = 0` and `h = F` on `∂B`; moreover `F = (1 - |x|²) g + h` with `g` a polynomial of total degree at most `m - 2`.

The proof is the book's (CP 469-471). `V_m` is the space of polynomials of total degree at most `m` (`degSpace`, `V_m = {0}` for `m < 0`), `Δ` maps `V_m` to `V_{m-2}`
(`mvDegLE_mvLaplacian`) and multiplication by `1 - |x|²` is a linear map `V_{m-2} → V_m` (`mvDegLE_ballPoly_mul`). If `(1 - |x|²) g` is harmonic in `B`, it is zero in `B` by
the minimum principle, so `g = 0` (`eq_zero_of_mvLaplacian_ballPoly_mul`); hence `g ↦ Δ((1 - |x|²) g)` is an injective linear map of `V_{m-2}` to itself
(`ballLapRestrict_injective`), so surjective since `V_{m-2}` is finite-dimensional (`ballLapRestrict_surjective`); pick `g` with `Δ((1 - |x|²) g) = ΔF` and set
`h = F - (1 - |x|²) g` (`harmonicextensionofpolynomial`).

Book-line map:
* CP 456 ("`Δ` maps `V_m` to `V_{m-2}`", "multiplication by `|x|²` is a linear map `V_{m-2} → V_m`"): `degSpace`, `mvDegLE_pderiv`, `mvDegLE_mvLaplacian`, `mvDegLE_ballPoly_mul`.
* CP 470 ("`(1 - |x|²) g` harmonic in `B` is identically zero in `B` by the minimum principle, so `g` is the zero polynomial"):
  `eq_zero_of_mvLaplacian_ballPoly_mul`, the minimum principle through the Dirichlet uniqueness `eq_of_isHarmonicR_of_eq_on_sphere` (for the function and its negative, against `0`).
* CP 470 ("injective linear map from `V_{m-2}` to itself", "finite-dimensional, so surjective"): `ballLapRestrict`, `ballLapRestrict_injective`, `ballLapRestrict_surjective`.
* CP 470 (the choice of `g`, `h = F - (1 - |x|²) g`, the degree of `h`, `Δh = 0`, `h = F` on `∂B` since `1 - |x|²` vanishes there): `harmonicextensionofpolynomial`.

FILLs (steps the book omits):
* `polyEval`, `contDiff_polyEval`, `hasDerivAt_polyEval_line`, `euclLaplacian_polyEval`, `isHarmonicR_polyEval`: the formal Laplacian `mvLaplacian` of a polynomial against the analytic one
  (`euclLaplacian` of the function), so that `mvLaplacian = 0` gives `IsHarmonicR`, to which the minimum principle (stated through `IsMVHarmonicOn`, bridge of CP 375) applies.
* `eq_zero_of_polyEval_eq_zero_on_ball`: a polynomial vanishing on the open unit ball is the zero polynomial.
* `ballPoly_ne_zero` and `mul_eq_zero`: `(1 - |x|²) g = 0` forces `g = 0` (no zero divisors).
* `mvDegLE_pderiv_monomial`, `mvDegLE_pderiv`, `mvDegLE_mvLaplacian`: the degree bounds for `Δ` on monomials, summed.
-/

open MvPolynomial Metric Set

namespace LaplacianGrowth.Continuum

open LaplacianGrowth LaplacianGrowth.DiscretePolynomial

variable {d : ℕ}

/-- The function `ℝ^d → ℝ` of a polynomial `p ∈ ℝ[x_1, …, x_d]`. -/
noncomputable def polyEval (d : ℕ) (p : MvPolynomial (Fin d) ℝ) : EucSpace d → ℝ := fun x => eval (fun i => x i) p

theorem polyEval_add (p q : MvPolynomial (Fin d) ℝ) (x : EucSpace d) :
    polyEval d (p + q) x = polyEval d p x + polyEval d q x := by simp [polyEval]

theorem polyEval_mul (p q : MvPolynomial (Fin d) ℝ) (x : EucSpace d) :
    polyEval d (p * q) x = polyEval d p x * polyEval d q x := by simp [polyEval]

theorem polyEval_sub (p q : MvPolynomial (Fin d) ℝ) (x : EucSpace d) :
    polyEval d (p - q) x = polyEval d p x - polyEval d q x := by simp [polyEval]

theorem polyEval_zero (x : EucSpace d) : polyEval d 0 x = 0 := by simp [polyEval]

theorem polyEval_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) (x : EucSpace d) :
    polyEval d (∑ i ∈ s, f i) x = ∑ i ∈ s, polyEval d (f i) x := by
  simp only [polyEval, map_sum]

theorem contDiff_polyEval (p : MvPolynomial (Fin d) ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (polyEval d p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : polyEval d (C a) = fun _ => a := by funext x; simp [polyEval]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : polyEval d (p + q) = fun x => polyEval d p x + polyEval d q x := funext (polyEval_add p q)
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : polyEval d (p * X j) = fun x => polyEval d p x * x j := by
      funext x; simp [polyEval]
    rw [this]
    exact hp.mul ((EuclideanSpace.proj j : EucSpace d →L[ℝ] ℝ).contDiff)


/-! ### The Laplacian of the function of a polynomial -/

theorem eval_piSingle (y : Fin d → ℝ) (i j : Fin d) :
    eval y ((Pi.single i 1 : Fin d → MvPolynomial (Fin d) ℝ) j) = (Pi.single i 1 : Fin d → ℝ) j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The derivative of `t ↦ p(x + t 𝐞_i)` is the function of `∂p/∂x_i` (the chain rule for a polynomial along a coordinate line; FILL: the formal Laplacian `mvLaplacian`
against the analytic one). -/
theorem hasDerivAt_polyEval_line (p : MvPolynomial (Fin d) ℝ) (x : EucSpace d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => polyEval d p (x + t • eucBasis d i)) (polyEval d (pderiv i p) (x + s • eucBasis d i)) s := by
  classical
  have hco : ∀ j, HasDerivAt (fun t : ℝ => (x + t • eucBasis d i) j) ((Pi.single i (1 : ℝ) : Fin d → ℝ) j) s := by
    intro j
    have e : (fun t : ℝ => (x + t • eucBasis d i) j) = fun t => x j + t * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j) := by
      funext t
      simp [eucBasis, PiLp.single_apply, Pi.single_apply]
    rw [e]
    simpa using ((hasDerivAt_id s).mul_const ((Pi.single i (1 : ℝ) : Fin d → ℝ) j)).const_add (x j)
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : (fun t : ℝ => polyEval d (C a) (x + t • eucBasis d i)) = fun _ => a := by funext t; simp [polyEval]
    rw [e, show polyEval d (pderiv i (C a)) (x + s • eucBasis d i) = 0 by simp [polyEval]]
    exact hasDerivAt_const s a
  | add p q hp hq =>
    have e : (fun t : ℝ => polyEval d (p + q) (x + t • eucBasis d i)) =
        fun t => polyEval d p (x + t • eucBasis d i) + polyEval d q (x + t • eucBasis d i) := funext fun t => polyEval_add p q _
    rw [e, map_add, polyEval_add]
    exact hp.add hq
  | mul_X p j hp =>
    have e : (fun t : ℝ => polyEval d (p * X j) (x + t • eucBasis d i)) =
        fun t => polyEval d p (x + t • eucBasis d i) * (x + t • eucBasis d i) j := by
      funext t; simp [polyEval]
    have e2 : polyEval d (pderiv i (p * X j)) (x + s • eucBasis d i) =
        polyEval d (pderiv i p) (x + s • eucBasis d i) * (x + s • eucBasis d i) j +
          polyEval d p (x + s • eucBasis d i) * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
      rw [Derivation.leibniz, pderiv_X]
      simp only [polyEval, smul_eq_mul, map_add, map_mul, eval_X, eval_piSingle]
      ring
    rw [e, e2]
    exact hp.mul (hco j)

/-- `Δ` of the function of a polynomial is the function of the formal Laplacian: `Δ (p(x)) = (Δ p)(x)` (FILL: the formal Laplacian `mvLaplacian` against the analytic
`euclLaplacian`, used by the book's "harmonic" for a polynomial in `l.harmonicextensionofpolynomial`). -/
theorem euclLaplacian_polyEval (p : MvPolynomial (Fin d) ℝ) (x : EucSpace d) :
    euclLaplacian d (polyEval d p) x = polyEval d (mvLaplacian d p) x := by
  rw [LaplacianGrowth.Taylor.euclLaplacian_eq, mvLaplacian, polyEval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl := LaplacianGrowth.Taylor.iteratedDeriv_line (f := polyEval d p) (Ω := Set.univ) isOpen_univ (k := 2)
    (by exact_mod_cast (contDiff_polyEval p 2).contDiffOn) x (eucBasis d i) 2 le_rfl 0 (Set.mem_univ _)
  rw [zero_smul, add_zero] at hl
  unfold purePartial
  rw [← hl, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun t : ℝ => polyEval d p (x + t • eucBasis d i)) =
      fun s => polyEval d (pderiv i p) (x + s • eucBasis d i) := funext fun s => (hasDerivAt_polyEval_line p x i s).deriv
  rw [h1, (hasDerivAt_polyEval_line (pderiv i p) x i 0).deriv, zero_smul, add_zero]

/-- A polynomial with `Δ p = 0` (formally) gives a function harmonic in any open set (`IsHarmonicR`). -/
theorem isHarmonicR_polyEval {p : MvPolynomial (Fin d) ℝ} (h : mvLaplacian d p = 0) (Ω : Set (EucSpace d)) :
    IsHarmonicR d Ω (polyEval d p) :=
  ⟨(contDiff_polyEval p 2).contDiffOn, fun x _ => by rw [euclLaplacian_polyEval, h, polyEval_zero]⟩

/-! ### The polynomial `1 - |x|²` -/

/-- The polynomial `1 - |x|² = 1 - ∑ x_i²`. -/
noncomputable def ballPoly (d : ℕ) : MvPolynomial (Fin d) ℝ := 1 - ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2

theorem polyEval_ballPoly (x : EucSpace d) : polyEval d (ballPoly d) x = 1 - ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [polyEval, ballPoly]

theorem polyEval_ballPoly_mul_of_mem_sphere (g : MvPolynomial (Fin d) ℝ) {x : EucSpace d} (hx : x ∈ sphere (0 : EucSpace d) 1) :
    polyEval d (ballPoly d * g) x = 0 := by
  rw [polyEval_mul, polyEval_ballPoly, mem_sphere_zero_iff_norm.1 hx]
  simp

theorem ballPoly_ne_zero : ballPoly d ≠ 0 := by
  intro h
  have := congrArg (fun q => polyEval d q 0) h
  simp [polyEval_ballPoly, polyEval_zero] at this

/-- A polynomial that vanishes on the open unit ball is the zero polynomial (FILL: "a polynomial vanishing on the open unit ball is the zero polynomial"). -/
theorem eq_zero_of_polyEval_eq_zero_on_ball (hd : 1 ≤ d) (q : MvPolynomial (Fin d) ℝ) (h : ∀ x ∈ ball (0 : EucSpace d) 1, polyEval d q x = 0) :
    q = 0 := by
  have hε : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  refine MvPolynomial.funext_set (fun _ : Fin d => Set.Ioo (-(1 / ((d : ℝ) + 1))) (1 / ((d : ℝ) + 1)))
    (fun _ => Set.Ioo_infinite (by linarith)) (fun x hx => ?_)
  have hxb : (WithLp.toLp 2 x : EucSpace d) ∈ ball (0 : EucSpace d) 1 := by
    rw [mem_ball_zero_iff]
    have hx2 : ∀ i, x i ^ 2 ≤ (1 / ((d : ℝ) + 1)) ^ 2 := fun i => by
      have := hx i (Set.mem_univ i)
      exact sq_le_sq' (by linarith [this.1]) this.2.le
    have hsum : ‖(WithLp.toLp 2 x : EucSpace d)‖ ^ 2 ≤ (d : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (WithLp.toLp 2 x : EucSpace d).ofLp i ^ 2 = ∑ i, x i ^ 2 := by simp
        _ ≤ ∑ _i : Fin d, (1 / ((d : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ => hx2 i
        _ = _ := by simp
    have hlt : (d : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith
    by_contra hcon
    have hcon := not_lt.1 hcon
    nlinarith [norm_nonneg (WithLp.toLp 2 x : EucSpace d)]
  have := h _ hxb
  simpa [polyEval] using this

/-- The core of the minimum principle step of `l.harmonicextensionofpolynomial` (65beea4 line 470): if `(1 - |x|²) g` is harmonic (`Δ ((1 - |x|²) g) = 0`), then
`g = 0`. Book: "`(1 - |x|²) g` is identically zero in `B` by the minimum principle, so `g` is the zero polynomial"; the minimum principle is used through the uniqueness
for the Dirichlet problem on the ball (`eq_of_isHarmonicR_of_eq_on_sphere`, the minimum principle for the function and its negative, against `0`). FILLs: a polynomial
vanishing on the open unit ball is the zero polynomial (`eq_zero_of_polyEval_eq_zero_on_ball`), and `(1 - |x|²) g = 0` forces `g = 0` (no zero divisors). -/
theorem eq_zero_of_mvLaplacian_ballPoly_mul (hd : 1 ≤ d) {g : MvPolynomial (Fin d) ℝ} (h : mvLaplacian d (ballPoly d * g) = 0) : g = 0 := by
  have hu := isHarmonicR_polyEval h (ball (0 : EucSpace d) 1)
  have h0 : mvLaplacian d (0 : MvPolynomial (Fin d) ℝ) = 0 := by simp [mvLaplacian]
  have hv := isHarmonicR_polyEval h0 (ball (0 : EucSpace d) 1)
  have hzero := eq_of_isHarmonicR_of_eq_on_sphere hd hu hv (contDiff_polyEval _ 0).continuous.continuousOn
    (contDiff_polyEval _ 0).continuous.continuousOn
    (fun x hx => by rw [polyEval_ballPoly_mul_of_mem_sphere g hx, polyEval_zero])
  have hq : ballPoly d * g = 0 :=
    eq_zero_of_polyEval_eq_zero_on_ball hd _ fun x hx => by
      rw [hzero x (ball_subset_closedBall hx), polyEval_zero]
  exact (mul_eq_zero.1 hq).resolve_left ballPoly_ne_zero


/-! ### Degree bookkeeping: `Δ` maps `V_m` to `V_{m-2}` (65beea4 line 456) -/

theorem sum_sub_single (u : Fin d →₀ ℕ) (i : Fin d) (hi : 1 ≤ u i) :
    ((u - Finsupp.single i 1).sum fun _ e => e) + 1 = u.sum fun _ e => e := by
  have h : u - Finsupp.single i 1 + Finsupp.single i 1 = u := tsub_add_cancel_of_le (by rwa [Finsupp.single_le_iff])
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem mvDegLE_pderiv_monomial (i : Fin d) (u : Fin d →₀ ℕ) (c : ℝ) {n : ℤ} (hu : ((u.sum fun _ e => e : ℕ) : ℤ) ≤ n) :
    MvDegLE (n - 1) (pderiv i (monomial u c)) := by
  rw [pderiv_monomial]
  by_cases hc : c * (u i : ℝ) = 0
  · rw [hc, map_zero]; exact mvDegLE_zero _
  · have hui : 1 ≤ u i := Nat.one_le_iff_ne_zero.2 fun h0 => hc (by simp [h0])
    have h1 : (((u - Finsupp.single i 1).sum fun _ e => e : ℕ) : ℤ) + 1 = ((u.sum fun _ e => e : ℕ) : ℤ) := by
      exact_mod_cast sum_sub_single u i hui
    refine Or.inr ⟨by omega, ?_⟩
    rw [totalDegree_monomial _ hc]
    omega

theorem mvDegLE_pderiv (i : Fin d) {n : ℤ} {p : MvPolynomial (Fin d) ℝ} (h : MvDegLE n p) : MvDegLE (n - 1) (pderiv i p) := by
  rcases h with rfl | ⟨h0, h1⟩
  · rw [map_zero]; exact mvDegLE_zero _
  · rw [as_sum p, map_sum]
    refine mvDegLE_sum _ _ fun m hm => mvDegLE_pderiv_monomial i m _ ?_
    have := le_totalDegree hm
    have h2 : ((m.sum fun _ e => e : ℕ) : ℤ) ≤ (p.totalDegree : ℤ) := by exact_mod_cast this
    exact h2.trans h1

/-- `Δ` maps the polynomials of degree at most `n` to those of degree at most `n - 2` (65beea4 line 456: "`Δ` maps `V_m` to `V_{m-2}`"). -/
theorem mvDegLE_mvLaplacian {n : ℤ} {p : MvPolynomial (Fin d) ℝ} (h : MvDegLE n p) : MvDegLE (n - 2) (mvLaplacian d p) := by
  unfold mvLaplacian
  refine mvDegLE_sum _ _ fun i _ => ?_
  exact mvDegLE_cast (mvDegLE_pderiv i (mvDegLE_pderiv i h)) (by ring)

theorem mvDegLE_ballPoly : MvDegLE 2 (ballPoly d) := by
  unfold ballPoly
  refine mvDegLE_sub ?_ ?_
  · have := mvDegLE_mono (mvDegLE_C (d := d) 1) (show (0 : ℤ) ≤ 2 by norm_num)
    rwa [map_one] at this
  · exact mvDegLE_sum _ _ fun i _ => by simpa using mvDegLE_Xpow i 2

/-- Multiplication by `1 - |x|²` is a linear map `V_{m-2} → V_m` (65beea4 line 456). -/
theorem mvDegLE_ballPoly_mul {n : ℤ} {g : MvPolynomial (Fin d) ℝ} (hg : MvDegLE n g) : MvDegLE (n + 2) (ballPoly d * g) :=
  mvDegLE_cast (mvDegLE_mul mvDegLE_ballPoly hg) (by ring)

theorem totalDegree_le_of_mvDegLE {p : MvPolynomial (Fin d) ℝ} {k : ℕ} (h : MvDegLE (k : ℤ) p) : p.totalDegree ≤ k := by
  rcases h with rfl | ⟨-, h⟩
  · simp
  · exact_mod_cast h

/-- `V_n`, the vector space of polynomials in `ℝ[x_1, …, x_d]` of total degree at most `n`, with `V_n = {0}` when `n < 0` (65beea4 line 456; the same space is
`𝒫_j^d` of `l.dimension`, 65beea4 line 2122). -/
def degSpace (d : ℕ) (n : ℤ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) where
  carrier := {p | MvDegLE n p}
  add_mem' := mvDegLE_add
  zero_mem' := mvDegLE_zero n
  smul_mem' c p hp := by
    have := mvDegLE_mul (mvDegLE_C c) hp
    rw [zero_add] at this
    rwa [smul_eq_C_mul]

theorem mem_degSpace {n : ℤ} {p : MvPolynomial (Fin d) ℝ} : p ∈ degSpace d n ↔ MvDegLE n p := Iff.rfl

theorem degSpace_natCast (k : ℕ) : degSpace d (k : ℤ) = restrictTotalDegree (Fin d) ℝ k := by
  ext p
  rw [mem_degSpace, mem_restrictTotalDegree]
  exact ⟨totalDegree_le_of_mvDegLE, mvDegLE_of_totalDegree_le⟩

theorem degSpace_neg {n : ℤ} (hn : n < 0) : degSpace d n = ⊥ := by
  ext p
  rw [mem_degSpace, Submodule.mem_bot]
  constructor
  · rintro (h | ⟨h0, -⟩)
    · exact h
    · omega
  · rintro rfl; exact mvDegLE_zero n

instance moduleFinite_degSpace (n : ℤ) : Module.Finite ℝ (degSpace d n) := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [degSpace_natCast]; infer_instance
  · rw [degSpace_neg hn]; infer_instance

/-- `Δ` as a linear map. -/
noncomputable def mvLapLin (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem mvLapLin_apply (p : MvPolynomial (Fin d) ℝ) : mvLapLin d p = mvLaplacian d p := by
  simp [mvLapLin, mvLaplacian, LinearMap.sum_apply]

/-- `g ↦ Δ((1 - |x|²) g)` as a linear map on `ℝ[x_1, …, x_d]` (65beea4 line 470). -/
noncomputable def ballLap (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  mvLapLin d ∘ₗ LinearMap.mulLeft ℝ (ballPoly d)

theorem ballLap_apply (g : MvPolynomial (Fin d) ℝ) : ballLap d g = mvLaplacian d (ballPoly d * g) := by
  simp [ballLap, mvLapLin_apply]

theorem ballLap_mem (n : ℤ) {g : MvPolynomial (Fin d) ℝ} (hg : g ∈ degSpace d n) : ballLap d g ∈ degSpace d n := by
  rw [ballLap_apply]
  exact mvDegLE_cast (mvDegLE_mvLaplacian (mvDegLE_ballPoly_mul hg)) (by ring)

/-- The injective linear map `g ↦ Δ((1 - |x|²) g)` of `V_n` to itself (65beea4 line 470: injective by the minimum principle, `eq_zero_of_mvLaplacian_ballPoly_mul`). -/
noncomputable def ballLapRestrict (d : ℕ) (n : ℤ) : degSpace d n →ₗ[ℝ] degSpace d n :=
  (ballLap d).restrict fun _ hg => ballLap_mem n hg

theorem ballLapRestrict_injective (hd : 1 ≤ d) (n : ℤ) : Function.Injective (ballLapRestrict d n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have h : ballLap d g.1 = 0 := congrArg Subtype.val hg
  rw [ballLap_apply] at h
  exact Subtype.ext (eq_zero_of_mvLaplacian_ballPoly_mul hd h)

/-- Since `V_n` is finite-dimensional, the injective map is also surjective (65beea4 line 470). -/
theorem ballLapRestrict_surjective (hd : 1 ≤ d) (n : ℤ) : Function.Surjective (ballLapRestrict d n) :=
  LinearMap.injective_iff_surjective.1 (ballLapRestrict_injective hd n)

/-! ### `l.harmonicextensionofpolynomial` (65beea4 lines 460-471) -/

/-- `l.harmonicextensionofpolynomial` (65beea4 line 461), in the form of the Book statement. -/
theorem harmonicextensionofpolynomial (hd : 1 ≤ d) (F : MvPolynomial (Fin d) ℝ) :
    ∃ h g : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ F.totalDegree ∧ mvLaplacian d h = 0 ∧
      (∀ x ∈ sphere (0 : EucSpace d) 1, eval (fun i => x i) h = eval (fun i => x i) F) ∧
      F = (1 - ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2) * g + h ∧ MvDegLE ((F.totalDegree : ℤ) - 2) g := by
  have hF : F ∈ degSpace d (F.totalDegree : ℤ) := mvDegLE_of_totalDegree_le le_rfl
  have hΔF : mvLaplacian d F ∈ degSpace d ((F.totalDegree : ℤ) - 2) := mvDegLE_mvLaplacian hF
  obtain ⟨g, hg⟩ := ballLapRestrict_surjective hd ((F.totalDegree : ℤ) - 2) ⟨_, hΔF⟩
  have hg' : mvLaplacian d (ballPoly d * g.1) = mvLaplacian d F := by
    rw [← ballLap_apply]; exact congrArg Subtype.val hg
  have hmul : ballPoly d * g.1 ∈ degSpace d (F.totalDegree : ℤ) :=
    mvDegLE_cast (mvDegLE_ballPoly_mul g.2) (by ring)
  refine ⟨F - ballPoly d * g.1, g.1, ?_, ?_, ?_, ?_, g.2⟩
  · exact totalDegree_le_of_mvDegLE (Submodule.sub_mem _ hF hmul)
  · rw [← mvLapLin_apply, map_sub, mvLapLin_apply, mvLapLin_apply, hg', sub_self]
  · intro x hx
    have := polyEval_ballPoly_mul_of_mem_sphere g.1 hx
    have h2 : polyEval d (F - ballPoly d * g.1) x = polyEval d F x := by rw [polyEval_sub, this, sub_zero]
    exact h2
  · show F = ballPoly d * g.1 + (F - ballPoly d * g.1)
    ring

end LaplacianGrowth.Continuum
