import LaplacianGrowth.Potential.ExercisesPeriodicQuadratic
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Potential.PolynomialDimension

/-!
# `x.periodiclaplacian` and `x.Laplacianpoly`: functions of polynomial growth with a periodic or a polynomial Laplacian

`chapter-discrete-potential-theory.tex` (65beea4), lines 3222 and 3235; solutions in `chapter-solutions.tex`, lines 2577-2588 and 2590-2599.

Solution-line map.
* `x.periodiclaplacian`, lines 2578-2579 (`x.quadraticplusperiodic` gives `c` and a periodic `F` with `Δ^∙ u = Δ^∙ (F + c |x|²)`), 2580 (`h = u - F - c |x|²`
  is discrete harmonic with polynomial growth), 2580-2581 (hence a polynomial by `t.polynomialgrowth`), 2582-2587 (`u = F + P`, `P = c |x|² + h`):
  `exists_periodic_add_poly`.
* `x.Laplacianpoly`, lines 2591-2592 (the case `Δ^∙ f = 0`), 2592-2596 (`k` the degree of `Δ^∙ f`; by `l.dimension` and rank-nullity `Δ^∙` maps the
  polynomials of degree at most `k + 2` onto those of degree at most `k`): `finrank_ker_lapRestrict`, `exists_poly_laplacian_eq`; lines 2596-2598 (`f - F` is
  discrete harmonic and of polynomial growth, hence a polynomial, and so is `f`): `isPoly_of_laplacian_poly`.

FILLs (steps the solutions omit): `bounded_of_periodic` (a periodic function is bounded), `abs_mvPolyFun_le` (a polynomial is bounded by a power of `|x|`),
`growth_aux`, `tendsto_growth_sub` (the difference of a function of polynomial growth and a function bounded by a power of `|x|` has polynomial growth),
`lapPolyLin_mem` (`Δ^∙` maps the polynomials of degree at most `k + 2` into those of degree at most `k`, by `l.discretepolynomial`).
-/

open MvPolynomial Filter Topology

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.DiscretePolynomial

variable {d : ℕ}

/-! ### Polynomial growth (FILL) -/

/-- The Laplacian of a difference is the difference of the Laplacians. -/
theorem laplacian_sub {V : Type*} (G : Digraph V) (f g : V → ℝ) (x : V) :
    G.laplacian (fun z => f z - g z) x = G.laplacian f x - G.laplacian g x := by
  simp only [Digraph.laplacian, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `|x| → ∞` along the cofinite filter of `ℤ^d`. -/
theorem tendsto_zdNorm_cofinite : Tendsto (zdNorm : (Fin d → ℤ) → ℝ) cofinite atTop := by
  refine tendsto_atTop.2 fun R => ?_
  rw [eventually_cofinite]
  exact (PolynomialGrowth.finite_zdBall (d := d) R).subset fun x hx => not_le.1 hx

/-- FILL (solution line 2580, "with polynomial growth"): a periodic function on `ℤ^d` is bounded, by the sum of its absolute values over one period. -/
theorem bounded_of_periodic {F : (Fin d → ℤ) → ℝ} {M : ℕ} (hM : 0 < M) (hF : ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |F x| ≤ B := by
  refine ⟨∑ r ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) (M : ℤ)), |F r|, Finset.sum_nonneg fun r _ => abs_nonneg _, fun x => ?_⟩
  have hM' : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hx : x = (fun i => x i % (M : ℤ)) + (M : ℤ) • (fun i => x i / (M : ℤ)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (x i) (M : ℤ)).symm
  have hmem : (fun i => x i % (M : ℤ)) ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) (M : ℤ)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨Int.emod_nonneg _ hM'.ne', (Int.emod_lt_of_pos _ hM').le⟩
  have h1 : F x = F (fun i => x i % (M : ℤ)) := by
    conv_lhs => rw [hx]
    exact hF _ _
  rw [h1]
  exact Finset.single_le_sum (f := fun r => |F r|) (fun r _ => abs_nonneg _) hmem

/-- FILL (solution line 2597, "of polynomial growth"): the function of a polynomial `p` is bounded by a constant times `|x|^{deg p}` for `|x| ≥ 1`. -/
theorem abs_mvPolyFun_le (p : MvPolynomial (Fin d) ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Fin d → ℤ, 1 ≤ zdNorm x → |mvPolyFun d p x| ≤ A * zdNorm x ^ p.totalDegree := by
  refine ⟨∑ v ∈ p.support, |p.coeff v|, Finset.sum_nonneg fun v _ => abs_nonneg _, fun x hx => ?_⟩
  unfold mvPolyFun
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  have h1 : ∏ i, |((x i : ℤ) : ℝ) ^ v i| ≤ ∏ i, zdNorm x ^ v i := by
    refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm x i) _
  have h2 : ∑ i, v i ≤ p.totalDegree := by
    have h := MvPolynomial.le_totalDegree hv
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  calc ∏ i, |((x i : ℤ) : ℝ) ^ v i| ≤ ∏ i, zdNorm x ^ v i := h1
    _ = zdNorm x ^ ∑ i, v i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ zdNorm x ^ p.totalDegree := pow_le_pow_right₀ hx h2

/-- FILL: the inequality of real numbers behind `tendsto_growth_sub`. -/
theorem growth_aux {a b A r s t : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t) (hb : b ≤ a + A * t) :
    b / (s * (t * r)) ≤ a / s + A * r⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (a / s + A * r⁻¹) * (s * (t * r)) = a * (t * r) + A * s * t := by
    calc (a / s + A * r⁻¹) * (s * (t * r)) = (a / s * s) * (t * r) + A * s * t * (r⁻¹ * r) := by ring
      _ = a * (t * r) + A * s * t := by rw [div_mul_cancel₀ _ hs0.ne', inv_mul_cancel₀ hr0.ne', mul_one]
  rw [e]
  have h1 : 1 ≤ t * r := by nlinarith
  nlinarith [mul_nonneg ha (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hA (sub_nonneg.2 hs)) ht0.le]

/-- FILL (solution lines 2580 and 2597, "with polynomial growth"): if `|u(x)|/|x|^n → 0` and `|g(x)| ≤ A |x|^m` for `|x| ≥ 1`, then
`|u(x) - g(x)|/|x|^{n+m+1} → 0` as `|x| → ∞`. -/
theorem tendsto_growth_sub {u g : (Fin d → ℤ) → ℝ} {n m : ℕ} (hu : Tendsto (fun x => |u x| / zdNorm x ^ n) cofinite (𝓝 0))
    {A : ℝ} (hA : 0 ≤ A) (hg : ∀ x : Fin d → ℤ, 1 ≤ zdNorm x → |g x| ≤ A * zdNorm x ^ m) :
    Tendsto (fun x => |u x - g x| / zdNorm x ^ (n + m + 1)) cofinite (𝓝 0) := by
  have hinv : Tendsto (fun x : Fin d → ℤ => (zdNorm x)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_zdNorm_cofinite
  have hsum : Tendsto (fun x : Fin d → ℤ => |u x| / zdNorm x ^ n + A * (zdNorm x)⁻¹) cofinite (𝓝 0) := by
    have h := hu.add (hinv.const_mul A)
    simpa using h
  have hev : ∀ᶠ x : Fin d → ℤ in cofinite, 1 ≤ zdNorm x := tendsto_zdNorm_cofinite.eventually_ge_atTop 1
  refine squeeze_zero' (Filter.Eventually.of_forall fun x =>
    div_nonneg (abs_nonneg _) (pow_nonneg (BallExit.zdNorm_nonneg x) _)) ?_ hsum
  filter_upwards [hev] with x hx
  have e : zdNorm x ^ (n + m + 1) = zdNorm x ^ n * (zdNorm x ^ m * zdNorm x) := by
    rw [add_assoc, pow_add, pow_succ]
  rw [e]
  exact growth_aux (abs_nonneg _) hA hx (one_le_pow₀ hx) (one_le_pow₀ hx)
    ((abs_sub (u x) (g x)).trans (add_le_add le_rfl (hg x hx)))

/-! ### `x.periodiclaplacian` -/

/-- `x.periodiclaplacian` (solution lines 2578-2587): by `x.quadraticplusperiodic` (`ExercisesPeriodic.exists_quadratic_plus_periodic`) there are `c ∈ ℝ`
and a periodic function `F` such that `Δ^∙ u = Δ^∙ (F + c |x|²)`, so `h = u - F - c |x|²` is discrete harmonic with polynomial growth (FILL:
`bounded_of_periodic`, `tendsto_growth_sub`), hence a polynomial by `t.polynomialgrowth` (`PolynomialGrowth.polynomialgrowth`), and `u = F + P` with
`P(x) = c |x|² + h(x)`. -/
theorem exists_periodic_add_poly (hd : 2 ≤ d) (u : (Fin d → ℤ) → ℝ)
    (hgrow : ∃ n : ℕ, Tendsto (fun x => |u x| / zdNorm x ^ n) cofinite (𝓝 0))
    (hper : ∃ m : ℕ, 0 < m ∧ ∀ x y : Fin d → ℤ, (zd d).laplacian u (x + (m : ℤ) • y) = (zd d).laplacian u x) :
    ∃ (F : (Fin d → ℤ) → ℝ) (P : MvPolynomial (Fin d) ℝ), (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      (∀ x : Fin d → ℤ, u x = F x + mvPolyFun d P x) ∧
      ∃ (c : ℝ) (h : MvPolynomial (Fin d) ℝ), (∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d h) x = 0) ∧
        ∀ x : Fin d → ℤ, mvPolyFun d P x = c * zdNorm x ^ 2 + mvPolyFun d h x := by
  obtain ⟨n, hn⟩ := hgrow
  -- lines 2578-2579: `x.quadraticplusperiodic` for `Δ^∙ u`
  obtain ⟨c, F, ⟨M, hM, hFM⟩, hlap⟩ := ExercisesPeriodic.exists_quadratic_plus_periodic (by omega) ((zd d).laplacian u) hper
  -- line 2580: `h = u - F - c |x|²` is discrete harmonic
  have hharm : ∀ x, (zd d).laplacian (fun z => u z - (F z + c * zdNorm z ^ 2)) x = 0 := fun x => by
    rw [laplacian_sub, ← hlap x, sub_self]
  -- line 2580: `h` has polynomial growth
  obtain ⟨B, hB0, hB⟩ := bounded_of_periodic hM hFM
  have hbd : ∀ x : Fin d → ℤ, 1 ≤ zdNorm x → |F x + c * zdNorm x ^ 2| ≤ (B + |c|) * zdNorm x ^ 2 := by
    intro x hx
    have h1 := abs_le.1 (hB x)
    have h2 : (1 : ℝ) ≤ zdNorm x ^ 2 := one_le_pow₀ hx
    have h3 : -(|c| * zdNorm x ^ 2) ≤ c * zdNorm x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le c) (by positivity : (0 : ℝ) ≤ zdNorm x ^ 2)
      linarith
    have h4 : c * zdNorm x ^ 2 ≤ |c| * zdNorm x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hB0 (sub_nonneg.2 h2), h1.1, h1.2]
  have hg := tendsto_growth_sub hn (add_nonneg hB0 (abs_nonneg c)) hbd
  -- lines 2580-2581: hence a polynomial, by `t.polynomialgrowth`
  obtain ⟨p, -, hp⟩ := PolynomialGrowth.polynomialgrowth hd _ hharm _ hg
  -- lines 2582-2587: `u = F + P` with `P(x) = c |x|² + h(x)`
  have hnorm : ∀ x : Fin d → ℤ, zdNorm x ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := fun x => by
    unfold zdNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hP : ∀ x : Fin d → ℤ, mvPolyFun d (C c * ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2 + p) x =
      c * zdNorm x ^ 2 + mvPolyFun d p x := fun x => by
    rw [hnorm x]
    simp [mvPolyFun]
  refine ⟨F, C c * ∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2 + p, ⟨M, hM, hFM⟩, fun x => ?_, c, p, fun x => ?_, hP⟩
  · have h : u x - (F x + c * zdNorm x ^ 2) = mvPolyFun d p x := congrFun hp x
    rw [hP x, ← h]
    ring
  · rw [← hp]
    exact hharm x

/-! ### `x.Laplacianpoly` -/

/-- The function on `ℤ^d` of a polynomial, as a linear map. -/
noncomputable def polyFunLin (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ((Fin d → ℤ) → ℝ) where
  toFun := mvPolyFun d
  map_add' p q := by funext x; simp [mvPolyFun]
  map_smul' c p := by funext x; simp [mvPolyFun]

theorem polyFunLin_apply (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) : polyFunLin d p x = mvPolyFun d p x := rfl

/-- A polynomial is determined by its function on `ℤ^d` (`DiscretePolynomial.eq_zero_of_mvPolyFun_eq_zero`). -/
theorem polyFunLin_injective : Function.Injective (polyFunLin d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  exact eq_zero_of_mvPolyFun_eq_zero g fun x => congrFun hg x

/-- The Laplacian of a graph as a linear map on the functions on the vertices. -/
noncomputable def lapLin {V : Type*} (G : Digraph V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := fun x => G.laplacian f x
  map_add' f g := by
    funext x
    show G.laplacian (f + g) x = G.laplacian f x + G.laplacian g x
    simp only [Digraph.laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    funext x
    show G.laplacian (c • f) x = c * G.laplacian f x
    simp only [Digraph.laplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The discrete Laplacian `Δ^∙` on polynomials: `p ↦ Δ^∙ (the function of p)`, a linear map into the functions on `ℤ^d`. -/
noncomputable def lapPolyLin (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ((Fin d → ℤ) → ℝ) := (lapLin (zd d)).comp (polyFunLin d)

theorem lapPolyLin_apply (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) :
    lapPolyLin d p x = (zd d).laplacian (mvPolyFun d p) x := rfl

/-- `Δ^∙` restricted to the polynomials of degree at most `k + 2` (solution line 2594). -/
noncomputable def lapRestrict (d k : ℕ) : degSpace d ((k + 2 : ℕ) : ℤ) →ₗ[ℝ] ((Fin d → ℤ) → ℝ) :=
  (lapPolyLin d).domRestrict (degSpace d ((k + 2 : ℕ) : ℤ))

/-- FILL (solution lines 2594-2595, "`Δ^∙` maps the polynomials of degree at most `k + 2` [in]to those of degree at most `k`"): a polynomial `p` of degree
at most `k + 2` is `Ξ(g)` with `g` of degree at most `k + 2`, and `Δ^∙ Ξ(g) = Ξ(Δ g)` by `l.discretepolynomial` (a), of degree at most `k`. -/
theorem lapPolyLin_mem (k : ℕ) {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ degSpace d ((k + 2 : ℕ) : ℤ)) :
    lapPolyLin d p ∈ (degSpace d (k : ℤ)).map (polyFunLin d) := by
  obtain ⟨g, hg⟩ := PolynomialDimension.XiRestrict_surjective (k + 2) ⟨p, hp⟩
  have hgp : discXi d g.1 = p := congrArg Subtype.val hg
  have h1 : mvLaplacian d g.1 ∈ degSpace d (k : ℤ) :=
    mvDegLE_cast (mvDegLE_mvLaplacian g.2) (by push_cast; ring)
  refine Submodule.mem_map.2 ⟨discXi d (mvLaplacian d g.1), PolynomialDimension.XiLin_mem_degSpace k h1, ?_⟩
  funext x
  rw [polyFunLin_apply, lapPolyLin_apply, ← hgp, lap_discXi]

/-- Solution line 2593 (`l.dimension`): the kernel of `Δ^∙` on the polynomials of degree at most `k + 2` is the space of discrete harmonic polynomials of
degree at most `k + 2`, of dimension `C(k + 2 + d, d) - C(k + d, d)` by `l.dimension` (`PolynomialDimension.dimension`). -/
theorem finrank_ker_lapRestrict (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (LinearMap.ker (lapRestrict d k)) = (k + 2 + d).choose d - (k + d).choose d := by
  have hS : ((LinearMap.ker (lapRestrict d k)).map (degSpace d ((k + 2 : ℕ) : ℤ)).subtype : Set (MvPolynomial (Fin d) ℝ)) =
      discHarmPolySet d (k + 2) := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h0 : lapRestrict d k w = 0 := LinearMap.mem_ker.1 hw
      exact ⟨totalDegree_le_of_mvDegLE w.2, fun x => congrFun h0 x⟩
    · rintro ⟨hdeg, hlap⟩
      refine Submodule.mem_map.2 ⟨⟨p, mvDegLE_of_totalDegree_le hdeg⟩, LinearMap.mem_ker.2 ?_, rfl⟩
      funext x
      exact hlap x
  have h1 := PolynomialDimension.dimension hd (k + 2)
  rw [← hS, Submodule.span_eq, if_neg (by omega)] at h1
  rw [(Submodule.equivMapOfInjective (degSpace d ((k + 2 : ℕ) : ℤ)).subtype (Submodule.injective_subtype _)
    (LinearMap.ker (lapRestrict d k))).finrank_eq, h1, show k + 2 + d - 2 = k + d by omega]

/-- Solution lines 2592-2596: let `k` be the degree of the polynomial `q`. By `l.dimension` (`finrank_ker_lapRestrict`) and rank-nullity
(`LinearMap.finrank_range_add_finrank_ker`), the image under `Δ^∙` of the polynomials of degree at most `k + 2` has the dimension `C(k + d, d)` of the
polynomials of degree at most `k`, in which it is contained (`lapPolyLin_mem`): `Δ^∙` maps the polynomials of degree at most `k + 2` onto those of degree at
most `k`, so there is a polynomial `F` such that `Δ^∙ F = q`. -/
theorem exists_poly_laplacian_eq (hd : 1 ≤ d) (q : MvPolynomial (Fin d) ℝ) :
    ∃ F : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d F) x = mvPolyFun d q x := by
  obtain ⟨k, hk⟩ : ∃ k, q.totalDegree = k := ⟨_, rfl⟩
  have hle : LinearMap.range (lapRestrict d k) ≤ (degSpace d (k : ℤ)).map (polyFunLin d) := by
    intro y hy
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hy
    exact lapPolyLin_mem k w.2
  haveI : Module.Finite ℝ ↥((degSpace d (k : ℤ)).map (polyFunLin d)) := Module.Finite.map _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker (lapRestrict d k)
  rw [finrank_ker_lapRestrict hd k, PolynomialDimension.finrank_degSpace_natCast] at hrn
  have hmono : (k + d).choose d ≤ (k + 2 + d).choose d := Nat.choose_le_choose d (by omega)
  have hE : Module.finrank ℝ ↥((degSpace d (k : ℤ)).map (polyFunLin d)) = (k + d).choose d := by
    rw [← (Submodule.equivMapOfInjective (polyFunLin d) polyFunLin_injective (degSpace d (k : ℤ))).finrank_eq,
      PolynomialDimension.finrank_degSpace_natCast]
  have heq : LinearMap.range (lapRestrict d k) = (degSpace d (k : ℤ)).map (polyFunLin d) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hE]; omega)
  have hq : polyFunLin d q ∈ LinearMap.range (lapRestrict d k) := by
    rw [heq]
    exact Submodule.mem_map.2 ⟨q, mvDegLE_of_totalDegree_le hk.le, rfl⟩
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hq
  exact ⟨w.1, fun x => congrFun hw x⟩

/-- `x.Laplacianpoly` (solution lines 2591-2598): if `Δ^∙ f = 0`, then `f` is a polynomial by `t.polynomialgrowth`. Otherwise there is a polynomial `F`
such that `Δ^∙ F = Δ^∙ f` (`exists_poly_laplacian_eq`, by `l.dimension` and rank-nullity); `f - F` is discrete harmonic and of polynomial growth (FILL:
`abs_mvPolyFun_le`, `tendsto_growth_sub`), hence a polynomial by `t.polynomialgrowth`, and so is `f`. -/
theorem isPoly_of_laplacian_poly (hd : 2 ≤ d) (f : (Fin d → ℤ) → ℝ)
    (hgrow : ∃ n : ℕ, Tendsto (fun x => |f x| / zdNorm x ^ n) cofinite (𝓝 0))
    (hq : ∃ q : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℤ, (zd d).laplacian f x = mvPolyFun d q x) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℤ, f x = mvPolyFun d p x := by
  obtain ⟨n, hn⟩ := hgrow
  obtain ⟨q, hq⟩ := hq
  by_cases h0 : ∀ x, (zd d).laplacian f x = 0
  · -- lines 2591-2592
    obtain ⟨p, -, hp⟩ := PolynomialGrowth.polynomialgrowth hd f h0 n hn
    exact ⟨p, fun x => congrFun hp x⟩
  · -- lines 2592-2596
    obtain ⟨F, hF⟩ := exists_poly_laplacian_eq (by omega) q
    -- lines 2596-2598
    have hharm : ∀ x, (zd d).laplacian (fun z => f z - mvPolyFun d F z) x = 0 := fun x => by
      rw [laplacian_sub, hq x, hF x, sub_self]
    obtain ⟨A, hA, hbd⟩ := abs_mvPolyFun_le F
    have hg := tendsto_growth_sub hn hA hbd
    obtain ⟨p, -, hp⟩ := PolynomialGrowth.polynomialgrowth hd _ hharm _ hg
    refine ⟨p + F, fun x => ?_⟩
    have h : f x - mvPolyFun d F x = mvPolyFun d p x := congrFun hp x
    rw [mvPolyFun_add]
    linarith

end LaplacianGrowth.ExercisesGrowth
