import LaplacianGrowth.Continuum.ExercisesPolynomialParabolaGrowth

/-!
# `x.vanishing-on-parabola`, part (c): the harmonic extension (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Part (c) of Exercise `x.vanishing-on-parabola` (chapter line 2448) is the claim of the exercise: for every polynomial
`F` of degree `m` there is a harmonic polynomial `h` of degree at most `m` with `h = F` on `∂W`; moreover
`F = p g + h` with `g` of degree at most `m - 2`. The proof is the book's (`chapter-solutions.tex`, lines 766-775; the
lines cited below are lines of that file). `V_n` is the library's `degSpace d n`.

* Line 766 ("if `m < 2`, then `F` is affine, so take `g = 0` and `h = F`"): the first case of
  `exists_harmonic_extension`.
* Lines 768-770 ("if `g ∈ V_{m-2}` and `pg` is harmonic, then `pg` is a harmonic function of polynomial growth on `W`
  vanishing on `∂W`, so `pg` is identically zero by part (b), and hence `g = 0`"):
  `eq_zero_of_mvLaplacian_parabolaPoly_mul`. FILLs: a polynomial has polynomial growth (`exists_polyEval_growth`);
  `p > 0` in `W`, so `g = 0` in `W`, and a polynomial vanishing on `W` is the zero polynomial
  (`eq_zero_of_polyEval_eq_zero_on_parabolaSet`, on a box inside `W`).
* Lines 771-773 ("`g ↦ Δ(pg)` defines an injective linear map from `V_{m-2}` to itself; since `V_{m-2}` is
  finite-dimensional, this map is also surjective"): `parLap`, `parLap_mem`, `parLapRestrict`,
  `parLapRestrict_injective`, `parLapRestrict_surjective`.
* Lines 773-775 ("there exists `g ∈ V_{m-2}` such that `Δ(pg) = ΔF`; set `h = F - pg`, which is harmonic, has degree
  at most `m`, and agrees with `F` on `∂W`"): the second case of `exists_harmonic_extension`.
-/

open MvPolynomial

namespace LaplacianGrowth.Continuum.Parabola

open LaplacianGrowth LaplacianGrowth.DiscretePolynomial LaplacianGrowth.Continuum

variable {d : ℕ}

/-! ### Polynomial growth of a polynomial -/

/-- FILL (line 769, "a harmonic function of polynomial growth"): the function of a polynomial is bounded by
`C (1 + |x|)^k` for some `C ≥ 0` and some natural number `k`. -/
theorem exists_polyEval_growth (q : MvPolynomial (Fin d) ℝ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x : EucSpace d, |polyEval d q x| ≤ C * (1 + ‖x‖) ^ k := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x => by simp [polyEval]⟩
  | add p q hp hq =>
    obtain ⟨C1, k1, h1, hp⟩ := hp
    obtain ⟨C2, k2, h2, hq⟩ := hq
    refine ⟨C1 + C2, max k1 k2, add_nonneg h1 h2, fun x => ?_⟩
    have hb : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hA : |polyEval d p x| ≤ C1 * (1 + ‖x‖) ^ max k1 k2 :=
      (hp x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left k1 k2)) h1)
    have hB : |polyEval d q x| ≤ C2 * (1 + ‖x‖) ^ max k1 k2 :=
      (hq x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_right k1 k2)) h2)
    rw [polyEval_add, add_mul]
    exact abs_le.2 ⟨by linarith [neg_abs_le (polyEval d p x), neg_abs_le (polyEval d q x)],
      by linarith [le_abs_self (polyEval d p x), le_abs_self (polyEval d q x)]⟩
  | mul_X p j hp =>
    obtain ⟨C, k, hC, hp⟩ := hp
    refine ⟨C, k + 1, hC, fun x => ?_⟩
    have e : polyEval d (p * X j) x = polyEval d p x * x j := by simp [polyEval]
    have hxj : |x j| ≤ 1 + ‖x‖ := by
      have h := PiLp.norm_apply_le x j
      rw [Real.norm_eq_abs] at h
      linarith
    have hx0 := norm_nonneg x
    rw [e, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp x) hxj (abs_nonneg _) (mul_nonneg hC (pow_nonneg (by linarith) k))

/-! ### A polynomial vanishing on `W` -/

/-- A box inside `W`: `x_d ∈ (1, 2)` and `|x_i| < 1/(d + 1)` for the other coordinates. -/
def boxSet (l i : Fin d) : Set ℝ :=
  if i = l then Set.Ioo 1 2 else Set.Ioo (-(1 / ((d : ℝ) + 1))) (1 / ((d : ℝ) + 1))

theorem boxSet_infinite (l i : Fin d) : (boxSet l i).Infinite := by
  have hε : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  by_cases h : i = l
  · rw [boxSet, if_pos h]
    exact Set.Ioo_infinite (by norm_num)
  · rw [boxSet, if_neg h]
    exact Set.Ioo_infinite (by linarith)

/-- FILL (line 770, "and hence `g = 0`"): a polynomial that vanishes on `W` is the zero polynomial (`W` contains a
box). -/
theorem eq_zero_of_polyEval_eq_zero_on_parabolaSet (l : Fin d) (q : MvPolynomial (Fin d) ℝ)
    (h : ∀ x ∈ parabolaSet l, polyEval d q x = 0) : q = 0 := by
  refine MvPolynomial.funext_set (boxSet l) (boxSet_infinite l) fun x hx => ?_
  have hxl : 1 < x l := by
    have h1 := hx l (Set.mem_univ l)
    rw [boxSet, if_pos rfl] at h1
    exact h1.1
  have hx2 : ∀ i, i ≠ l → x i ^ 2 ≤ (1 / ((d : ℝ) + 1)) ^ 2 := fun i hi => by
    have h1 := hx i (Set.mem_univ i)
    rw [boxSet, if_neg hi] at h1
    exact sq_le_sq' (by linarith [h1.1]) h1.2.le
  have hmem : (WithLp.toLp 2 x : EucSpace d) ∈ parabolaSet l := by
    rw [mem_parabolaSet]
    show ∑ i ∈ Finset.univ.erase l, x i ^ 2 < x l
    have h1 : ∑ i ∈ Finset.univ.erase l, x i ^ 2 ≤ ∑ _i ∈ Finset.univ.erase l, (1 / ((d : ℝ) + 1)) ^ 2 :=
      Finset.sum_le_sum fun i hi => hx2 i (Finset.ne_of_mem_erase hi)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (((Finset.univ : Finset (Fin d)).erase l).card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hlt : (d : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (1 / ((d : ℝ) + 1)))
    linarith
  have := h _ hmem
  simpa [polyEval] using this

/-! ### The map `g ↦ Δ(pg)` on `V_n` -/

theorem mvDegLE_parabolaPoly (l : Fin d) : MvDegLE 2 (parabolaPoly l) := by
  unfold parabolaPoly
  refine mvDegLE_sub ?_ ?_
  · have h1 : MvDegLE 1 (X l : MvPolynomial (Fin d) ℝ) := by simpa using mvDegLE_Xpow l 1
    exact mvDegLE_mono h1 (by norm_num)
  · exact mvDegLE_sum _ _ fun i _ => by simpa using mvDegLE_Xpow i 2

/-- Lines 768-770: if `pg` is harmonic, then `g = 0`. The function of `pg` is harmonic in `W` (`d.harmonic`), of
polynomial growth, and vanishes on `∂W` (where `p = 0`), so it is zero in `W` by part (b); `p > 0` in `W`, so `g`
vanishes in `W`, hence `g = 0`. -/
theorem eq_zero_of_mvLaplacian_parabolaPoly_mul {i0 l : Fin d} (h0l : i0 ≠ l) {g : MvPolynomial (Fin d) ℝ}
    (h : mvLaplacian d (parabolaPoly l * g) = 0) : g = 0 := by
  obtain ⟨C, k, -, hgrow⟩ := exists_polyEval_growth (parabolaPoly l * g)
  have hharm : IsMVHarmonicOn (parabolaSet l) (polyEval d (parabolaPoly l * g)) :=
    (isMVHarmonicOn_iff_isHarmonicR (Fin.pos l) (isOpen_parabolaSet l)).2 (isHarmonicR_polyEval h _)
  have hzero := eq_zero_of_polynomial_growth h0l hharm (continuous_polyEval _).continuousOn
    (fun x hx => by rw [polyEval_mul, polyEval_eq_zero_of_mem_frontier hx, zero_mul]) C (k : ℝ)
    (Nat.cast_nonneg k) (fun x _ => by rw [Real.rpow_natCast]; exact hgrow x)
  refine eq_zero_of_polyEval_eq_zero_on_parabolaSet l g fun x hx => ?_
  have hpos : 0 < polyEval d (parabolaPoly l) x := hx
  have h1 := hzero x hx
  rw [polyEval_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hpos.ne'

/-- `g ↦ Δ(pg)` as a linear map on `ℝ[x_1, …, x_d]` (line 771). -/
noncomputable def parLap (l : Fin d) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  mvLapLin d ∘ₗ LinearMap.mulLeft ℝ (parabolaPoly l)

theorem parLap_apply (l : Fin d) (g : MvPolynomial (Fin d) ℝ) :
    parLap l g = mvLaplacian d (parabolaPoly l * g) := by
  simp [parLap, mvLapLin_apply]

/-- Line 771: `g ↦ Δ(pg)` maps `V_n` to itself (`p` has degree `2` and `Δ` lowers the degree by two). -/
theorem parLap_mem (l : Fin d) (n : ℤ) {g : MvPolynomial (Fin d) ℝ} (hg : g ∈ degSpace d n) :
    parLap l g ∈ degSpace d n := by
  rw [parLap_apply]
  exact mvDegLE_cast (mvDegLE_mvLaplacian (mvDegLE_mul (mvDegLE_parabolaPoly l) hg)) (by ring)

/-- The linear map `g ↦ Δ(pg)` of `V_n` to itself (line 771). -/
noncomputable def parLapRestrict (l : Fin d) (n : ℤ) : degSpace d n →ₗ[ℝ] degSpace d n :=
  (parLap l).restrict fun _ hg => parLap_mem l n hg

/-- Line 771: the map `g ↦ Δ(pg)` on `V_n` is injective. -/
theorem parLapRestrict_injective {i0 l : Fin d} (h0l : i0 ≠ l) (n : ℤ) :
    Function.Injective (parLapRestrict l n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have h : parLap l g.1 = 0 := congrArg Subtype.val hg
  rw [parLap_apply] at h
  exact Subtype.ext (eq_zero_of_mvLaplacian_parabolaPoly_mul h0l h)

/-- Lines 772-773: "since `V_{m-2}` is finite-dimensional, this map is also surjective". -/
theorem parLapRestrict_surjective {i0 l : Fin d} (h0l : i0 ≠ l) (n : ℤ) :
    Function.Surjective (parLapRestrict l n) :=
  LinearMap.injective_iff_surjective.1 (parLapRestrict_injective h0l n)

/-! ### The claim of the exercise -/

/-- `x.vanishing-on-parabola`, the claim (part (c), lines 766-775): for every polynomial `F` of degree `m` there are
polynomials `h` and `g` with `h` harmonic of degree at most `m`, `h = F` on `∂W`, `F = p g + h` and `g` of degree at
most `m - 2`. If `m < 2`, then `F` is affine: `g = 0` and `h = F`. If `m ≥ 2`, choose `g ∈ V_{m-2}` with
`Δ(pg) = ΔF` and set `h = F - pg`. -/
theorem exists_harmonic_extension {i0 l : Fin d} (h0l : i0 ≠ l) (F : MvPolynomial (Fin d) ℝ) :
    ∃ h g : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ F.totalDegree ∧ mvLaplacian d h = 0 ∧
      (∀ x ∈ frontier (parabolaSet l), eval (fun i => x i) h = eval (fun i => x i) F) ∧
      F = parabolaPoly l * g + h ∧ MvDegLE ((F.totalDegree : ℤ) - 2) g := by
  have hF : F ∈ degSpace d (F.totalDegree : ℤ) := mvDegLE_of_totalDegree_le le_rfl
  have hΔF : mvLaplacian d F ∈ degSpace d ((F.totalDegree : ℤ) - 2) := mvDegLE_mvLaplacian hF
  rcases Nat.lt_or_ge F.totalDegree 2 with hm | _
  · have hΔ : mvLaplacian d F = 0 := by
      rcases hΔF with h | ⟨h0, -⟩
      · exact h
      · omega
    exact ⟨F, 0, le_rfl, hΔ, fun _ _ => rfl, by rw [mul_zero, zero_add], mvDegLE_zero _⟩
  · obtain ⟨g, hg⟩ := parLapRestrict_surjective h0l ((F.totalDegree : ℤ) - 2) ⟨_, hΔF⟩
    have hg' : mvLaplacian d (parabolaPoly l * g.1) = mvLaplacian d F := by
      rw [← parLap_apply]
      exact congrArg Subtype.val hg
    have hmul : parabolaPoly l * g.1 ∈ degSpace d (F.totalDegree : ℤ) :=
      mvDegLE_cast (mvDegLE_mul (mvDegLE_parabolaPoly l) g.2) (by ring)
    refine ⟨F - parabolaPoly l * g.1, g.1, ?_, ?_, ?_, ?_, g.2⟩
    · exact totalDegree_le_of_mvDegLE (Submodule.sub_mem _ hF hmul)
    · rw [← mvLapLin_apply, map_sub, mvLapLin_apply, mvLapLin_apply, hg', sub_self]
    · intro x hx
      have h2 : polyEval d (F - parabolaPoly l * g.1) x = polyEval d F x := by
        rw [polyEval_sub, polyEval_mul, polyEval_eq_zero_of_mem_frontier hx, zero_mul, sub_zero]
      exact h2
    · ring

end LaplacianGrowth.Continuum.Parabola
