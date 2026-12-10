import LaplacianGrowth.Potential.DiscretePolynomial
import LaplacianGrowth.Lattice.Properties

/-!
# `l.discretepolynomial`: the map `Ξ` and discrete harmonic polynomials (`chapter-discrete-potential-theory.tex`, lines 2065-2096)

Following the book (lines 2036-2050 and the proof 2077-2096): `P_k(x ± 1/2) = (x ± k/2) P_{k-1}(x)` (`pk_succ_up`,
`pk_succ_down`), therefore `eq:pk-deriv`, `𝒟 P_k = k P_{k-1}` for the central difference `𝒟` (`pk_deriv`, `pk_deriv'`).
For (a): applying `𝒟_i` to `Ξ` of a monomial changes only the factor `P_{k_i}(x_i)` (`centralDiff_prod_pk`), hence
`𝒟_i Ξ(f) = Ξ(∂f/∂x_i)` for monomials and by linearity for all `f` (`centralDiff_discXi`); applying this twice
(`centralDiff_twice_discXi`) and summing over `i`, with `Δ^∙ = 𝒟_1² + ⋯ + 𝒟_d²` (`centralDiff_twice`), gives
`Δ^∙ Ξ = Ξ Δ` (`lap_discXi`). For (b): `P_k - x^k` has degree at most `k - 2` (monic and of the parity of `k`: the
coefficient of `x^{k-1}`, the sum of the roots, vanishes).
-/

open MvPolynomial

namespace LaplacianGrowth.DiscretePolynomial

open LaplacianGrowth

/-- The real function `t ↦ P_k(t)`. -/
noncomputable def pk (k : ℕ) (t : ℝ) : ℝ := ∏ j ∈ Finset.range k, (t + j - ((k : ℝ) - 1) / 2)

theorem eval_centralPoly (k : ℕ) (t : ℝ) : (centralPoly k).eval t = pk k t := by
  unfold centralPoly pk
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem pk_zero (t : ℝ) : pk 0 t = 1 := by simp [pk]

/-- Book lines 2038-2040: "For $k\geq1$, the products for $P_k(x+\frac12)$ and $P_k(x-\frac12)$ share the $k-1$
factors of $P_{k-1}(x)$: we have $P_k(x\pm\frac12)=(x\pm\frac k2)P_{k-1}(x)$", the sign `+` (with `k + 1` for `k`). -/
theorem pk_succ_up (k : ℕ) (t : ℝ) : pk (k + 1) (t + 1 / 2) = (t + ((k : ℝ) + 1) / 2) * pk k t := by
  unfold pk
  rw [Finset.prod_range_succ, mul_comm]
  congr 1
  · push_cast; ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring

/-- Book lines 2038-2040, the sign `-`: `P_k(x - 1/2) = (x - k/2) P_{k-1}(x)` (with `k + 1` for `k`). -/
theorem pk_succ_down (k : ℕ) (t : ℝ) : pk (k + 1) (t - 1 / 2) = (t - ((k : ℝ) + 1) / 2) * pk k t := by
  unfold pk
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · push_cast; ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring

/-- `eq:pk-deriv` for `k ≥ 1` (book lines 2040-2044): "Therefore $\mathcal D P_k=kP_{k-1}$", the difference of the
two identities `P_k(x ± 1/2) = (x ± k/2) P_{k-1}(x)` (with `k + 1` for `k`). -/
theorem pk_deriv (k : ℕ) (t : ℝ) : pk (k + 1) (t + 1 / 2) - pk (k + 1) (t - 1 / 2) = ((k : ℝ) + 1) * pk k t := by
  rw [pk_succ_up, pk_succ_down]
  ring

/-- `eq:pk-deriv` for `k = 0` (book lines 2045-2046): `𝒟 P_0 = 0` (`P_0 = 1`). -/
theorem pk_deriv_zero (t : ℝ) : pk 0 (t + 1 / 2) - pk 0 (t - 1 / 2) = 0 := by
  rw [pk_zero, pk_zero, sub_self]

/-- The two cases of `eq:pk-deriv` (book lines 2041-2047) in one formula: `𝒟 P_k = k P_{k-1}`, where for `k = 0` the
right side is `0`. -/
theorem pk_deriv' (k : ℕ) (t : ℝ) : pk k (t + 1 / 2) - pk k (t - 1 / 2) = (k : ℝ) * pk (k - 1) t := by
  cases k with
  | zero => rw [pk_deriv_zero]; simp
  | succ k => rw [pk_deriv, Nat.add_sub_cancel]; push_cast; ring

/-! ### `Ξ` on monomials -/

section Xi

variable {d : ℕ}

/-- `Ξ(∏ x_j^{m_j}) = ∏ P_{m_j}(x_j)`. -/
noncomputable def ximon (d : ℕ) (m : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℝ := ∏ j, Polynomial.aeval (X j) (centralPoly (m j))

theorem eval_aeval_centralPoly (x : Fin d → ℝ) (j : Fin d) (k : ℕ) :
    eval x (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k)) = pk k (x j) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (X j : MvPolynomial (Fin d) ℝ) (centralPoly k)
  rw [MvPolynomial.aeval_X] at h
  rw [← eval_centralPoly, ← Polynomial.coe_aeval_eq_eval, h]
  rfl

theorem eval_ximon (m : Fin d →₀ ℕ) (y : Fin d → ℝ) : eval y (ximon d m) = ∏ j, pk (m j) (y j) := by
  unfold ximon
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => eval_aeval_centralPoly _ j (m j)

theorem discXi_monomial (u : Fin d →₀ ℕ) (c : ℝ) : discXi d (monomial u c) = C c * ximon d u := by
  by_cases hc : c = 0
  · subst hc; simp [discXi]
  · unfold discXi
    rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]
    rfl

theorem discXi_eq_sum (f : MvPolynomial (Fin d) ℝ) (s : Finset (Fin d →₀ ℕ)) (h : f.support ⊆ s) :
    discXi d f = ∑ m ∈ s, C (f.coeff m) * ximon d m := by
  unfold discXi
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.1 hm]; simp

theorem discXi_add (f g : MvPolynomial (Fin d) ℝ) : discXi d (f + g) = discXi d f + discXi d g := by
  classical
  have h1 : f.support ⊆ f.support ∪ g.support := Finset.subset_union_left
  have h2 : g.support ⊆ f.support ∪ g.support := Finset.subset_union_right
  have h3 : (f + g).support ⊆ f.support ∪ g.support := support_add
  rw [discXi_eq_sum _ _ h1, discXi_eq_sum _ _ h2, discXi_eq_sum _ _ h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add, C_add, add_mul]

theorem discXi_zero : discXi d (0 : MvPolynomial (Fin d) ℝ) = 0 := by simp [discXi]

/-- `Ξ` as an additive map. -/
noncomputable def XiHom (d : ℕ) : MvPolynomial (Fin d) ℝ →+ MvPolynomial (Fin d) ℝ := AddMonoidHom.mk' (discXi d) discXi_add

/-- Replacing the `i`th coordinate: the product over `j` splits as the `i`th factor times the product over `j ≠ i`. -/
theorem prod_split (F : Fin d → ℝ → ℝ) (y : Fin d → ℝ) (i : Fin d) :
    ∏ j, F j (y j) = F i (y i) * ∏ j ∈ Finset.univ.erase i, F j (y j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => F j (y j)) (Finset.mem_univ i)).symm

/-- The central difference `𝒟_i g(x) = g(x + ½ e_i) - g(x - ½ e_i)` in direction `e_i` (book lines 2012-2020), for a
real function `g` on `ℝ^d`. -/
noncomputable def centralDiff (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  g (y + (1 / 2 : ℝ) • Pi.single i 1) - g (y - (1 / 2 : ℝ) • Pi.single i 1)

/-- Book lines 2020-2028: "Applying it twice gives the symmetric second difference
$\mathcal D_i^2g(x)=g(x+\basis_i)-2g(x)+g(x-\basis_i)$". -/
theorem centralDiff_twice (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    centralDiff i (centralDiff i g) y = g (y + Pi.single i 1) - 2 * g y + g (y - Pi.single i 1) := by
  unfold centralDiff
  have e1 : y + (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single i 1 = y + Pi.single i 1 := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : y + (1 / 2 : ℝ) • Pi.single i 1 - (1 / 2 : ℝ) • Pi.single i 1 = y := by
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e3 : y - (1 / 2 : ℝ) • Pi.single i 1 + (1 / 2 : ℝ) • Pi.single i 1 = y := by
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e4 : y - (1 / 2 : ℝ) • Pi.single i 1 - (1 / 2 : ℝ) • Pi.single i 1 = y - Pi.single i 1 := by
    ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, e3, e4]
  ring

/-- Book lines 2077-2079: "Applying $\mathcal D_i$ to $\Xi$ of a monomial changes only the factor $P_{k_i}(x_i)$,
which by~\eqref{eq:pk-deriv} becomes $k_iP_{k_i-1}(x_i)$ if $k_i\geq1$, and zero if $k_i=0$" (`pk_deriv'`). -/
theorem centralDiff_prod_pk (u : Fin d →₀ ℕ) (i : Fin d) (y : Fin d → ℝ) :
    centralDiff i (fun z => ∏ j, pk (u j) (z j)) y = (u i : ℝ) * ∏ j, pk ((u - Finsupp.single i 1 : Fin d →₀ ℕ) j) (y j) := by
  unfold centralDiff
  dsimp only
  -- the factors `j ≠ i` do not change
  have hr : ∀ z : Fin d → ℝ, (∀ j, j ≠ i → z j = y j) →
      ∏ j ∈ Finset.univ.erase i, pk (u j) (z j) = ∏ j ∈ Finset.univ.erase i, pk (u j) (y j) := fun z hz =>
    Finset.prod_congr rfl fun j hj => by rw [hz j (Finset.ne_of_mem_erase hj)]
  have hp := hr (y + (1 / 2 : ℝ) • Pi.single i 1) fun j hj => by simp [hj]
  have hm := hr (y - (1 / 2 : ℝ) • Pi.single i 1) fun j hj => by simp [hj]
  have hl : ∏ j ∈ Finset.univ.erase i, pk ((u - Finsupp.single i 1 : Fin d →₀ ℕ) j) (y j) =
      ∏ j ∈ Finset.univ.erase i, pk (u j) (y j) :=
    Finset.prod_congr rfl fun j hj => by
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Ne.symm this]
  have h1 := prod_split (fun j t => pk (u j) t) (y + (1 / 2 : ℝ) • Pi.single i 1) i
  have h2 := prod_split (fun j t => pk (u j) t) (y - (1 / 2 : ℝ) • Pi.single i 1) i
  have h0 := prod_split (fun j t => pk ((u - Finsupp.single i 1 : Fin d →₀ ℕ) j) t) y i
  rw [h1, h2, h0, hp, hm, hl]
  -- the factor `P_{k_i}(x_i)` becomes `k_i P_{k_i - 1}(x_i)` by `eq:pk-deriv`
  have a1 : (y + (1 / 2 : ℝ) • Pi.single i 1 : Fin d → ℝ) i = y i + 1 / 2 := by simp
  have a2 : (y - (1 / 2 : ℝ) • Pi.single i 1 : Fin d → ℝ) i = y i - 1 / 2 := by simp
  have a3 : (u - Finsupp.single i 1 : Fin d →₀ ℕ) i = u i - 1 := by simp
  rw [a1, a2, a3]
  linear_combination (∏ j ∈ Finset.univ.erase i, pk (u j) (y j)) * pk_deriv' (u i) (y i)

/-- Book lines 2079-2086: "Hence $\mathcal D_i\,\Xi(f)=\Xi\left(\frac{\partial f}{\partial x_i}\right)$ for monomials,
and by linearity for all polynomials $f\in\R[x_1,\ldots,x_d]$." -/
theorem centralDiff_discXi (f : MvPolynomial (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ) :
    centralDiff i (fun z => eval z (discXi d f)) y = eval y (discXi d (pderiv i f)) := by
  induction f using MvPolynomial.induction_on' generalizing y with
  | monomial u c =>
    -- for monomials: `centralDiff_prod_pk`
    have h := centralDiff_prod_pk u i y
    rw [pderiv_monomial, discXi_monomial, discXi_monomial]
    unfold centralDiff at h ⊢
    simp only [map_mul, eval_C, eval_ximon] at h ⊢
    rw [← mul_sub, h]
    ring
  | add p q hp hq =>
    -- by linearity
    have hp' := hp y
    have hq' := hq y
    unfold centralDiff at hp' hq' ⊢
    simp only [discXi_add, map_add] at hp' hq' ⊢
    linarith

/-- Book lines 2086-2087: "Applying this twice gives $\mathcal D_i^2\,\Xi(f)=\Xi(\partial^2f/\partial x_i^2)$". -/
theorem centralDiff_twice_discXi (f : MvPolynomial (Fin d) ℝ) (i : Fin d) (y : Fin d → ℝ) :
    centralDiff i (centralDiff i (fun z => eval z (discXi d f))) y = eval y (discXi d (pderiv i (pderiv i f))) := by
  have h : centralDiff i (fun z => eval z (discXi d f)) = fun z => eval z (discXi d (pderiv i f)) :=
    funext fun z => centralDiff_discXi f i z
  rw [h, centralDiff_discXi]

/-- `Δ^∙ Ξ(f) = Ξ(Δ f)` on `ℤ^d` (`l.discretepolynomial` (a), first claim, book line 2068; proof lines 2077-2088):
"summing over $1\leq i\leq d$ gives the identity", with `Δ^∙ = 𝒟_1² + ⋯ + 𝒟_d²` (book lines 2023-2028,
`centralDiff_twice`). -/
theorem lap_discXi (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (mvPolyFun d (discXi d f)) x = mvPolyFun d (discXi d (mvLaplacian d f)) x := by
  rw [zd_laplacian_apply]
  unfold mvPolyFun mvLaplacian
  have hX : discXi d (∑ i, pderiv i (pderiv i f)) = ∑ i, discXi d (pderiv i (pderiv i f)) := map_sum (XiHom d) _ _
  rw [hX, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (fun j => (((x + Pi.single i 1 : Fin d → ℤ) j : ℤ) : ℝ)) = (fun j => (x j : ℝ)) + Pi.single i 1 := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hm : (fun j => (((x - Pi.single i 1 : Fin d → ℤ) j : ℤ) : ℝ)) = (fun j => (x j : ℝ)) - Pi.single i 1 := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  -- `𝒟_i² Ξ(f) = Ξ(∂²f/∂x_i²)` at the point `x`
  have h2 := centralDiff_twice i (fun z => eval z (discXi d f)) (fun j => (x j : ℝ))
  rw [centralDiff_twice_discXi] at h2
  rw [hp, hm, h2]
  ring

/-- FILL (algebra, used by the exercises of the chapters): the evaluation map `mvPolyFun` is additive over finite sums. -/
theorem mvPolyFun_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) :
    mvPolyFun d (∑ i ∈ s, f i) x = ∑ i ∈ s, mvPolyFun d (f i) x := by
  unfold mvPolyFun; exact map_sum _ _ _

/-- FILL (algebra, used by the exercises of the chapters): the Laplacian of polynomials is additive. -/
theorem mvLaplacian_add (f g : MvPolynomial (Fin d) ℝ) : mvLaplacian d (f + g) = mvLaplacian d f + mvLaplacian d g := by
  unfold mvLaplacian
  simp only [map_add, Finset.sum_add_distrib]

/-- FILL (algebra, used by the exercises of the chapters): the evaluation map `mvPolyFun` is additive. -/
theorem mvPolyFun_add (f g : MvPolynomial (Fin d) ℝ) (x : Fin d → ℤ) :
    mvPolyFun d (f + g) x = mvPolyFun d f x + mvPolyFun d g x := by
  unfold mvPolyFun; exact map_add _ _ _

/-- FILL (algebra, used by the exercises of the chapters): the Laplacian of a monomial, term by term. -/
theorem mvLaplacian_monomial (u : Fin d →₀ ℕ) (c : ℝ) :
    mvLaplacian d (monomial u c) =
      ∑ i, monomial (u - Finsupp.single i 1 - Finsupp.single i 1) (c * u i * (((u - Finsupp.single i 1 : Fin d →₀ ℕ) i : ℕ) : ℝ)) := by
  unfold mvLaplacian
  simp only [pderiv_monomial]

end Xi

/-! ### The degree of `f - Ξ(f)` (`l.discretepolynomial` (b), statement book lines 2071-2072, proof 2092-2095) -/

section Degree

variable {d : ℕ}

theorem centralPoly_monic (k : ℕ) : (centralPoly k).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

theorem centralPoly_natDegree (k : ℕ) : (centralPoly k).natDegree = k := by
  unfold centralPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The coefficient of `x^m` of `p(-x)` is `(-1)^m` times that of `p` (used for the parity of `P_k`, book lines 2036-2038). -/
theorem coeff_comp_neg_X (p : Polynomial ℝ) (m : ℕ) : (p.comp (-Polynomial.X)).coeff m = (-1) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]; ring
  | monomial n a =>
    have e : (-Polynomial.X : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [neg_pow, map_pow, map_neg, map_one]
    rw [Polynomial.monomial_comp, e, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

/-- The parity of `P_k`: `P_k(-x) = (-1)^k P_k(x)` (book lines 2036-2038: the roots of `P_k` are symmetric about `0`; the factor `x + j - (k-1)/2` of `P_k(-x)` is
`-1` times the factor `x + (k-1-j) - (k-1)/2`, so the product is reflected). -/
theorem centralPoly_comp_neg (k : ℕ) : (centralPoly k).comp (-Polynomial.X) = Polynomial.C ((-1) ^ k) * centralPoly k := by
  unfold centralPoly
  rw [Polynomial.prod_comp]
  have h1 : ∀ j ∈ Finset.range k, (Polynomial.X + Polynomial.C ((j : ℝ) - ((k : ℝ) - 1) / 2)).comp (-Polynomial.X) =
      Polynomial.C (-1) * (Polynomial.X + Polynomial.C (((k - 1 - j : ℕ) : ℝ) - ((k : ℝ) - 1) / 2)) := by
    intro j hj
    have hjk := Finset.mem_range.1 hj
    have : (((k - 1 - j : ℕ) : ℝ)) = (k : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hb : ((k - 1 - j : ℕ) : ℝ) - ((k : ℝ) - 1) / 2 = -((j : ℝ) - ((k : ℝ) - 1) / 2) := by rw [this]; ring
    rw [hb]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg, map_one]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Polynomial.C_pow]
  congr 1
  exact Finset.prod_range_reflect (fun j => Polynomial.X + Polynomial.C ((j : ℝ) - ((k : ℝ) - 1) / 2)) k

/-- A monic polynomial with the parity of `k` has no `x^{k-1}` term (book lines 2092-2095): the coefficient of `x^{k-1}` of `P_k` vanishes, by the parity of `P_k`. -/
theorem centralPoly_nextCoeff (k : ℕ) : (centralPoly k).nextCoeff = 0 := by
  unfold Polynomial.nextCoeff
  rw [centralPoly_natDegree]
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun q => q.coeff m) (centralPoly_comp_neg (m + 1))
    simp only [coeff_comp_neg_X, Polynomial.coeff_C_mul, pow_succ] at h
    rw [Nat.add_sub_cancel]
    have h2 : ((-1 : ℝ) ^ m) * (2 * (centralPoly (m + 1)).coeff m) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by norm_num))
    · linarith

/-- `P_k - x^k` has degree at most `k - 2` (all coefficients above `k - 2` vanish; for `k < 2` it is `0`). -/
theorem centralPoly_sub_coeff (k : ℕ) (m : ℕ) (hm : k - 1 ≤ m) (hk : 2 ≤ k) : (centralPoly k - Polynomial.X ^ k).coeff m = 0 := by
  have hdeg := centralPoly_natDegree k
  have hmon := centralPoly_monic k
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rcases lt_trichotomy m k with h | h | h
  · have hm' : m = k - 1 := by omega
    subst hm'
    have := centralPoly_nextCoeff k
    rw [Polynomial.nextCoeff, if_neg (by omega), hdeg] at this
    rw [this, if_neg (by omega)]; simp
  · subst h
    have := hmon.coeff_natDegree
    rw [hdeg] at this
    rw [this]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), if_neg (by omega)]; simp

theorem totalDegree_aeval_le (q : Polynomial ℝ) (n : ℕ) (hq : ∀ m, n < m → q.coeff m = 0) (j : Fin d) :
    (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) q).totalDegree ≤ n := by
  have hnd : q.natDegree < n + 1 := Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hq)
  rw [Polynomial.aeval_eq_sum_range' hnd, ← MvPolynomial.mem_restrictTotalDegree]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_X_pow]
  have := Finset.mem_range.1 hi
  omega

/-! #### Degree bookkeeping with the convention that `0` has degree `-1` -/

theorem mvDegLE_zero (n : ℤ) : MvDegLE n (0 : MvPolynomial (Fin d) ℝ) := Or.inl rfl

theorem mvDegLE_of_totalDegree_le {p : MvPolynomial (Fin d) ℝ} {n : ℕ} (h : p.totalDegree ≤ n) : MvDegLE (n : ℤ) p :=
  Or.inr ⟨Int.natCast_nonneg n, by exact_mod_cast h⟩

theorem mvDegLE_mono {p : MvPolynomial (Fin d) ℝ} {n n' : ℤ} (h : MvDegLE n p) (hn : n ≤ n') : MvDegLE n' p := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0.trans hn, h1.trans hn⟩

theorem mvDegLE_add {p q : MvPolynomial (Fin d) ℝ} {n : ℤ} (hp : MvDegLE n p) (hq : MvDegLE n q) : MvDegLE n (p + q) := by
  rcases hp with rfl | ⟨h0, h1⟩
  · rw [zero_add]; exact hq
  rcases hq with rfl | ⟨-, h2⟩
  · rw [add_zero]; exact Or.inr ⟨h0, h1⟩
  refine Or.inr ⟨h0, ?_⟩
  have := totalDegree_add p q
  have h3 : ((p + q).totalDegree : ℤ) ≤ max (p.totalDegree : ℤ) (q.totalDegree : ℤ) := by exact_mod_cast this
  exact h3.trans (max_le h1 h2)

theorem mvDegLE_sub {p q : MvPolynomial (Fin d) ℝ} {n : ℤ} (hp : MvDegLE n p) (hq : MvDegLE n q) : MvDegLE n (p - q) := by
  rcases hp with rfl | ⟨h0, h1⟩
  · rcases hq with rfl | ⟨h0', h2⟩
    · rw [sub_self]; exact mvDegLE_zero _
    · refine Or.inr ⟨h0', ?_⟩
      rw [zero_sub, totalDegree_neg]; exact h2
  rcases hq with rfl | ⟨-, h2⟩
  · rw [sub_zero]; exact Or.inr ⟨h0, h1⟩
  refine Or.inr ⟨h0, ?_⟩
  have := totalDegree_sub p q
  have h3 : ((p - q).totalDegree : ℤ) ≤ max (p.totalDegree : ℤ) (q.totalDegree : ℤ) := by exact_mod_cast this
  exact h3.trans (max_le h1 h2)

theorem mvDegLE_mul {p q : MvPolynomial (Fin d) ℝ} {n n' : ℤ} (hp : MvDegLE n p) (hq : MvDegLE n' q) : MvDegLE (n + n') (p * q) := by
  rcases hp with rfl | ⟨h0, h1⟩
  · rw [zero_mul]; exact mvDegLE_zero _
  rcases hq with rfl | ⟨h0', h2⟩
  · rw [mul_zero]; exact mvDegLE_zero _
  refine Or.inr ⟨by omega, ?_⟩
  have := totalDegree_mul p q
  have h3 : ((p * q).totalDegree : ℤ) ≤ (p.totalDegree : ℤ) + (q.totalDegree : ℤ) := by exact_mod_cast this
  omega

theorem mvDegLE_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) {n : ℤ} (h : ∀ i ∈ s, MvDegLE n (f i)) :
    MvDegLE n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvDegLE_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mvDegLE_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mvDegLE_C (c : ℝ) : MvDegLE 0 (C c : MvPolynomial (Fin d) ℝ) := by
  by_cases hc : c = 0
  · subst hc; simpa using mvDegLE_zero (d := d) 0
  · exact Or.inr ⟨le_rfl, by simp [totalDegree_C]⟩

theorem mvDegLE_ev (j : Fin d) (k : ℕ) : MvDegLE (k : ℤ) (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k)) := by
  exact mvDegLE_of_totalDegree_le (totalDegree_aeval_le _ k (fun m hm =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [centralPoly_natDegree]; exact hm)) j)

theorem mvDegLE_Xpow (j : Fin d) (k : ℕ) : MvDegLE (k : ℤ) ((X j : MvPolynomial (Fin d) ℝ) ^ k) :=
  mvDegLE_of_totalDegree_le (by rw [totalDegree_X_pow])

theorem mvDegLE_ev_sub (j : Fin d) (k : ℕ) :
    MvDegLE ((k : ℤ) - 2) (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k) := by
  by_cases hk : 2 ≤ k
  · have h := totalDegree_aeval_le (centralPoly k - Polynomial.X ^ k) (k - 2) (fun m hm => centralPoly_sub_coeff k m (by omega) hk) (d := d) j
    have e : Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k - Polynomial.X ^ k) =
        Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k := by simp
    rw [e] at h
    have := mvDegLE_of_totalDegree_le h
    rwa [show (((k - 2 : ℕ)) : ℤ) = (k : ℤ) - 2 by omega] at this
  · have : Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k = 0 := by
      interval_cases k
      · simp [centralPoly]
      · simp [centralPoly]
    rw [this]; exact mvDegLE_zero _

/-- Book lines 2060-2061, "every $P_k$ is monic of degree $k$": `P_k(x) - x^k` has degree at most `k - 1` (it is `0`
for `k = 0`). Only monicity and the degree are used, not the parity. -/
theorem mvDegLE_ev_sub_one (j : Fin d) (k : ℕ) :
    MvDegLE ((k : ℤ) - 1) (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k) := by
  by_cases hk : k = 0
  · subst hk
    have : Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly 0) - (X j : MvPolynomial (Fin d) ℝ) ^ 0 = 0 := by
      simp [centralPoly]
    rw [this]; exact mvDegLE_zero _
  have hdeg := centralPoly_natDegree k
  have hcoeff : ∀ m, k - 1 < m → (centralPoly k - Polynomial.X ^ k).coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases Nat.lt_or_ge k m with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), if_neg (by omega)]; simp
    · have hmk : m = k := by omega
      subst hmk
      have := (centralPoly_monic m).coeff_natDegree
      rw [hdeg] at this
      rw [this]; simp
  have h := totalDegree_aeval_le (centralPoly k - Polynomial.X ^ k) (k - 1) hcoeff (d := d) j
  have e : Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k - Polynomial.X ^ k) =
      Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k := by simp
  rw [e] at h
  have := mvDegLE_of_totalDegree_le h
  rwa [show (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 by omega] at this

theorem mvDegLE_cast {p : MvPolynomial (Fin d) ℝ} {n n' : ℤ} (h : MvDegLE n p) (e : n = n') : MvDegLE n' p := e ▸ h

/-- The telescoping product estimate: if every `P_k(x) - x^k` has degree at most `k - c`, applying this to each
factor of a monomial `∏ x_j^{u_j}` gives degree at most `∑ u_j - c` for `Ξ(∏ x_j^{u_j}) - ∏ x_j^{u_j}`. -/
theorem prod_deg_of (c : ℤ)
    (hev : ∀ (j : Fin d) (k : ℕ), MvDegLE ((k : ℤ) - c)
      (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k))
    (u : Fin d →₀ ℕ) (s : Finset (Fin d)) :
    MvDegLE ((∑ j ∈ s, u j : ℕ) : ℤ) (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j))) ∧
    MvDegLE ((∑ j ∈ s, u j : ℕ) : ℤ) (∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j)) ∧
    MvDegLE (((∑ j ∈ s, u j : ℕ) : ℤ) - c) (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j)) -
      ∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, Nat.cast_zero, sub_self]
    exact ⟨by simpa using (mvDegLE_C (d := d) 1), by simpa using (mvDegLE_C (d := d) 1), mvDegLE_zero _⟩
  | insert a s ha ih =>
    obtain ⟨ihb, iha, ihd⟩ := ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    simp only [Nat.cast_add]
    refine ⟨mvDegLE_mul (mvDegLE_ev a (u a)) ihb, mvDegLE_mul (mvDegLE_Xpow a (u a)) iha, ?_⟩
    have e : Polynomial.aeval (X a : MvPolynomial (Fin d) ℝ) (centralPoly (u a)) * ∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j)) -
        (X a : MvPolynomial (Fin d) ℝ) ^ (u a) * ∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j) =
        Polynomial.aeval (X a : MvPolynomial (Fin d) ℝ) (centralPoly (u a)) * (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j)) -
          ∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j)) +
        (Polynomial.aeval (X a : MvPolynomial (Fin d) ℝ) (centralPoly (u a)) - (X a : MvPolynomial (Fin d) ℝ) ^ (u a)) *
          ∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j) := by ring
    rw [e]
    have h1 := mvDegLE_mul (mvDegLE_ev a (u a)) ihd
    have h2 := mvDegLE_mul (hev a (u a)) iha
    exact mvDegLE_add (mvDegLE_cast h1 (by ring)) (mvDegLE_cast h2 (by ring))

/-- The telescoping product estimate behind (b) (book lines 2092-2095): applying `P_k - x^k` (degree `≤ k - 2`) to each factor. -/
theorem prod_deg (u : Fin d →₀ ℕ) (s : Finset (Fin d)) :
    MvDegLE ((∑ j ∈ s, u j : ℕ) : ℤ) (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j))) ∧
    MvDegLE ((∑ j ∈ s, u j : ℕ) : ℤ) (∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j)) ∧
    MvDegLE (((∑ j ∈ s, u j : ℕ) : ℤ) - 2) (∏ j ∈ s, Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly (u j)) -
      ∏ j ∈ s, (X j : MvPolynomial (Fin d) ℝ) ^ (u j)) :=
  prod_deg_of 2 mvDegLE_ev_sub u s

/-- Applying the degree bound `k - c` for `P_k(x) - x^k` to each factor of every monomial: `Ξ(f) - f` has degree at
most `k - c` when `f` has total degree at most `k`. -/
theorem discXi_sub_deg_of (c : ℤ)
    (hev : ∀ (j : Fin d) (k : ℕ), MvDegLE ((k : ℤ) - c)
      (Polynomial.aeval (X j : MvPolynomial (Fin d) ℝ) (centralPoly k) - (X j : MvPolynomial (Fin d) ℝ) ^ k))
    (f : MvPolynomial (Fin d) ℝ) (k : ℕ) (hk : f.totalDegree ≤ k) :
    MvDegLE ((k : ℤ) - c) (discXi d f - f) := by
  classical
  have h1 : discXi d f = ∑ m ∈ f.support, C (f.coeff m) * ximon d m := discXi_eq_sum f _ subset_rfl
  have h2 : f = ∑ m ∈ f.support, C (f.coeff m) * ∏ j, (X j : MvPolynomial (Fin d) ℝ) ^ (m j) := by
    conv_lhs => rw [as_sum f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h3 : discXi d f - f = ∑ m ∈ f.support, C (f.coeff m) * (ximon d m - ∏ j, (X j : MvPolynomial (Fin d) ℝ) ^ (m j)) := by
    have e : discXi d f - f = (∑ m ∈ f.support, C (f.coeff m) * ximon d m) -
        ∑ m ∈ f.support, C (f.coeff m) * ∏ j, (X j : MvPolynomial (Fin d) ℝ) ^ (m j) := by
      rw [← h1, ← h2]
    rw [e, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => (mul_sub _ _ _).symm
  rw [h3]
  refine mvDegLE_sum _ _ fun m hm => ?_
  have hmk : (∑ j, m j) ≤ k := by
    have := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hk
  have hd := (prod_deg_of c hev m Finset.univ).2.2
  have := mvDegLE_mul (mvDegLE_C (f.coeff m)) (mvDegLE_mono hd (show (((∑ j, m j : ℕ)) : ℤ) - c ≤ (k : ℤ) - c by
    have : ((∑ j, m j : ℕ) : ℤ) ≤ k := by exact_mod_cast hmk
    omega))
  rw [zero_add] at this
  exact this

/-- `l.discretepolynomial` (b), book lines 2092-2095: `P_k - x^k` has degree at most `k - 2` (monic, with the parity of
`k`), applied to each factor of every monomial. -/
theorem discXi_sub_deg (f : MvPolynomial (Fin d) ℝ) (k : ℕ) (hk : f.totalDegree ≤ k) :
    MvDegLE ((k : ℤ) - 2) (discXi d f - f) :=
  discXi_sub_deg_of 2 mvDegLE_ev_sub f k hk

theorem discXi_const (c : ℝ) : discXi d (C c) = C c := by
  have : (C c : MvPolynomial (Fin d) ℝ) = monomial 0 c := by rw [C_apply]
  rw [this, discXi_monomial]
  simp [ximon, centralPoly]

end Degree

/-! ### `l.discretepolynomial` -/

section Main

variable {d : ℕ}

/-- A polynomial whose function vanishes on `ℤ^d` is zero (book lines 2089-2090: "a polynomial that vanishes on `ℤ^d` is zero"). -/
theorem eq_zero_of_mvPolyFun_eq_zero (g : MvPolynomial (Fin d) ℝ) (h : ∀ x : Fin d → ℤ, mvPolyFun d g x = 0) : g = 0 := by
  refine MvPolynomial.funext_set (fun _ : Fin d => Set.range ((↑) : ℤ → ℝ)) (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    (fun x hx => ?_)
  choose z hz using fun i => hx i (Set.mem_univ i)
  have := h z
  unfold mvPolyFun at this
  have e : (fun i => (z i : ℝ)) = x := funext hz
  rw [e] at this
  simpa using this

/-- `Ξ` is invertible (book lines 2060-2061): "Since every $P_k$ is monic of degree $k$, the map $\Xi$ is triangular
with ones on its diagonal in the monomial basis, so it is invertible." Monic of degree `k`: `P_k(x) - x^k` has degree
`≤ k - 1` (`mvDegLE_ev_sub_one`); triangular with ones on the diagonal (for the order by total degree): `Ξ(g) - g` has
total degree below that of `g` (`discXi_sub_deg_of 1`); so `Ξ(g) = 0` forces `g = 0`. -/
theorem discXi_eq_zero (g : MvPolynomial (Fin d) ℝ) (h : discXi d g = 0) : g = 0 := by
  by_contra hg
  -- triangular with ones on the diagonal: `deg(Ξ(g) - g) ≤ deg g - 1`
  have h1 := discXi_sub_deg_of 1 mvDegLE_ev_sub_one g g.totalDegree le_rfl
  rw [h, zero_sub] at h1
  rcases h1 with h1 | ⟨-, h1⟩
  · exact hg (neg_eq_zero.1 h1)
  · rw [totalDegree_neg] at h1
    -- `totalDegree g ≤ totalDegree g - 1` is impossible
    omega

theorem discretepolynomial (f : MvPolynomial (Fin d) ℝ) (k : ℕ) (hk : f.totalDegree = k) :
    (∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d (discXi d f)) x = mvPolyFun d (discXi d (mvLaplacian d f)) x) ∧
    ((∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d (discXi d f)) x = 0) ↔ mvLaplacian d f = 0) ∧
    (k = 0 → discXi d f = f) ∧ (1 ≤ k → MvDegLE ((k : ℤ) - 2) (f - discXi d f)) := by
  refine ⟨lap_discXi f, ⟨fun h => ?_, fun h x => ?_⟩, fun hk0 => ?_, fun hk1 => ?_⟩
  · refine discXi_eq_zero _ (eq_zero_of_mvPolyFun_eq_zero _ fun x => ?_)
    rw [← lap_discXi, h x]
  · rw [lap_discXi, h, discXi_zero]
    unfold mvPolyFun; simp
  · subst hk0
    have : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 hk
    rw [this, discXi_const]
  · have := discXi_sub_deg f k hk.le
    have e : f - discXi d f = 0 - (discXi d f - f) := by ring
    rw [e]
    exact mvDegLE_sub (mvDegLE_zero _) this

end Main

end LaplacianGrowth.DiscretePolynomial
