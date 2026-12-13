import LaplacianGrowth.Potential.DiscretePolynomial
import LaplacianGrowth.Lattice.Properties

/-!
# Discrete harmonic functions of polynomial growth (`chapter-discrete-potential-theory.tex`, lines 1629-2000)

`l.zeroboundary` (lines 1641-1652), `l.finitedif` (1670-1703) and the lemmas leading to `t.polynomialgrowth`.
-/

open Filter Topology

namespace LaplacianGrowth.PolynomialGrowth

variable {d : ℕ}

/-- Balls of `ℤ^d` are finite. -/
theorem finite_zdBall (R : ℝ) : (zdBall d R).Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -⌈R⌉) (fun _ => ⌈R⌉)).subset fun x hx => ?_
  have h1 : ∀ i, |(x i : ℝ)| < R := fun i => lt_of_le_of_lt (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm x i) hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_lt.1 (h1 i)).1
    have h2 : (-(⌈R⌉ : ℤ) : ℝ) ≤ x i := by
      have := Int.le_ceil R
      linarith
    exact_mod_cast h2
  · have := (abs_lt.1 (h1 i)).2
    have h2 : (x i : ℝ) ≤ (⌈R⌉ : ℤ) := by
      have := Int.le_ceil R
      linarith
    exact_mod_cast h2

/-- `l.zeroboundary` (book lines 1641-1652). -/
theorem zeroboundary (hd : 1 ≤ d) (h : (Fin d → ℤ) → ℝ) (hh : ∀ x, (zd d).laplacian h x = 0)
    (ht : Tendsto h cofinite (𝓝 0)) (x : Fin d → ℤ) : h x = 0 := by
  have key : ∀ ε : ℝ, 0 < ε → |h x| < ε := by
    intro ε hε
    have hS : {y | ε ≤ |h y|}.Finite := by
      have := (Metric.tendsto_nhds.1 ht) ε hε
      rw [Filter.eventually_cofinite] at this
      refine this.subset fun y hy => ?_
      simp only [Set.mem_setOf_eq, dist_zero_right, Real.norm_eq_abs, not_lt] at hy ⊢
      exact hy
    obtain ⟨M, hM⟩ := (hS.image zdNorm).bddAbove
    set R : ℝ := max M (zdNorm x) + 1 with hR
    have hR0 : 0 < R := by
      have := BallExit.zdNorm_nonneg x
      have := le_max_right M (zdNorm x)
      linarith
    have hxA : x ∈ zdBall d R := by
      have := le_max_right M (zdNorm x)
      show zdNorm x < R
      linarith
    have hbd : ∀ y ∈ (zd d).outerBoundary (zdBall d R), |h y| < ε := by
      intro y hy
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : zdNorm y ≤ M := hM ⟨y, hcon, rfl⟩
      have h2 := le_max_left M (zdNorm x)
      exact hy.1 (show zdNorm y < R by linarith)
    have hfin := finite_zdBall (d := d) R
    have hne : (zdBall d R).Nonempty := ⟨x, hxA⟩
    obtain ⟨-, hmp1⟩ := zd_discreteMP d hd _ hfin hne h (fun y _ => (hh y).le)
    obtain ⟨-, hmp2⟩ := zd_discreteMP d hd _ hfin hne (fun y => -h y) (fun y _ => by
      rw [Digraph.fmax_lap_neg, hh y]; simp)
    obtain ⟨y1, hy1, hle1⟩ := hmp1 x (Or.inl hxA)
    obtain ⟨y2, hy2, hle2⟩ := hmp2 x (Or.inl hxA)
    have a1 := abs_lt.1 (hbd y1 hy1)
    have a2 := abs_lt.1 (hbd y2 hy2)
    rw [abs_lt]
    constructor <;> linarith
  by_contra hne
  have := key (|h x|) (abs_pos.2 hne)
  exact lt_irrefl _ this

/-! ### Polynomial functions as a span of monomial functions -/

/-- The monomial function `x ↦ ∏ x_j^{m_j}` on `ℤ^d`. -/
def mono (m : Fin d → ℕ) : (Fin d → ℤ) → ℝ := fun x => ∏ j, ((x j : ℤ) : ℝ) ^ m j

/-- The span of the monomial functions of degree at most `n`. -/
def PS (d : ℕ) (n : ℤ) : Submodule ℝ ((Fin d → ℤ) → ℝ) :=
  Submodule.span ℝ {f | ∃ m : Fin d → ℕ, ((∑ j, m j : ℕ) : ℤ) ≤ n ∧ f = mono m}

theorem mono_mem {n : ℤ} (m : Fin d → ℕ) (hm : ((∑ j, m j : ℕ) : ℤ) ≤ n) : mono m ∈ PS d n :=
  Submodule.subset_span ⟨m, hm, rfl⟩

theorem PS_mono {n n' : ℤ} (h : n ≤ n') : PS d n ≤ PS d n' :=
  Submodule.span_mono fun _ ⟨m, hm, hf⟩ => ⟨m, hm.trans h, hf⟩

theorem mvDegLE_add {n : ℤ} {p q : MvPolynomial (Fin d) ℝ} (hp : MvDegLE n p) (hq : MvDegLE n q) : MvDegLE n (p + q) := by
  rcases hp with rfl | ⟨h0, hp⟩
  · simpa using hq
  rcases hq with rfl | ⟨-, hq⟩
  · exact Or.inr ⟨h0, by simpa using hp⟩
  · refine Or.inr ⟨h0, ?_⟩
    have h4 := MvPolynomial.totalDegree_add p q
    have h3 : ((max p.totalDegree q.totalDegree : ℕ) : ℤ) ≤ n := by
      rcases max_choice p.totalDegree q.totalDegree with h | h <;> rw [h] <;> assumption
    calc ((p + q).totalDegree : ℤ) ≤ ((max p.totalDegree q.totalDegree : ℕ) : ℤ) := by exact_mod_cast h4
      _ ≤ n := h3

theorem mvDegLE_smul {n : ℤ} {p : MvPolynomial (Fin d) ℝ} (c : ℝ) (hp : MvDegLE n p) : MvDegLE n (c • p) := by
  rcases hp with rfl | ⟨h0, hp⟩
  · left; simp
  · refine Or.inr ⟨h0, ?_⟩
    calc ((c • p).totalDegree : ℤ) ≤ (p.totalDegree : ℤ) := by exact_mod_cast MvPolynomial.totalDegree_smul_le c p
      _ ≤ n := hp

theorem isPolyLE_of_mem {n : ℤ} {f : (Fin d → ℤ) → ℝ} (hf : f ∈ PS d n) : IsPolyLE d n f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, rfl⟩ := hf
    refine ⟨∏ j, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ m j, Or.inr ⟨le_trans (by positivity) hm, ?_⟩, ?_⟩
    · calc (((∏ j, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ m j).totalDegree : ℕ) : ℤ) ≤ ((∑ j, m j : ℕ) : ℤ) := by
            refine Nat.cast_le.2 ((MvPolynomial.totalDegree_finsetProd _ _).trans (le_of_eq ?_))
            exact Finset.sum_congr rfl fun j _ => MvPolynomial.totalDegree_X_pow j (m j)
        _ ≤ n := hm
    · funext x; simp [mvPolyFun, mono]
  | zero => exact ⟨0, Or.inl rfl, by funext x; simp [mvPolyFun]⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, rfl⟩ := hf
    obtain ⟨q, hq, rfl⟩ := hg
    exact ⟨p + q, mvDegLE_add hp hq, by funext x; simp [mvPolyFun]⟩
  | smul c f _ hf =>
    obtain ⟨p, hp, rfl⟩ := hf
    exact ⟨c • p, mvDegLE_smul c hp, by funext x; simp [mvPolyFun]⟩

theorem mem_of_isPolyLE {n : ℤ} {f : (Fin d → ℤ) → ℝ} (hf : IsPolyLE d n f) : f ∈ PS d n := by
  obtain ⟨p, hp, rfl⟩ := hf
  rcases hp with rfl | ⟨h0, hp⟩
  · have : mvPolyFun d 0 = 0 := by funext x; simp [mvPolyFun]
    rw [this]; exact Submodule.zero_mem _
  have hsum : mvPolyFun d p = ∑ v ∈ p.support, MvPolynomial.coeff v p • mono (fun j => v j) := by
    funext x
    conv_lhs => rw [mvPolyFun, p.as_sum, map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
    simp [mono]
  rw [hsum]
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (mono_mem _ ?_)
  have h1 := MvPolynomial.le_totalDegree hv
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact (Nat.cast_le.2 h1).trans hp

/-! ### Differences of monomials -/

/-- The difference `D_i f(x) = f(x + 𝐞_i) - f(x)`. -/
def D (i : Fin d) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ := fun x => f (x + Pi.single i 1) - f x

/-- The product of the monomial `m` over the coordinates other than `i`. -/
def Q (i : Fin d) (m : Fin d → ℕ) (x : Fin d → ℤ) : ℝ := ∏ j ∈ Finset.univ.erase i, ((x j : ℤ) : ℝ) ^ m j

theorem mono_eq (i : Fin d) (m : Fin d → ℕ) (x : Fin d → ℤ) : mono m x = ((x i : ℤ) : ℝ) ^ m i * Q i m x := by
  unfold mono Q
  rw [Finset.mul_prod_erase Finset.univ (fun j => ((x j : ℤ) : ℝ) ^ m j) (Finset.mem_univ i)]

theorem mono_update (i : Fin d) (m : Fin d → ℕ) (l : ℕ) (x : Fin d → ℤ) :
    mono (Function.update m i l) x = ((x i : ℤ) : ℝ) ^ l * Q i m x := by
  rw [mono_eq i]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem Q_shift (i : Fin d) (m : Fin d → ℕ) (x : Fin d → ℤ) : Q i m (x + Pi.single i 1) = Q i m x := by
  unfold Q
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

theorem sum_update (i : Fin d) (m : Fin d → ℕ) (l : ℕ) :
    ∑ j, Function.update m i l j + m i = ∑ j, m j + l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ (α := Fin d) i)]
  rw [Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) l m)]
  simp only [Function.update_self]
  ring

theorem D_mono (i : Fin d) (m : Fin d → ℕ) :
    D i (mono m) = ∑ l ∈ Finset.range (m i), (Nat.choose (m i) l : ℝ) • mono (Function.update m i l) := by
  funext x
  simp only [D, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mono_update]
  rw [mono_eq i m (x + Pi.single i 1), mono_eq i m x, Q_shift]
  have h1 : ((((x + Pi.single i 1 : Fin d → ℤ) i : ℤ)) : ℝ) = ((x i : ℤ) : ℝ) + 1 := by simp
  have key : ∀ (a : ℝ) (n : ℕ), (a + 1) ^ n - a ^ n = ∑ l ∈ Finset.range n, (Nat.choose n l : ℝ) * a ^ l := by
    intro a n
    rw [add_pow, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
    rw [add_sub_cancel_right]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, ← sub_mul, key, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem D_add (i : Fin d) (f g : (Fin d → ℤ) → ℝ) : D i (f + g) = D i f + D i g := by
  funext x; simp only [D, Pi.add_apply]; ring

theorem D_smul (i : Fin d) (c : ℝ) (f : (Fin d → ℤ) → ℝ) : D i (c • f) = c • D i f := by
  funext x; simp only [D, Pi.smul_apply, smul_eq_mul]; ring

theorem D_zero (i : Fin d) : D i (0 : (Fin d → ℤ) → ℝ) = 0 := by
  funext x; simp [D]

/-- The forward direction of `l.finitedif`: a difference lowers the degree (book lines 1675-1676, the binomial theorem). -/
theorem D_mem {n : ℤ} (i : Fin d) {f : (Fin d → ℤ) → ℝ} (hf : f ∈ PS d n) : D i f ∈ PS d (n - 1) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, rfl⟩ := hf
    rw [D_mono]
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (mono_mem _ ?_)
    have h1 := sum_update i m l
    have h2 := Finset.mem_range.1 hl
    have h3 : (∑ j, Function.update m i l j : ℕ) + 1 ≤ ∑ j, m j := by omega
    have : ((∑ j, Function.update m i l j : ℕ) : ℤ) + 1 ≤ n := le_trans (by exact_mod_cast h3) hm
    linarith
  | zero => rw [D_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [D_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [D_smul]; exact Submodule.smul_mem _ _ hf

/-! ### Discrete antiderivatives in one variable (book lines 1683-1690) -/

/-- The space of polynomials of degree at most `k` in one variable, as a span of powers. -/
def T (k : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {f | ∃ l ≤ k, f = fun t => t ^ l}

theorem pow_mem_T {k : ℕ} (l : ℕ) (hl : l ≤ k) : (fun t : ℝ => t ^ l) ∈ T k := Submodule.subset_span ⟨l, hl, rfl⟩

theorem T_mono {k k' : ℕ} (h : k ≤ k') : T k ≤ T k' :=
  Submodule.span_mono fun _ ⟨l, hl, hf⟩ => ⟨l, hl.trans h, hf⟩

/-- The polynomial `binom(t, j) = t(t-1)...(t-j+1)/j!` (book line 1683). -/
noncomputable def binomPoly (j : ℕ) (t : ℝ) : ℝ := (∏ i ∈ Finset.range j, (t - i)) / (j.factorial : ℝ)

theorem binomPoly_zero (t : ℝ) : binomPoly 0 t = 1 := by simp [binomPoly]

/-- `binom(t, j + 1)` vanishes at `t = 0` (book line 1684). -/
theorem binomPoly_succ_zero (j : ℕ) : binomPoly (j + 1) 0 = 0 := by
  unfold binomPoly
  rw [Finset.prod_range_succ']
  simp

/-- Pascal's rule `binom(t+1, j+1) - binom(t, j+1) = binom(t, j)` (book line 1683). -/
theorem binomPoly_pascal (j : ℕ) (t : ℝ) : binomPoly (j + 1) (t + 1) - binomPoly (j + 1) t = binomPoly j t := by
  unfold binomPoly
  have h1 : ∏ i ∈ Finset.range (j + 1), (t + 1 - (i : ℝ)) = (t + 1) * ∏ i ∈ Finset.range j, (t - (i : ℝ)) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  have h2 : ∏ i ∈ Finset.range (j + 1), (t - (i : ℝ)) = (∏ i ∈ Finset.range j, (t - (i : ℝ))) * (t - j) := Finset.prod_range_succ _ _
  rw [h1, h2, Nat.factorial_succ]
  push_cast
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The product `t(t-1)...(t-j+1)`. -/
def descProd (j : ℕ) (t : ℝ) : ℝ := ∏ i ∈ Finset.range j, (t - i)

theorem descProd_eq (j : ℕ) (t : ℝ) : descProd j t = (j.factorial : ℝ) * binomPoly j t := by
  unfold descProd binomPoly
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Multiplying by `t - c` raises the degree by one. -/
theorem mulXsub_mem {K : ℕ} (c : ℝ) {p : ℝ → ℝ} (hp : p ∈ T K) : (fun t => (t - c) * p t) ∈ T (K + 1) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    have : (fun t : ℝ => (t - c) * t ^ l) = (fun t : ℝ => t ^ (l + 1)) - c • (fun t : ℝ => t ^ l) := by
      funext t; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact Submodule.sub_mem _ (pow_mem_T _ (by omega)) (Submodule.smul_mem _ _ (pow_mem_T _ (by omega)))
  | zero =>
    have : (fun t : ℝ => (t - c) * (0 : ℝ → ℝ) t) = 0 := by funext t; simp
    rw [this]; exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun t : ℝ => (t - c) * (f + g) t) = (fun t : ℝ => (t - c) * f t) + (fun t : ℝ => (t - c) * g t) := by
      funext t; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    have : (fun t : ℝ => (t - c) * (a • f) t) = a • (fun t : ℝ => (t - c) * f t) := by
      funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ _ hf

/-- `t(t-1)...(t-j+1)` is a polynomial of degree at most `j`. -/
theorem descProd_mem (j : ℕ) : descProd j ∈ T j := by
  induction j with
  | zero =>
    have : descProd 0 = fun t : ℝ => t ^ 0 := by funext t; simp [descProd]
    rw [this]; exact pow_mem_T 0 le_rfl
  | succ j ih =>
    have : descProd (j + 1) = fun t : ℝ => (t - j) * descProd j t := by
      funext t; unfold descProd; rw [Finset.prod_range_succ, mul_comm]
    rw [this]; exact mulXsub_mem _ ih

theorem binomPoly_mem_T (j : ℕ) : binomPoly j ∈ T j := by
  have : binomPoly j = ((j.factorial : ℝ)⁻¹) • descProd j := by
    funext t
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    simp only [Pi.smul_apply, smul_eq_mul, descProd_eq]
    field_simp
  rw [this]; exact Submodule.smul_mem _ _ (descProd_mem j)

/-- `descProd (k + 1) - t^{k+1}` is a polynomial of degree at most `k` (book line 1685: `binom(t, j)` has degree exactly `j`). -/
theorem descProd_sub_pow_mem (k : ℕ) : (fun t : ℝ => descProd (k + 1) t - t ^ (k + 1)) ∈ T k := by
  induction k with
  | zero =>
    have : (fun t : ℝ => descProd (0 + 1) t - t ^ (0 + 1)) = 0 := by funext t; simp [descProd]
    rw [this]; exact Submodule.zero_mem _
  | succ k ih =>
    have e : (fun t : ℝ => descProd (k + 1 + 1) t - t ^ (k + 1 + 1)) =
        (fun t : ℝ => (t - ((k + 1 : ℕ) : ℝ)) * (descProd (k + 1) t - t ^ (k + 1))) - ((k + 1 : ℝ)) • (fun t : ℝ => t ^ (k + 1)) := by
      funext t
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      unfold descProd
      rw [Finset.prod_range_succ _ (k + 1)]
      push_cast
      ring
    rw [e]
    exact Submodule.sub_mem _ (mulXsub_mem _ ih) (Submodule.smul_mem _ _ (pow_mem_T _ le_rfl))

/-- The span of the polynomials `binom(t, 0), ..., binom(t, k)`. -/
def BS (k : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {f | ∃ j ≤ k, f = binomPoly j}

theorem BS_mono {k k' : ℕ} (h : k ≤ k') : BS k ≤ BS k' :=
  Submodule.span_mono fun _ ⟨l, hl, hf⟩ => ⟨l, hl.trans h, hf⟩

theorem binomPoly_mem_BS {j k : ℕ} (h : j ≤ k) : binomPoly j ∈ BS k := Submodule.subset_span ⟨j, h, rfl⟩

/-- Every power `t^k` is a linear combination of `binom(t, 0), ..., binom(t, k)` (book lines 1685-1687: `binom(t, j)` has degree exactly `j`, a triangular
change of basis; by induction on `k`, `t^{k+1} = (k+1)! binom(t, k+1) - (descProd (k+1) - t^{k+1})` with the last term of degree at most `k`). -/
theorem pow_mem_BS (k : ℕ) : (fun t : ℝ => t ^ k) ∈ BS k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · have : (fun t : ℝ => t ^ 0) = binomPoly 0 := by funext t; simp [binomPoly_zero]
      rw [this]; exact binomPoly_mem_BS le_rfl
    · have hT : T m ≤ BS (m + 1) := by
        refine Submodule.span_le.2 ?_
        rintro f ⟨l, hl, rfl⟩
        exact BS_mono (by omega : l ≤ m + 1) (ih l (by omega))
      have hd := hT (descProd_sub_pow_mem m)
      have e : (fun t : ℝ => t ^ (m + 1)) = ((m + 1).factorial : ℝ) • binomPoly (m + 1) - (fun t : ℝ => descProd (m + 1) t - t ^ (m + 1)) := by
        funext t
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, descProd_eq]
        ring
      rw [e]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (binomPoly_mem_BS le_rfl)) hd

/-- Raising each lower index by one: every element of `BS k` is the difference of a polynomial of degree at most `k + 1` vanishing at `0` (book lines 1687-1690). -/
theorem exists_antideriv_of_mem_BS {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ BS k) : ∃ g ∈ T (k + 1), g 0 = 0 ∧ ∀ t : ℝ, g (t + 1) - g t = f t := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    exact ⟨binomPoly (j + 1), T_mono (by omega) (binomPoly_mem_T (j + 1)), binomPoly_succ_zero j, fun t => binomPoly_pascal j t⟩
  | zero => exact ⟨0, Submodule.zero_mem _, rfl, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨g1, h1, z1, d1⟩ := hf
    obtain ⟨g2, h2, z2, d2⟩ := hg
    exact ⟨g1 + g2, Submodule.add_mem _ h1 h2, by simp [z1, z2], fun t => by simp only [Pi.add_apply]; rw [← d1 t, ← d2 t]; ring⟩
  | smul a f _ hf =>
    obtain ⟨g1, h1, z1, d1⟩ := hf
    exact ⟨a • g1, Submodule.smul_mem _ _ h1, by simp [z1], fun t => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← d1 t]; ring⟩

/-- For every `k` there is a polynomial `g` of degree at most `k + 1` with `g(0) = 0` and `g(t + 1) - g(t) = t^k` (book lines 1683-1690: the polynomials
`binom(t, j)`, Pascal's rule, `t^k` as a combination of `binom(t, 0..k)`, raising the lower indices). -/
theorem antideriv (k : ℕ) : ∃ g ∈ T (k + 1), g 0 = 0 ∧ ∀ t : ℝ, g (t + 1) - g t = t ^ k :=
  exists_antideriv_of_mem_BS (f := fun t : ℝ => t ^ k) (pow_mem_BS k)

theorem Q_mul_mem (i : Fin d) (m : Fin d → ℕ) {K : ℕ} {g : ℝ → ℝ} (hg : g ∈ T K) :
    (fun x : Fin d → ℤ => Q i m x * g ((x i : ℤ) : ℝ)) ∈ PS d ((∑ j, m j : ℕ) - (m i : ℤ) + K) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, hl, rfl⟩ := hg
    have : (fun x : Fin d → ℤ => Q i m x * ((x i : ℤ) : ℝ) ^ l) = mono (Function.update m i l) := by
      funext x; rw [mono_update]; ring
    rw [this]
    refine mono_mem _ ?_
    have h1 := sum_update i m l
    have h2 : (((∑ j, Function.update m i l j : ℕ) : ℤ) + m i = ((∑ j, m j : ℕ) : ℤ) + l) := by exact_mod_cast h1
    have h3 : (l : ℤ) ≤ K := by exact_mod_cast hl
    linarith
  | zero =>
    have : (fun x : Fin d → ℤ => Q i m x * (0 : ℝ → ℝ) ((x i : ℤ) : ℝ)) = 0 := by funext x; simp
    rw [this]; exact Submodule.zero_mem _
  | add g h _ _ hg hh =>
    have : (fun x : Fin d → ℤ => Q i m x * (g + h) ((x i : ℤ) : ℝ)) =
        (fun x : Fin d → ℤ => Q i m x * g ((x i : ℤ) : ℝ)) + (fun x : Fin d → ℤ => Q i m x * h ((x i : ℤ) : ℝ)) := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hg hh
  | smul c g _ hg =>
    have : (fun x : Fin d → ℤ => Q i m x * (c • g) ((x i : ℤ) : ℝ)) = c • (fun x : Fin d → ℤ => Q i m x * g ((x i : ℤ) : ℝ)) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ _ hg

/-- Discrete antiderivatives (book lines 1691-1696): if `D_i`-differences are of degree at most `n - 1`, they are the `i`th difference of a polynomial of degree at most `n`
vanishing at `x_i = 0`. -/
theorem exists_antiderivative (i : Fin d) {n : ℤ} {q : (Fin d → ℤ) → ℝ} (hq : q ∈ PS d (n - 1)) :
    ∃ P ∈ PS d n, D i P = q ∧ ∀ x : Fin d → ℤ, x i = 0 → P x = 0 := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨m, hm, rfl⟩ := hq
    obtain ⟨g, hgT, hg0, hgd⟩ := antideriv (m i)
    refine ⟨fun x => Q i m x * g ((x i : ℤ) : ℝ), ?_, ?_, ?_⟩
    · refine PS_mono ?_ (Q_mul_mem i m hgT)
      push_cast at hm ⊢; linarith
    · funext x
      have h1 : ((((x + Pi.single i 1 : Fin d → ℤ) i : ℤ)) : ℝ) = ((x i : ℤ) : ℝ) + 1 := by simp
      simp only [D, Q_shift, h1]
      rw [← mul_sub, hgd, mono_eq i m x]; ring
    · intro x hx
      simp [hx, hg0]
  | zero => exact ⟨0, Submodule.zero_mem _, D_zero i, fun _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨P1, h1, d1, z1⟩ := hf
    obtain ⟨P2, h2, d2, z2⟩ := hg
    exact ⟨P1 + P2, Submodule.add_mem _ h1 h2, by rw [D_add, d1, d2], fun x hx => by simp [z1 x hx, z2 x hx]⟩
  | smul c f _ hf =>
    obtain ⟨P1, h1, d1, z1⟩ := hf
    exact ⟨c • P1, Submodule.smul_mem _ _ h1, by rw [D_smul, d1], fun x hx => by simp [z1 x hx]⟩

/-! ### Setting coordinates to zero, and the converse of `l.finitedif` -/

/-- `f` with the coordinates outside `S` set to `0`. -/
def zeroOut (S : Finset (Fin d)) (f : (Fin d → ℤ) → ℝ) : (Fin d → ℤ) → ℝ := fun x => f fun j => if j ∈ S then x j else 0

theorem zeroOut_mem {n : ℤ} (S : Finset (Fin d)) {f : (Fin d → ℤ) → ℝ} (hf : f ∈ PS d n) : zeroOut S f ∈ PS d n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, rfl⟩ := hf
    by_cases h : ∀ j, j ∉ S → m j = 0
    · have : zeroOut S (mono m) = mono m := by
        funext x
        unfold zeroOut mono
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, h j hj]
      rw [this]; exact mono_mem m hm
    · push Not at h
      obtain ⟨j, hj, hmj⟩ := h
      have : zeroOut S (mono m) = 0 := by
        funext x
        unfold zeroOut mono
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hmj])
      rw [this]; exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ _ hf

theorem eq_update_zero {h : (Fin d → ℤ) → ℝ} (k : Fin d) (hk : ∀ x, h (x + Pi.single k 1) = h x) (x : Fin d → ℤ) :
    h x = h (Function.update x k 0) := by
  have step : ∀ (y : Fin d → ℤ) (z : ℤ), Function.update y k (z + 1) = Function.update y k z + Pi.single k 1 := by
    intro y z
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have key : ∀ z : ℤ, h (Function.update x k z) = h (Function.update x k 0) := by
    intro z
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, hk, ih]
    | pred i ih =>
      have : Function.update x k (-(i : ℤ) - 1 + 1) = Function.update x k (-(i : ℤ) - 1) + Pi.single k 1 := step _ _
      rw [← hk (Function.update x k (-(i : ℤ) - 1)), ← this, ← ih]
      congr 2; ring
  have := key (x k)
  rwa [Function.update_eq_self] at this

/-- The converse direction of `l.finitedif` (65beea4 lines 1690-1702). "Changing one coordinate at a time along the path
from `0` to `x`" (lines 1695-1696) is an induction over the set `T` of coordinates already restored, `zeroOut T f` being
`f` with the coordinates outside `T` set to `0`. Restoring the coordinate `k`, the printed `P_k` (lines 1691-1695,
`exists_antiderivative`) is taken for `zeroOut (insert k T) f`, whose `k`-th difference is `D_k f` with the same
coordinates set to `0` and has degree at most `n - 1` (`zeroOut_mem`). `P` vanishes at `x_k = 0` and
`zeroOut (insert k T) f - P` does not depend on `x_k` (`eq_update_zero`), so `zeroOut (insert k T) f = zeroOut T f + P`:
the term `P_k(x_1, …, x_k, 0, …, 0)` of the display at line 1698. The empty set gives the constant `f(0)`, and the case
`n = 0` (lines 1701-1702) needs no separate argument. -/
theorem mem_of_D_mem {n : ℕ} {f : (Fin d → ℤ) → ℝ} (hf : ∀ i, D i f ∈ PS d ((n : ℤ) - 1)) : f ∈ PS d n := by
  have claim : ∀ T : Finset (Fin d), zeroOut T f ∈ PS d n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : zeroOut ∅ f = f 0 • mono (fun _ => 0) := by
        funext x; simp [zeroOut, mono]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (mono_mem _ (by simp))
    | insert k T hk ih =>
      set g := zeroOut (insert k T) f with hg
      have hDg : D k g = zeroOut (insert k T) (D k f) := by
        funext x
        simp only [D, hg, zeroOut]
        have : (fun j => if j ∈ insert k T then (x + Pi.single k 1 : Fin d → ℤ) j else 0) =
            (fun j => if j ∈ insert k T then x j else 0) + Pi.single k 1 := by
          funext j
          by_cases hj : j = k
          · subst hj; simp
          · by_cases hjT : j ∈ T <;> simp [hj, hjT]
        rw [this]
      obtain ⟨P, hP, hDP, hP0⟩ := exists_antiderivative k (zeroOut_mem (insert k T) (hf k))
      have hh : ∀ x, (g - P) (x + Pi.single k 1) = (g - P) x := by
        intro x
        have := congrFun (hDg.trans hDP.symm) x
        simp only [D, Pi.sub_apply] at this ⊢
        linarith
      have hgP : g = zeroOut T f + P := by
        funext x
        have h1 := eq_update_zero k hh x
        simp only [Pi.sub_apply] at h1
        have hz : P (Function.update x k 0) = 0 := hP0 _ (by simp)
        rw [hz] at h1
        have h2 : g (Function.update x k 0) = zeroOut T f x := by
          simp only [hg, zeroOut]
          congr 1
          funext j
          by_cases hj : j = k
          · subst hj; simp [hk]
          · by_cases hjT : j ∈ T <;> simp [hj, hjT]
        simp only [Pi.add_apply]
        linarith
      rw [hgP]
      exact Submodule.add_mem _ ih hP
  have : zeroOut Finset.univ f = f := by funext x; simp [zeroOut]
  rw [← this]; exact claim _

/-- `l.finitedif` (book lines 1670-1703). -/
theorem finitedif (n : ℕ) (f : (Fin d → ℤ) → ℝ) :
    IsPolyLE d n f ↔ ∀ i : Fin d, IsPolyLE d ((n : ℤ) - 1) (fun x => f (x + Pi.single i 1) - f x) := by
  constructor
  · intro hf i
    exact isPolyLE_of_mem (D_mem i (mem_of_isPolyLE hf))
  · intro hf
    exact isPolyLE_of_mem (mem_of_D_mem fun i => mem_of_isPolyLE (hf i))

end LaplacianGrowth.PolynomialGrowth
