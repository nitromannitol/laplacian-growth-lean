import LaplacianGrowth.Rotor.ExercisesVisitsTail

/-!
# Random walk side of `x.swee.hong.lemma35`: the matrix `K_s`

`chapter-solutions.tex` (pin 65beea4), solution of `x.swee.hong.lemma35`, lines 5047-5059, 5084 and 5085-5094. With
`A = V ∖ {s}`, `P(y, x) = 1/deg(y)` for `y ∼ x` (`y, x ≠ s`) is the transition matrix of simple random walk killed at
`s` (`FiniteVolume.killedKernel`), and `P^k(y, x) = P_y{X_k = x, k < τ_s}` (`FiniteVolume.killedProb`; the matrix-power
recursion is `killedProb_zero`, `killedProb_succ_kernel`). The expected number of visits
`K_s(y, x) = 𝔼_y ∑_{k<τ_s} 1{X_k = x} = ∑_{k≥0} P^k(y, x)` is `visitKernel`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesVisits

open Digraph FiniteVolume

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `K_s(y, x) = ∑_{k ≥ 0} P^k(y, x)`, with `P^k(y, x) = P_y{X_k = x, k < τ_s}` (solution lines 5047-5057). -/
noncomputable def visitKernel (s y x : V) : ℝ := ∑' k : ℕ, killedProb G ({s}ᶜ : Set V) k y x

omit [DecidableEq V] in
/-- The hitting time of `s` is the hitting time of the complement of `A = V ∖ {s}`. -/
theorem compl_compl_singleton (s : V) : (({s} : Set V)ᶜ)ᶜ = {s} := compl_compl _

/-- `∑_{k ≥ 0} 1{k < t} = t` in `[0, ∞]`, for `t ∈ ℕ ∪ {∞}`. -/
theorem tsum_ite_lt (t : ℕ∞) :
    ∑' k : ℕ, (if (k : ℕ∞) < t then (1 : ℝ≥0∞) else 0) = (t : ℝ≥0∞) := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [ENat.coe_lt_top, if_true, ENat.toENNReal_top]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m) (fun k hk => by
      rw [if_neg (by simpa [Finset.mem_range] using hk)])]
    rw [Finset.sum_congr rfl (fun k hk => if_pos (by exact_mod_cast Finset.mem_range.1 hk)), ENat.toENNReal_coe]
    simp

omit [DecidableEq V] in
/-- `K_s(y, x) = 0` when `y = s` or `x = s`. -/
theorem visitKernel_of_left (s x : V) : visitKernel G s s x = 0 := by
  unfold visitKernel
  simp [killedProb_of_notMem_left G (show s ∉ ({s}ᶜ : Set V) by simp)]

omit [DecidableEq V] in
theorem visitKernel_nonneg (s y x : V) : 0 ≤ visitKernel G s y x :=
  tsum_nonneg fun _ => ENNReal.toReal_nonneg

section Measure

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- Solution lines 5050-5056, definition of `K_s`: `𝔼_y ∑_{k<τ_s} 1{X_k = x} = ∑_{k≥0} P_y{X_k = x, k < τ_s}`
(monotone convergence: exchange of expectation and sum). -/
theorem lintegral_visits_toReal (s y x : V) :
    (∫⁻ ω, ∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath y ω) ∧ G.walkPath y ω k = x}
      (fun _ => (1 : ℝ≥0∞)) k ∂driverLaw).toReal = visitKernel G s y x := by
  have hm := fun k => measurableSet_killedEvent G ({s}ᶜ : Set V) y x k
  simp only [compl_compl_singleton] at hm
  have hfun : ∀ ω, (∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath y ω) ∧
      G.walkPath y ω k = x} (fun _ => (1 : ℝ≥0∞)) k) =
      ∑' k : ℕ, ({ω | G.walkPath y ω k = x ∧ (k : ℕ∞) < hitTime {s} (G.walkPath y ω)} :
        Set (ℕ → ℝ)).indicator 1 ω := fun ω => tsum_congr fun k => by
    by_cases h : (k : ℕ∞) < hitTime {s} (G.walkPath y ω) ∧ G.walkPath y ω k = x
    · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath y ω) ∧
        G.walkPath y ω k = x} from h), Set.indicator_of_mem (show ω ∈ {ω : ℕ → ℝ | G.walkPath y ω k = x ∧
        (k : ℕ∞) < hitTime {s} (G.walkPath y ω)} from ⟨h.2, h.1⟩)]
      rfl
    · rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath y ω) ∧
        G.walkPath y ω k = x} from h), Set.indicator_of_notMem (show ω ∉ {ω : ℕ → ℝ | G.walkPath y ω k = x ∧
        (k : ℕ∞) < hitTime {s} (G.walkPath y ω)} from fun h' => h ⟨h'.2, h'.1⟩)]
  simp_rw [hfun]
  rw [lintegral_tsum fun k => (measurable_one.indicator (hm k)).aemeasurable]
  rw [tsum_congr fun k => lintegral_indicator_one (hm k)]
  rw [ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _]
  unfold visitKernel killedProb
  simp only [compl_compl_singleton]

variable [Fintype V] [Nontrivial V]

/-- Solution lines 5058-5059, `K_s = (I - P)^{-1}`, in the form `(I - P) K_s = I` used at lines 5077-5081:
`K_s(z, x) = 1{z = x ≠ s} + ∑_y P(z, y) K_s(y, x)`. Split off `k = 0` (`P^0 = I` on `A`, `killedProb_zero`) and write
`P^{k+1} = P P^k` (`killedProb_succ_kernel`). -/
theorem visitKernel_eq (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s z x : V) :
    visitKernel G s z x = (if z = x ∧ z ≠ s then 1 else 0) +
      ∑ y, killedKernel G ({s}ᶜ : Set V) z y * visitKernel G s y x := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  have hA : ({s}ᶜ : Set V).Finite := Set.toFinite _
  unfold visitKernel
  rw [(summable_killedProb G hs hc s z x).tsum_eq_zero_add, killedProb_zero]
  have hiff : (z = x ∧ z ∈ ({s}ᶜ : Set V)) ↔ (z = x ∧ z ≠ s) := by simp
  congr 1
  · split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)
  simp_rw [killedProb_succ_kernel G hs hdeg hA]
  rw [(Summable.tsum_finsetSum fun y _ => (summable_killedProb G hs hc s y x).mul_left _)]
  simp_rw [tsum_mul_left]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  have hy' : y ∉ ({s}ᶜ : Set V) := fun h => hy (hA.mem_toFinset.2 h)
  simp [killedProb_of_notMem_left G hy']

/-- Solution line 5084, reversibility: `deg(y) K_s(y, x) = deg(x) K_s(x, y)` (sum of the path-reversal identity
`killedProb_reverse` over `k`). -/
theorem deg_mul_visitKernel (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (s y x : V) :
    (G.deg y : ℝ) * visitKernel G s y x = G.deg x * visitKernel G s x y := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  unfold visitKernel
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun k => killedProb_reverse G hs hsym hdeg (Set.toFinite _) k y x

/-- Solution lines 5092-5094: `∑_{y ≠ s} K_s(x, y) = 𝔼_x τ_s`. Pointwise `τ_s = ∑_k 1{k < τ_s}
= ∑_k ∑_y 1{X_k = y, k < τ_s}` (`tsum_ite_lt`), then exchange expectation and sums; each `K_s(x, y)` is finite by the
exponential tails (`summable_killedProb`). -/
theorem sum_visitKernel (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s x : V) :
    ∑ y, visitKernel G s x y = (G.expHitTime {s} x).toReal := by
  have hm := fun y k => measurableSet_killedEvent G ({s}ᶜ : Set V) x y k
  simp only [compl_compl_singleton] at hm
  have hpt : ∀ ω, ((hitTime {s} (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) =
      ∑' k : ℕ, ∑ y, ({ω | G.walkPath x ω k = y ∧ (k : ℕ∞) < hitTime {s} (G.walkPath x ω)} :
        Set (ℕ → ℝ)).indicator 1 ω := fun ω => by
    rw [← tsum_ite_lt]
    refine tsum_congr fun k => ?_
    rw [Finset.sum_eq_single (G.walkPath x ω k)]
    · by_cases h : (k : ℕ∞) < hitTime {s} (G.walkPath x ω)
      · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω' : ℕ → ℝ | G.walkPath x ω' k = G.walkPath x ω k ∧
          (k : ℕ∞) < hitTime {s} (G.walkPath x ω')} from ⟨rfl, h⟩)]
        rfl
      · rw [if_neg h, Set.indicator_of_notMem (fun h' => h h'.2)]
    · intro y _ hy
      exact Set.indicator_of_notMem (fun h' => hy h'.1.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hE : G.expHitTime {s} x = ∑ y, ∑' k : ℕ,
      driverLaw {ω | G.walkPath x ω k = y ∧ (k : ℕ∞) < hitTime {s} (G.walkPath x ω)} := by
    unfold expHitTime
    simp_rw [hpt]
    rw [lintegral_tsum fun k => (Finset.measurable_sum _ fun y _ =>
      measurable_one.indicator (hm y k)).aemeasurable]
    rw [tsum_congr fun k => lintegral_finsetSum _ fun y _ => measurable_one.indicator (hm y k)]
    rw [tsum_congr fun k => Finset.sum_congr rfl fun y _ => lintegral_indicator_one (hm y k)]
    exact Summable.tsum_finsetSum fun y _ => ENNReal.summable
  have hfin : ∀ y, ∑' k : ℕ, driverLaw {ω | G.walkPath x ω k = y ∧ (k : ℕ∞) < hitTime {s} (G.walkPath x ω)} ≠ ⊤ :=
    fun y => by
      -- finite by the exponential tails (`summable_killedProb`)
      have h : ∑' k : ℕ, driverLaw {ω | G.walkPath x ω k = y ∧ (k : ℕ∞) < hitTime {s} (G.walkPath x ω)} =
          ENNReal.ofReal (∑' k : ℕ, killedProb G ({s}ᶜ : Set V) k x y) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => killedProb_nonneg G _ k x y) (summable_killedProb G hs hc s x y)]
        refine tsum_congr fun k => ?_
        unfold killedProb
        simp only [compl_compl_singleton]
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [h]
      exact ENNReal.ofReal_ne_top
  rw [hE, ENNReal.toReal_sum fun y _ => hfin y]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold visitKernel killedProb
  rw [ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _]
  simp only [compl_compl_singleton]

end Measure

end LaplacianGrowth.ExercisesVisits
