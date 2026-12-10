import LaplacianGrowth.Potential.KilledGreenFacts

/-!
# The Laplacian of the killed Green function on all of `ℤ^d` (exercise `x.laplacianofgreenkernel`)

`chapter-solutions.tex` (pin `65beea4`), solution of `x.laplacianofgreenkernel`, lines 1976-1999. Let `A ⊂ ℤ^d` be finite
and `x ∈ A`.

* Lines 1977-1982: for `y ∈ A`, `Δ_y 𝒢_A(x, y) = -δ_x(y)` "by symmetry of the killed Green function and first-step
  conditioning". This is the library lemma `KilledGreen.killedGreen_poisson`, proved by that argument.
* Lines 1983-1988: for `y ∈ ∂A` "the killed Green function vanishes at `y`" (the definitional fact of
  `chapter-discrete-potential-theory.tex` line 837, `KilledGreenFacts.killedGreen_of_not_mem_right`), hence
  `Δ_y 𝒢_A(x, y) = ∑_{v ∈ A, v ∼ y} 𝒢_A(x, v)`: `laplacian_killedGreen_of_not_mem`.
* Lines 1989, 1994-1996: the middle identity `∑_{v ∈ A, v ∼ y} 𝒢_A(x, v) = P_x{X_{τ_{∂A}} = y}` "by conditioning on
  the last step": the event `{X_{τ_{∂A}} = y}` is the disjoint union over `n` of `{X_{n+1} = y, n < τ_{A^c}}`; "each
  visit to `v` is followed by the jump to `y` with probability `1/(2d)`" is the Markov property at the time `n` of the
  visit (`visit_jump`, `lastStep_eq_sum_visits`); summing over `n` gives the normalization of `eq:thegreenkernel`
  (`exitProb_eq_sum_killedGreen`).
* Lines 1990-1991: `= μ_x(y)`; lines 1996-1998: "both sides vanish outside `A ∪ ∂A`" (`laplacian_killedGreen_far`);
  `laplacian_killedGreen`: the identity on `ℤ^d`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGreenKilled

open BallExit KilledGreen ExitDistribution KilledGreenFacts

variable {d : ℕ}

open scoped Classical in
/-- Solution lines 1984-1988, the passage to the printed sum: the sum of `𝒢_A(x, ·)` over the `2d` neighbours
`y_k = (zd d).head y k` of `y` is the sum over `v ∈ A` with `v ∼ y`, since `𝒢_A(x, v) = 0` for `v ∉ A` (line 837 of the
chapter, `killedGreen_of_not_mem_right`). FILL (minimal: the book's Laplacian is written over all neighbours). -/
theorem sum_head_killedGreen_eq_sum_nbr (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) :
    ∑ k : Fin (2 * d), (zdKilledGreen d A x ((zd d).head y k)).toReal =
      ∑ v ∈ hA.toFinset.filter (fun v => (zd d).Adj v y), (zdKilledGreen d A x v).toReal := by
  have hg : ∀ v, v ∉ A → (zdKilledGreen d A x v).toReal = 0 := fun v hv => by
    rw [killedGreen_of_not_mem_right A x v hv, ENNReal.toReal_zero]
  have hinj : Function.Injective ((zd d).head y) := (zd_isSimple d).2 y
  rw [← Finset.sum_image (f := fun v => (zdKilledGreen d A x v).toReal) (s := Finset.univ)
    (g := fun k : Fin (2 * d) => (zd d).head y k) (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset (fun v hv => ?_) (fun v hvT hvS => ?_)
  · rw [Finset.mem_filter] at hv
    obtain ⟨k, hk⟩ := (zd_isSymmetric d v y).1 hv.2
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hvT
    refine hg _ fun hA' => hvS ?_
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hA', (zd_isSymmetric d _ _).1 ⟨k, rfl⟩⟩

open scoped Classical in
/-- Solution lines 1983-1988: for `y ∉ A` "the killed Green function vanishes at `y`" (`𝒢_A(x, y) = 0` by definition,
chapter line 837: `killedGreen_of_not_mem_right`), hence `Δ_y 𝒢_A(x, y) = ∑_{v ∈ A, v ∼ y} 𝒢_A(x, v)`. -/
theorem laplacian_killedGreen_of_not_mem (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ) (hy : y ∉ A) :
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y =
      ∑ v ∈ hA.toFinset.filter (fun v => (zd d).Adj v y), (zdKilledGreen d A x v).toReal := by
  rw [laplacian_zd_eq]
  simp only [killedGreen_of_not_mem_right A x y hy, ENNReal.toReal_zero, mul_zero, sub_zero]
  exact sum_head_killedGreen_eq_sum_nbr A hA x y

/-- Solution line 1995, "each visit to `v` is followed by the jump to `y` with probability `1/(2d)`": for `v ∼ y`,
`P_x{X_n = v, n < τ_{A^c}, X_{n+1} = y} = (2d)⁻¹ P_x{X_n = v, n < τ_{A^c}}`. This is the Markov property at the time `n`
of the visit (`BallExit.setIntegral_sel_mul`): the event `{X_n = v, n < τ_{A^c}}` is determined by the first `n`
instructions (`τ_{A^c}` is a stopping time, `BallExit.isStoppingTime_hitTime`), and on it `X_{n+1} = y` exactly when
the instruction at time `n` selects the edge from `v` to `y`. -/
theorem visit_jump (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (n : ℕ) (x v y : Fin d → ℤ) (hvy : (zd d).Adj v y) :
    driverLaw {ω | ((zd d).walkPath x ω n = v ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)) ∧
        (zd d).walkPath x ω (n + 1) = y} = (2 * d : ℝ≥0∞)⁻¹ * kP d A n x v := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨k, hk⟩ := hvy
  set s : Set (ℕ → ℝ) :=
    {ω | (zd d).walkPath x ω n = v ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} with hsdef
  set E : Set (ℕ → ℝ) := {ω | (zd d).walkPath x ω (n + 1) = y} with hEdef
  have hs : MeasurableSet[driverSigma n] s := by
    have h1 : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | (zd d).walkPath x ω n = v} :=
      Digraph.measurable_walkPath_driverSigma (zd d) x n (measurableSet_singleton v)
    have h2 : MeasurableSet[driverSigma n]
        {ω : ℕ → ℝ | Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ≤ (n : ℕ∞)} :=
      isStoppingTime_hitTime x Aᶜ n
    have h3 : MeasurableSet[driverSigma n]
        {ω : ℕ → ℝ | (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
      have : {ω : ℕ → ℝ | (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
          {ω | Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ≤ (n : ℕ∞)}ᶜ := by
        ext ω; simp
      rw [this]; exact h2.compl
    exact h1.inter h3
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  have hEm : MeasurableSet E := Digraph.measurable_walkPath_apply (zd d) x (n + 1) (measurableSet_singleton y)
  have hjump : ∀ ω ∈ s, 1 * sel hd n k ω = E.indicator 1 ω := by
    intro ω hω
    have hiff : (zd d).walkPath x ω (n + 1) = y ↔ idx hd (ω n) = k := by
      rw [walkPath_succ_zd hd, hω.1, ← hk]
      exact ((zd_isSimple d).2 v).eq_iff
    unfold sel
    simp only [one_mul, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, hEdef, hiff]
  have hM := setIntegral_sel_mul hd n k (fun _ => (1 : ℝ)) measurable_const s hs
  rw [setIntegral_congr_fun hsm hjump, integral_indicator_one hEm, measureReal_restrict_apply hEm,
    setIntegral_const, smul_eq_mul, mul_one] at hM
  have hd0 : (2 * d : ℝ≥0∞) ≠ 0 := by
    have : (2 * d : ℝ≥0∞) = ((2 * d : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [this]; exact_mod_cast (by omega : 2 * d ≠ 0)
  have hinv : ((2 * d : ℝ≥0∞)⁻¹).toReal = ((2 * d : ℝ))⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul]; simp
  have hlhs : driverLaw {ω | ((zd d).walkPath x ω n = v ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)) ∧
      (zd d).walkPath x ω (n + 1) = y} = driverLaw (E ∩ s) := by
    rw [Set.inter_comm]; rfl
  rw [hlhs, show kP d A n x v = driverLaw s from rfl,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hd0) (measure_ne_top _ _)), ENNReal.toReal_mul, hinv]
  exact hM

open scoped Classical in
/-- Solution lines 1994-1995 (the last step before `τ_{∂A}`): `P_x{X_{n+1} = y, n < τ_{A^c}}` splits over the site
`v = X_n ∈ A`, a neighbour of `y`, of the visit at time `n`, and each visit contributes `(2d)⁻¹ P_x{X_n = v, n < τ_{A^c}}`
(`visit_jump`): `P_x{X_{n+1} = y, n < τ_{A^c}} = ∑_{v ∈ A, v ∼ y} (2d)⁻¹ P_x{X_n = v, n < τ_{A^c}}`. -/
theorem lastStep_eq_sum_visits (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (n : ℕ) (x y : Fin d → ℤ) :
    lastStepProb d A n x y =
      ∑ v ∈ hA.toFinset.filter (fun v => (zd d).Adj v y), (2 * d : ℝ≥0∞)⁻¹ * kP d A n x v := by
  have hU : {ω : ℕ → ℝ | (zd d).walkPath x ω (n + 1) = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      ⋃ v ∈ hA.toFinset.filter (fun v => (zd d).Adj v y),
        {ω | ((zd d).walkPath x ω n = v ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)) ∧
          (zd d).walkPath x ω (n + 1) = y} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(zd d).walkPath x ω n, ⟨?_, ?_⟩, ⟨rfl, h2⟩, h1⟩
      · by_contra hn
        exact absurd h2 (not_lt.2 (Digraph.hitT_le_of_mem Aᶜ _ n hn))
      · rw [← h1]; exact walkPath_adj hd x ω n
    · rintro ⟨v, -, ⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  unfold lastStepProb
  rw [hU, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun v hv => visit_jump hd A n x v y (Finset.mem_filter.1 hv).2
  · intro v _ w _ hvw
    exact Set.disjoint_left.2 fun ω h1 h2 => hvw (h1.1.1.symm.trans h2.1.1)
  · intro v _
    exact (measurableSet_kP A n x v).inter
      (Digraph.measurable_walkPath_apply (zd d) x (n + 1) (measurableSet_singleton y))

open scoped Classical in
/-- Solution lines 1989, 1994-1996, the middle identity "by conditioning on the last step": for `x ∈ A` and `y ∉ A`,
`P_x{X_{τ_{∂A}} = y} = ∑_{v ∈ A, v ∼ y} 𝒢_A(x, v)`. The event is the disjoint union over `n` of
`{X_{n+1} = y, n < τ_{A^c}}` (`ExitDistribution.exitPoint_eq_iff`, with the library's FILL `τ_{∂A} = τ_{A^c}`); each
term is `lastStep_eq_sum_visits`, and summing over `n` gives `(2d)⁻¹ ∑_n P_x{X_n = v, n < τ_{A^c}} = 𝒢_A(x, v)`, the
normalization in `eq:thegreenkernel`. -/
theorem exitProb_eq_sum_killedGreen (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    {y : Fin d → ℤ} (hy : y ∉ A) :
    driverLaw {ω | (zd d).walkPath x ω
        (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = y} =
      ∑ v ∈ hA.toFinset.filter (fun v => (zd d).Adj v y), zdKilledGreen d A x v := by
  set E : ℕ → Set (ℕ → ℝ) :=
    fun n => {ω | (zd d).walkPath x ω (n + 1) = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} with hEdef
  have hS : {ω | (zd d).walkPath x ω
      (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = y} = ⋃ n, E n := by
    ext ω
    rw [Set.mem_iUnion]
    exact exitPoint_eq_iff hd A hx hy ω
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun ω hm hn => hmn ?_
    have h1 := hitTime_compl_eq_succ A ((zd d).walkPath x ω) m (by rw [hm.1]; exact hy) hm.2
    have h2 := hitTime_compl_eq_succ A ((zd d).walkPath x ω) n (by rw [hn.1]; exact hy) hn.2
    have h3 : ((m + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := h1.symm.trans h2
    have h4 : m + 1 = n + 1 := by exact_mod_cast h3
    omega
  rw [hS, measure_iUnion hdisj (fun n => measurableSet_lastStep A n x y),
    show ∑' n, driverLaw (E n) = ∑' n, lastStepProb d A n x y from rfl]
  simp_rw [lastStep_eq_sum_visits hd A hA _ x y]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.tsum_mul_left, zdKilledGreen_eq_tsum]

/-- Solution lines 1983-1991: for `y ∈ ∂A`,
`Δ_y 𝒢_A(x, y) = ∑_{v ∈ A, v ∼ y} 𝒢_A(x, v) = P_x{X_{τ_{∂A}} = y}` (`laplacian_killedGreen_of_not_mem`, then the middle
identity `exitProb_eq_sum_killedGreen`). -/
theorem laplacian_killedGreen_bdry (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    {y : Fin d → ℤ} (hy : y ∈ (zd d).outerBoundary A) :
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y =
      (driverLaw {ω | (zd d).walkPath x ω
        (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = y}).toReal := by
  rw [laplacian_killedGreen_of_not_mem A hA x y hy.1, exitProb_eq_sum_killedGreen hd A hA hx hy.1,
    ENNReal.toReal_sum (fun v _ => (killedGreen_lt_top hd A hA x v).ne)]

/-- Solution lines 1996-1998 ("both sides vanish outside `A ∪ ∂A`"), FILL of the vanishing of the left side: if
`y ∉ A` and `y ∉ ∂A`, no `v ∈ A` is a neighbour of `y`, so the sum `∑_{v ∈ A, v ∼ y} 𝒢_A(x, v)` of
`laplacian_killedGreen_of_not_mem` is empty. -/
theorem laplacian_killedGreen_far (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ) {y : Fin d → ℤ}
    (hyA : y ∉ A) (hyB : y ∉ (zd d).outerBoundary A) :
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y = 0 := by
  classical
  rw [laplacian_killedGreen_of_not_mem A hA x y hyA]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hv
  exact absurd ⟨hyA, v, hv.1, hv.2⟩ hyB

/-- Exercise `x.laplacianofgreenkernel` (solution lines 1976-1999): for finite `A ⊂ ℤ^d` and `x ∈ A`,
`Δ^∙ 𝒢_A(x, ·) = μ_x - δ_x` on `ℤ^d`, with `μ_x` the harmonic measure seen from `x`, extended by zero off `∂A`. -/
theorem laplacian_killedGreen (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    (y : Fin d → ℤ) :
    (zd d).laplacian (fun z => (zdKilledGreen d A x z).toReal) y =
      ((zd d).outerBoundary A).indicator
        (fun z => (driverLaw {ω | (zd d).walkPath x ω
          (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = z}).toReal) y -
        (if y = x then 1 else 0) := by
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_notMem (fun h : y ∈ (zd d).outerBoundary A => h.1 hy), zero_sub]
    exact killedGreen_poisson hd A hA x y hy
  · have hyx : ¬ y = x := fun h => hy (by rw [h]; exact hx)
    rw [if_neg hyx, sub_zero]
    by_cases hb : y ∈ (zd d).outerBoundary A
    · rw [Set.indicator_of_mem hb]
      exact laplacian_killedGreen_bdry hd A hA hx hb
    · rw [Set.indicator_of_notMem hb]
      exact laplacian_killedGreen_far A hA x hy hb

end LaplacianGrowth.ExercisesGreenKilled
