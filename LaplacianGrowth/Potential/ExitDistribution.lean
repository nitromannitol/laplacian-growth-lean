import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.ExitExpectation

/-!
# The exit distribution of a finite set, by summing over the last step

`chapter-discrete-potential-theory.tex` (pin `65beea4`), proof of `l.discrete-harnack`: for `u ∈ B` and `w ∈ ∂B`,
`μ_u(w) = P_u{X_{τ_{∂B}} = w}` (lines 1608-1609), and "Summing over the last step before `τ_{∂B}` (and using the normalization in
`eq:thegreenkernel`), we find that" (lines 1610-1611) `μ_u(w) = ∑_{q ∈ B, q ∼ w} 𝒢_B(u, q)` (display, line 1613).  Then, as used in the
display `h(x) = ∑_{w ∈ ∂B} μ_x(w) h(w)` (line 1620), `E_u F(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) F(w)`.

* (3a, FILL) `hitTime_bdry_eq_compl`: for the walk from `u ∈ B`, `τ_{∂B} = τ_{B^c}`.  The book defines `𝒢_B` with `τ_{B^c}` (`eq:thegreenkernel`, display
  lines 827-834, `n < τ_{A^c}` at line 832) and `μ_u` with `τ_{∂B}` (line 1609) and uses both for the same time without comment.
* (3b, FILL) `lastStepProb_eq`: `P_u{X_{n+1} = w, n < τ_{B^c}} = ∑_{k} (2d)⁻¹ P_u{X_n = w_k, n < τ_{B^c}}`, the sum over the `2d`
  neighbours of `w` (the book's "Summing over the last step before `τ_{∂B}`", line 1610).  Proved by induction on `n` with the first-step decomposition, as
  `KilledGreen.kP_last`.
* (3c) `exitDistribution_eq_of_not_mem`, `exitDistribution_eq_sum_killedGreen`: for `w ∉ B` the event `{X_{τ_{∂B}} = w}` is the disjoint union over
  `n` of `{X_{n+1} = w, n < τ_{B^c}}`; summing over `n` with the normalization `𝒢_B = (2d)⁻¹ ∑_n P_u{X_n = ·, n < τ_{B^c}}` (`eq:thegreenkernel`,
  display lines 827-834, the factor `1/(2d)` at line 831) gives the displayed formula of line 1613.
* (3d) `exitExp_eq_sum_killedGreen`: `E_u F(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) F(w)` (the display at line 1620), by linearity over the finite
  set `∂B`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExitDistribution

open BallExit KilledGreen

variable {d : ℕ}

/-! ### (3a) `τ_{∂B} = τ_{B^c}` for walks started in `B` (FILL) -/

/-- Along a path that starts in `B` and moves between neighbours of `ℤ^d`, the hitting time of `∂B` is the hitting time of `B^c`: the first site
outside `B` has its predecessor in `B`, so it lies in `∂B`. -/
theorem hitTime_outerBoundary_eq (B : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) (h0 : p 0 ∈ B)
    (hstep : ∀ j, (zd d).Adj (p j) (p (j + 1))) :
    Digraph.hitTime ((zd d).outerBoundary B) p = Digraph.hitTime Bᶜ p := by
  apply le_antisymm
  · by_cases h : Digraph.hitTime Bᶜ p = ⊤
    · rw [h]; exact le_top
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ h
      rw [hjeq]
      cases j with
      | zero => exact absurd h0 hj
      | succ k =>
        refine Digraph.hitT_le_of_mem _ _ (k + 1) ⟨hj, p k, ?_, hstep k⟩
        by_contra hk
        exact ((Digraph.hitT_eq_nat_iff Bᶜ p (k + 1)).1 hjeq).2 k (Nat.lt_succ_self k) hk
  · by_cases h : Digraph.hitTime ((zd d).outerBoundary B) p = ⊤
    · rw [h]; exact le_top
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ h
      rw [hjeq]
      exact Digraph.hitT_le_of_mem _ _ j hj.1

/-- (3a) FILL: for the walk from `u ∈ B`, `τ_{∂B} = τ_{B^c}` (the book uses both for the same time: `𝒢_B` is defined with `τ_{B^c}`,
`eq:thegreenkernel` at line 832, and `μ_u` with `τ_{∂B}`, line 1609). -/
theorem hitTime_bdry_eq_compl (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) {u : Fin d → ℤ} (hu : u ∈ B) (ω : ℕ → ℝ) :
    Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath u ω) = Digraph.hitTime Bᶜ ((zd d).walkPath u ω) :=
  hitTime_outerBoundary_eq B _ (show (zd d).walkPath u ω 0 ∈ B from hu) (walkPath_adj hd u ω)

/-! ### (3b) The last step (FILL of "Summing over the last step before `τ_{∂B}`", line 1610) -/

/-- `P_u{X_{n+1} = w, n < τ_{B^c}}`: the walk from `u` stays in `B` up to time `n` and its `(n+1)`-st step goes to `w`. -/
noncomputable def lastStepProb (d : ℕ) (B : Set (Fin d → ℤ)) (n : ℕ) (u w : Fin d → ℤ) : ℝ≥0∞ :=
  driverLaw {ω | (zd d).walkPath u ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath u ω)}

theorem measurableSet_lastStep (B : Set (Fin d → ℤ)) (n : ℕ) (u w : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath u ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath u ω)} :=
  ((Digraph.measurable_walkPath_apply (zd d) u (n + 1)) (measurableSet_singleton w)).inter
    (((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) u))
      (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet)

theorem lastStepProb_of_not_mem (B : Set (Fin d → ℤ)) (n : ℕ) (u w : Fin d → ℤ) (hu : u ∉ B) :
    lastStepProb d B n u w = 0 := by
  unfold lastStepProb
  have : {ω : ℕ → ℝ | (zd d).walkPath u ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath u ω)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    rw [Digraph.hitTime_of_mem Bᶜ _ (by simpa [Digraph.walkPath] using hu)]
    exact zero_le
  rw [this]; simp

/-- The first step at time `0`: for `u ∈ B`, `P_u{X_1 = w, 0 < τ_{B^c}} = (2d)⁻¹ #{k : u_k = w}`, `u_k = (zd d).head u k` the `k`-th neighbour of `u`. -/
theorem lastStepProb_zero (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (u w : Fin d → ℤ) (hu : u ∈ B) :
    lastStepProb d B 0 u w = ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * (if (zd d).head u k = w then 1 else 0) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hdeg : 0 < (zd d).deg u := by show 0 < 2 * d; omega
  have hev : ∀ z : Fin d → ℤ, {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ => p (0 + 1) = w ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Bᶜ p)
      (seqCons u ((zd d).walkPath z ω))} = {_ω | z = w} := by
    intro z
    ext ω
    change seqCons u ((zd d).walkPath z ω) (0 + 1) = w ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Bᶜ (seqCons u ((zd d).walkPath z ω)) ↔ z = w
    rw [Digraph.hitTime_seqCons_of_not_mem Bᶜ u _ (by simpa using hu)]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le (b := 1) (by simp) le_add_self⟩⟩
  have := (zd d).driverLaw_walkPath_firstStep u hdeg
    (fun p : ℕ → Fin d → ℤ => p (0 + 1) = w ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Bᶜ p)
    (fun z => by rw [hev z]; exact MeasurableSet.const _)
  unfold lastStepProb
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev]
  congr 1
  · show (((2 * d : ℕ) : ℝ≥0∞))⁻¹ = (2 * d : ℝ≥0∞)⁻¹
    push_cast; rfl
  · by_cases h : (zd d).head u k = w <;> simp [h]

/-- The first step: for `u ∈ B`, `P_u{X_{n+2} = w, n + 1 < τ_{B^c}} = ∑_k (2d)⁻¹ P_{u_k}{X_{n+1} = w, n < τ_{B^c}}` (as `KilledGreen.kP_succ`). -/
theorem lastStepProb_succ (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (n : ℕ) (u w : Fin d → ℤ) (hu : u ∈ B) :
    lastStepProb d B (n + 1) u w = ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * lastStepProb d B n ((zd d).head u k) w := by
  have hdeg : 0 < (zd d).deg u := by show 0 < 2 * d; omega
  have hev : ∀ z : Fin d → ℤ, {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ => p (n + 1 + 1) = w ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Bᶜ p)
      (seqCons u ((zd d).walkPath z ω))} =
      {ω | (zd d).walkPath z ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath z ω)} := by
    intro z
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [Digraph.hitTime_seqCons_of_not_mem Bᶜ u _ (by simpa using hu)]
    show _ ∧ _ ↔ _ ∧ _
    have : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
    rw [this, ENat.add_lt_add_iff_right (k := 1) (by simp)]
    rfl
  have := (zd d).driverLaw_walkPath_firstStep u hdeg
    (fun p : ℕ → Fin d → ℤ => p (n + 1 + 1) = w ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Bᶜ p)
    (fun z => by rw [hev z]; exact measurableSet_lastStep B n z w)
  unfold lastStepProb
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev]
  congr 1
  show (((2 * d : ℕ) : ℝ≥0∞))⁻¹ = (2 * d : ℝ≥0∞)⁻¹
  push_cast; rfl

/-- (3b) FILL, the last step (book line 1610, "Summing over the last step before `τ_{∂B}`"):
`P_u{X_{n+1} = w, n < τ_{B^c}} = ∑_k (2d)⁻¹ P_u{X_n = w_k, n < τ_{B^c}}`, the sum over the `2d` neighbours of `w`.  By induction on `n`, both
sides satisfying the first-step recursion (`lastStepProb_succ`, `KilledGreen.kP_succ'`), as in `KilledGreen.kP_last`. -/
theorem lastStepProb_eq (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) : ∀ (n : ℕ) (u w : Fin d → ℤ),
    lastStepProb d B n u w = ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * kP d B n u ((zd d).head w k) := by
  classical
  intro n
  induction n with
  | zero =>
    intro u w
    by_cases hu : u ∈ B
    · have hc : ∀ a b : Fin d → ℤ, ∑ k : Fin (2 * d), (if (zd d).head a k = b then (1 : ℝ≥0∞) else 0) =
          ((zd d).adj a b : ℝ≥0∞) := by
        intro a b
        unfold Digraph.adj
        rw [Finset.card_filter]
        push_cast
        rfl
      have hadj : (zd d).adj u w = (zd d).adj w u := by
        rw [Digraph.adj_eq_ite_of_simple (zd d) (zd_isSimple d), Digraph.adj_eq_ite_of_simple (zd d) (zd_isSimple d)]
        exact if_congr (zd_isSymmetric d u w) rfl rfl
      rw [lastStepProb_zero hd B u w hu]
      simp only [kP_zero B u _ hu]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hc]
      have : ∑ k : Fin (2 * d), (if u = (zd d).head w k then (1 : ℝ≥0∞) else 0) =
          ∑ k : Fin (2 * d), (if (zd d).head w k = u then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_congr rfl fun k _ => if_congr eq_comm rfl rfl
      rw [this, hc, hadj]
    · rw [lastStepProb_of_not_mem B 0 u w hu]
      simp [kP_of_not_mem B 0 u _ hu]
  | succ n ih =>
    intro u w
    by_cases hu : u ∈ B
    · rw [lastStepProb_succ hd B n u w hu]
      simp_rw [ih _ w, kP_succ hd B n u _ hu]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    · rw [lastStepProb_of_not_mem B _ u w hu]
      simp [kP_of_not_mem B _ u _ hu]

/-! ### (3c) Summing over the last step, with the normalization of `eq:thegreenkernel` -/

/-- Summing the last step over `n` (the normalization of lines 1610-1611, `eq:thegreenkernel`: display lines 827-834,
the factor `1/(2d)` at line 831):
`∑_n P_u{X_{n+1} = w, n < τ_{B^c}} = ∑_k 𝒢_B(u, w_k)`. -/
theorem tsum_lastStepProb (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (u w : Fin d → ℤ) :
    ∑' n : ℕ, lastStepProb d B n u w = ∑ k : Fin (2 * d), zdKilledGreen d B u ((zd d).head w k) := by
  simp_rw [lastStepProb_eq hd B _ u w]
  rw [Summable.tsum_finsetSum (fun k _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.tsum_mul_left, zdKilledGreen_eq_tsum]

/-- If the walk steps to a site `w ∉ B` at time `n + 1` without having left `B` before, it leaves `B` at time `n + 1`. -/
theorem hitTime_compl_eq_succ (B : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) (n : ℕ) (h1 : p (n + 1) ∉ B)
    (h2 : (n : ℕ∞) < Digraph.hitTime Bᶜ p) : Digraph.hitTime Bᶜ p = ((n + 1 : ℕ) : ℕ∞) := by
  have hle : Digraph.hitTime Bᶜ p ≤ ((n + 1 : ℕ) : ℕ∞) := Digraph.hitT_le_of_mem Bᶜ p (n + 1) h1
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) hle)
  rw [← hj] at hle h2 ⊢
  have h3 : n < j := by exact_mod_cast h2
  have h4 : j ≤ n + 1 := by exact_mod_cast hle
  have : j = n + 1 := by omega
  rw [this]

/-- For the walk from `u ∈ B` and `w ∉ B`: `X_{τ_{∂B}} = w` iff for some `n` the walk is in `B` up to time `n` and `X_{n+1} = w` (the last step
before `τ_{∂B}` goes from `X_n ∈ B` to `w`). -/
theorem exitPoint_eq_iff (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) {u : Fin d → ℤ} (hu : u ∈ B) {w : Fin d → ℤ} (hw : w ∉ B)
    (ω : ℕ → ℝ) :
    (zd d).walkPath u ω (Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath u ω)).toNat = w ↔
      ∃ n : ℕ, (zd d).walkPath u ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath u ω) := by
  rw [hitTime_bdry_eq_compl hd B hu ω]
  constructor
  · intro h
    by_cases htop : Digraph.hitTime Bᶜ ((zd d).walkPath u ω) = ⊤
    · rw [htop] at h
      exact absurd (show u ∈ B from hu) (by rw [show u = w from h]; exact hw)
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ htop
      cases j with
      | zero => exact absurd (show (zd d).walkPath u ω 0 ∈ B from hu) hj
      | succ n =>
        rw [hjeq, ENat.toNat_coe] at h
        refine ⟨n, h, ?_⟩
        rw [hjeq]
        exact_mod_cast Nat.lt_succ_self n
  · rintro ⟨n, h1, h2⟩
    have h1' : (zd d).walkPath u ω (n + 1) ∉ B := by rw [h1]; exact hw
    rw [hitTime_compl_eq_succ B _ n h1' h2, ENat.toNat_coe]
    exact h1

/-- The exit distribution at a site `w ∉ B`, summed over the last step:
`μ_u(w) = E_u 1{X_{τ_{∂B}} = w} = ∑_k 𝒢_B(u, w_k)` for `u ∈ B` (book: definition of `μ_u` at lines 1608-1609, the formula displayed at line 1613). -/
theorem exitDistribution_eq_of_not_mem (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite) {u : Fin d → ℤ} (hu : u ∈ B)
    {w : Fin d → ℤ} (hw : w ∉ B) :
    zdExitExp d B (fun v => if v = w then 1 else 0) u = ∑ k : Fin (2 * d), (zdKilledGreen d B u ((zd d).head w k)).toReal := by
  set S : Set (ℕ → ℝ) :=
    {ω | (zd d).walkPath u ω (Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath u ω)).toNat = w} with hSdef
  set E : ℕ → Set (ℕ → ℝ) :=
    fun n => {ω | (zd d).walkPath u ω (n + 1) = w ∧ (n : ℕ∞) < Digraph.hitTime Bᶜ ((zd d).walkPath u ω)} with hEdef
  have hS : S = ⋃ n, E n := by
    ext ω
    rw [Set.mem_iUnion]
    exact exitPoint_eq_iff hd B hu hw ω
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_lastStep B n u w
  have hSm : MeasurableSet S := by rw [hS]; exact MeasurableSet.iUnion hEm
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun ω hm hn => hmn ?_
    have h1 := hitTime_compl_eq_succ B ((zd d).walkPath u ω) m (by rw [hm.1]; exact hw) hm.2
    have h2 := hitTime_compl_eq_succ B ((zd d).walkPath u ω) n (by rw [hn.1]; exact hw) hn.2
    have h3 : ((m + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := h1.symm.trans h2
    have h4 : m + 1 = n + 1 := by exact_mod_cast h3
    omega
  have hint : zdExitExp d B (fun v => if v = w then 1 else 0) u = ∫ ω, S.indicator 1 ω ∂driverLaw := by
    unfold zdExitExp
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : (zd d).walkPath u ω (Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath u ω)).toNat = w
    · have hω : ω ∈ S := h
      simp [h, hω]
    · have hω : ω ∉ S := h
      simp [h, hω]
  rw [hint, integral_indicator_one hSm]
  show (driverLaw S).toReal = _
  rw [hS, measure_iUnion hdisj hEm]
  rw [show ∑' n, driverLaw (E n) = ∑' n, lastStepProb d B n u w from rfl, tsum_lastStepProb hd B u w,
    ENNReal.toReal_sum (fun k _ => (killedGreen_lt_top hd B hB u _).ne)]

open scoped Classical in
/-- The sum over the `2d` neighbours `w_k = (zd d).head w k` of `w` of `𝒢_B(u, ·)` is the sum over the neighbours of `w` in `B`, since `𝒢_B(u, q) = 0` for `q ∉ B` (book line 837, "By definition, `𝒢_A(x, y) = 0` whenever
`x ∉ A` or `y ∉ A`"; here the case `q ∉ B` is obtained from `killedGreen_symm` and `killedGreen_of_not_mem` for the first argument). -/
theorem sum_head_killedGreen_eq (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite) (u w : Fin d → ℤ) :
    ∑ k : Fin (2 * d), (zdKilledGreen d B u ((zd d).head w k)).toReal =
      ∑ q ∈ hB.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B u q).toReal := by
  have hg : ∀ q, q ∉ B → (zdKilledGreen d B u q).toReal = 0 := fun q hq => by
    rw [killedGreen_symm hd B u q, killedGreen_of_not_mem B q u hq, ENNReal.toReal_zero]
  have hinj : Function.Injective ((zd d).head w) := (zd_isSimple d).2 w
  rw [← Finset.sum_image (f := fun q => (zdKilledGreen d B u q).toReal) (s := Finset.univ)
    (g := fun k : Fin (2 * d) => (zd d).head w k) (fun a _ b _ h => hinj h)]
  symm
  refine Finset.sum_subset (fun q hq => ?_) (fun q hqT hqS => ?_)
  · rw [Finset.mem_filter] at hq
    obtain ⟨k, hk⟩ := (zd_isSymmetric d q w).1 hq.2
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hqT
    refine hg _ fun hB' => hqS ?_
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hB', (zd_isSymmetric d _ _).1 ⟨k, rfl⟩⟩

open scoped Classical in
/-- The last-step formula (book: `μ_u` defined at lines 1608-1609, the sentence at lines 1610-1611, the display at line 1613):
for `u ∈ B` and `w ∈ ∂B`, `μ_u(w) = P_u{X_{τ_{∂B}} = w} = ∑_{q ∈ B, q ∼ w} 𝒢_B(u, q)`.
FILLs: `τ_{∂B} = τ_{B^c}` (`hitTime_bdry_eq_compl`) and the last-step identity (`lastStepProb_eq`). -/
theorem exitDistribution_eq_sum_killedGreen (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite) {u : Fin d → ℤ} (hu : u ∈ B)
    {w : Fin d → ℤ} (hw : w ∈ (zd d).outerBoundary B) :
    zdExitExp d B (fun v => if v = w then 1 else 0) u =
      ∑ q ∈ hB.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B u q).toReal := by
  rw [exitDistribution_eq_of_not_mem hd B hB hu hw.1, sum_head_killedGreen_eq hd B hB u w]

/-! ### (3d) `E_u F(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) F(w)` (book, the display at line 1620) -/

/-- `E_u` of a finite sum is the sum of the `E_u`'s. -/
theorem zdExitExp_finset_sum (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite) {u : Fin d → ℤ}
    (hu : u ∈ B ∨ u ∈ (zd d).outerBoundary B) {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℤ) → ℝ) :
    zdExitExp d B (fun v => ∑ i ∈ s, f i v) u = ∑ i ∈ s, zdExitExp d B (f i) u := by
  unfold zdExitExp
  exact integral_finsetSum s (f := fun i ω => f i ((zd d).walkPath u ω
    (Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath u ω)).toNat))
    fun i _ => ExitExpectation.integrable_exit hd B hB (f i) u hu

open scoped Classical in
/-- The exit expectation from `u ∈ B` against the exit distribution (book: `μ_u` at lines 1608-1609 and
its formula at line 1613, used in the display at line 1620):
`E_u F(X_{τ_{∂B}}) = ∑_{w ∈ ∂B} μ_u(w) F(w)` with `μ_u(w) = ∑_{q ∈ B, q ∼ w} 𝒢_B(u, q)`. -/
theorem exitExp_eq_sum_killedGreen (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite)
    {u : Fin d → ℤ} (hu : u ∈ B) (F : (Fin d → ℤ) → ℝ) :
    zdExitExp d B F u = ∑ w ∈ (BallExit.outerBoundary_finite B hB).toFinset,
      (∑ q ∈ hB.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B u q).toReal) * F w := by
  have h1 : zdExitExp d B F u = zdExitExp d B (fun v => ∑ w ∈ (BallExit.outerBoundary_finite B hB).toFinset,
      F w * (if v = w then 1 else 0)) u := by
    refine ExitExpectation.zdExitExp_congr hd B hB _ _ (fun z hz => ?_) u (Or.inl hu)
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos ((Set.Finite.mem_toFinset _).2 hz)]
  rw [h1, zdExitExp_finset_sum hd B hB (Or.inl hu)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← exitDistribution_eq_sum_killedGreen hd B hB hu ((Set.Finite.mem_toFinset _).1 hw), mul_comm]
  exact ExitExpectation.zdExitExp_const_mul d B (F w) (fun v => if v = w then 1 else 0) u

end LaplacianGrowth.ExitDistribution
