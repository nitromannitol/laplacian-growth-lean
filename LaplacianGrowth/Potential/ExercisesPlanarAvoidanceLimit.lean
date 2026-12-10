import LaplacianGrowth.Potential.ExercisesPlanarAvoidance
import LaplacianGrowth.Potential.ExercisesPlanarHalfplaneAsymp
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.ExitDistribution

/-!
# The walk conditioned to escape before hitting the origin (`x.planar-avoidance`, last part)

The solution of `x.planar-avoidance` (book pin `65beea4`, `chapter-solutions.tex` lines 2451-2457):
let `h_R(w) = P_w{τ_{∂𝔹_R} < τ_0}`.

1. optional stopping of `a` gives `a(w) = E_w[a(X_{τ_{∂𝔹_R}}) 1{τ_{∂𝔹_R} < τ_0}]` (`opt_stop`; FILL: stopped at the
   hitting time of `{0} ∪ 𝔹_R^c`, which is `τ_0 ∧ τ_{∂𝔹_R}`);
2. `a = (1/2π) log R + κ + O(R^{-1})` on `∂𝔹_R` by `t.greenasymp` (`hR_bounds`: `R ≤ |y| < R + 1` on `∂𝔹_R`, so
   `0 ≤ log |y| - log R ≤ 1/R` and `|y|^{-2} ≤ R^{-1}`), so `m_R h_R(w) ≤ a(w) ≤ (m_R + 2C/R) h_R(w)` with
   `m_R = (1/2π) log R + κ - C/R → ∞`, hence `h_R(y)/h_R(x) → a(y)/a(x)`;
3. by `eq:h-telescoping` with `A = 𝔹_R ∖ {0}` and `h = h_R`, the conditional probability of a path `x_0, …, x_n` is
   `4^{-n} h_R(x_n)/h_R(x_0)` (`path_prob`; FILL: by the first-step decomposition), which converges to
   `4^{-n} a(x_n)/a(x_0) = ∏ p^a(x_{j-1}, x_j)` (`ExercisesPlanarAvoidance.prod_prob`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesPlanarAvoidanceLimit

local notation "pk" => potentialKernel 2

/-- The event `{τ_{∂𝔹_R} < τ_0}` for a path. -/
def escSet (R : ℝ) : Set (ℕ → Fin 2 → ℤ) :=
  {p | Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) p < Digraph.hitTime {0} p}

theorem measurableSet_escSet (R : ℝ) : MeasurableSet (escSet R) := by
  have h : Measurable fun p : ℕ → Fin 2 → ℤ =>
      (Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) p, Digraph.hitTime {0} p) :=
    (Digraph.measurable_hitTime _).prodMk (Digraph.measurable_hitTime _)
  exact h (Set.to_countable {q : ℕ∞ × ℕ∞ | q.1 < q.2}).measurableSet

/-- `{X_j = γ_j, j ≤ n} ∩ {τ_{∂𝔹_R} < τ_0}` for a path. -/
def pathSet (R : ℝ) {n : ℕ} (γ : Fin (n + 1) → Fin 2 → ℤ) : Set (ℕ → Fin 2 → ℤ) :=
  {p | (∀ j : Fin (n + 1), p j = γ j)} ∩ escSet R

theorem measurableSet_pathSet (R : ℝ) {n : ℕ} (γ : Fin (n + 1) → Fin 2 → ℤ) : MeasurableSet (pathSet R γ) := by
  refine MeasurableSet.inter ?_ (measurableSet_escSet R)
  have : {p : ℕ → Fin 2 → ℤ | ∀ j : Fin (n + 1), p j = γ j} = ⋂ j : Fin (n + 1), (fun p => p j) ⁻¹' {γ j} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun j => measurable_pi_apply _ (measurableSet_singleton _)

/-! ### Step 3, first half: `eq:h-telescoping` with `h = h_R` (solution lines 2455-2457) -/

theorem hitTime_seqCons_lt {A A' : Set (Fin 2 → ℤ)} (x : Fin 2 → ℤ) (hx : x ∉ A) (hx' : x ∉ A')
    (p : ℕ → Fin 2 → ℤ) :
    Digraph.hitTime A (seqCons x p) < Digraph.hitTime A' (seqCons x p) ↔
      Digraph.hitTime A p < Digraph.hitTime A' p := by
  rw [Digraph.hitTime_seqCons_of_not_mem A x p hx, Digraph.hitTime_seqCons_of_not_mem A' x p hx']
  exact ENat.add_lt_add_iff_right (k := 1) (by simp)

/-- FILL (the first-step decomposition behind `eq:h-telescoping`): for a nearest-neighbour path `γ_0, …, γ_n` in
`𝔹_R ∖ {0}`, `P_{γ_0}{X_j = γ_j, j ≤ n, τ_{∂𝔹_R} < τ_0} = 4^{-n} h_R(γ_n)`. -/
theorem path_prob (R : ℝ) (n : ℕ) : ∀ γ : Fin (n + 1) → Fin 2 → ℤ, (∀ j, γ j ∈ zdBall 2 R) → (∀ j, γ j ≠ 0) →
    (∀ j : Fin n, (zd 2).Adj (γ j.castSucc) (γ j.succ)) →
    driverLaw ((zd 2).walkPath (γ 0) ⁻¹' pathSet R γ) =
      (4 : ℝ≥0∞)⁻¹ ^ n * driverLaw ((zd 2).walkPath (γ (Fin.last n)) ⁻¹' escSet R) := by
  induction n with
  | zero =>
    intro γ _ _ _
    have : (zd 2).walkPath (γ 0) ⁻¹' pathSet R γ = (zd 2).walkPath (γ (Fin.last 0)) ⁻¹' escSet R := by
      ext ω
      simp only [pathSet, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq]
      simp [Digraph.walkPath, Fin.last]
    rw [this, pow_zero, one_mul]
  | succ n ih =>
    intro γ hB h0 hadj
    set x := γ 0 with hx
    have hxBd : x ∉ (zd 2).outerBoundary (zdBall 2 R) := fun h => h.1 (hB 0)
    have hx0 : x ∉ ({0} : Set (Fin 2 → ℤ)) := h0 0
    set γ' : Fin (n + 1) → Fin 2 → ℤ := fun j => γ j.succ with hγ'
    have hstep := (zd 2).driverLaw_walkPath_firstStep x (show 0 < (zd 2).deg x from show 0 < 2 * 2 by norm_num)
      (fun p => p ∈ pathSet R γ) (fun y => (measurableSet_pathSet R γ).preimage
        ((Digraph.measurable_seqCons_path x).comp (Digraph.measurable_walkPath (zd 2) y)))
    have hev : ∀ y : Fin 2 → ℤ, {ω | seqCons x ((zd 2).walkPath y ω) ∈ pathSet R γ} =
        if y = γ' 0 then (zd 2).walkPath (γ' 0) ⁻¹' pathSet R γ' else ∅ := by
      intro y
      ext ω
      simp only [pathSet, escSet, Set.mem_setOf_eq, Set.mem_inter_iff]
      rw [hitTime_seqCons_lt x hxBd hx0]
      rw [Fin.forall_fin_succ]
      have e0 : seqCons x ((zd 2).walkPath y ω) ((0 : Fin (n + 2)) : ℕ) = γ 0 := rfl
      have es : ∀ j : Fin (n + 1), seqCons x ((zd 2).walkPath y ω) ((j.succ : Fin (n + 2)) : ℕ) =
          (zd 2).walkPath y ω j := fun j => by simp [Fin.val_succ, seqCons]
      simp only [e0, es, true_and]
      split_ifs with hy
      · subst hy
        simp [γ']
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro h _
        exact hy (by simpa [Digraph.walkPath, γ'] using h 0)
    have hset : (zd 2).walkPath x ⁻¹' pathSet R γ = {ω | (fun p => p ∈ pathSet R γ) ((zd 2).walkPath x ω)} := rfl
    rw [hset, hstep]
    simp only [hev]
    obtain ⟨i0, hi0'⟩ : (zd 2).Adj x (γ' 0) := by simpa [γ', x] using hadj 0
    have huniq : ∀ i, (zd 2).head x i = γ' 0 ↔ i = i0 := fun i =>
      ⟨fun h => (zd_isSimple 2).2 x (h.trans hi0'.symm), fun h => h ▸ hi0'⟩
    simp only [huniq]
    rw [Finset.sum_eq_single i0 (fun b _ hb => by rw [if_neg hb, measure_empty, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    rw [ih γ' (fun j => hB _) (fun j => h0 _) (fun j => hadj j.succ)]
    have hlast : γ' (Fin.last n) = γ (Fin.last (n + 1)) := by simp [γ']
    rw [hlast, pow_succ, ← mul_assoc, mul_comm ((4 : ℝ≥0∞)⁻¹ ^ n)]
    congr 2

/-! ### Step 1: optional stopping of `a` (solution lines 2452-2453) -/

open Classical in
/-- `a` cut off outside `𝔹_R ∪ ∂𝔹_R`. -/
noncomputable def gCut (R : ℝ) (z : Fin 2 → ℤ) : ℝ :=
  if z ∈ zdBall 2 R ∪ (zd 2).outerBoundary (zdBall 2 R) then pk z else 0

/-- The stopping set `{0} ∪ 𝔹_R^c`. -/
def stopSet (R : ℝ) : Set (Fin 2 → ℤ) := {0} ∪ (zdBall 2 R)ᶜ

theorem gCut_bounded (R : ℝ) : ∃ C, ∀ z, |gCut R z| ≤ C := by
  have hf : (zdBall 2 R ∪ (zd 2).outerBoundary (zdBall 2 R)).Finite :=
    (PolynomialGrowth.finite_zdBall R).union (BallExit.outerBoundary_finite _ (PolynomialGrowth.finite_zdBall R))
  refine ⟨∑ z ∈ hf.toFinset, |pk z|, fun z => ?_⟩
  unfold gCut
  split_ifs with hz
  · exact Finset.single_le_sum (f := fun z => |pk z|) (fun _ _ => abs_nonneg _) (hf.mem_toFinset.2 hz)
  · simpa using Finset.sum_nonneg fun z _ => abs_nonneg (pk z)

theorem gCut_harmonic (R : ℝ) (x : Fin 2 → ℤ) (hx : x ∉ stopSet R) : (zd 2).laplacian (gCut R) x = 0 := by
  have hxB : x ∈ zdBall 2 R := by
    by_contra h; exact hx (Or.inr h)
  have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
  have hcongr : (zd 2).laplacian (gCut R) x = (zd 2).laplacian pk x := by
    unfold Digraph.laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (zd 2).head x i ∈ zdBall 2 R ∪ (zd 2).outerBoundary (zdBall 2 R) := by
      by_cases h : (zd 2).head x i ∈ zdBall 2 R
      · exact Or.inl h
      · exact Or.inr ⟨h, x, hxB, i, rfl⟩
    simp [gCut, hi, Or.inl hxB]
  rw [hcongr, PotentialKernel.laplacian_potentialKernel, if_neg hx0]

/-- Step 1 (solution lines 2452-2453), pathwise: for the walk from `w ∈ 𝔹_R ∖ {0}` with `τ = τ_{{0} ∪ 𝔹_R^c} < ∞`,
either `X_τ = 0` and `τ_{∂𝔹_R} < τ_0` does not hold, or `X_τ ∈ ∂𝔹_R` and `τ_{∂𝔹_R} < τ_0`. -/
theorem exit_cases (R : ℝ) (hRpos : 0 < R) (w : Fin 2 → ℤ) (hw : w ∈ zdBall 2 R) (_hw0 : w ≠ 0) (ω : ℕ → ℝ)
    (hτ : Digraph.hitTime (stopSet R) ((zd 2).walkPath w ω) ≠ ⊤) :
    ((zd 2).walkPath w ω (Digraph.hitTime (stopSet R) ((zd 2).walkPath w ω)).toNat = 0 ∧
        (zd 2).walkPath w ω ∉ escSet R) ∨
      ((zd 2).walkPath w ω (Digraph.hitTime (stopSet R) ((zd 2).walkPath w ω)).toNat ∈
        (zd 2).outerBoundary (zdBall 2 R) ∧ (zd 2).walkPath w ω ∈ escSet R) := by
  have hadjp : ∀ j, (zd 2).Adj ((zd 2).walkPath w ω j) ((zd 2).walkPath w ω (j + 1)) :=
    fun j => ExitDistribution.walkPath_adj (by norm_num) w ω j
  have hp0 : (zd 2).walkPath w ω 0 = w := by simp [Digraph.walkPath]
  generalize (zd 2).walkPath w ω = p at hτ hadjp hp0 ⊢
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hτ
  rw [← ht, ENat.toNat_coe]
  obtain ⟨htK, hbefore⟩ := (Digraph.hitT_eq_nat_iff (stopSet R) p t).1 ht.symm
  have hbB : ∀ j < t, p j ∈ zdBall 2 R ∧ p j ≠ 0 := fun j hj => by
    have := hbefore j hj
    exact ⟨by by_contra h; exact this (Or.inr h), fun h => this (Or.inl h)⟩
  have h0B : (0 : Fin 2 → ℤ) ∈ zdBall 2 R := by
    show zdNorm (0 : Fin 2 → ℤ) < R
    simpa [zdNorm] using hRpos
  rcases htK with h0 | hout
  · left
    have h0' : p t = 0 := h0
    refine ⟨h0', ?_⟩
    simp only [escSet, Set.mem_setOf_eq, not_lt]
    have h1 : Digraph.hitTime {0} p ≤ (t : ℕ∞) := Digraph.hitT_le_of_mem _ _ t h0
    have h2 : ((t + 1 : ℕ) : ℕ∞) ≤ Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) p := by
      refine Digraph.hitT_ge_of_forall _ _ _ fun j hj => ?_
      by_contra hlt
      rcases Nat.lt_or_ge j t with hjt | hjt
      · exact hj.1 (hbB j hjt).1
      · have hjt' : j = t := by omega
        rw [hjt', h0'] at hj
        exact hj.1 h0B
    exact h1.trans ((ENat.coe_le_coe.2 (Nat.le_succ t)).trans h2)
  · right
    cases t with
    | zero => exact (hout (by rw [hp0]; exact hw)).elim
    | succ s =>
      have hbd : p (s + 1) ∈ (zd 2).outerBoundary (zdBall 2 R) :=
        ⟨hout, p s, (hbB s (Nat.lt_succ_self s)).1, hadjp s⟩
      refine ⟨hbd, ?_⟩
      simp only [escSet, Set.mem_setOf_eq]
      have h1 : Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) p ≤ ((s + 1 : ℕ) : ℕ∞) :=
        Digraph.hitT_le_of_mem _ _ _ hbd
      have h2 : ((s + 1 + 1 : ℕ) : ℕ∞) ≤ Digraph.hitTime {0} p := by
        refine Digraph.hitT_ge_of_forall _ _ _ fun j hj => ?_
        by_contra hlt
        rcases Nat.lt_or_ge j (s + 1) with hjt | hjt
        · exact (hbB j hjt).2 hj
        · have hjt' : j = s + 1 := by omega
          have h0' : p j = 0 := hj
          rw [hjt'] at h0'
          exact hout (by rw [h0']; exact h0B)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (ENat.coe_lt_coe.2 (Nat.lt_succ_self _)) h2)

/-! ### Step 2: the bounds `m_R h_R ≤ a ≤ (m_R + 2C/R) h_R` (solution lines 2453-2455) -/

/-- `h_R(w) = P_w{τ_{∂𝔹_R} < τ_0}`. -/
noncomputable def hR (R : ℝ) (w : Fin 2 → ℤ) : ℝ := (driverLaw ((zd 2).walkPath w ⁻¹' escSet R)).toReal

/-- If `m ≤ a ≤ M` on `∂𝔹_R` then `m h_R(w) ≤ a(w) ≤ M h_R(w)` for `w ∈ 𝔹_R ∖ {0}`: optional stopping of the bounded
function `gCut R`, harmonic off `{0} ∪ 𝔹_R^c`, at `τ_{{0} ∪ 𝔹_R^c}` (`ExternalHarmonicMeasure.hitExp_eq`). -/
theorem opt_stop (R : ℝ) (hRpos : 0 < R) (m M : ℝ) (hm : ∀ y ∈ (zd 2).outerBoundary (zdBall 2 R), m ≤ pk y ∧ pk y ≤ M)
    (w : Fin 2 → ℤ) (hw : w ∈ zdBall 2 R) (hw0 : w ≠ 0) :
    m * hR R w ≤ pk w ∧ pk w ≤ M * hR R w := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨C, hC⟩ := gCut_bounded R
  have hK : (stopSet R).Nonempty := ⟨0, Or.inl rfl⟩
  have heq := ExternalHarmonicMeasure.hitExp_eq (stopSet R) hK (gCut R) hC (gCut_harmonic R) w
  have hgw : gCut R w = pk w := by simp [gCut, Set.mem_union, hw]
  rw [hgw] at heq
  unfold zdHitExp at heq
  set E := (zd 2).walkPath w ⁻¹' escSet R with hE
  have hEm : MeasurableSet E := (measurableSet_escSet R).preimage (Digraph.measurable_walkPath (zd 2) w)
  set F : (ℕ → ℝ) → ℝ := fun ω => gCut R ((zd 2).walkPath w ω
    (Digraph.hitTime (stopSet R) ((zd 2).walkPath w ω)).toNat) with hF
  have hfin := ExternalHarmonicMeasure.hitTime_ne_top_ae (stopSet R) hK w
  have hcase : ∀ᵐ ω ∂driverLaw, E.indicator (fun _ => m) ω ≤ F ω ∧ F ω ≤ E.indicator (fun _ => M) ω := by
    filter_upwards [hfin] with ω hω
    rcases exit_cases R hRpos w hw hw0 ω hω with ⟨h0, hnE⟩ | ⟨hbd, hE'⟩
    · have hnE' : ω ∉ E := hnE
      simp only [hF, Set.indicator_of_notMem hnE', h0, gCut, PotentialKernel.potentialKernel_zero]
      simp
    · have hE'' : ω ∈ E := hE'
      have hg : F ω = pk ((zd 2).walkPath w ω (Digraph.hitTime (stopSet R) ((zd 2).walkPath w ω)).toNat) := by
        simp only [hF, gCut]
        rw [if_pos (Set.mem_union_right _ hbd)]
      rw [hg, Set.indicator_of_mem hE'', Set.indicator_of_mem hE'']
      exact hm _ hbd
  -- integrability: `F` agrees a.e. with a measurable bounded function
  have hFm : AEStronglyMeasurable F driverLaw := by
    have hmeas : Measurable fun ω => BallExit.exitF (stopSet R) (gCut R) ((zd 2).walkPath w ω) :=
      (BallExit.measurable_exitF _ _).comp (Digraph.measurable_walkPath (zd 2) w)
    refine hmeas.aestronglyMeasurable.congr (hfin.mono fun ω hω => ?_)
    simp [BallExit.exitF, hω, hF]
  have hFi : Integrable F driverLaw :=
    Integrable.of_bound hFm C (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC _)
  have hmi : Integrable (E.indicator fun _ => m) driverLaw := (integrable_const m).indicator hEm
  have hMi : Integrable (E.indicator fun _ => M) driverLaw := (integrable_const M).indicator hEm
  have h1 := integral_mono_ae hmi hFi (hcase.mono fun ω h => h.1)
  have h2 := integral_mono_ae hFi hMi (hcase.mono fun ω h => h.2)
  rw [integral_indicator_const _ hEm, smul_eq_mul, measureReal_def] at h1 h2
  have hFint : ∫ ω, F ω ∂driverLaw = pk w := heq
  rw [hFint] at h1 h2
  have e : hR R w = (driverLaw E).toReal := rfl
  rw [e]
  exact ⟨by linarith, by linarith⟩

/-- Step 2 (solution lines 2453-2455): by `t.greenasymp`, `a = (1/2π) log R + κ + O(R^{-1})` on `∂𝔹_R`: there `R ≤ |y| <
R + 1` (`ExternalHarmonicMeasure.bdry_dist_bounds`), so `0 ≤ log |y| - log R ≤ |y|/R - 1 < 1/R`, and the error term of
`t.greenasymp` is `C₀ |y|^{-2} ≤ C₀/R`. With `C = 1/(2π) + C₀`, `|a(y) - (1/2π) log R - κ| ≤ C/R` on `∂𝔹_R`, so
`m_R h_R(w) ≤ a(w) ≤ (m_R + 2C/R) h_R(w)` for `m_R = (1/2π) log R + κ - C/R` (`opt_stop`). -/
theorem hR_bounds : ∃ C R₁ : ℝ, 0 ≤ C ∧ 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ w ∈ zdBall 2 R, w ≠ 0 →
    ((1 / (2 * Real.pi)) * Real.log R + potentialKappa - C / R) * hR R w ≤ pk w ∧
      pk w ≤ ((1 / (2 * Real.pi)) * Real.log R + potentialKappa - C / R + 2 * C / R) * hR R w := by
  obtain ⟨C₀, R₀, hC₀, hasymp⟩ := ExercisesPlanarHalfplane.pk_asymp
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  refine ⟨1 / (2 * Real.pi) + C₀, max R₀ 1, by positivity, le_max_right _ _, fun R hR w hw hw0 => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : R₀ ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := by linarith
  refine opt_stop R hRpos _ _ (fun y hy => ?_) w hw hw0
  have hball : zdBallAt 2 0 R = zdBall 2 R := by ext z; simp [zdBallAt, zdBall]
  have hy' : y ∈ (zd 2).outerBoundary (zdBallAt 2 0 R) := by rw [hball]; exact hy
  obtain ⟨hy1, hy2⟩ := ExternalHarmonicMeasure.bdry_dist_bounds 0 R hy'
  rw [sub_zero] at hy1 hy2
  have hpos : 0 < zdNorm y := by linarith
  have h := hasymp y (by linarith)
  -- `|y|^{-2} ≤ R^{-2} ≤ R^{-1}`
  have hpow : zdNorm y ^ (-(2 : ℝ)) ≤ 1 / R := by
    calc zdNorm y ^ (-(2 : ℝ)) ≤ R ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hRpos hy1 (by norm_num)
      _ = 1 / R ^ 2 := by rw [Real.rpow_neg hRpos.le, Real.rpow_two, one_div]
      _ ≤ 1 / R := one_div_le_one_div_of_le hRpos (by nlinarith)
  have hCpow : C₀ * zdNorm y ^ (-(2 : ℝ)) ≤ C₀ / R := by
    calc C₀ * zdNorm y ^ (-(2 : ℝ)) ≤ C₀ * (1 / R) := mul_le_mul_of_nonneg_left hpow hC₀
      _ = C₀ / R := by ring
  -- `0 ≤ log |y| - log R ≤ 1/R`
  have hl1 : Real.log R ≤ Real.log (zdNorm y) := Real.log_le_log hRpos hy1
  have hl2 : Real.log (zdNorm y) ≤ Real.log R + 1 / R := by
    have e : Real.log (zdNorm y) - Real.log R = Real.log (zdNorm y / R) := (Real.log_div hpos.ne' hRpos.ne').symm
    have h3 := Real.log_le_sub_one_of_pos (div_pos hpos hRpos)
    have h4 : zdNorm y / R - 1 ≤ 1 / R := by
      rw [div_sub_one hRpos.ne', div_le_div_iff_of_pos_right hRpos]
      linarith
    linarith
  have hA := mul_le_mul_of_nonneg_left hl1 hc.le
  have hB := mul_le_mul_of_nonneg_left hl2 hc.le
  have hsplit : (1 / (2 * Real.pi) + C₀) / R = 1 / (2 * Real.pi) * (1 / R) + C₀ / R := by ring
  have hsplit2 : 2 * (1 / (2 * Real.pi) + C₀) / R = 2 * (1 / (2 * Real.pi) * (1 / R)) + 2 * (C₀ / R) := by ring
  have hnn : 0 ≤ 1 / (2 * Real.pi) * (1 / R) := mul_nonneg hc.le (one_div_nonneg.2 hRpos.le)
  rw [mul_add] at hB
  rw [abs_le] at h
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-! ### Step 3, second half: the limit (solution lines 2455-2457) -/

/-- The convergence of `x.planar-avoidance`: for a nearest-neighbour path `γ_0, …, γ_n` avoiding `0`,
`P_{γ_0}{X_j = γ_j, j ≤ n | τ_{∂𝔹_R} < τ_0} = 4^{-n} h_R(γ_n)/h_R(γ_0) → 4^{-n} a(γ_n)/a(γ_0) = ∏ p^a(γ_{j-1}, γ_j)`. -/
theorem cond_tendsto (n : ℕ) (γ : Fin (n + 1) → Fin 2 → ℤ) (h0 : ∀ j, γ j ≠ 0)
    (hadj : ∀ j : Fin n, (zd 2).Adj (γ j.castSucc) (γ j.succ)) :
    Tendsto (fun R : ℝ =>
        (driverLaw {ω | (∀ j : Fin (n + 1), (zd 2).walkPath (γ 0) ω j = γ j) ∧
            Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal /
          (driverLaw {ω | Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal)
      atTop (𝓝 (∏ j : Fin n, potentialTransformProb (γ j.castSucc) (γ j.succ))) := by
  obtain ⟨C₀, R₁, hC₀, hR₁, hb⟩ := hR_bounds
  set mR : ℝ → ℝ := fun R => (1 / (2 * Real.pi)) * Real.log R + potentialKappa - C₀ / R with hmR
  have hmt : Tendsto mR atTop atTop := by
    have hc : 0 < 1 / (2 * Real.pi) := by positivity
    have := (Real.tendsto_log_atTop.const_mul_atTop hc)
    have h1 : Tendsto (fun R : ℝ => potentialKappa - C₀ / R) atTop (𝓝 (potentialKappa - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have h2 := this.atTop_add h1
    exact h2.congr fun R => by simp only [hmR]; ring
  set a0 := pk (γ 0)
  set an := pk (γ (Fin.last n))
  have ha0 : 0 < a0 := ExercisesPlanarAvoidance.pk_pos_of_ne _ (h0 0)
  have han : 0 < an := ExercisesPlanarAvoidance.pk_pos_of_ne _ (h0 _)
  set c : ℝ := (1 / 4 : ℝ) ^ n with hc
  have hcpos : 0 < c := by positivity
  set t : ℝ := c * (an / a0) with ht
  rw [ExercisesPlanarAvoidance.prod_prob n γ h0]
  set S : ℝ := ∑ j, zdNorm (γ j) with hS
  have hev : ∀ᶠ R in atTop, max R₁ (S + 1) ≤ R ∧ 1 ≤ mR R :=
    (eventually_ge_atTop _).and (hmt.eventually_ge_atTop 1)
  have hbound : ∀ᶠ R in atTop, ‖(driverLaw {ω | (∀ j : Fin (n + 1), (zd 2).walkPath (γ 0) ω j = γ j) ∧
            Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal /
          (driverLaw {ω | Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
              Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)}).toReal - t‖ ≤ t * (2 * C₀ / R) / mR R := by
    filter_upwards [hev] with R ⟨hRle, hm1⟩
    have hRR1 : R₁ ≤ R := le_trans (le_max_left _ _) hRle
    have hB : ∀ j, γ j ∈ zdBall 2 R := fun j => by
      show zdNorm (γ j) < R
      have : zdNorm (γ j) ≤ S :=
        Finset.single_le_sum (f := fun j => zdNorm (γ j)) (fun j _ => BallExit.zdNorm_nonneg _) (Finset.mem_univ j)
      linarith [le_max_right R₁ (S + 1), hRle]
    have hnum := path_prob R n γ hB h0 hadj
    have e1 : {ω | (∀ j : Fin (n + 1), (zd 2).walkPath (γ 0) ω j = γ j) ∧
        Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
          Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)} = (zd 2).walkPath (γ 0) ⁻¹' pathSet R γ := rfl
    have e2 : {ω | Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath (γ 0) ω) <
        Digraph.hitTime {0} ((zd 2).walkPath (γ 0) ω)} = (zd 2).walkPath (γ 0) ⁻¹' escSet R := rfl
    rw [e1, e2, hnum, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
    have h4 : ((4 : ℝ≥0∞)).toReal = 4 := by norm_num
    rw [h4]
    have hcc : (4 : ℝ)⁻¹ ^ n = c := by rw [hc, one_div]
    rw [hcc]
    change ‖c * hR R (γ (Fin.last n)) / hR R (γ 0) - t‖ ≤ _
    obtain ⟨l0, u0⟩ := hb R hRR1 (γ 0) (hB 0) (h0 0)
    obtain ⟨ln, un⟩ := hb R hRR1 (γ (Fin.last n)) (hB _) (h0 _)
    set m := mR R
    have hmpos : 0 < m := by linarith
    have hRpos : 0 < R := by linarith [hRR1, hR₁]
    set D := 2 * C₀ / R with hD
    have hD0 : 0 ≤ D := by positivity
    set h₀ := hR R (γ 0)
    set hn := hR R (γ (Fin.last n))
    have hh0 : 0 < h₀ := by
      by_contra hneg
      push Not at hneg
      have : (m + D) * h₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    have hhn : 0 ≤ hn := ENNReal.toReal_nonneg
    have key : c * hn / h₀ - t = c * (hn * a0 - an * h₀) / (h₀ * a0) := by
      rw [ht]; field_simp
    have hnum1 : |hn * a0 - an * h₀| ≤ D * hn * h₀ := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hhn hh0.le]
    rw [Real.norm_eq_abs, key, abs_div, abs_mul, abs_of_pos hcpos, abs_of_pos (mul_pos hh0 ha0)]
    calc c * |hn * a0 - an * h₀| / (h₀ * a0) ≤ c * (D * hn * h₀) / (h₀ * a0) := by gcongr
      _ = c * D * hn / a0 := by field_simp
      _ ≤ c * D * (an / m) / a0 := by
          have ln' : m * hn ≤ an := ln
          have hle : hn ≤ an / m := (le_div_iff₀ hmpos).2 (by rw [mul_comm]; exact ln')
          gcongr
      _ = t * D / m := by rw [ht]; field_simp
  have hlim : Tendsto (fun R => t * (2 * C₀ / R) / mR R) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => t * (2 * C₀ / R)) atTop (𝓝 (t * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_id)
    rw [mul_zero] at h0
    exact h0.div_atTop hmt
  have := squeeze_zero_norm' hbound hlim
  have h2 := this.add (tendsto_const_nhds (x := t))
  simp only [sub_add_cancel, zero_add] at h2
  exact h2

end LaplacianGrowth.ExercisesPlanarAvoidanceLimit
