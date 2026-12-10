import LaplacianGrowth.Continuum.BrownianD.NonnegTwoDimRecurrence
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Probability.Martingale.Basic

/-!
# `l.superharmonic-nonnegative-two-dimensions` by Brownian motion: the annulus (steps 1, 3 and 4)

Solution of `x.brownian-motion-superharmonic-nonnegative`, `chapter-solutions.tex` (pin 65beea4), lines 1346-1365.
Fix `x ≠ y` in `ℝ²` and `0 < δ < |x - y| < R`.

* Lines 1348-1350, "Stop Brownian motion started at `x` on first hitting `𝔹̄(y,δ)` or leaving `𝔹(y,R)`. This stopping
  time is at most the exit time `τ` of `𝔹(y,R)`" (step 1). The stopping time is the exit time `τ_{∂A}` of the annulus
  `A = 𝔹(y,R) ∖ 𝔹̄(y,δ)`: `hittingAfter_frontier_annulus_eq` (it is the first of the two hitting times) and
  `hittingAfter_frontier_annulus_le` (it is at most `τ`). The first assertion of the exercise is applied with `D = A`,
  which is a bounded domain (`isOpen_annulus`, `isConnected_annulus`, `isBounded_annulus`).
* Lines 1355-1357, "Since `u` is bounded on the closed annulus, by bounded convergence we may let `t → ∞` in the
  supermartingale inequality at time `t`" (step 3): `integral_le_of_supermartingale`.
* Lines 1357-1365, "Since `u` is nonnegative, this gives `u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`"
  (step 4): `mul_measure_le_integral`, and the two together `hitLowerBound_of_supermartingale`.

The supermartingale (the first assertion, for `D = A`, `U = ℝ²`, `f = u`) and the almost sure finiteness of `τ`
(lines 1350-1355, step 2, in `NonnegTwoDimExit.lean`) are hypotheses here.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianD

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- FILL: a Brownian motion in `ℝ^d` from `x` starts at `x` almost surely. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.ae_eq_start {d : ℕ} {Z : ℝ≥0 → Ω → EucSpace d}
    {x : EucSpace d} (hZ : IsBrownianEuc P Z x) : ∀ᵐ ω ∂P, Z 0 ω = x := by
  filter_upwards [hZ.isBrownianSpace.start] with ω hω
  rw [← sqrt_smul_eucLibPoint (Z 0 ω), ← sqrt_smul_eucLibPoint x]
  exact congrArg (fun v => Real.sqrt d • v) hω

/-- FILL: a finite value of `WithTop ℝ≥0` is the coercion of its `untopA`. -/
theorem coe_untopA_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) : ((a.untopA : ℝ≥0) : WithTop ℝ≥0) = a := by
  rw [WithTop.untopA_eq_untop ha, WithTop.coe_untop]

/-! ### The annulus `A = 𝔹(y,R) ∖ 𝔹̄(y,δ)` -/

/-- The open annulus `𝔹(y,R) ∖ 𝔹̄(y,δ)` of lines 1348-1349 and 1355. -/
def annulus (y : EucSpace 2) (δ R : ℝ) : Set (EucSpace 2) := ball y R \ closedBall y δ

variable {y : EucSpace 2} {δ R : ℝ}

theorem mem_annulus {z : EucSpace 2} : z ∈ annulus y δ R ↔ δ < ‖z - y‖ ∧ ‖z - y‖ < R := by
  simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]
  exact and_comm

theorem isOpen_annulus : IsOpen (annulus y δ R) := isOpen_ball.sdiff isClosed_closedBall

theorem isBounded_annulus : Bornology.IsBounded (annulus y δ R) := isBounded_ball.subset sdiff_subset

/-- FILL: the annulus is connected, as the image of the connected set `(δ, R) × ∂𝔹(0,1)` under
`(r, v) ↦ y + r v` (the unit circle of `ℝ²` is connected, `isConnected_sphere`). -/
theorem isConnected_annulus (hδ : 0 ≤ δ) (hδR : δ < R) : IsConnected (annulus y δ R) := by
  have hrank : 1 < Module.rank ℝ (EucSpace 2) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hP := (isConnected_Ioo hδR).prod (isConnected_sphere hrank (0 : EucSpace 2) zero_le_one)
  have himg : (fun p : ℝ × EucSpace 2 => y + p.1 • p.2) '' (Ioo δ R ×ˢ sphere 0 1) = annulus y δ R := by
    ext z
    constructor
    · rintro ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
      have hv' : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      have hn : ‖y + r • v - y‖ = r := by
        rw [add_sub_cancel_left, norm_smul, hv', mul_one, Real.norm_eq_abs, abs_of_pos (hδ.trans_lt hr.1)]
      rw [mem_annulus, hn]
      exact hr
    · intro hz
      rw [mem_annulus] at hz
      have hpos : 0 < ‖z - y‖ := hδ.trans_lt hz.1
      refine ⟨(‖z - y‖, ‖z - y‖⁻¹ • (z - y)), ⟨hz, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  rw [← himg]
  exact hP.image _ (by fun_prop : Continuous fun p : ℝ × EucSpace 2 => y + p.1 • p.2).continuousOn

/-- FILL: the frontier of the annulus lies on its two circles. -/
theorem frontier_annulus_subset : frontier (annulus y δ R) ⊆ sphere y δ ∪ sphere y R := by
  intro z hz
  rw [annulus, sdiff_eq] at hz
  rcases frontier_inter_subset _ _ hz with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inr (frontier_ball_subset_sphere h1)
  · rw [frontier_compl] at h2
    exact Or.inl (frontier_closedBall_subset_sphere h2)

/-- FILL: the closure of the annulus lies in the closed annulus `𝔹̄(y,R) ∖ 𝔹(y,δ)` (line 1356). -/
theorem closure_annulus_subset : closure (annulus y δ R) ⊆ closedBall y R \ ball y δ :=
  closure_minimal (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    (isClosed_closedBall.sdiff isOpen_ball)

/-! ### Step 1: the stopping time (lines 1348-1350) -/

omit [MeasurableSpace Ω] in
/-- FILL: a continuous path started in the open set `A` reaches `∂A` no later than it reaches a closed set `F`
disjoint from `A`: at a time `s < τ_{∂A}` the path is still in `A` (`mem_of_lt_hittingAfter_frontier`). -/
theorem hittingAfter_frontier_le_of_disjoint {Z : ℝ≥0 → Ω → EucSpace 2} {A F : Set (EucSpace 2)} {ω : Ω}
    (hA : IsOpen A) (hF : IsClosed F) (hAF : Disjoint A F) (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ A) :
    hittingAfter Z (frontier A) 0 ω ≤ hittingAfter Z F 0 ω := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : hittingAfter Z F 0 ω ≠ ⊤ := (hlt.trans_le le_top).ne
  have hmem := hittingAfter_mem_of_ne_top hF hc hne
  have hcoe : (((hittingAfter Z F 0 ω).untopA : ℝ≥0) : WithTop ℝ≥0) = hittingAfter Z F 0 ω :=
    coe_untopA_of_ne_top hne
  have hin := mem_of_lt_hittingAfter_frontier hA hc h0 (s := (hittingAfter Z F 0 ω).untopA) (by rw [hcoe]; exact hlt)
  exact Set.disjoint_left.1 hAF hin hmem

theorem disjoint_annulus_closedBall : Disjoint (annulus y δ R) (closedBall y δ) :=
  Set.disjoint_left.2 fun _ hz hz' => hz.2 hz'

theorem disjoint_annulus_frontier_ball : Disjoint (annulus y δ R) (frontier (ball y R)) :=
  Set.disjoint_left.2 fun z hz hz' => by
    have h1 := (mem_annulus.1 hz).2
    have h2 := frontier_ball_subset_sphere hz'
    rw [mem_sphere, dist_eq_norm] at h2
    exact h1.ne h2

omit [MeasurableSpace Ω] in
/-- Lines 1349-1350, "This stopping time is at most the exit time `τ` of `𝔹(y,R)`": `τ_{∂A} ≤ τ_{∂𝔹(y,R)}` for a
continuous path started in the annulus. -/
theorem hittingAfter_frontier_annulus_le {Z : ℝ≥0 → Ω → EucSpace 2} {ω : Ω} (hc : Continuous fun t => Z t ω)
    (h0 : Z 0 ω ∈ annulus y δ R) :
    hittingAfter Z (frontier (annulus y δ R)) 0 ω ≤ hittingAfter Z (frontier (ball y R)) 0 ω :=
  hittingAfter_frontier_le_of_disjoint isOpen_annulus isClosed_frontier disjoint_annulus_frontier_ball hc h0

omit [MeasurableSpace Ω] in
/-- Lines 1348-1349, "Stop Brownian motion started at `x` on first hitting `𝔹̄(y,δ)` or leaving `𝔹(y,R)`": for a
continuous path started in the annulus, this time `min(τ_{𝔹̄(y,δ)}, τ_{∂𝔹(y,R)})` is the exit time `τ_{∂A}` of the
annulus. FILL: `≤` since the path is in `A` before `τ_{∂A}` and `A` meets neither set; `≥` since at `τ_{∂A}` the path
is on one of the two circles (`frontier_annulus_subset`, `hittingAfter_mem_of_ne_top`). -/
theorem hittingAfter_frontier_annulus_eq (hR : 0 < R) {Z : ℝ≥0 → Ω → EucSpace 2} {ω : Ω}
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ annulus y δ R) :
    hittingAfter Z (frontier (annulus y δ R)) 0 ω =
      min (hittingAfter Z (closedBall y δ) 0 ω) (hittingAfter Z (frontier (ball y R)) 0 ω) := by
  refine le_antisymm (le_min (hittingAfter_frontier_le_of_disjoint isOpen_annulus isClosed_closedBall
    disjoint_annulus_closedBall hc h0) (hittingAfter_frontier_annulus_le hc h0)) ?_
  rcases eq_or_ne (hittingAfter Z (frontier (annulus y δ R)) 0 ω) ⊤ with htop | hne
  · rw [htop]
    exact le_top
  have hmem := hittingAfter_mem_of_ne_top isClosed_frontier hc hne
  have hcoe : (((hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA : ℝ≥0) : WithTop ℝ≥0) =
      hittingAfter Z (frontier (annulus y δ R)) 0 ω := coe_untopA_of_ne_top hne
  rw [← hcoe]
  rcases frontier_annulus_subset hmem with h | h
  · exact min_le_of_left_le ((hittingAfter_le_coe_iff isClosed_closedBall hc _).2
      ⟨_, le_rfl, sphere_subset_closedBall h⟩)
  · rw [← frontier_ball y hR.ne'] at h
    exact min_le_of_right_le ((hittingAfter_le_coe_iff isClosed_frontier hc _).2 ⟨_, le_rfl, h⟩)

omit [MeasurableSpace Ω] in
/-- FILL (for line 1362, "`min_{𝔹̄(y,δ)} u`"): on the event `{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`, the stopped path at
`τ_{∂A}` is in `𝔹̄(y,δ)`: then `τ_{∂A} = τ_{𝔹̄(y,δ)}` (`hittingAfter_frontier_annulus_eq`), a finite hitting time of
a closed set. -/
theorem mem_closedBall_of_mem_hitBeforeExit (hR : 0 < R) {Z : ℝ≥0 → Ω → EucSpace 2} {ω : Ω}
    (hc : Continuous fun t => Z t ω) (h0 : Z 0 ω ∈ annulus y δ R) (hE : ω ∈ hitBeforeExit Z y δ R) :
    Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω ∈ closedBall y δ := by
  have hlt : hittingAfter Z (closedBall y δ) 0 ω < hittingAfter Z (frontier (ball y R)) 0 ω := hE
  rw [hittingAfter_frontier_annulus_eq hR hc h0, min_eq_left hlt.le]
  exact hittingAfter_mem_of_ne_top isClosed_closedBall hc (hlt.trans_le le_top).ne

/-! ### Step 3: bounded convergence (lines 1355-1357) -/

/-- Lines 1355-1357, "Since `u` is bounded on the closed annulus, by bounded convergence we may let `t → ∞` in the
supermartingale inequality at time `t`". The supermartingale is `u(Z_{t ∧ τ_{∂A}})` (the first assertion, for
`D = A` and `U = ℝ²`; written `1_U u` as there), so `E u(Z_{t ∧ τ_{∂A}}) ≤ E u(Z_0) = u(x)`. As `t → ∞` through the
integers, `Z_{t ∧ τ_{∂A}} → Z_{τ_{∂A}}` almost surely, because `τ_{∂A} ≤ τ < ∞` almost surely (lines 1349-1351,
`hittingAfter_frontier_annulus_le`). The values stay in the closed annulus (`closure_annulus_subset`), where `|u| ≤ C`.
So `E u(Z_{τ_{∂A}}) ≤ u(x)`, and `u(Z_{τ_{∂A}})` is integrable. -/
theorem integral_le_of_supermartingale [IsProbabilityMeasure P] {u : EucSpace 2 → ℝ} (hu : Continuous u)
    {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = x) (hx : x ∈ annulus y δ R)
    (hsup : Supermartingale (stoppedProcess (fun t ω => (univ : Set (EucSpace 2)).indicator u (Z t ω))
      (hittingAfter Z (frontier (annulus y δ R)) 0)) (Filtration.natural Z fun t => (hm t).stronglyMeasurable) P)
    (hfin : ∀ᵐ ω ∂P, hittingAfter Z (frontier (ball y R)) 0 ω ≠ ⊤) :
    Integrable (fun ω => u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω)) P ∧
      ∫ ω, u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω) ∂P ≤ u x := by
  set σ := hittingAfter Z (frontier (annulus y δ R)) 0 with hσ
  set X := stoppedProcess (fun t ω => (univ : Set (EucSpace 2)).indicator u (Z t ω)) σ with hX
  have hXeq : ∀ t ω, X t ω = u (stoppedProcess Z σ t ω) := fun t ω => by
    simp [X, stoppedProcess]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall y R).diff isOpen_ball).exists_bound_of_continuousOn hu.continuousOn
  have hbound : ∀ᵐ ω ∂P, ∀ n : ℕ, ‖X n ω‖ ≤ C := by
    filter_upwards [h0] with ω hω n
    rw [hXeq]
    exact hC _ (closure_annulus_subset
      (stoppedProcess_hittingAfter_frontier_mem_closure isOpen_annulus (hc ω) (hω ▸ hx) n))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X n ω) atTop (𝓝 (u (Z (σ ω).untopA ω))) := by
    filter_upwards [h0, hfin] with ω hω hτ
    have hne : σ ω ≠ ⊤ := ((hittingAfter_frontier_annulus_le (hc ω) (hω ▸ hx)).trans_lt (lt_top_iff_ne_top.2 hτ)).ne
    obtain ⟨N, hN⟩ := exists_nat_ge (σ ω).untopA
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← coe_untopA_of_ne_top hne]
      exact WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn))
    rw [hXeq, stoppedProcess_eq_of_ge hle]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (X n) P := fun n => (hsup.integrable n).aestronglyMeasurable
  have hT := tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C)
    (fun n => by filter_upwards [hbound] with ω h using h n) hlim
  have hAE := aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hlimb : ∀ᵐ ω ∂P, ‖u (Z (σ ω).untopA ω)‖ ≤ C := by
    filter_upwards [hlim, hbound] with ω h1 h2
    exact le_of_tendsto' h1.norm h2
  have hint : Integrable (fun ω => u (Z (σ ω).untopA ω)) P := Integrable.mono' (integrable_const C) hAE hlimb
  have hX0 : X 0 =ᵐ[P] fun _ => u x := by
    filter_upwards [h0] with ω hω
    rw [hXeq, stoppedProcess_eq_of_le (by simp), hω]
  have hle : ∀ n : ℕ, ∫ ω, X n ω ∂P ≤ u x := by
    intro n
    have h := hsup.setIntegral_le (zero_le : (0 : ℝ≥0) ≤ n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae hX0, integral_const] at h
    simpa using h
  exact ⟨hint, le_of_tendsto' hT hle⟩

/-! ### Step 4: `u ≥ 0` (lines 1357-1365) -/

/-- Lines 1357-1365, "Since `u` is nonnegative, this gives `u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`":
`E u(Z_{τ_{∂A}}) ≥ E[u(Z_{τ_{∂A}}); τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}] ≥ min_{𝔹̄(y,δ)} u · P{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`,
since `u ≥ 0` and on the event `Z_{τ_{∂A}} ∈ 𝔹̄(y,δ)` (`mem_closedBall_of_mem_hitBeforeExit`). -/
theorem mul_measure_le_integral [IsProbabilityMeasure P] {u : EucSpace 2 → ℝ} (hu : Continuous u)
    (hu0 : ∀ z, 0 ≤ u z) (hR : 0 < R) {Z : ℝ≥0 → Ω → EucSpace 2} {x : EucSpace 2} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = x) (hx : x ∈ annulus y δ R)
    (hint : Integrable (fun ω => u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω)) P) :
    sInf (u '' closedBall y δ) * (P (hitBeforeExit Z y δ R)).toReal ≤
      ∫ ω, u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω) ∂P := by
  have hE := measurableSet_hitBeforeExit hm hc y δ R
  have hbdd : BddBelow (u '' closedBall y δ) := ((isCompact_closedBall y δ).image hu).bddBelow
  calc sInf (u '' closedBall y δ) * (P (hitBeforeExit Z y δ R)).toReal
      = ∫ _ in hitBeforeExit Z y δ R, sInf (u '' closedBall y δ) ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    _ ≤ ∫ ω in hitBeforeExit Z y δ R, u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω) ∂P := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top _ _)) hint.integrableOn ?_
        refine (ae_restrict_iff' hE).2 ?_
        filter_upwards [h0] with ω hω hωE
        exact csInf_le hbdd (mem_image_of_mem u
          (mem_closedBall_of_mem_hitBeforeExit hR (hc ω) (hω ▸ hx) hωE))
    _ ≤ ∫ ω, u (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω) ∂P :=
        setIntegral_le_integral hint
          (ae_of_all P fun ω => hu0 (Z (hittingAfter Z (frontier (annulus y δ R)) 0 ω).untopA ω))

/-- Lines 1355-1365 together (steps 3 and 4): given the supermartingale of the first assertion for the annulus and the
almost sure finiteness of the exit time `τ` of `𝔹(y,R)`, `u(x) ≥ min_{𝔹̄(y,δ)} u · P_x{τ_{𝔹̄(y,δ)} < τ_{∂𝔹(y,R)}}`. -/
theorem hitLowerBound_of_supermartingale [IsProbabilityMeasure P] {u : EucSpace 2 → ℝ} (hu : Continuous u)
    (hu0 : ∀ z, 0 ≤ u z) {x : EucSpace 2} (hxδ : δ < ‖x - y‖) (hxR : ‖x - y‖ < R)
    {Z : ℝ≥0 → Ω → EucSpace 2} (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω)
    (hsup : Supermartingale (stoppedProcess (fun t ω => (univ : Set (EucSpace 2)).indicator u (Z t ω))
      (hittingAfter Z (frontier (annulus y δ R)) 0)) (Filtration.natural Z fun t => (hm t).stronglyMeasurable) P)
    (hfin : ∀ᵐ ω ∂P, hittingAfter Z (frontier (ball y R)) 0 ω ≠ ⊤) :
    sInf (u '' closedBall y δ) * (P (hitBeforeExit Z y δ R)).toReal ≤ u x := by
  have hx : x ∈ annulus y δ R := mem_annulus.2 ⟨hxδ, hxR⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt hxR
  obtain ⟨hint, hle⟩ := integral_le_of_supermartingale hu hm hc hZ.ae_eq_start hx hsup hfin
  exact (mul_measure_le_integral hu hu0 hR hm hc hZ.ae_eq_start hx hint).trans hle

end LaplacianGrowth.Continuum.BrownianD
