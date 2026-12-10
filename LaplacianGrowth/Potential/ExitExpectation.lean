import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.DirichletConvergence
import LaplacianGrowth.Potential.SlicedBall

/-!
# Expectations at the exit time of a finite set, and the Dirichlet estimate at one mesh size

`chapter-discrete-potential-theory.tex` (pin `65beea4`), proof of `l.killed-green-convergence`: the expectation facts used in Step 1 (lines 1344-1360) and
Step 4 (lines 1453-1465).

* (lines 1354-1360, 1437) `E_x` is linear, preserves constants (the constant added in dimension two cancels), is bounded by the bound of the integrand on
  `∂A`, and depends only on the values of the integrand on `∂A`: `zdExitExp_const`, `zdExitExp_sub`, `zdExitExp_add`, `zdExitExp_const_mul`,
  `abs_zdExitExp_le`, `zdExitExp_congr`.  FILL: the book writes these as manipulations of `E_x` without comment; the proofs use that the exit time of
  `∂A` is almost surely finite (`BallExit.hitTime_bdry_ae_ne_top`), so the exit point is almost surely one of the finitely many sites of `∂A`.
* (line 1457, "after scaling") `latticeOuterBoundary_phi` (FILL), `scaledExit`, `scaledExit_harmonic_boundary`: `z ↦ E_{z/δ} F(δ X_τ)` is
  discrete harmonic in `φ(A)` and equals `F` on the outer boundary of `φ(A)` in `δℤ^d`, from `l.exitharmonic` (`BallExit.exitharmonic`) and the scaling of
  the Laplacian (`DirichletConvergence.laplacian_phi`).
* (lines 1458-1465) `scaledExit_error`: `t.dirichletconvergenceC2` (b) applied at the single mesh size `δ = 1/R`, as in the book, through
  `DirichletConvergence.part_b'` (the frozen family statement cannot be used since its hypothesis is required for all `δ`).  The domain of the family is
  `φ(A)` at `δ` and empty at every other mesh size (the book's `U` need only be given at one `δ`).
-/

open MeasureTheory

namespace LaplacianGrowth.ExitExpectation

variable {d : ℕ}

/-! ### Expectations at the exit time of a finite set -/

/-- Starting in `A ∪ ∂A`, almost surely the exit point `X_{τ_{∂A}}` is a site of `∂A` (the exit time of `∂A` is almost surely finite, and it is attained). -/
theorem exitPoint_mem_ae (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ)
    (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    ∀ᵐ ω ∂driverLaw, (zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat ∈ (zd d).outerBoundary A := by
  filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd A hA x hx] with ω hω
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
  rw [hjeq, ENat.toNat_coe]
  exact hj

/-- The exit value `F(X_{τ_{∂A}})` is integrable: almost surely it is a value of `F` at one of the finitely many sites of `∂A`. -/
theorem integrable_exit (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    Integrable (fun ω => F ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat)) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hae := BallExit.hitTime_bdry_ae_ne_top hd A hA x hx
  have hFm : Measurable fun ω : ℕ → ℝ => BallExit.exitF ((zd d).outerBoundary A) F ((zd d).walkPath x ω) :=
    (BallExit.measurable_exitF _ F).comp (Digraph.measurable_walkPath (zd d) x)
  have hEq : (fun ω => F ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat)) =ᵐ[driverLaw]
      fun ω => BallExit.exitF ((zd d).outerBoundary A) F ((zd d).walkPath x ω) := by
    filter_upwards [hae] with ω hω
    simp [BallExit.exitF, hω]
  have hPfin := BallExit.outerBoundary_finite A hA
  have hb : ∀ᵐ ω ∂driverLaw, ‖F ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat)‖ ≤
      ∑ y ∈ hPfin.toFinset, |F y| := by
    filter_upwards [exitPoint_mem_ae hd A hA x hx] with ω hω
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun y => |F y|) (fun _ _ => abs_nonneg _) (hPfin.mem_toFinset.2 hω)
  exact Integrable.of_bound (hFm.aestronglyMeasurable.congr hEq.symm) _ hb

/-- `E_x c = c` (book lines 1354-1355, "the constant added in dimension two cancels"). -/
theorem zdExitExp_const (d : ℕ) (A : Set (Fin d → ℤ)) (c : ℝ) (x : Fin d → ℤ) : zdExitExp d A (fun _ => c) x = c := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold zdExitExp
  simp

/-- `E_x (F - G) = E_x F - E_x G` (book lines 1354-1360). -/
theorem zdExitExp_sub (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F G : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    zdExitExp d A (fun z => F z - G z) x = zdExitExp d A F x - zdExitExp d A G x := by
  unfold zdExitExp
  exact integral_sub (integrable_exit hd A hA F x hx) (integrable_exit hd A hA G x hx)

/-- `E_x (F + G) = E_x F + E_x G` (book lines 1354-1360). -/
theorem zdExitExp_add (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F G : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    zdExitExp d A (fun z => F z + G z) x = zdExitExp d A F x + zdExitExp d A G x := by
  unfold zdExitExp
  exact integral_add (integrable_exit hd A hA F x hx) (integrable_exit hd A hA G x hx)

/-- `E_x (c F) = c E_x F` (book lines 1354-1360). -/
theorem zdExitExp_const_mul (d : ℕ) (A : Set (Fin d → ℤ)) (c : ℝ) (F : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    zdExitExp d A (fun z => c * F z) x = c * zdExitExp d A F x := by
  unfold zdExitExp
  exact integral_const_mul c _

/-- On a site of `∂A` the exit time is `0`: `E_y F(X_τ) = F(y)` for `y ∈ ∂A` (the boundary half of `l.exitharmonic`). -/
theorem zdExitExp_of_mem_bdry (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ) {y : Fin d → ℤ}
    (hy : y ∈ (zd d).outerBoundary A) : zdExitExp d A F y = F y :=
  (BallExit.exitharmonic d hd A hA F (fun x => zdExitExp d A F x) (fun _ => rfl)).1 y hy

/-- If `|F| ≤ M` on `∂A` then `|E_x F(X_τ)| ≤ M` (book lines 1437, 1440-1451, "the average of a bound over a probability").  The case `x ∈ A` is
`BallGreens.zdExitExp_sub_const_le` with `c = 0`. -/
theorem abs_zdExitExp_le (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ) (M : ℝ)
    (hF : ∀ z ∈ (zd d).outerBoundary A, |F z| ≤ M) (x : Fin d → ℤ) (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    |zdExitExp d A F x| ≤ M := by
  rcases hx with hx | hx
  · have := BallGreens.zdExitExp_sub_const_le hd A hA F 0 M (fun v hv => by simpa using hF v hv) x hx
    simpa using this
  · rw [zdExitExp_of_mem_bdry hd A hA F hx]
    exact hF x hx

/-- `E_x F` depends only on the values of `F` on `∂A`. -/
theorem zdExitExp_congr (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F G : (Fin d → ℤ) → ℝ)
    (hFG : ∀ z ∈ (zd d).outerBoundary A, F z = G z) (x : Fin d → ℤ) (hx : x ∈ A ∨ x ∈ (zd d).outerBoundary A) :
    zdExitExp d A F x = zdExitExp d A G x := by
  unfold zdExitExp
  refine integral_congr_ae ?_
  filter_upwards [exitPoint_mem_ae hd A hA x hx] with ω hω
  exact hFG _ hω

/-! ### The outer boundary of `φ(A)` in `δℤ^d` (book line 1457, "after scaling") -/

open DirichletConvergence

/-- The converse of `DirichletConvergence.phi_mem_latticeOuterBoundary`: every site of the outer boundary of `φ(A)` in `δℤ^d` is `φ` of a site of `∂A`.
FILL: the book says only "after scaling" (line 1457). -/
theorem latticeOuterBoundary_phi {δ : ℝ} {A : Set (Fin d → ℤ)} {y : EucSpace d}
    (hy : y ∈ latticeOuterBoundary d δ (phi d δ '' A)) : ∃ z ∈ (zd d).outerBoundary A, phi d δ z = y := by
  obtain ⟨-, hyn, w, ⟨x, hxA, rfl⟩, i, h | h⟩ := hy
  · have hk : (zd d).head x ⟨i.val, by show i.val < 2 * d; have := i.isLt; omega⟩ = x + Pi.single i 1 := by
      show (if h : i.val < d then x + Pi.single (⟨i.val, h⟩ : Fin d) 1 else x - Pi.single ⟨i.val - d, by omega⟩ 1) = _
      rw [dif_pos i.isLt]
    refine ⟨x + Pi.single i 1, ⟨fun hz => hyn ⟨_, hz, ?_⟩, x, hxA, _, hk⟩, ?_⟩
    · rw [CompactnessScaling.lat_add_single, h]
    · rw [CompactnessScaling.lat_add_single, h]
  · have hk : (zd d).head x ⟨d + i.val, by show d + i.val < 2 * d; have := i.isLt; omega⟩ = x - Pi.single i 1 := by
      show (if h : d + i.val < d then x + Pi.single (⟨d + i.val, h⟩ : Fin d) 1 else x - Pi.single ⟨d + i.val - d, by omega⟩ 1) = _
      rw [dif_neg (by omega)]
      congr 2
      ext
      simp
    refine ⟨x - Pi.single i 1, ⟨fun hz => hyn ⟨_, hz, ?_⟩, x, hxA, _, hk⟩, ?_⟩
    · rw [CompactnessScaling.lat_sub_single, h]
    · rw [CompactnessScaling.lat_sub_single, h]

/-! ### The scaled exit expectation (book lines 1457-1458) -/

/-- The scaled exit expectation `w ↦ E_{φ⁻¹ w} F(φ(X_τ))`, `τ = τ_{∂A}`, `φ z = δ z`, a function on `ℝ^d` (junk away from `δℤ^d`); on `φ(A)` it is the
function `z ↦ E_{z/δ} F(δ X_τ)` of the book (line 1457, "after scaling"). -/
noncomputable def scaledExit (d : ℕ) (δ : ℝ) (A : Set (Fin d → ℤ)) (F : EucSpace d → ℝ) (w : EucSpace d) : ℝ :=
  zdExitExp d A (fun v => F (phi d δ v)) (Function.invFun (phi d δ) w)

theorem scaledExit_phi {δ : ℝ} (hδ : δ ≠ 0) (A : Set (Fin d → ℤ)) (F : EucSpace d → ℝ) (x : Fin d → ℤ) :
    scaledExit d δ A F (phi d δ x) = zdExitExp d A (fun v => F (phi d δ v)) x := by
  unfold scaledExit
  rw [Function.leftInverse_invFun (phi_injective hδ) x]

/-- The scaled exit expectation is discrete harmonic on `φ(A)` for `Δ_δ^∙` and equals `F` on the outer boundary of `φ(A)` in `δℤ^d` (book lines
1457-1458, `l.exitharmonic` after scaling). -/
theorem scaledExit_harmonic_boundary (hd : 1 ≤ d) {δ : ℝ} (hδ : δ ≠ 0) {A : Set (Fin d → ℤ)} (hA : A.Finite) (F : EucSpace d → ℝ) :
    (∀ x ∈ phi d δ '' A, discreteLapDelta d δ (scaledExit d δ A F) x = 0) ∧
      ∀ y ∈ latticeOuterBoundary d δ (phi d δ '' A), scaledExit d δ A F y = F y := by
  obtain ⟨hb, hh⟩ := BallExit.exitharmonic d hd A hA (fun v => F (phi d δ v)) (fun x => zdExitExp d A (fun v => F (phi d δ v)) x) (fun _ => rfl)
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨x, hxA, rfl⟩
    have h2 : (zd d).laplacian (fun w => scaledExit d δ A F (phi d δ w)) x = 0 := by
      have : (fun w => scaledExit d δ A F (phi d δ w)) = fun x => zdExitExp d A (fun v => F (phi d δ v)) x :=
        funext fun w => scaledExit_phi hδ A F w
      rw [this]
      exact hh x hxA
    rw [laplacian_phi hδ] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hδ)
  · obtain ⟨z, hz, rfl⟩ := latticeOuterBoundary_phi hy
    rw [scaledExit_phi hδ]
    exact hb z hz

/-! ### The Dirichlet estimate at one mesh size (book lines 1458-1465) -/

/-- `t.dirichletconvergenceC2` (b) at one mesh size (book lines 1456-1460): for `F` harmonic and `C⁴` on `𝔹(0, r + ε)` with `‖D⁴F‖ ≤ M` there, a finite `A`
with `φ(A) ⊂ 𝔹(0, r)` (`A ⊂ 𝔹^∙_{r/δ}`) and `δ < ε`, `|E_x F(φ(X_τ)) - F(φ(x))| ≤ (r + ε)² δ² M / 24` for `x ∈ A`.
The book applies the family statement at `δ = 1/R` only; `DirichletConvergence.part_b'` is applied with the family `U δ' = φ(A)` if `δ' = δ`, and
`U δ' = ∅` otherwise.  FILL: the book's "the sites of `R⁻¹ A` are in `Ω_{1/R}^+`" (lines 1455-1456): `‖φ z‖ < r` and `δ < ε` give `φ z + t 𝐞_i ∈ 𝔹(0, r + ε)`
for `|t| ≤ δ`; and `∑_i sup |∂_i⁴ F| ≤ d M`. -/
theorem scaledExit_error (hd : 1 ≤ d) {δ r ε M : ℝ} (hδ : 0 < δ) (hε : δ < ε) {A : Set (Fin d → ℤ)} (hA : A.Finite) (hAr : A ⊆ zdBall d (r / δ))
    {F : EucSpace d → ℝ} (hF : IsHarmonicR d (Metric.ball 0 (r + ε)) F) (h4 : ContDiffOn ℝ 4 F (Metric.ball 0 (r + ε)))
    (hM : ∀ x ∈ Metric.ball (0 : EucSpace d) (r + ε), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M) :
    ∀ x ∈ A, |scaledExit d δ A F (phi d δ x) - F (phi d δ x)| ≤ (r + ε) ^ 2 * δ ^ 2 * M / 24 := by
  intro x hx
  have hnorm : ∀ z ∈ A, ‖phi d δ z‖ < r := fun z hz => by
    have h1 : zdNorm z < r / δ := hAr hz
    have e : ‖phi d δ z‖ = δ * zdNorm z := by
      simp [phi, norm_smul, PolynomialGrowth.norm_zdToEuc, abs_of_pos hδ]
    rw [e]
    calc δ * zdNorm z < δ * (r / δ) := mul_lt_mul_of_pos_left h1 hδ
      _ = r := by field_simp
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) (hnorm x hx)
  have hε0 : 0 < ε := lt_trans hδ hε
  have hU : ∀ δ' : ℝ, 0 < δ' → (if δ' = δ then phi d δ '' A else ∅) ⊆ interiorLatticePoints d δ' (Metric.ball 0 (r + ε)) := by
    intro δ' hδ'
    by_cases h : δ' = δ
    · rw [if_pos h, h]
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, phi_mem_latticeDelta _ z, fun i t ht => ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        linarith [hnorm z hz]
      · rw [Metric.mem_ball, dist_zero_right]
        calc ‖phi d δ z + t • eucBasis d i‖ ≤ ‖phi d δ z‖ + ‖t • eucBasis d i‖ := norm_add_le _ _
          _ = ‖phi d δ z‖ + |t| := by rw [norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_eq_abs]
          _ < r + ε := by
            have : |t| ≤ δ := abs_le.2 ⟨ht.1, ht.2⟩
            linarith [hnorm z hz]
    · rw [if_neg h]
      exact Set.empty_subset _
  have hH : ∀ δ' : ℝ, 0 < δ' → (∀ x ∈ (if δ' = δ then phi d δ '' A else ∅), discreteLapDelta d δ' (scaledExit d δ A F) x = 0) ∧
      ∀ y ∈ latticeOuterBoundary d δ' (if δ' = δ then phi d δ '' A else ∅), scaledExit d δ A F y = F y := by
    intro δ' hδ'
    by_cases h : δ' = δ
    · rw [if_pos h, h]
      exact scaledExit_harmonic_boundary hd hδ.ne' hA F
    · rw [if_neg h]
      refine ⟨fun x hx => absurd hx (Set.notMem_empty x), fun y hy => ?_⟩
      obtain ⟨-, -, w, hw, -⟩ := hy
      exact absurd hw (Set.notMem_empty w)
  have hmem : phi d δ x ∈ (if δ = δ then phi d δ '' A else ∅) := by
    rw [if_pos rfl]
    exact ⟨x, hx, rfl⟩
  have key := DirichletConvergence.part_b' hd Metric.isOpen_ball (Set.Subset.refl (Metric.ball (0 : EucSpace d) (r + ε))) hF
    (fun δ' => if δ' = δ then phi d δ '' A else ∅) (fun _ => scaledExit d δ A F) hU hH h4 ⟨M, hM⟩ hδ _ hmem
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Metric.mem_ball_self (by linarith)))
  have hsup : ∀ i : Fin d, (⨆ y : Metric.ball (0 : EucSpace d) (r + ε), |purePartial d 4 F i y|) ≤ M := fun i =>
    Real.iSup_le (fun y => Taylor.abs_purePartial_le 4 i (hM y y.2)) hM0
  have hsum : ∑ i : Fin d, ⨆ y : Metric.ball (0 : EucSpace d) (r + ε), |purePartial d 4 F i y| ≤ d * M := by
    calc _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hsup i
      _ = d * M := by simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ (r + ε) ^ 2 * δ ^ 2 / (24 * d) := by positivity
  refine key.trans ?_
  calc (r + ε) ^ 2 * δ ^ 2 / (24 * d) * ∑ i : Fin d, ⨆ y : Metric.ball (0 : EucSpace d) (r + ε), |purePartial d 4 F i y|
      ≤ (r + ε) ^ 2 * δ ^ 2 / (24 * d) * (d * M) := mul_le_mul_of_nonneg_left hsum hc
    _ = (r + ε) ^ 2 * δ ^ 2 * M / 24 := by field_simp

/-- `scaledExit_error` in terms of the exit expectation itself: `|E_x F(δ X_τ) - F(δ x)| ≤ (r + ε)² δ² M / 24` for `x ∈ A`, where `F(δ X_τ)` is `F(φ(X_τ))`.
With `δ = 1/R`, `A = 𝔹^∙_{rR}` this is the estimate of the book at line 1460. -/
theorem zdExitExp_phi_error (hd : 1 ≤ d) {δ r ε M : ℝ} (hδ : 0 < δ) (hε : δ < ε) {A : Set (Fin d → ℤ)} (hA : A.Finite) (hAr : A ⊆ zdBall d (r / δ))
    {F : EucSpace d → ℝ} (hF : IsHarmonicR d (Metric.ball 0 (r + ε)) F) (h4 : ContDiffOn ℝ 4 F (Metric.ball 0 (r + ε)))
    (hM : ∀ x ∈ Metric.ball (0 : EucSpace d) (r + ε), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M) :
    ∀ x ∈ A, |zdExitExp d A (fun v => F (phi d δ v)) x - F (phi d δ x)| ≤ (r + ε) ^ 2 * δ ^ 2 * M / 24 := fun x hx => by
  have := scaledExit_error hd hδ hε hA hAr hF h4 hM x hx
  rwa [scaledExit_phi hδ.ne'] at this

end LaplacianGrowth.ExitExpectation
