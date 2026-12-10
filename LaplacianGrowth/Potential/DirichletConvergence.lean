import LaplacianGrowth.Potential.Taylor
import LaplacianGrowth.Lattice.Properties

/-!
# `t.dirichletconvergenceC2`: convergence of discrete Dirichlet problems (`chapter-discrete-potential-theory.tex`, lines 1192-1288)

The book's proof compares `e = h_δ - h` with the explicit barriers `B(z) = ε/(2d) (R² - |z - x₀|²)` and `b_x(z) = (β δ²/2d)(dist(x, ∂U_δ)² - |z - x|²)`, using
`Δ_δ^∙ |z - c|² = 2d` and the discrete maximum principle on `δℤ^d` (for `±e - B`, book lines 1248-1250) and the
minimum principle (for `e - b_x`, book line 1278), then `l.taylor234`. The library states these principles on the graph
`ℤ^d` (`Digraph.exists_mem_outerBoundary_le` for `l.finite-graph-maximum`, `zd_discreteMP` for `l.discreteMP`), while
`Δ_δ^∙` and `∂U_δ` are formulas on `ℝ^d`; here the principles are transported to `δℤ^d ⊂ ℝ^d` by `z ↦ δ z`
(`discreteMaxP_delta`, `discreteMP_delta`): the identification of the graph `δℤ^d` of book lines 1049-1051 with `ℤ^d`.
-/

open Filter Topology

namespace LaplacianGrowth.DirichletConvergence

variable {d : ℕ}

theorem zdToEuc_single (i : Fin d) : zdToEuc d (Pi.single i 1) = eucBasis d i := by
  ext j
  simp [zdToEuc, eucBasis, Pi.single_apply]

theorem phi_injective {δ : ℝ} (hδ : δ ≠ 0) : Function.Injective (phi d δ) := by
  intro z w h
  funext i
  have := congrFun (congrArg (fun v : EucSpace d => (v : Fin d → ℝ)) h) i
  simp [phi, zdToEuc, hδ] at this
  exact this

theorem exists_phi {δ : ℝ} {x : EucSpace d} (hx : x ∈ latticeDelta d δ) : ∃ z, phi d δ z = x := by
  choose z hz using hx
  refine ⟨z, ?_⟩
  ext i
  simp [phi, zdToEuc, hz i]

/-- The Laplacian of `ℤ^d` on `F ∘ φ` is `δ²` times the scaled Laplacian of `F` (book line 1055). -/
theorem laplacian_phi {δ : ℝ} (hδ : δ ≠ 0) (F : EucSpace d → ℝ) (z : Fin d → ℤ) :
    (zd d).laplacian (fun w => F (phi d δ w)) z = δ ^ 2 * discreteLapDelta d δ F (phi d δ z) := by
  rw [zd_laplacian_apply]
  unfold discreteLapDelta
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hδ), one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CompactnessScaling.lat_add_single, CompactnessScaling.lat_sub_single]
  ring

/-- Outer boundary points of `φ⁻¹ U` are mapped to the outer boundary of `U` in the lattice. -/
theorem phi_mem_latticeOuterBoundary {δ : ℝ} {U : Set (EucSpace d)} {y : Fin d → ℤ}
    (hy : y ∈ (zd d).outerBoundary (phi d δ ⁻¹' U)) : phi d δ y ∈ latticeOuterBoundary d δ U := by
  obtain ⟨hyA, x, hx, k, hk⟩ := hy
  refine ⟨phi_mem_latticeDelta δ y, hyA, phi d δ x, hx, ?_⟩
  have hk' : (if h : k.val < d then x + Pi.single (⟨k.val, h⟩ : Fin d) 1 else x - Pi.single (⟨k.val - d, by have h2 : (zd d).deg x = 2 * d := rfl; have := k.isLt; omega⟩ : Fin d) 1) = y := hk
  by_cases hkd : k.val < d
  · rw [dif_pos hkd] at hk'
    exact ⟨⟨k.val, hkd⟩, Or.inl (by rw [← hk', CompactnessScaling.lat_add_single])⟩
  · rw [dif_neg hkd] at hk'
    exact ⟨⟨k.val - d, by have h2 : (zd d).deg x = 2 * d := rfl; have := k.isLt; omega⟩, Or.inr (by rw [← hk', CompactnessScaling.lat_sub_single])⟩

/-- The set `φ⁻¹ U` of a finite set of lattice points is finite. -/
theorem finite_preimage_phi {δ : ℝ} (hδ : δ ≠ 0) {U : Set (EucSpace d)} (hU : U.Finite) :
    (phi d δ ⁻¹' U).Finite :=
  hU.preimage (phi_injective hδ).injOn

/-- DIFFERENCE OF FORM (E-047): the book makes δℤ^d a graph by definition
(neighbours differ by δ in one coordinate, outer boundaries and harmonic functions "as in Section
s.discreteharmonic"); the library's `discreteLapDelta`, `latticeOuterBoundary` are formulas on ℝ^d with no graph
object, and the statement is written with them. `phi : z ↦ δz` with `laplacian_phi` and
`phi_mem_latticeOuterBoundary` is exactly the identification of δℤ^d with the graph ℤ^d that the printed definition
makes; building a second `Digraph` on δℤ^d would need the same identification to reach `discreteLapDelta`.
The discrete minimum principle on `δℤ^d` (`l.discreteMP` transported by `z ↦ δ z`): a function superharmonic for
`Δ_δ^∙` on a finite nonempty set `U ⊂ δℤ^d` attains at a site of `∂U` a value at most its value at `x`, for every
`x ∈ U`. -/
theorem discreteMP_delta (hd : 1 ≤ d) {δ : ℝ} (hδ : δ ≠ 0) {U : Set (EucSpace d)} (hUl : U ⊆ latticeDelta d δ) (hUf : U.Finite)
    (hUn : U.Nonempty) (F : EucSpace d → ℝ) (hF : ∀ x ∈ U, discreteLapDelta d δ F x ≤ 0) :
    ∀ x ∈ U, ∃ y ∈ latticeOuterBoundary d δ U, F y ≤ F x := by
  intro x hx
  obtain ⟨z, rfl⟩ := exists_phi (hUl hx)
  obtain ⟨x0, hx0⟩ := hUn
  obtain ⟨z0, rfl⟩ := exists_phi (hUl hx0)
  have hAn : (phi d δ ⁻¹' U).Nonempty := ⟨z0, hx0⟩
  have hsup : ∀ w ∈ phi d δ ⁻¹' U, (zd d).laplacian (fun w => F (phi d δ w)) w ≤ 0 := fun w hw => by
    rw [laplacian_phi hδ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (hF _ hw)
  obtain ⟨-, hmp⟩ := zd_discreteMP d hd _ (finite_preimage_phi hδ hUf) hAn _ hsup
  obtain ⟨y, hy, hle⟩ := hmp z (Or.inl hx)
  exact ⟨phi d δ y, phi_mem_latticeOuterBoundary hy, hle⟩

/-- DIFFERENCE OF FORM (E-047): the book makes δℤ^d a graph by definition
(neighbours differ by δ in one coordinate, outer boundaries and harmonic functions "as in Section
s.discreteharmonic"); the library's `discreteLapDelta`, `latticeOuterBoundary` are formulas on ℝ^d with no graph
object, and the statement is written with them. `phi : z ↦ δz` with `laplacian_phi` and
`phi_mem_latticeOuterBoundary` is exactly the identification of δℤ^d with the graph ℤ^d that the printed definition
makes; building a second `Digraph` on δℤ^d would need the same identification to reach `discreteLapDelta`.
The maximum principle on `δℤ^d` (`l.finite-graph-maximum`, book lines 73-92, in the library form
`Digraph.exists_mem_outerBoundary_le`, on the graph `ℤ^d` and transported by `z ↦ δ z` as in `discreteMP_delta`): a
function subharmonic for `Δ_δ^∙` on a finite nonempty `U ⊂ δℤ^d` has, at every `x ∈ U`, a value at most its value at
some site of `∂U`. -/
theorem discreteMaxP_delta (hd : 1 ≤ d) {δ : ℝ} (hδ : δ ≠ 0) {U : Set (EucSpace d)} (hUl : U ⊆ latticeDelta d δ)
    (hUf : U.Finite) (F : EucSpace d → ℝ) (hF : ∀ x ∈ U, 0 ≤ discreteLapDelta d δ F x) :
    ∀ x ∈ U, ∃ y ∈ latticeOuterBoundary d δ U, F x ≤ F y := by
  intro x hx
  obtain ⟨z, rfl⟩ := exists_phi (hUl hx)
  have hAn : (phi d δ ⁻¹' U).Nonempty := ⟨z, hx⟩
  have hinf : Infinite (Fin d → ℤ) := zd_infinite d hd
  have hfin := finite_preimage_phi hδ hUf
  have hprop : phi d δ ⁻¹' U ≠ Set.univ := by
    intro h
    rw [h] at hfin
    exact Set.infinite_univ hfin
  have hsub : ∀ w ∈ phi d δ ⁻¹' U, 0 ≤ (zd d).laplacian (fun w => F (phi d δ w)) w := fun w hw => by
    rw [laplacian_phi hδ]
    exact mul_nonneg (sq_nonneg δ) (hF _ hw)
  obtain ⟨y, hy, hle⟩ := Digraph.exists_mem_outerBoundary_le (zd d) (zd_isSimple d) (zd_isSymmetric d)
    (zd_isStronglyConnected d) _ hfin hAn hprop _ hsub z hx
  exact ⟨phi d δ y, phi_mem_latticeOuterBoundary hy, hle⟩

/-! ### The Laplacian `Δ_δ^∙` of the barriers -/

theorem discreteLap_sub (δ : ℝ) (F G : EucSpace d → ℝ) (x : EucSpace d) :
    discreteLapDelta d δ (fun z => F z - G z) x = discreteLapDelta d δ F x - discreteLapDelta d δ G x := by
  unfold discreteLapDelta
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem discreteLap_const_mul (δ c : ℝ) (F : EucSpace d → ℝ) (x : EucSpace d) :
    discreteLapDelta d δ (fun z => c * F z) x = c * discreteLapDelta d δ F x := by
  unfold discreteLapDelta
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem discreteLap_const (δ c : ℝ) (x : EucSpace d) : discreteLapDelta d δ (fun _ => c) x = 0 := by
  simp [discreteLapDelta]

/-- `Δ_δ^∙ |z - c|² = 2d` (book line 1247). -/
theorem discreteLap_sqnorm {δ : ℝ} (hδ : δ ≠ 0) (c x : EucSpace d) :
    discreteLapDelta d δ (fun z => ‖z - c‖ ^ 2) x = 2 * d := by
  unfold discreteLapDelta
  have hi : ∀ i : Fin d, (‖x + δ • eucBasis d i - c‖ ^ 2 - ‖x - c‖ ^ 2) + (‖x - δ • eucBasis d i - c‖ ^ 2 - ‖x - c‖ ^ 2) = 2 * δ ^ 2 := by
    intro i
    have key : ∀ v : EucSpace d, (‖v + δ • eucBasis d i‖ ^ 2 - ‖v‖ ^ 2) + (‖v - δ • eucBasis d i‖ ^ 2 - ‖v‖ ^ 2) = 2 * δ ^ 2 := by
      intro v
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Continuum.GaussHeat.norm_eucBasis', inner_smul_right, Real.norm_eq_abs]
      have : |δ| ^ 2 = δ ^ 2 := sq_abs δ
      nlinarith [this]
    have e1 : x + δ • eucBasis d i - c = (x - c) + δ • eucBasis d i := by abel
    have e2 : x - δ • eucBasis d i - c = (x - c) - δ • eucBasis d i := by abel
    rw [e1, e2]
    exact key (x - c)
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### Finiteness of the lattice points in a ball -/

theorem finite_lattice_ball {δ : ℝ} (hδ : 0 < δ) (x₀ : EucSpace d) (R : ℝ) :
    {x : EucSpace d | x ∈ latticeDelta d δ ∧ x ∈ Metric.ball x₀ R}.Finite := by
  set g : EucSpace d → (Fin d → ℤ) := fun x i => ⌊x i / δ⌋ with hg
  set S : Set (EucSpace d) := {x | x ∈ latticeDelta d δ ∧ x ∈ Metric.ball x₀ R} with hS
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    obtain ⟨zx, hzx⟩ : ∃ z : Fin d → ℤ, phi d δ z = x := exists_phi hx.1
    obtain ⟨zy, hzy⟩ : ∃ z : Fin d → ℤ, phi d δ z = y := exists_phi hy.1
    subst hzx; subst hzy
    have : ∀ (z : Fin d → ℤ) (i : Fin d), g (phi d δ z) i = z i := fun z i => by
      simp [hg, phi, zdToEuc, hδ.ne']
    have h1 : zx = zy := funext fun i => by rw [← this zx i, ← this zy i, hxy]
    rw [h1]
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.finite_Icc (fun i => ⌊(x₀ i - R) / δ⌋) (fun i => ⌊(x₀ i + R) / δ⌋)).subset ?_
  rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
  have hb : ∀ i, |x i - x₀ i| < R := fun i => by
    have := PiLp.norm_apply_le (x - x₀) i
    rw [Metric.mem_ball, dist_eq_norm] at hx
    simpa using lt_of_le_of_lt this hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_lt.1 (hb i)).1]) hδ.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_lt.1 (hb i)).2]) hδ.le)

/-! ### The mesh error bound (book `eq:mesh-error-bound`, lines 1237-1258, display 1251-1258) -/

/-- `ε = max_{U_δ} |Δ_δ^∙ h|` (book line 1242): the supremum of the finitely many values, which is their maximum when
`U` is finite and nonempty. -/
noncomputable def lapMax (δ : ℝ) (h : EucSpace d → ℝ) (U : Set (EucSpace d)) : ℝ :=
  sSup ((fun x => |discreteLapDelta d δ h x|) '' U)

theorem le_lapMax {δ : ℝ} {h : EucSpace d → ℝ} {U : Set (EucSpace d)} (hUf : U.Finite) {x : EucSpace d}
    (hx : x ∈ U) : |discreteLapDelta d δ h x| ≤ lapMax δ h U :=
  le_csSup (hUf.image _).bddAbove (Set.mem_image_of_mem _ hx)

theorem lapMax_le {δ : ℝ} {h : EucSpace d → ℝ} {U : Set (EucSpace d)} (hUn : U.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ U, |discreteLapDelta d δ h x| ≤ c) : lapMax δ h U ≤ c :=
  csSup_le (hUn.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

theorem mem_of_latticeOuterBoundary {δ : ℝ} (hδ : 0 < δ) {Ω U : Set (EucSpace d)} (hU : U ⊆ interiorLatticePoints d δ Ω)
    {y : EucSpace d} (hy : y ∈ latticeOuterBoundary d δ U) : y ∈ Ω := by
  obtain ⟨-, -, x, hx, i, h | h⟩ := hy
  · rw [h]; simpa using (hU hx).2.2 i δ ⟨by linarith, le_rfl⟩
  · rw [h]; simpa [sub_eq_add_neg, ← neg_smul] using (hU hx).2.2 i (-δ) ⟨le_rfl, by linarith⟩

/-- `eq:mesh-error-bound` (book lines 1237-1258): with `e = h_δ - h`, `ε = max_{U_δ}|Δ_δ^∙ h|` (`lapMax`) and
`B(z) = ε/(2d)(R² - |z - x₀|²)`, `|e(z)| ≤ B(z)` on `U`. -/
theorem mesh_error_bound (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {x₀ : EucSpace d} {R : ℝ} {Ω U : Set (EucSpace d)}
    (hΩ : Ω ⊆ Metric.ball x₀ R) (hU : U ⊆ interiorLatticePoints d δ Ω) (hUn : U.Nonempty)
    {h hd' : EucSpace d → ℝ} (hharm : ∀ x ∈ U, discreteLapDelta d δ hd' x = 0)
    (hbd : ∀ y ∈ latticeOuterBoundary d δ U, hd' y = h y) :
    ∀ z ∈ U, |hd' z - h z| ≤ (R ^ 2 - ‖z - x₀‖ ^ 2) / (2 * d) * lapMax δ h U := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < 2 * d := by linarith
  -- the finite set `U_δ ∪ ∂U_δ` lies in `Ω ⊂ B(x₀, R)` (book lines 1237-1238)
  have hUl : U ⊆ latticeDelta d δ := fun x hx => (hU hx).2.1
  have hUf : U.Finite := (finite_lattice_ball hδ x₀ R).subset fun x hx => ⟨(hU hx).2.1, hΩ (hU hx).1⟩
  -- `ε = max_{U_δ} |Δ_δ^∙ h|` (book line 1242)
  set ε : ℝ := lapMax δ h U with hεdef
  have hε : ∀ x ∈ U, |discreteLapDelta d δ h x| ≤ ε := fun x hx => le_lapMax hUf hx
  have hε0 : 0 ≤ ε := by
    obtain ⟨x, hx⟩ := hUn
    exact (abs_nonneg _).trans (hε x hx)
  -- the barrier `B(z) = ε/(2d)(R² - |z - x₀|²)` (book line 1244), `B ≥ 0` on the boundary
  set c : ℝ := ε / (2 * d) with hc
  have hc0 : 0 ≤ c := by positivity
  have hB : ∀ y ∈ latticeOuterBoundary d δ U, 0 ≤ c * (R ^ 2 - ‖y - x₀‖ ^ 2) := by
    intro y hy
    have hyb : y ∈ Metric.ball x₀ R := hΩ (mem_of_latticeOuterBoundary hδ hU hy)
    rw [Metric.mem_ball, dist_eq_norm] at hyb
    have : ‖y - x₀‖ ^ 2 ≤ R ^ 2 := by
      have := norm_nonneg (y - x₀)
      nlinarith
    exact mul_nonneg hc0 (by linarith)
  -- `Δ_δ^∙ |z - x₀|² = 2d` (book line 1247), so `Δ_δ^∙ B = -ε`
  have hLB : ∀ x, discreteLapDelta d δ (fun z => c * (R ^ 2 - ‖z - x₀‖ ^ 2)) x = -ε := by
    intro x
    rw [discreteLap_const_mul, show (fun z : EucSpace d => R ^ 2 - ‖z - x₀‖ ^ 2) = fun z => (fun _ => R ^ 2) z - (fun z => ‖z - x₀‖ ^ 2) z from rfl,
      discreteLap_sub, discreteLap_const, discreteLap_sqnorm hδ.ne', hc]
    field_simp
    ring
  -- book lines 1248-1250: `Δ_δ^∙(e - B) = -Δ_δ^∙ h + ε ≥ 0` on `U_δ`; on the boundary `e = 0` and `B ≥ 0`, so the
  -- maximum principle gives `e ≤ B`
  have hup : ∀ z ∈ U, hd' z - h z ≤ c * (R ^ 2 - ‖z - x₀‖ ^ 2) := by
    set F : EucSpace d → ℝ := fun w => (hd' w - h w) - c * (R ^ 2 - ‖w - x₀‖ ^ 2) with hF
    have hFl : ∀ x ∈ U, 0 ≤ discreteLapDelta d δ F x := by
      intro x hx
      rw [hF, discreteLap_sub, hLB, discreteLap_sub, hharm x hx]
      have := (abs_le.1 (hε x hx)).2
      linarith
    intro z hz
    obtain ⟨y, hy, hle⟩ := discreteMaxP_delta hd hδ.ne' hUl hUf F hFl z hz
    have hFy := hB y hy
    simp only [hF, hbd y hy] at hle
    linarith
  -- book line 1250: "Applying the same argument to `-e`": `Δ_δ^∙(-e - B) = Δ_δ^∙ h + ε ≥ 0`, so `-e ≤ B`
  have hdown : ∀ z ∈ U, h z - hd' z ≤ c * (R ^ 2 - ‖z - x₀‖ ^ 2) := by
    set F : EucSpace d → ℝ := fun w => (h w - hd' w) - c * (R ^ 2 - ‖w - x₀‖ ^ 2) with hF
    have hFl : ∀ x ∈ U, 0 ≤ discreteLapDelta d δ F x := by
      intro x hx
      rw [hF, discreteLap_sub, hLB, discreteLap_sub, hharm x hx]
      have := (abs_le.1 (hε x hx)).1
      linarith
    intro z hz
    obtain ⟨y, hy, hle⟩ := discreteMaxP_delta hd hδ.ne' hUl hUf F hFl z hz
    have hFy := hB y hy
    simp only [hF, hbd y hy] at hle
    linarith
  -- `eq:mesh-error-bound`
  intro z hz
  have hrw : (R ^ 2 - ‖z - x₀‖ ^ 2) / (2 * d) * ε = c * (R ^ 2 - ‖z - x₀‖ ^ 2) := by rw [hc]; ring
  rw [hrw, abs_le]
  exact ⟨by linarith [hdown z hz], hup z hz⟩

/-! ### The lower bound (book `eq:mesh-lower-bound`, lines 1264-1287, display 1279-1286) -/

/-- `eq:mesh-lower-bound` (book lines 1271-1286): if `Δ_δ^∙ h ≥ β δ²` on `U`, fix `x ∈ U` and set
`b_x(z) = (β δ²/2d)(dist(x, ∂U)² - |z - x|²)`; then `Δ_δ^∙(e - b_x) ≤ 0` on `U`, `e - b_x = -b_x ≥ 0` on the boundary,
and the minimum principle gives `e(z) ≥ b_x(z)` for every `z ∈ U`. -/
theorem mesh_lower_bound_all (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {U : Set (EucSpace d)} {Ω : Set (EucSpace d)}
    {x₀ : EucSpace d} {R : ℝ} (hΩ : Ω ⊆ Metric.ball x₀ R) (hU : U ⊆ interiorLatticePoints d δ Ω) (hUn : U.Nonempty)
    {h hd' : EucSpace d → ℝ} (hharm : ∀ x ∈ U, discreteLapDelta d δ hd' x = 0)
    (hbd : ∀ y ∈ latticeOuterBoundary d δ U, hd' y = h y) {β : ℝ} (hβ : 0 < β)
    (hlow : ∀ x ∈ U, β * δ ^ 2 ≤ discreteLapDelta d δ h x) (x : EucSpace d) (_hx : x ∈ U) :
    ∀ z ∈ U, β * δ ^ 2 / (2 * d) * (Metric.infDist x (latticeOuterBoundary d δ U) ^ 2 - ‖z - x‖ ^ 2) ≤
      hd' z - h z := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < 2 * d := by linarith
  have hUl : U ⊆ latticeDelta d δ := fun x hx => (hU hx).2.1
  have hUf : U.Finite := (finite_lattice_ball hδ x₀ R).subset fun x hx => ⟨(hU hx).2.1, hΩ (hU hx).1⟩
  set D : ℝ := Metric.infDist x (latticeOuterBoundary d δ U) with hD
  set c : ℝ := β * δ ^ 2 / (2 * d) with hc
  have hc0 : 0 ≤ c := by positivity
  -- `Δ_δ^∙(e - b_x) ≤ 0` on `U_δ` (book line 1277)
  set F : EucSpace d → ℝ := fun w => (hd' w - h w) - c * (D ^ 2 - ‖w - x‖ ^ 2) with hF
  have hLb : ∀ w, discreteLapDelta d δ (fun z => c * (D ^ 2 - ‖z - x‖ ^ 2)) w = -(β * δ ^ 2) := by
    intro w
    rw [discreteLap_const_mul, show (fun z : EucSpace d => D ^ 2 - ‖z - x‖ ^ 2) = fun z => (fun _ => D ^ 2) z - (fun z => ‖z - x‖ ^ 2) z from rfl,
      discreteLap_sub, discreteLap_const, discreteLap_sqnorm hδ.ne', hc]
    field_simp
    ring
  have hFl : ∀ w ∈ U, discreteLapDelta d δ F w ≤ 0 := by
    intro w hw
    have e1 : discreteLapDelta d δ F w = discreteLapDelta d δ (fun z => hd' z - h z) w -
        discreteLapDelta d δ (fun z => c * (D ^ 2 - ‖z - x‖ ^ 2)) w := discreteLap_sub δ _ _ w
    have e2 : discreteLapDelta d δ (fun z => hd' z - h z) w = discreteLapDelta d δ hd' w - discreteLapDelta d δ h w := discreteLap_sub δ _ _ w
    rw [e1, e2, hLb, hharm w hw]
    linarith [hlow w hw]
  -- `e - b_x = -b_x ≥ 0` on the boundary (book lines 1277-1278)
  have hFy : ∀ y ∈ latticeOuterBoundary d δ U, 0 ≤ F y := by
    intro y hy
    have hDy : D ≤ ‖y - x‖ := by
      have := Metric.infDist_le_dist_of_mem (x := x) hy
      rwa [dist_eq_norm, norm_sub_rev] at this
    have hD0 : 0 ≤ D := Metric.infDist_nonneg
    simp only [hF, hbd y hy, sub_self, zero_sub]
    have : 0 ≤ D ^ 2 := sq_nonneg D
    have : D ^ 2 ≤ ‖y - x‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 this)]
  -- the minimum principle gives `eq:mesh-lower-bound` at every `z ∈ U_δ` (book lines 1278-1286)
  intro z hz
  obtain ⟨y, hy, hle⟩ := discreteMP_delta hd hδ.ne' hUl hUf hUn F hFl z hz
  have hFz : 0 ≤ F z := le_trans (hFy y hy) hle
  simp only [hF] at hFz
  linarith

/-- Book line 1287: "Taking $z=x$ proves~(c)": `eq:mesh-lower-bound` (`mesh_lower_bound_all`) at `z = x`. -/
theorem mesh_lower_bound (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {U : Set (EucSpace d)} {Ω : Set (EucSpace d)} {x₀ : EucSpace d} {R : ℝ}
    (hΩ : Ω ⊆ Metric.ball x₀ R) (hU : U ⊆ interiorLatticePoints d δ Ω) (hUn : U.Nonempty)
    {h hd' : EucSpace d → ℝ} (hharm : ∀ x ∈ U, discreteLapDelta d δ hd' x = 0)
    (hbd : ∀ y ∈ latticeOuterBoundary d δ U, hd' y = h y) {β : ℝ} (hβ : 0 < β)
    (hlow : ∀ x ∈ U, β * δ ^ 2 ≤ discreteLapDelta d δ h x) :
    ∀ x ∈ U, β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ U) ^ 2 ≤ hd' x - h x := by
  intro x hx
  have h1 := mesh_lower_bound_all hd hδ hΩ hU hUn hharm hbd hβ hlow x hx x hx
  rw [sub_self, norm_zero] at h1
  have e : β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ U) ^ 2 =
      β * δ ^ 2 / (2 * d) * (Metric.infDist x (latticeOuterBoundary d δ U) ^ 2 - 0 ^ 2) := by ring
  rw [e]
  exact h1

/-! ### The theorem (book lines 1192-1288) -/

variable {Ω : Set (EucSpace d)}

theorem sum_iSup_nonneg (k : ℕ) (f : EucSpace d → ℝ) (Ω : Set (EucSpace d)) :
    0 ≤ ∑ i, ⨆ y : Ω, |purePartial d k f i y| :=
  Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => abs_nonneg _

/-- `eq:mesh-error-bound` with `R² - |z - x₀|² ≤ R²`: `|e| ≤ R²/(2d) · max_{U_δ}|Δ_δ^∙ h|` on `U` (the form in which
parts (a) and (b) use it, book lines 1259-1262). -/
theorem upper_of_lap_bound (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {x₀ : EucSpace d} {R : ℝ}
    {Ω U : Set (EucSpace d)} (hΩ : Ω ⊆ Metric.ball x₀ R) (hU : U ⊆ interiorLatticePoints d δ Ω) (hUn : U.Nonempty)
    {h hd' : EucSpace d → ℝ} (hharm : ∀ x ∈ U, discreteLapDelta d δ hd' x = 0)
    (hbd : ∀ y ∈ latticeOuterBoundary d δ U, hd' y = h y) :
    ∀ z ∈ U, |hd' z - h z| ≤ R ^ 2 / (2 * d) * lapMax δ h U := by
  intro z hz
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hUf : U.Finite := (finite_lattice_ball hδ x₀ R).subset fun x hx => ⟨(hU hx).2.1, hΩ (hU hx).1⟩
  have hε0 : 0 ≤ lapMax δ h U := (abs_nonneg _).trans (le_lapMax hUf hz)
  refine (mesh_error_bound hd hδ hΩ hU hUn hharm hbd z hz).trans ?_
  have : 0 ≤ ‖z - x₀‖ ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) < 2 * d := by linarith
  have h3 : (R ^ 2 - ‖z - x₀‖ ^ 2) / (2 * d) ≤ R ^ 2 / (2 * d) := div_le_div_of_nonneg_right (by linarith) h2.le
  exact mul_le_mul_of_nonneg_right h3 hε0

/-- Part (a) (book `65beea4` statement lines 1199-1205, proof lines 1259-1260), for the successor statement (book lines
1195-1196: "For each `δ>0` with `Ω_δ^+` nonempty, let `U_δ` be a nonempty subset of `Ω_δ^+`"; the frozen successor
asks only `U_δ ⊆ Ω_δ^+`, and each conclusion is at a point `x ∈ U_δ`). "As $h$ is harmonic, Lemma~\ref{l.taylor234}(a) shows that the maximum on the right tends
to zero": `Taylor.part_a` bounds `max_{U_δ}|Δ_δ^∙ h|` (`lapMax_le`) by `2dε/R²` for small `δ`. -/
theorem part_a' (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hR : 0 < R) (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (huc : UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 h x) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ, |hδ δ x - h x| ≤ ε := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR2 : 0 < R ^ 2 := by positivity
  have hε1 : 0 < 2 * d * ε / R ^ 2 := by positivity
  obtain ⟨δ₀, hδ₀, hT⟩ := Taylor.part_a hd hΩo hh.1 huc hε1
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt x hx => ?_⟩
  have hsub := hU δ hδpos
  obtain ⟨hharm, hbd⟩ := hH δ hδpos
  have hlap : ∀ y ∈ U δ, |discreteLapDelta d δ h y| ≤ 2 * d * ε / R ^ 2 := fun y hy => by
    have := hT δ hδpos hδlt y (hsub hy)
    rwa [hh.2 y (hsub hy).1, sub_zero] at this
  -- the maximum `max_{U_δ}|Δ_δ^∙ h|` is small
  have hmax : lapMax δ h (U δ) ≤ 2 * d * ε / R ^ 2 := lapMax_le ⟨x, hx⟩ hlap
  refine (upper_of_lap_bound hd hδpos hΩ hsub ⟨x, hx⟩ hharm hbd x hx).trans ?_
  calc R ^ 2 / (2 * d) * lapMax δ h (U δ) ≤ R ^ 2 / (2 * d) * (2 * d * ε / R ^ 2) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = ε := by field_simp

/-- Part (b) (book `65beea4` statement lines 1206-1215, proof lines 1260-1262), for the successor statement (book
lines 1195-1196; the frozen successor asks only `U_δ ⊆ Ω_δ^+`). "Part~(b) of that lemma bounds this maximum by
$\frac{\delta^2}{12}\sum_i\sup_\Omega|\partial_i^4h|$": `Taylor.part_b` and `lapMax_le`. -/
theorem part_b' (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (h4 : ContDiffOn ℝ 4 h Ω) (hM : ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 h x‖ ≤ M) {δ : ℝ} (hδpos : 0 < δ) :
    ∀ x ∈ U δ, |hδ δ x - h x| ≤ R ^ 2 * δ ^ 2 / (24 * d) * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y| := by
  obtain ⟨M, hM⟩ := hM
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub := hU δ hδpos
  obtain ⟨hharm, hbd⟩ := hH δ hδpos
  have hlap : ∀ y ∈ U δ, |discreteLapDelta d δ h y| ≤ δ ^ 2 / 12 * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y| := fun y hy => by
    have := Taylor.part_b hΩo h4 hM hδpos (hsub hy)
    rwa [hh.2 y (hsub hy).1, sub_zero] at this
  intro x hx
  -- the maximum `max_{U_δ}|Δ_δ^∙ h|` is at most `δ²/12 ∑_i sup_Ω |∂_i⁴ h|`
  have hmax : lapMax δ h (U δ) ≤ δ ^ 2 / 12 * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y| := lapMax_le ⟨x, hx⟩ hlap
  refine (upper_of_lap_bound hd hδpos hΩ hsub ⟨x, hx⟩ hharm hbd x hx).trans ?_
  calc R ^ 2 / (2 * d) * lapMax δ h (U δ) ≤ R ^ 2 / (2 * d) * (δ ^ 2 / 12 * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y|) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = _ := by field_simp; ring

/-- Part (c) (book `65beea4` statement lines 1216-1231, proof lines 1264-1287), for the successor statement (book
lines 1195-1196; the frozen successor asks only `U_δ ⊆ Ω_δ^+`). `Taylor.part_c` gives `Δ_δ^∙ h ≥ 2βδ² - (2δ⁴/6!) ∑_i sup|∂_i⁶h| ≥ βδ²` for
`δ < δ₀ = √(β/(S+1))` (FILL: the explicit `δ₀`), then `eq:mesh-lower-bound` at `z = x` (`mesh_lower_bound`). -/
theorem part_c' (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (h6 : ContDiffOn ℝ 6 h Ω) (hM : ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 h x‖ ≤ M)
    {β : ℝ} (hβ : 0 < β) (hpos : ∀ x ∈ Ω, 2 * β ≤ (1 / 12) * ∑ i, purePartial d 4 h i x) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ,
      β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ (U δ)) ^ 2 ≤ hδ δ x - h x := by
  obtain ⟨M, hM⟩ := hM
  set S : ℝ := ∑ i, ⨆ y : Ω, |purePartial d 6 h i y| with hS
  have hS0 : 0 ≤ S := sum_iSup_nonneg 6 h Ω
  have hq : 0 < β / (S + 1) := by positivity
  refine ⟨Real.sqrt (β / (S + 1)), Real.sqrt_pos.2 hq, fun δ hδpos hδlt x hx => ?_⟩
  have hsub := hU δ hδpos
  obtain ⟨hharm, hbd⟩ := hH δ hδpos
  have hδ2 : δ ^ 2 < β / (S + 1) := (Real.lt_sqrt hδpos.le).1 hδlt
  have hδ2' : δ ^ 2 * (S + 1) < β := by
    rw [lt_div_iff₀ (by positivity)] at hδ2
    exact hδ2
  have hlow : ∀ y ∈ U δ, β * δ ^ 2 ≤ discreteLapDelta d δ h y := fun y hy => by
    have hc := Taylor.part_c hΩo h6 hM hδpos (hsub hy)
    rw [hh.2 y (hsub hy).1, sub_zero] at hc
    have h1 := (abs_le.1 hc).1
    have h2 := hpos y (hsub hy).1
    have h3 : 2 * β * δ ^ 2 ≤ δ ^ 2 / 12 * ∑ i, purePartial d 4 h i y := by
      have : δ ^ 2 / 12 * ∑ i, purePartial d 4 h i y = δ ^ 2 * ((1 / 12) * ∑ i, purePartial d 4 h i y) := by ring
      rw [this]; nlinarith [sq_nonneg δ]
    have h4 : 2 * δ ^ 4 / (Nat.factorial 6 : ℝ) * S ≤ β * δ ^ 2 := by
      norm_num [Nat.factorial]
      have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) hS0]
    linarith
  exact mesh_lower_bound hd hδpos hΩ hsub ⟨x, hx⟩ hharm hbd hβ hlow x hx

/-- Part (a) (book statement lines 1199-1205, proof lines 1259-1260), with `U δ` nonempty (the predecessor of `part_a'`). -/
theorem part_a (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hR : 0 < R) (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → (U δ).Nonempty ∧ U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (huc : UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 h x) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ, |hδ δ x - h x| ≤ ε :=
  part_a' hd hR hΩo hΩ hh U hδ (fun δ hδ' => (hU δ hδ').2) hH huc hε

/-- Part (b) (book statement lines 1206-1215, proof lines 1260-1262), with `U δ` nonempty (the predecessor of `part_b'`). -/
theorem part_b (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → (U δ).Nonempty ∧ U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (h4 : ContDiffOn ℝ 4 h Ω) (hM : ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 h x‖ ≤ M) {δ : ℝ} (hδpos : 0 < δ) :
    ∀ x ∈ U δ, |hδ δ x - h x| ≤ R ^ 2 * δ ^ 2 / (24 * d) * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y| :=
  part_b' hd hΩo hΩ hh U hδ (fun δ hδ' => (hU δ hδ').2) hH h4 hM hδpos

/-- Part (c) (book statement lines 1216-1231, proof lines 1264-1287), with `U δ` nonempty (the predecessor of `part_c'`). -/
theorem part_c (hd : 1 ≤ d) {x₀ : EucSpace d} {R : ℝ} (hΩo : IsOpen Ω) (hΩ : Ω ⊆ Metric.ball x₀ R)
    {h : EucSpace d → ℝ} (hh : IsHarmonicR d Ω h) (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ)
    (hU : ∀ δ : ℝ, 0 < δ → (U δ).Nonempty ∧ U δ ⊆ interiorLatticePoints d δ Ω)
    (hH : ∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y)
    (h6 : ContDiffOn ℝ 6 h Ω) (hM : ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 h x‖ ≤ M)
    {β : ℝ} (hβ : 0 < β) (hpos : ∀ x ∈ Ω, 2 * β ≤ (1 / 12) * ∑ i, purePartial d 4 h i x) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ,
      β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ (U δ)) ^ 2 ≤ hδ δ x - h x :=
  part_c' hd hΩo hΩ hh U hδ (fun δ hδ' => (hU δ hδ').2) hH h6 hM hβ hpos

end LaplacianGrowth.DirichletConvergence
