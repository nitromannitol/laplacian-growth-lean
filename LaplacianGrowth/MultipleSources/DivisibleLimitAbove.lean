import LaplacianGrowth.MultipleSources.Comparison
import LaplacianGrowth.MultipleSources.DomainContinuity
import LaplacianGrowth.MultipleSources.DomainContinuityL1
import LaplacianGrowth.MultipleSources.GrowthLemma
import LaplacianGrowth.MultipleSources.OvalQuartic
import LaplacianGrowth.Growth.RotorAggregate.GreenGradient
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Lattice.Properties

/-!
# The divisible sandpile from two sources, scaled sites, the odometer from above

Moved unchanged from `LaplacianGrowth.MultipleSources.DivisibleLimit`, which imports this file. Sections: The divisible
sandpile from `σ_n = n δ₀ + n δ_{b_n}` (lines 65-71); The shape `Ω(q)` is open (line 45); Scaled sites; Step 1: the
odometer from above (lines 561-579).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth Digraph

/-- **`t.multiple-sources` (i)** (`chapter-multiple-sources.tex` line 79, statement lines 79-81 and 83-88, with the
setting of lines 65-71): let `p ∈ ℝ² = ℂ` and `b_n ∈ ℤ²` with `b_n/√n → p`. For every `ε > 0` and all sufficiently
large `n`, `√n Ω(p)_ε ∩ ℤ² ⊂ {ξ_n = 1} ⊂ {ξ_n > 0} ⊂ √n Ω(p)^ε`, where `ξ_n` is the final mass of the divisible
sandpile from `σ_n = n δ₀ + n δ_{b_n}`.

(reading: the divisible objects are written as in the frozen `t_LAP` and `t_divsandcirc` (`Book/Statements/DivisibleScaling.lean`):
`σ_n` is `Pi.single 0 n + Pi.single b_n n`, the odometer `u_n` is `(zd 2).divOdometerLim σ_n v` (in `[0, ∞]`) and
`ξ_n = σ_n + Δu_n` is `(zd 2).divFinal σ_n v`, for every thorough toppling sequence `v`. The facts of the setting,
lines 69-71 ("By Lemma `l.odom-support`, ... `0 ≤ ξ_n ≤ 1`"), are the first conjunct, for every `n`: `u_n < ∞`
(so `ξ_n` is `σ_n` plus the Laplacian of the real odometer) and `0 ≤ ξ_n ≤ 1`. A site `x` lies in `√n A` iff
`x/√n = scaledSite n x` lies in `A` (`n ≥ 1`); `Ω(p)_ε` and `Ω(p)^ε` are `innerNbhd` and `outerNbhd` of `limitShape p`
(lines 46-53); `b_n/√n` is `pn n (b n)`; "for all sufficiently large `n`" is `∃ N, ∀ n ≥ N`, for each `ε`.) -/
def DivisibleLimitShape : Prop :=
  ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
    (∀ (n : ℕ) (v : ℕ → (Fin 2 → ℤ)), IsThorough v → ∀ x : Fin 2 → ℤ,
      (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x < ⊤ ∧
        0 ≤ (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x ∧
        (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x ≤ 1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℕ → (Fin 2 → ℤ), IsThorough v → ∀ x : Fin 2 → ℤ,
      (scaledSite n x ∈ innerNbhd (limitShape p) ε →
        (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x = 1) ∧
      ((zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x = 1 →
        0 < (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x) ∧
      (0 < (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x →
        scaledSite n x ∈ outerNbhd (limitShape p) ε)

namespace DivisibleLimit

/-! ### The divisible sandpile from `σ_n = n δ₀ + n δ_{b_n}` (lines 65-71) -/

theorem hdeg : ∀ x : Fin 2 → ℤ, 1 ≤ (zd 2).deg x :=
  (zd 2).one_le_deg_of_isStronglyConnected (zd_isStronglyConnected 2)

/-- `σ_n(x) = n 1_{x = 0} + n 1_{x = b_n}` (line 66). -/
theorem twoSources_apply (n : ℕ) (b x : Fin 2 → ℤ) :
    (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) x =
      n * (if x = 0 then 1 else 0) + n * (if x = b then 1 else 0) := by
  simp only [Pi.add_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- `σ_n ≥ 0` (line 71). -/
theorem twoSources_nonneg (n : ℕ) (b : Fin 2 → ℤ) :
    0 ≤ (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) := by
  refine Pi.le_def.2 fun x => ?_
  rw [twoSources_apply]
  simp only [Pi.zero_apply]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> linarith

/-- `σ_n` is finitely supported (on `{0, b_n}`). -/
theorem twoSources_support_finite (n : ℕ) (b : Fin 2 → ℤ) :
    (Function.support (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ)).Finite :=
  ((Set.finite_singleton 0).union (Set.finite_singleton b)).subset
    ((Function.support_add _ _).trans (Set.union_subset_union Pi.support_single_subset Pi.support_single_subset))

/-- At a source, `σ_n ≥ n`. -/
theorem le_twoSources_zero (n : ℕ) (b : Fin 2 → ℤ) :
    (n : ℝ) ≤ (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) 0 := by
  rw [twoSources_apply]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> simp_all

/-- At a source, `σ_n ≥ n`. -/
theorem le_twoSources_b (n : ℕ) (b : Fin 2 → ℤ) :
    (n : ℝ) ≤ (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) b := by
  rw [twoSources_apply]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> simp_all

/-- Off the sources, `σ_n = 0`. -/
theorem twoSources_eq_zero {n : ℕ} {b x : Fin 2 → ℤ} (h0 : x ≠ 0) (hb : x ≠ b) :
    (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) x = 0 := by
  rw [twoSources_apply, if_neg h0, if_neg hb]
  ring

section Sandpile

variable {σ : (Fin 2 → ℤ) → ℝ} {v : ℕ → (Fin 2 → ℤ)}

/-- `l.odom-support` (ii) on `ℤ²`: a finitely supported `σ` stabilizes. -/
theorem stabilizes (hfin : (Function.support σ).Finite) : (zd 2).DivStabilizes σ := by
  haveI : Infinite (Fin 2 → ℤ) := zd_infinite 2 (by norm_num)
  exact ((zd 2).divStabilizes_of_finite_support (zd_isSimple 2) (zd_isSymmetric 2) (zd_isStronglyConnected 2) σ
    hfin).1

/-- `t.LAP` (ii): the odometer of a thorough sequence is finite. -/
theorem odometer_lt_top (hfin : (Function.support σ).Finite) (hv : IsThorough v) (x : Fin 2 → ℤ) :
    (zd 2).divOdometerLim σ v x < ⊤ :=
  ((zd 2).divOdometerLim_isLeast (zd_isSimple 2) hdeg σ (stabilizes hfin) v hv).1 x

/-- `t.LAP` (ii): the final configuration of a thorough sequence is stable, `ξ ≤ 1`. -/
theorem divFinal_le_one (hfin : (Function.support σ).Finite) (hv : IsThorough v) (x : Fin 2 → ℤ) :
    (zd 2).divFinal σ v x ≤ 1 :=
  Pi.le_def.1 ((zd 2).divOdometerLim_isLeast (zd_isSimple 2) hdeg σ (stabilizes hfin) v hv).2.1.2 x

/-- `l.odom-support` (i): `ξ = 1` where the odometer is positive. -/
theorem divFinal_eq_one (hfin : (Function.support σ).Finite) (hv : IsThorough v) {x : Fin 2 → ℤ}
    (hx : 0 < (zd 2).divOdometerLim σ v x) : (zd 2).divFinal σ v x = 1 :=
  (zd 2).divFinal_eq_one_of_pos (zd_isSimple 2) hdeg σ (stabilizes hfin) v hv x hx

/-- `Δu = ξ - σ` (the definition of the final mass `ξ_n = σ_n + Δu_n`, line 68). -/
theorem laplacian_odometer (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun y => ((zd 2).divOdometerLim σ v y).toReal) x = (zd 2).divFinal σ v x - σ x := by
  rw [Digraph.divFinal, Pi.add_apply]
  ring

/-- For a finite odometer, `u > 0` in `[0, ∞]` iff its real value is positive. -/
theorem toReal_pos_iff (hfin : (Function.support σ).Finite) (hv : IsThorough v) (x : Fin 2 → ℤ) :
    0 < ((zd 2).divOdometerLim σ v x).toReal ↔ 0 < (zd 2).divOdometerLim σ v x := by
  rw [ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, odometer_lt_top hfin hv x⟩⟩

/-- Where the odometer vanishes, `ξ = σ + ∑_{y∼x} u(y)`. -/
theorem divFinal_of_odometer_eq_zero {x : Fin 2 → ℤ} (hx : ¬ 0 < (zd 2).divOdometerLim σ v x) :
    (zd 2).divFinal σ v x = σ x + ∑ i : Fin ((zd 2).deg x), ((zd 2).divOdometerLim σ v ((zd 2).head x i)).toReal := by
  have hu0 : ((zd 2).divOdometerLim σ v x).toReal = 0 := by
    rw [nonpos_iff_eq_zero.1 (not_lt.1 hx), ENNReal.toReal_zero]
  rw [Digraph.divFinal, Pi.add_apply, Digraph.laplacian_apply_eq, hu0, mul_zero, sub_zero]

/-- FILL (lines 70-71, "`0 ≤ ξ_n` ... since ... `σ_n ≥ 0`"): where `u > 0`, `ξ = 1` (`l.odom-support`); where
`u = 0`, `ξ = σ + ∑_{y∼x} u(y) ≥ 0`. -/
theorem divFinal_nonneg (hσ0 : 0 ≤ σ) (hfin : (Function.support σ).Finite) (hv : IsThorough v) (x : Fin 2 → ℤ) :
    0 ≤ (zd 2).divFinal σ v x := by
  by_cases hx : 0 < (zd 2).divOdometerLim σ v x
  · rw [divFinal_eq_one hfin hv hx]
    exact zero_le_one
  · rw [divFinal_of_odometer_eq_zero hx]
    exact add_nonneg (Pi.le_def.1 hσ0 x) (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)

/-- `t.LAP` (i): every `f ∈ 𝓕_σ` bounds the odometer, `u ≤ f`. -/
theorem odometer_le_of_mem_divF {f : (Fin 2 → ℤ) → ℝ} (hf : f ∈ (zd 2).divF σ) (x : Fin 2 → ℤ) :
    ((zd 2).divOdometerLim σ v x).toReal ≤ f x :=
  ENNReal.toReal_le_of_le_ofReal (Pi.le_def.1 hf.1 x) ((zd 2).divOdometerLim_le_of_mem_divF hdeg σ f hf v x)

end Sandpile

/-! ### The shape `Ω(q)` is open (line 45) -/

/-- FILL (line 45, "These are open sets"): `𝒪_a` is open for `a ≥ 0`; for `a < r₀` this is
`OvalPositivity.isOpen_oval`, for `a ≥ r₀` the shape is a union of two open disks. -/
theorem isOpen_oval {a : ℝ} (ha : 0 ≤ a) : IsOpen (oval a) := by
  rcases lt_or_ge a r₀ with h | h
  · exact OvalPositivity.isOpen_oval ha h
  · rw [oval_of_le h]
    exact isOpen_ball.union isOpen_ball

/-- FILL (line 45, "These are open sets"): `Ω(q)` is open, as the image of `𝒪_{|q|/2}` under the isometry
`y ↦ q/2 + (q/|q|) y` (`DomainContinuity.shapeMap`). -/
theorem isOpen_limitShape (q : ℂ) : IsOpen (limitShape q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [limitShape_zero, oval_zero]
    exact isOpen_ball
  · have e : limitShape q =
        (fun z => (DomainContinuity.shapeRotation q).symm (z - q / 2)) ⁻¹' oval (‖q‖ / 2) := by
      ext z
      simp only [Set.mem_preimage]
      rw [← DomainContinuity.mem_limitShape_shapeMap hq, DomainContinuity.shapeMap_symm]
    rw [e]
    exact (isOpen_oval (by positivity)).preimage
      ((DomainContinuity.shapeRotation q).symm.continuous.comp (continuous_id.sub continuous_const))

/-! ### Scaled sites -/

theorem sqrt_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : 0 < Real.sqrt n :=
  Real.sqrt_pos.2 (by exact_mod_cast hn)

theorem one_le_sqrt_of_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.sqrt n :=
  Real.one_le_sqrt.2 (by exact_mod_cast hn)

theorem norm_sqrt_complex (n : ℕ) : ‖((Real.sqrt n : ℝ) : ℂ)‖ = Real.sqrt n := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `|x/√n| = |x|/√n`. -/
theorem norm_scaledSite (n : ℕ) (x : Fin 2 → ℤ) : ‖scaledSite n x‖ = zdNorm x / Real.sqrt n := by
  rw [scaledSite, norm_div, norm_latticeToPlane, norm_sqrt_complex]

/-- `|x/√n - p_n| = |x - b_n|/√n`. -/
theorem norm_scaledSite_sub_pn (n : ℕ) (x b : Fin 2 → ℤ) :
    ‖scaledSite n x - pn n b‖ = zdNorm (x - b) / Real.sqrt n := by
  rw [Comparison.scaledSite_sub_pn, norm_div, norm_latticeToPlane, norm_sqrt_complex]

/-- `|x/√n - y/√n| = |x - y|/√n`. -/
theorem dist_scaledSite (n : ℕ) (x y : Fin 2 → ℤ) :
    dist (scaledSite n x) (scaledSite n y) = zdNorm (x - y) / Real.sqrt n := by
  rw [dist_eq_norm, ← norm_scaledSite_sub_pn]
  rfl

/-- `|x/√n - w/√n| = |x - w|/√n` for `w ∈ ℂ`. -/
theorem dist_scaledSite_div (n : ℕ) (x : Fin 2 → ℤ) (w : ℂ) :
    dist (scaledSite n x) (w / ((Real.sqrt n : ℝ) : ℂ)) = ‖latticeToPlane x - w‖ / Real.sqrt n := by
  rw [scaledSite, dist_eq_norm, ← sub_div, norm_div, norm_sqrt_complex]

/-- The source `0` sits at `0/√n = 0`. -/
theorem scaledSite_zero (n : ℕ) : scaledSite n 0 = 0 := by
  simp [scaledSite, latticeToPlane]

/-- `w ∈ √n Ω` iff `w/√n ∈ Ω`. -/
theorem mem_smul_iff {n : ℕ} (hn : 1 ≤ n) (S : Set ℂ) (w : ℂ) :
    w ∈ Real.sqrt n • S ↔ w / ((Real.sqrt n : ℝ) : ℂ) ∈ S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (sqrt_pos_of_one_le hn).ne', Complex.real_smul, Complex.ofReal_inv,
    div_eq_inv_mul]

/-- A site at positive distance from `Ω(p_n)` (in the scaled picture) is not a source: both sources lie in `Ω(p_n)`
(`zero_mem_limitShape_and_mem`). -/
theorem ne_sources_of_infDist_pos {n : ℕ} {b x : Fin 2 → ℤ}
    (h : 0 < infDist (scaledSite n x) (limitShape (pn n b))) : x ≠ 0 ∧ x ≠ b := by
  obtain ⟨h0, hb⟩ := zero_mem_limitShape_and_mem (pn n b)
  constructor
  · rintro rfl
    rw [scaledSite_zero, infDist_zero_of_mem h0] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [show scaledSite n x = pn n x from rfl, infDist_zero_of_mem hb] at h
    exact lt_irrefl _ h

/-- A point at positive distance from a set is not in it. -/
theorem not_mem_of_infDist_pos {z : ℂ} {S : Set ℂ} (h : 0 < infDist z S) : z ∉ S := fun hz => by
  rw [infDist_zero_of_mem hz] at h
  exact lt_irrefl _ h

/-- For `n ≥ 1`, a site whose scaled position lies outside `Ω(p_n)` is at distance at least `r₀√n` from both sources
(`l.ms-domain-continuity` (ii): `Ω(p_n)` contains the disks of radius `r₀` about `0` and `p_n`). -/
theorem le_zdNorm_of_not_mem {n : ℕ} (hn : 1 ≤ n) {b x : Fin 2 → ℤ} (hx : scaledSite n x ∉ limitShape (pn n b)) :
    r₀ * Real.sqrt n ≤ zdNorm x ∧ r₀ * Real.sqrt n ≤ zdNorm (x - b) := by
  have hs := sqrt_pos_of_one_le hn
  obtain ⟨h0, hb⟩ := DomainContinuity.ball_subset_limitShape (pn n b)
  constructor
  · have h1 : r₀ ≤ ‖scaledSite n x‖ := by
      by_contra h
      exact hx (h0 (mem_ball_zero_iff.2 (not_le.1 h)))
    rw [norm_scaledSite, le_div_iff₀ hs] at h1
    exact h1
  · have h1 : r₀ ≤ ‖scaledSite n x - pn n b‖ := by
      by_contra h
      exact hx (hb (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h))
    rw [norm_scaledSite_sub_pn, le_div_iff₀ hs] at h1
    exact h1

/-- Eventually `A ≤ √n`. -/
theorem eventually_le_sqrt (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ Real.sqrt n := by
  refine eventually_atTop.2 ⟨⌈A ^ 2⌉₊, fun n hn => ?_⟩
  have h1 : A ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  calc A ≤ |A| := le_abs_self A
    _ = Real.sqrt (A ^ 2) := (Real.sqrt_sq_eq_abs A).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1

/-! ### Step 1: the odometer from above (lines 561-579) -/

/-- The Laplacian does not see an added constant. -/
theorem laplacian_add_const (g : (Fin 2 → ℤ) → ℝ) (c : ℝ) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun y => g y + c) x = (zd 2).laplacian g x := by
  simp only [Digraph.laplacian, add_sub_add_right_eq_sub]

/-- `ΔF_n = μ_n - σ_n` (line 441, `laplacian_comparisonFun`), with `σ_n` as a configuration. -/
theorem laplacian_comparisonFun_eq (n : ℕ) (b x : Fin 2 → ℤ) :
    (zd 2).laplacian (comparisonFun n b) x =
      cellArea n b x - (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) x := by
  rw [laplacian_comparisonFun, twoSources_apply]

/-- Lines 561-564: "The function `F_n + C√n` is nonnegative by Lemma `l.ms-comparison` (iii), and its Laplacian plus
`σ_n` equals `μ_n ≤ 1`, so `u_n ≤ F_n + C√n` by the least action principle, Theorem `t.LAP`." -/
theorem odometer_le_comparisonFun {n : ℕ} {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} {C : ℝ}
    (hC : ∀ x, -(C * Real.sqrt n) ≤ comparisonFun n b x) (x : Fin 2 → ℤ) :
    ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x).toReal ≤
      comparisonFun n b x + C * Real.sqrt n := by
  have hf : (fun y => comparisonFun n b y + C * Real.sqrt n) ∈
      (zd 2).divF (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) := by
    refine ⟨Pi.le_def.2 fun y => ?_, Pi.le_def.2 fun y => ?_⟩
    · simp only [Pi.zero_apply]
      linarith [hC y]
    · rw [Pi.add_apply, laplacian_add_const, laplacian_comparisonFun_eq, Pi.one_apply]
      linarith [cellArea_le_one n b y]
  exact odometer_le_of_mem_divF hf x

/-- Lines 565-568: "Outside `√n Ω(p_n)`, both sources are at distance at least `r₀√n` by Lemma
`l.ms-domain-continuity` (ii), and `U_{p_n} = 0` there by Theorem `t.ms-oval`, so `eq:ms-comparison` gives
`u_n ≤ C√n`." -/
theorem exists_odometer_le_outside (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z)
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ (v : ℕ → (Fin 2 → ℤ)) (x : Fin 2 → ℤ),
      scaledSite n x ∉ limitShape (pn n (b n)) →
        ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x).toReal ≤ C₁ * Real.sqrt n := by
  obtain ⟨C, hi, -, hiii⟩ := Comparison.ms_comparison hvol hW p b hp
  obtain ⟨Cη, hCη⟩ := hi r₀ r₀_pos
  refine ⟨max (Cη + C) 0, le_max_right _ _, fun n hn v x hx => ?_⟩
  have hs := sqrt_pos_of_one_le hn
  obtain ⟨h1, h2⟩ := le_zdNorm_of_not_mem hn hx
  have hU : potentialU (pn n (b n)) (scaledSite n x) = 0 := DomainContinuity.potentialU_eq_zero hext _ hx
  have hF := hCη n hn x h1 h2
  rw [hU, mul_zero, sub_zero] at hF
  have hu := odometer_le_comparisonFun (v := v) (hiii n hn) x
  have : (Cη + C) * Real.sqrt n ≤ max (Cη + C) 0 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  linarith [(abs_le.1 hF).2]

/-- Lines 569-574: "If `x ∈ S_n` is at distance `r > 4` from `√n Ω(p_n)`, then we apply Lemma `l.ms-growth` with
`f = u_n` and `e = λ = 0` on the disk `𝔹^∙(x, r/2)`, which contains no source; `Δu_n = 1` on `{u_n > 0}` by Lemma
`l.odom-support`. The boundary of this disk lies outside `√n Ω(p_n)`, so `r²/16 < C√n`." The distance of `x` from
`√n Ω(p_n)` is `r = √n · dist(x/√n, Ω(p_n))`; `hout` is the bound `u_n ≤ C₁√n` outside `√n Ω(p_n)` of lines 565-568. -/
theorem sq_lt_of_odometer_pos {n : ℕ} (hn : 1 ≤ n) {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v)
    {C₁ : ℝ} (hout : ∀ x, scaledSite n x ∉ limitShape (pn n b) →
      ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x).toReal ≤ C₁ * Real.sqrt n)
    {x : Fin 2 → ℤ} (hx : 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x)
    (hr : 4 < Real.sqrt n * infDist (scaledSite n x) (limitShape (pn n b))) :
    (Real.sqrt n * infDist (scaledSite n x) (limitShape (pn n b))) ^ 2 < 16 * (C₁ * Real.sqrt n) := by
  obtain ⟨C₀, -, hC₀⟩ := GrowthLemma.ms_growth (RotorAggregate.greengradient_local (by norm_num))
  have hfin := twoSources_support_finite n b
  have hs := sqrt_pos_of_one_le hn
  set d := infDist (scaledSite n x) (limitShape (pn n b)) with hd
  -- `√n dist(y/√n, Ω(p_n)) ≥ √n d - |y - x|`
  have hnear : ∀ y : Fin 2 → ℤ,
      Real.sqrt n * d - zdNorm (y - x) ≤ Real.sqrt n * infDist (scaledSite n y) (limitShape (pn n b)) := by
    intro y
    have h1 := infDist_le_infDist_add_dist (x := scaledSite n x) (y := scaledSite n y) (s := limitShape (pn n b))
    rw [dist_comm, dist_scaledSite] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    rw [mul_add, mul_div_cancel₀ _ hs.ne'] at h2
    linarith
  have hpos : ∀ y : Fin 2 → ℤ, zdNorm (y - x) + 1 ≤ Real.sqrt n * d / 2 + 1 →
      0 < infDist (scaledSite n y) (limitShape (pn n b)) := by
    intro y hy
    have h1 := hnear y
    exact pos_of_mul_pos_right (by linarith) hs.le
  -- the disk `𝔹^∙(x, r/2)` contains no source, and `Δu_n = 1` on `{u_n > 0}` there
  have hlap : ∀ w ∈ zdBallAt 2 x (Real.sqrt n * d / 2),
      0 < ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v w).toReal →
      (zd 2).laplacian (fun y => ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v y).toReal) w =
        1 - ∑ i : Fin ((zd 2).deg w), (fun _ _ => (0 : ℝ)) ((zd 2).head w i) w := by
    intro w hw hw0
    have hw' : zdNorm (w - x) < Real.sqrt n * d / 2 := hw
    obtain ⟨h0, hb⟩ := ne_sources_of_infDist_pos (hpos w (by linarith))
    rw [laplacian_odometer, divFinal_eq_one hfin hv ((toReal_pos_iff hfin hv w).1 hw0), twoSources_eq_zero h0 hb]
    simp
  obtain ⟨y, ⟨-, w, hw, hwy⟩, hy⟩ := hC₀ x (Real.sqrt n * d / 2) 0 (by linarith) le_rfl (fun _ _ => 0)
    (fun _ _ => by simp) (fun _ => by simp) _ (by rw [mul_zero, zero_mul]; exact (toReal_pos_iff hfin hv x).2 hx) hlap
  -- the site `y` of the outer boundary lies outside `√n Ω(p_n)`
  have hw' : zdNorm (w - x) < Real.sqrt n * d / 2 := hw
  have hyx : zdNorm (y - x) ≤ zdNorm (w - x) + 1 := GrowthLemma.zdNorm_sub_le_of_adj hwy x
  have hyout : scaledSite n y ∉ limitShape (pn n b) := not_mem_of_infDist_pos (by
    have h1 := hnear y
    exact pos_of_mul_pos_right (by linarith) hs.le)
  have huy := hout y hyout
  have e : (Real.sqrt n * d / 2) ^ 2 / 4 = (Real.sqrt n * d) ^ 2 / 16 := by ring
  rw [e] at hy
  linarith

/-- `n^{1/4}` squared is `√n`. -/
theorem sqrt_eq_rpow_sq (n : ℕ) : Real.sqrt n = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- `eq:ms-toppled-outer` (lines 574-579): there is `C` with `S_n ⊂ {x : dist(x, √n Ω(p_n)) ≤ C n^{1/4}} ⊂ 𝔹^∙(0, C√n)`
for every `n ≥ 1`, with `dist(x, √n Ω(p_n)) = √n · dist(x/√n, Ω(p_n))` and `S_n = {u_n > 0}` (line 69). The first
inclusion is `sq_lt_of_odometer_pos` (for `r > 4`; FILL: `r ≤ 4 ≤ 4 n^{1/4}` otherwise); the second (FILL) holds as
`Ω(p_n) ⊂ 𝔹(0, |p_n| + 2 r₀)` (`DomainContinuityL1.limitShape_subset_ball`) and `p_n` is bounded. -/
theorem exists_toppled_outer (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z)
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ v : ℕ → (Fin 2 → ℤ), IsThorough v → ∀ x : Fin 2 → ℤ,
      0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x →
        Real.sqrt n * infDist (scaledSite n x) (limitShape (pn n (b n))) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
          x ∈ zdBall 2 (C * Real.sqrt n) := by
  obtain ⟨C₁, hC₁0, hout⟩ := exists_odometer_le_outside hvol hW hext hp
  obtain ⟨P, hP⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hp)
  have hr := r₀_pos
  set C₃ := 4 + 4 * Real.sqrt C₁ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set D := |P| + 2 * r₀ + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨C₃ + D, fun n hn v hv x hx => ?_⟩
  have hs := sqrt_pos_of_one_le hn
  set t := (n : ℝ) ^ (1 / 4 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hst : Real.sqrt n = t ^ 2 := sqrt_eq_rpow_sq n
  set d := infDist (scaledSite n x) (limitShape (pn n (b n))) with hd
  have hd0 : 0 ≤ d := infDist_nonneg
  have h1 : Real.sqrt n * d ≤ C₃ * t := by
    rcases le_or_gt (Real.sqrt n * d) 4 with h | h
    · have : 4 ≤ C₃ * t := by nlinarith [Real.sqrt_nonneg C₁]
      linarith
    · have h2 := sq_lt_of_odometer_pos hn hv (hout n hn v) hx h
      have e : 16 * (C₁ * Real.sqrt n) = (4 * Real.sqrt C₁ * t) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC₁0, hst]
        ring
      rw [e] at h2
      have h3 : Real.sqrt n * d < 4 * Real.sqrt C₁ * t :=
        (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
      nlinarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  -- the second inclusion
  obtain ⟨w, hw, hdw⟩ := (infDist_lt_iff ⟨0, (zero_mem_limitShape_and_mem (pn n (b n))).1⟩).1
    (show d < d + 1 by linarith)
  have hwn : ‖w‖ < ‖pn n (b n)‖ + 2 * r₀ := mem_ball_zero_iff.1 (DomainContinuityL1.limitShape_subset_ball _ hw)
  have hPn : ‖pn n (b n)‖ ≤ |P| := (hP _ ⟨n, rfl⟩).trans (le_abs_self P)
  have hsx : ‖scaledSite n x‖ < d + D := by
    have := norm_le_norm_add_norm_sub' (scaledSite n x) w
    rw [← dist_eq_norm] at this
    linarith
  rw [norm_scaledSite, div_lt_iff₀ hs] at hsx
  have htt : t ≤ Real.sqrt n := by rw [hst]; nlinarith
  show zdNorm x < (C₃ + D) * Real.sqrt n
  nlinarith

end DivisibleLimit
end LaplacianGrowth.MultipleSources
