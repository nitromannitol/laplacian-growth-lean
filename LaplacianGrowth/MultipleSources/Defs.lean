import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Multiple sources: definitions (`chapter-multiple-sources.tex`, book pin `65beea4`)

The objects of the first sections of the chapter, up to and including the comparison function `F_n`
(lines 27-53, 142-165, 320-346, 414-474), without the stack objects (rotor aggregate, internal DLA), which wait for
the stack definitions of the single-source chapters. The statements built on them are in
`LaplacianGrowth/Book/Statements/MultipleSources.lean`.

* The plane is `ℂ`, as in the book ("We identify `ℝ²` with `ℂ`", line 29). The library's Green function and
  potential of `ℝ²` live on `EucSpace 2`; the linear isometry `planarEquiv : ℂ ≃ₗᵢ[ℝ] EucSpace 2` is fixed once and used
  in exactly one place, the two definitions `cGreen` and `cPotential` below (`𝒢` and `𝒢σ` of line 144-147 on `ℂ`).
* Lattice sites are the library's `Fin 2 → ℤ`; `latticeToPlane` is the embedding `ℤ² ⊂ ℂ`, and `zdGreen 2` is the
  book's `\dgreen` (minus the potential kernel of the plane, line 422).
* The book's `𝒢(0) = +∞` is the library's `contGreen 2 0 = 0` (`log 0 = 0`): every statement says where it avoids
  the sources, and the junk value is never used.

Each definition has a sanity lemma on a simple case.
-/

open MeasureTheory Filter Topology
open scoped Pointwise ENNReal

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### The plane `ℝ² = ℂ` and the Green function and potential on it -/

/-- Sanity (`Continuum.Planar.planarEquiv`): `ℂ` and `EucSpace 2` carry the same Lebesgue measure, so the isometry preserves it. -/
theorem planeEquiv_measurePreserving : MeasurePreserving Continuum.Planar.planarEquiv volume volume :=
  LinearIsometryEquiv.measurePreserving Continuum.Planar.planarEquiv

/-- The Green function `𝒢(z) = -(2π)⁻¹ log |z|` of `ℝ² = ℂ` (65beea4 line 144, `eq:greenkernel`), the library's
`contGreen 2` read through `Continuum.Planar.planarEquiv`. The book's value `𝒢(0) = +∞` is the library's `0`: statements that use `cGreen`
stay away from `0`. -/
noncomputable def cGreen (z : ℂ) : ℝ := contGreen 2 (Continuum.Planar.planarEquiv z)

/-- Sanity (`cGreen`): `𝒢(z) = -(2π)⁻¹ log |z|` on `ℂ`. -/
theorem cGreen_apply (z : ℂ) : cGreen z = -(1 / (2 * Real.pi)) * Real.log ‖z‖ := by
  simp [cGreen, contGreen]

/-- The potential `𝒢σ(z) = ∫ 𝒢(z - w) σ(w) dw` of `σ : ℂ → ℝ` (65beea4 line 146, `eq:thepotential`), the library's
`contPotential 2` of `σ` read through `Continuum.Planar.planarEquiv`. -/
noncomputable def cPotential (σ : ℂ → ℝ) (z : ℂ) : ℝ :=
  contPotential 2 (fun x => σ (Continuum.Planar.planarEquiv.symm x)) (Continuum.Planar.planarEquiv z)

/-- Sanity (`cPotential`): the book's formula `𝒢σ(z) = ∫ 𝒢(z - w) σ(w) dw` with the Lebesgue measure of `ℂ`. -/
theorem cPotential_apply (σ : ℂ → ℝ) (z : ℂ) : cPotential σ z = ∫ w, cGreen (z - w) * σ w := by
  rw [cPotential, contPotential_apply]
  have hmp := planeEquiv_measurePreserving.integral_comp' (f := Continuum.Planar.planarEquiv.toHomeomorph.toMeasurableEquiv)
    (fun x => contGreen 2 (Continuum.Planar.planarEquiv z - x) * σ (Continuum.Planar.planarEquiv.symm x))
  rw [← hmp]
  simp [cGreen]

/-! ### The radius `r₀` and the shapes `𝒪_a` and `Ω(q)` -/

/-- `r₀ = π^{-1/2}`, the radius of a disk of area one (65beea4 line 31). -/
noncomputable def r₀ : ℝ := Real.pi ^ (-(1 / 2 : ℝ))

/-- Sanity (`r₀`): `r₀ > 0`. -/
theorem r₀_pos : 0 < r₀ := Real.rpow_pos_of_pos Real.pi_pos _

/-- Sanity (`r₀`): `r₀ = 1/√π`. -/
theorem r₀_eq : r₀ = (Real.sqrt Real.pi)⁻¹ := by
  rw [r₀, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul Real.pi_pos.le]
  norm_num

/-- Sanity (`r₀`): the disk of radius `r₀` has area `π r₀² = 1`. -/
theorem pi_mul_r₀_sq : Real.pi * r₀ ^ 2 = 1 := by
  rw [r₀_eq, inv_pow, Real.sq_sqrt Real.pi_pos.le]
  exact mul_inv_cancel₀ Real.pi_pos.ne'

/-- The shape `𝒪_a` of two sources of mass one at `±a` (65beea4 lines 34-42): for `0 ≤ a < r₀` the oval
`{r e^{iθ} : θ ∈ ℝ, 0 ≤ r < √(2 r₀² + 2 a² cos 2θ)}`, for `a ≥ r₀` the union of the two open disks of radius `r₀`
about `-a` and `a`. Defined for every real `a` (the book has `a ≥ 0`, the only case used; for `-r₀ < a < 0` the
formula gives `𝒪_{-a}`). -/
noncomputable def oval (a : ℝ) : Set ℂ :=
  if a < r₀ then
    {z | ∃ r θ : ℝ, 0 ≤ r ∧ r < Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ∧
      z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}
  else Metric.ball (-(a : ℂ)) r₀ ∪ Metric.ball (a : ℂ) r₀

/-- Sanity (`oval`): the oval case of the definition. -/
theorem oval_of_lt {a : ℝ} (h : a < r₀) :
    oval a = {z | ∃ r θ : ℝ, 0 ≤ r ∧ r < Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) ∧
      z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := if_pos h

/-- Sanity (`oval`): for `a ≥ r₀` the shape is the union of the two open disks of radius `r₀` about `-a` and `a`. -/
theorem oval_of_le {a : ℝ} (h : r₀ ≤ a) : oval a = Metric.ball (-(a : ℂ)) r₀ ∪ Metric.ball (a : ℂ) r₀ :=
  if_neg (not_lt.2 h)

/-- Sanity (`oval`): for `a < r₀`, the origin lies in `𝒪_a`. -/
theorem zero_mem_oval {a : ℝ} (h : a < r₀) : (0 : ℂ) ∈ oval a := by
  rw [oval_of_lt h]
  refine ⟨0, 0, le_rfl, ?_, by simp⟩
  have := r₀_pos
  apply Real.sqrt_pos.2
  simp only [mul_zero, Real.cos_zero, mul_one]
  positivity

/-- Sanity (`oval`), the cartesian form (the step of 65beea4 lines 301-302, "multiplying the polar boundary equation by
`r²`"): for `a < r₀`, a point `z ≠ 0` lies in `𝒪_a` iff `(x² + y²)² < 2 r₀² (x² + y²) + 2 a² (x² - y²)`, `z = x + iy`. -/
theorem mem_oval_iff_of_lt {a : ℝ} (h : a < r₀) {z : ℂ} (hz : z ≠ 0) :
    z ∈ oval a ↔ (z.re ^ 2 + z.im ^ 2) ^ 2 < 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) := by
  have hr : 0 < z.re ^ 2 + z.im ^ 2 := by
    rcases eq_or_ne z.re 0 with h1 | h1
    · have : z.im ≠ 0 := fun h2 => hz (Complex.ext h1 h2)
      positivity
    · positivity
  rw [oval_of_lt h]
  constructor
  · rintro ⟨r, θ, hr0, hlt, rfl⟩
    have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by simp
    have him : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by simp
    rw [hre, him] at hr ⊢
    have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq : r ^ 2 < 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) := by
      have := Real.sqrt_nonneg (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ))
      have h2 := Real.sq_sqrt (show 0 ≤ 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) by
        by_contra hneg
        have hneg' := not_le.1 hneg
        have : Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ)) = 0 := Real.sqrt_eq_zero_of_nonpos hneg'.le
        linarith)
      nlinarith
    have hrpos : 0 < r := by
      by_contra hr'
      have : r = 0 := le_antisymm (not_lt.1 hr') hr0
      subst this
      simp at hr
    have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have e2 : (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) := by rw [hc]; ring
    rw [e1, e2]
    have : 0 < r ^ 2 := by positivity
    nlinarith
  · intro hlt
    refine ⟨‖z‖, Complex.arg z, norm_nonneg _, ?_, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    have hre : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
    have him : z.im = ‖z‖ * Real.sin (Complex.arg z) := (Complex.norm_mul_sin_arg z).symm
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    set θ := Complex.arg z
    have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hre, him] at hlt
    have e1 : (‖z‖ * Real.cos θ) ^ 2 + (‖z‖ * Real.sin θ) ^ 2 = ‖z‖ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have e2 : (‖z‖ * Real.cos θ) ^ 2 - (‖z‖ * Real.sin θ) ^ 2 = ‖z‖ ^ 2 * Real.cos (2 * θ) := by rw [hc]; ring
    rw [e1, e2] at hlt
    have h3 : ‖z‖ ^ 2 < 2 * r₀ ^ 2 + 2 * a ^ 2 * Real.cos (2 * θ) := by
      have : 0 < ‖z‖ ^ 2 := by positivity
      nlinarith
    exact Real.lt_sqrt_of_sq_lt h3

/-- Sanity (`oval`, 65beea4 lines 233-234): both sources `-a` and `a` lie in `𝒪_a`, for `a ≥ 0`. -/
theorem ofReal_mem_oval {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a := by
  have hr := r₀_pos
  by_cases h : a < r₀
  · rw [oval_of_lt h]
    refine ⟨⟨a, 0, ha, ?_, by simp⟩, ⟨a, Real.pi, ha, ?_, ?_⟩⟩
    · apply Real.lt_sqrt_of_sq_lt
      simp only [mul_zero, Real.cos_zero, mul_one]
      nlinarith [sq_nonneg a]
    · apply Real.lt_sqrt_of_sq_lt
      have : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
      rw [this]
      nlinarith [sq_nonneg a]
    · simp [Complex.exp_pi_mul_I]
  · rw [oval_of_le (not_lt.1 h)]
    refine ⟨Or.inr ?_, Or.inl ?_⟩ <;> simpa using hr

/-- Sanity (`oval`): `𝒪_0` is the open disk of radius `√2 r₀` about the origin, of area `2 π r₀² = 2`. -/
theorem oval_zero : oval 0 = Metric.ball 0 (Real.sqrt 2 * r₀) := by
  have hr := r₀_pos
  rw [oval_of_lt hr]
  ext z
  simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
  have hs : ∀ θ : ℝ, Real.sqrt (2 * r₀ ^ 2 + 2 * (0 : ℝ) ^ 2 * Real.cos (2 * θ)) = Real.sqrt 2 * r₀ := by
    intro θ
    rw [show 2 * r₀ ^ 2 + 2 * (0 : ℝ) ^ 2 * Real.cos (2 * θ) = 2 * r₀ ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hr.le]
  constructor
  · rintro ⟨r, θ, hr0, hlt, rfl⟩
    rw [hs] at hlt
    simpa [abs_of_nonneg hr0] using hlt
  · intro hz
    refine ⟨‖z‖, Complex.arg z, norm_nonneg _, by rw [hs]; exact hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- The limit shape `Ω(q)` of two sources at `0` and `q` (65beea4 lines 43-45): `q/2 + (q/|q|) 𝒪_{|q|/2}` for
`q ≠ 0`, and the open disk `𝔹(0, √2 r₀)` for `q = 0`. -/
noncomputable def limitShape (q : ℂ) : Set ℂ :=
  if q = 0 then Metric.ball (0 : ℂ) (Real.sqrt 2 * r₀)
  else (fun z => q / 2 + (q / (‖q‖ : ℂ)) * z) '' oval (‖q‖ / 2)

/-- Sanity (`limitShape`): `Ω(0) = 𝒪_0`, the disk of area two. -/
theorem limitShape_zero : limitShape 0 = oval 0 := by
  rw [oval_zero, limitShape, if_pos rfl]

/-- Sanity (`limitShape`): for `q = 2a` real and positive, `Ω(q)` is `𝒪_a` translated by `a` (the rotation `q/|q|`
is `1`, the midpoint `q/2` is `a`). -/
theorem limitShape_two_mul {a : ℝ} (ha : 0 < a) :
    limitShape ((2 * a : ℝ) : ℂ) = (fun z => (a : ℂ) + z) '' oval a := by
  have hq : ((2 * a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * a : ℝ) ≠ 0)
  rw [limitShape, if_neg hq]
  have hn : ‖((2 * a : ℝ) : ℂ)‖ = 2 * a := by simp [abs_of_pos ha]
  have h1 : ((2 * a : ℝ) : ℂ) / 2 = a := by push_cast; ring
  have h2 : ((2 * a : ℝ) : ℂ) / ((‖((2 * a : ℝ) : ℂ)‖ : ℝ) : ℂ) = 1 := by
    rw [hn]; exact div_self hq
  have h3 : ‖((2 * a : ℝ) : ℂ)‖ / 2 = a := by rw [hn]; ring
  rw [h3]
  ext z
  simp only [Set.mem_image, h1, h2, one_mul]

/-- Sanity (`limitShape`, 65beea4 lines 320-322 and 337-338): both sources `0` and `q` lie in `Ω(q)`. -/
theorem zero_mem_limitShape_and_mem (q : ℂ) : (0 : ℂ) ∈ limitShape q ∧ q ∈ limitShape q := by
  by_cases hq : q = 0
  · subst hq
    rw [limitShape_zero, oval_zero]
    have := r₀_pos
    refine ⟨?_, ?_⟩ <;> simp <;> positivity
  · rw [limitShape, if_neg hq]
    have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
    have hmem := ofReal_mem_oval (a := ‖q‖ / 2) (by positivity)
    refine ⟨⟨-((‖q‖ / 2 : ℝ) : ℂ), hmem.2, ?_⟩, ⟨((‖q‖ / 2 : ℝ) : ℂ), hmem.1, ?_⟩⟩
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring

/-! ### The neighborhoods `Ω_ε` and `Ω^ε` -/

/-- The inner `ε`-neighborhood `Ω_ε = {z ∈ Ω : dist(z, ℝ² ∖ Ω) > ε}` (65beea4 line 49), with the distance to the
complement as an extended distance (`+∞` when the complement is empty, as in the book). -/
def innerNbhd (Ω : Set ℂ) (ε : ℝ) : Set ℂ :=
  {z | z ∈ Ω ∧ ENNReal.ofReal ε < Metric.infEDist z Ωᶜ}

/-- The outer `ε`-neighborhood `Ω^ε = {z : dist(z, Ω) < ε}` (65beea4 line 51): Mathlib's open thickening. -/
def outerNbhd (Ω : Set ℂ) (ε : ℝ) : Set ℂ := Metric.thickening ε Ω

/-- Sanity (`innerNbhd`): `Ω_ε ⊂ Ω`. -/
theorem innerNbhd_subset (Ω : Set ℂ) (ε : ℝ) : innerNbhd Ω ε ⊆ Ω := fun _ h => h.1

/-- Sanity (`outerNbhd`): `Ω^ε` is the set of points at distance `< ε` from a point of `Ω`. -/
theorem mem_outerNbhd_iff {Ω : Set ℂ} {ε : ℝ} {z : ℂ} : z ∈ outerNbhd Ω ε ↔ ∃ w ∈ Ω, dist z w < ε :=
  Metric.mem_thickening_iff

/-! ### Boundedness of the shapes -/

/-- Sanity (`oval`): `𝒪_a` is bounded. -/
theorem isBounded_oval (a : ℝ) : Bornology.IsBounded (oval a) := by
  rw [isBounded_iff_forall_norm_le]
  by_cases h : a < r₀
  · refine ⟨Real.sqrt (2 * r₀ ^ 2 + 2 * a ^ 2), ?_⟩
    rw [oval_of_lt h]
    rintro z ⟨r, θ, hr0, hlt, rfl⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine hlt.le.trans (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.cos_le_one (2 * θ), sq_nonneg a]
  · refine ⟨|a| + r₀, ?_⟩
    rw [oval_of_le (not_lt.1 h)]
    have hc : ∀ c : ℂ, ‖c‖ = |a| → ∀ z ∈ Metric.ball c r₀, ‖z‖ ≤ |a| + r₀ := by
      intro c hc z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ |a| + r₀ := by rw [hc]; linarith
    rintro z (hz | hz)
    · exact hc _ (by simp) z hz
    · exact hc _ (by simp) z hz

/-- Sanity (`limitShape`): `Ω(q)` is bounded. -/
theorem isBounded_limitShape (q : ℂ) : Bornology.IsBounded (limitShape q) := by
  by_cases hq : q = 0
  · rw [limitShape, if_pos hq]
    exact Metric.isBounded_ball
  · rw [limitShape, if_neg hq]
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_oval (‖q‖ / 2))
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖q‖ / 2 + R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hn : ‖q / (‖q‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.2 hq)
    calc ‖q / 2 + q / (‖q‖ : ℂ) * z‖ ≤ ‖q / 2‖ + ‖q / (‖q‖ : ℂ) * z‖ := norm_add_le _ _
      _ = ‖q‖ / 2 + ‖z‖ := by rw [norm_mul, hn, one_mul, norm_div]; simp
      _ ≤ ‖q‖ / 2 + R := by linarith [hR z hz]

/-! ### The potentials `w_a` and `U_q` -/

/-- `w_a(z) = 𝒢(z - a) + 𝒢(z + a) - 𝒢 1_{𝒪_a}(z)` (65beea4 lines 149-151), the potential of the two sources of mass one
at `±a` minus that of the uniform measure on `𝒪_a`. At the sources the book's value is `+∞` and the library's `𝒢(0) = 0`
gives a junk real number: statements about `w_a` stay away from `±a`. -/
noncomputable def potentialW (a : ℝ) (z : ℂ) : ℝ :=
  cGreen (z - a) + cGreen (z + a) - cPotential ((oval a).indicator fun _ => (1 : ℝ)) z

/-- `U_q(z) = 𝒢(z) + 𝒢(z - q) - 𝒢 1_{Ω(q)}(z)` (65beea4 lines 320-323), the same potential for the sources `0` and `q`.
Same convention at the sources as `potentialW`. -/
noncomputable def potentialU (q : ℂ) (z : ℂ) : ℝ :=
  cGreen z + cGreen (z - q) - cPotential ((limitShape q).indicator fun _ => (1 : ℝ)) z

/-- Sanity (`potentialU`): for `q = 0` both sources are at the origin and `U_0 = w_0`. -/
theorem potentialU_zero (z : ℂ) : potentialU 0 z = potentialW 0 z := by
  simp [potentialU, potentialW, limitShape_zero]

/-- Sanity (`potentialU`, 65beea4 line 325, "after rotation and translation"): for `q = 2a` real and positive,
`U_q(z) = w_a(z - a)` (the translation by `a`; no rotation is needed since `q/|q| = 1`). -/
theorem potentialU_two_mul {a : ℝ} (ha : 0 < a) (z : ℂ) : potentialU ((2 * a : ℝ) : ℂ) z = potentialW a (z - a) := by
  simp only [potentialU, potentialW, limitShape_two_mul ha, cPotential_apply]
  have e1 : z - ((2 * a : ℝ) : ℂ) = z - a - a := by push_cast; ring
  have e2 : z - (a : ℂ) + a = z := by ring
  rw [e1, e2, add_comm (cGreen z)]
  congr 1
  have himg : (fun z' : ℂ => (a : ℂ) + z') '' oval a = (fun z' : ℂ => -(a : ℂ) + z') ⁻¹' oval a := by
    rw [Set.image_add_left]
  calc ∫ w, cGreen (z - w) * ((fun z' : ℂ => (a : ℂ) + z') '' oval a).indicator (fun _ => (1 : ℝ)) w
      = ∫ w, cGreen (z - ((a : ℂ) + w)) * ((fun z' : ℂ => (a : ℂ) + z') '' oval a).indicator (fun _ => (1 : ℝ))
          ((a : ℂ) + w) :=
        (integral_add_left_eq_self (μ := (volume : Measure ℂ))
          (fun w => cGreen (z - w) * ((fun z' : ℂ => (a : ℂ) + z') '' oval a).indicator (fun _ => (1 : ℝ)) w)
          (a : ℂ)).symm
    _ = ∫ w, cGreen (z - a - w) * (oval a).indicator (fun _ => (1 : ℝ)) w := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        beta_reduce
        rw [show z - ((a : ℂ) + w) = z - a - w by ring, himg]
        have hiff : (a : ℂ) + w ∈ (fun z' : ℂ => -(a : ℂ) + z') ⁻¹' oval a ↔ w ∈ oval a := by
          simp only [Set.mem_preimage, neg_add_cancel_left]
        by_cases hw : w ∈ oval a
        · rw [Set.indicator_of_mem (hiff.2 hw), Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem (fun h => hw (hiff.1 h)), Set.indicator_of_notMem hw]

/-! ### Lattice sites, scaling and the cells `Q_y` -/

/-- The embedding `ℤ² ⊂ ℝ² = ℂ`, `y ↦ y₀ + i y₁`. -/
noncomputable def latticeToPlane (y : Fin 2 → ℤ) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

/-- Sanity (`latticeToPlane`): the modulus of the site is the library's Euclidean norm `|y|` of `y ∈ ℤ²`. -/
theorem norm_latticeToPlane (y : Fin 2 → ℤ) : ‖latticeToPlane y‖ = zdNorm y := by
  rw [Complex.norm_def, zdNorm, Complex.normSq_apply, Fin.sum_univ_two]
  simp [latticeToPlane, sq]

/-- `x/√n` for a site `x ∈ ℤ²` (65beea4 line 463, `U_{p_n}(x/√n)`, and line 421, `p_n = b_n/√n`). -/
noncomputable def scaledSite (n : ℕ) (x : Fin 2 → ℤ) : ℂ := latticeToPlane x / ((Real.sqrt n : ℝ) : ℂ)

/-- `p_n = b_n/√n` (65beea4 line 421). -/
noncomputable def pn (n : ℕ) (b : Fin 2 → ℤ) : ℂ := scaledSite n b

/-- The cell `Q_y = y + [-1/2, 1/2)²` of the site `y ∈ ℤ²` (65beea4 line 431), a subset of `ℝ² = ℂ`. -/
def cell (y : Fin 2 → ℤ) : Set ℂ :=
  {z | (z - latticeToPlane y).re ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∧ (z - latticeToPlane y).im ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)}

/-- Sanity (`cell`): the cell is the square `[y₀ - 1/2, y₀ + 1/2) × [y₁ - 1/2, y₁ + 1/2)`. -/
theorem mem_cell_iff (y : Fin 2 → ℤ) (z : ℂ) :
    z ∈ cell y ↔ z.re ∈ Set.Ico ((y 0 : ℝ) - 1 / 2) ((y 0 : ℝ) + 1 / 2) ∧
      z.im ∈ Set.Ico ((y 1 : ℝ) - 1 / 2) ((y 1 : ℝ) + 1 / 2) := by
  simp only [cell, Set.mem_setOf_eq, Set.mem_Ico, Complex.sub_re, Complex.sub_im, latticeToPlane, Complex.add_re,
    Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Sanity (`cell`): the cell has area one. -/
theorem volume_cell (y : Fin 2 → ℤ) : volume (cell y) = 1 := by
  have h : cell y = Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico ((y 0 : ℝ) - 1 / 2) ((y 0 : ℝ) + 1 / 2) ×ˢ Set.Ico ((y 1 : ℝ) - 1 / 2) ((y 1 : ℝ) + 1 / 2)) := by
    ext z
    rw [mem_cell_iff]
    rfl
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have e : ∀ c : ℝ, c + 1 / 2 - (c - 1 / 2) = 1 := fun c => by ring
  simp only [e, ENNReal.ofReal_one, mul_one]

/-- `μ_n(y) = |Q_y ∩ √n Ω(p_n)|` (65beea4 line 432), the area of the cell of `y` inside `√n Ω(p_n)`; `p_n = b_n/√n`,
so the dependence on `b_n ∈ ℤ²` is explicit. -/
noncomputable def cellArea (n : ℕ) (b : Fin 2 → ℤ) (y : Fin 2 → ℤ) : ℝ :=
  (volume (cell y ∩ (Real.sqrt n • limitShape (pn n b)))).toReal

/-- Sanity (`cellArea`, 65beea4 line 435): `0 ≤ μ_n ≤ 1`. -/
theorem cellArea_nonneg (n : ℕ) (b y : Fin 2 → ℤ) : 0 ≤ cellArea n b y := ENNReal.toReal_nonneg

/-- Sanity (`cellArea`, 65beea4 line 435): `μ_n(y) ≤ 1`, as the cell has area one. -/
theorem cellArea_le_one (n : ℕ) (b y : Fin 2 → ℤ) : cellArea n b y ≤ 1 := by
  have h1 : volume (cell y ∩ (Real.sqrt n • limitShape (pn n b))) ≤ 1 := volume_cell y ▸ measure_mono Set.inter_subset_left
  calc cellArea n b y = (volume (cell y ∩ (Real.sqrt n • limitShape (pn n b)))).toReal := rfl
    _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top h1
    _ = 1 := ENNReal.toReal_one

/-- Sanity (`cellArea`): only finitely many sites have `μ_n(y) ≠ 0` (the shape `Ω(p_n)` is bounded), so the sum over
`y ∈ ℤ²` in `F_n` is a finite sum. -/
theorem cellArea_support_finite (n : ℕ) (b : Fin 2 → ℤ) : (Function.support (cellArea n b)).Finite := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_limitShape (pn n b))
  set K : ℝ := Real.sqrt n * |R| + 1 with hK
  have key : ∀ y : Fin 2 → ℤ, cellArea n b y ≠ 0 → ∀ i : Fin 2, |(y i : ℝ)| ≤ K := by
    intro y hy i
    have hne : volume (cell y ∩ (Real.sqrt n • limitShape (pn n b))) ≠ 0 := fun h => hy (by simp [cellArea, h])
    obtain ⟨z, hz1, hz2⟩ := nonempty_of_measure_ne_zero hne
    obtain ⟨w, hw, rfl⟩ := hz2
    have hnorm : ‖Real.sqrt n • w‖ ≤ Real.sqrt n * |R| := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((hR w hw).trans (le_abs_self R)) (Real.sqrt_nonneg _)
    rw [mem_cell_iff] at hz1
    have hre := Complex.abs_re_le_norm (Real.sqrt n • w)
    have him := Complex.abs_im_le_norm (Real.sqrt n • w)
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [abs_le] at hre ⊢
      constructor <;> linarith [hz1.1.1, hz1.1.2]
    · simp only [Fin.mk_one]
      rw [abs_le] at him ⊢
      constructor <;> linarith [hz1.2.1, hz1.2.2]
  refine ((Set.Finite.pi (fun _ : Fin 2 => Set.finite_Icc (-⌈K⌉) ⌈K⌉)).subset ?_)
  intro y hy i _
  have h := key y hy i
  have h1 : (y i : ℝ) ≤ ⌈K⌉ := (abs_le.1 h).2.trans (Int.le_ceil K)
  have h2 : -(⌈K⌉ : ℝ) ≤ y i := by linarith [(abs_le.1 h).1, Int.le_ceil K]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

/-! ### The comparison function `F_n` -/

/-- `F_n(x) = n 𝒢(x) + n 𝒢(x - b_n) - ∑_y μ_n(y) 𝒢(x - y)` (65beea4 lines 436-439), the comparison function, with
`𝒢 = \dgreen = zdGreen 2` the Green function of `ℤ²` (minus the potential kernel). The sum over `y ∈ ℤ²` has finitely
many nonzero terms (`cellArea_support_finite`). -/
noncomputable def comparisonFun (n : ℕ) (b : Fin 2 → ℤ) (x : Fin 2 → ℤ) : ℝ :=
  n * zdGreen 2 x + n * zdGreen 2 (x - b) - ∑' y, cellArea n b y * zdGreen 2 (x - y)

/-- Sanity (`comparisonFun`): the sum over `y ∈ ℤ²` in `F_n` is the finite sum over any finite set of sites
containing the support of `μ_n`. -/
theorem comparisonFun_eq_sum (n : ℕ) (b x : Fin 2 → ℤ) (S : Finset (Fin 2 → ℤ))
    (hS : Function.support (cellArea n b) ⊆ S) :
    comparisonFun n b x = n * zdGreen 2 x + n * zdGreen 2 (x - b) - ∑ y ∈ S, cellArea n b y * zdGreen 2 (x - y) := by
  rw [comparisonFun, tsum_eq_sum (s := S)]
  intro y hy
  have : cellArea n b y = 0 := by
    by_contra h
    exact hy (hS (Function.mem_support.2 h))
  simp [this]

/-- Sanity (`comparisonFun`, 65beea4 line 441): `ΔF_n = μ_n - σ_n` with `σ_n = n δ_0 + n δ_{b_n}` (`Δ` the lattice
Laplacian `∑_{y ∼ x} (f(y) - f(x))`, and `Δ \dgreen = -δ_0`): this fixes the sign conventions of `F_n`. -/
theorem laplacian_comparisonFun (n : ℕ) (b x : Fin 2 → ℤ) :
    (zd 2).laplacian (comparisonFun n b) x =
      cellArea n b x - (n * (if x = 0 then 1 else 0) + n * (if x = b then 1 else 0)) := by
  classical
  set K : Finset (Fin 2 → ℤ) := (cellArea_support_finite n b).toFinset ∪ {0, b} with hK
  set ν : (Fin 2 → ℤ) → ℝ := fun v => (n * (if v = 0 then 1 else 0) + n * (if v = b then 1 else 0)) - cellArea n b v
    with hν
  have h0 : (0 : Fin 2 → ℤ) ∈ K := by simp [hK]
  have hb : b ∈ K := by simp [hK]
  have hsupp : Function.support (cellArea n b) ⊆ (K : Set (Fin 2 → ℤ)) := by
    intro y hy
    simp only [hK, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inl hy
  have hF : comparisonFun n b = fun z => ∑ v ∈ K, ν v * zdGreen 2 (z - v) := by
    funext z
    rw [comparisonFun_eq_sum n b z K hsupp]
    simp only [hν, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc]
    have e1 : ∑ v ∈ K, (n : ℝ) * ((if v = 0 then (1 : ℝ) else 0) * zdGreen 2 (z - v)) = n * zdGreen 2 z := by
      simp [Finset.sum_ite_eq', h0]
    have e2 : ∑ v ∈ K, (n : ℝ) * ((if v = b then (1 : ℝ) else 0) * zdGreen 2 (z - v)) = n * zdGreen 2 (z - b) := by
      simp [Finset.sum_ite_eq', hb]
    rw [e1, e2]
  rw [hF, ExternalHarmonicMeasure.laplacian_sum_shift]
  have hl : ∀ v : Fin 2 → ℤ, (zd 2).laplacian (zdGreen 2) (x - v) = -(if x = v then 1 else 0) := by
    intro v
    rw [KilledGreen.laplacian_zdGreen_all le_rfl]
    by_cases h : x = v
    · simp [h]
    · have : x - v ≠ 0 := sub_ne_zero.2 h
      simp [h, this]
  simp only [hl, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq]
  by_cases hx : x ∈ K
  · rw [if_pos hx]
    simp only [hν]
    by_cases h1 : x = 0 <;> by_cases h2 : x = b <;> simp [h1, h2]
  · rw [if_neg hx]
    have hμ : cellArea n b x = 0 := by
      by_contra h
      exact hx (by simpa using hsupp (Function.mem_support.2 h))
    have hx0 : x ≠ 0 := fun h => hx (h ▸ h0)
    have hxb : x ≠ b := fun h => hx (h ▸ hb)
    simp [hμ, hx0, hxb]

end LaplacianGrowth.MultipleSources

/-! Moved from `MultipleSources/DomainContinuity.lean` (shared by several modules). -/

namespace LaplacianGrowth.MultipleSources.DomainContinuity

noncomputable section

open MeasureTheory Filter Topology Set Metric
open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources

/-- FILL (used at lines 405-406 for the distributional Laplacian of `𝒢1_{Ω(q)}`): `𝒪_a` is measurable. For `a < r₀` it is
`{0}` together with the open set where the left side of `eq:ms-quartic` is negative (`mem_oval_iff_of_lt`, `zero_mem_oval`);
for `a ≥ r₀` it is a union of two disks. -/
theorem measurableSet_oval (a : ℝ) : MeasurableSet (oval a) := by
  by_cases h : a < r₀
  · have e : oval a = {0} ∪ {z : ℂ | (z.re ^ 2 + z.im ^ 2) ^ 2 <
        2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2)} := by
      ext z
      rcases eq_or_ne z 0 with rfl | hz
      · simp [zero_mem_oval h]
      · simp [hz, mem_oval_iff_of_lt h hz]
    rw [e]
    refine (measurableSet_singleton 0).union (IsOpen.measurableSet ?_)
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · rw [oval_of_le (not_lt.1 h)]
    exact measurableSet_ball.union measurableSet_ball

end

end LaplacianGrowth.MultipleSources.DomainContinuity

/-! Moved from `MultipleSources/RotorLimit.lean` (shared by several modules). -/

namespace LaplacianGrowth.MultipleSources.RotorLimit

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open LaplacianGrowth

/-- FILL (line 773): `closure Ω(p)_ε` is compact, as `Ω(p)` is bounded. -/
theorem isCompact_closure_innerNbhd (p : ℂ) (ε : ℝ) : IsCompact (closure (innerNbhd (limitShape p) ε)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((isBounded_limitShape p).subset (innerNbhd_subset _ _)).closure

end

end LaplacianGrowth.MultipleSources.RotorLimit
