import LaplacianGrowth.Continuum.Brownian.HittingPath
import LaplacianGrowth.Continuum.Brownian.StrongMarkovFinite
import LaplacianGrowth.Continuum.Brownian.Recurrence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The hitting probabilities `h_x(E) = P_x{τ_E ≤ τ_r}` as a function of the starting point

The chapter on continuous potential theory (pin 65beea4, `chapter-continuous-potential-theory.tex`) defines, before
`l.reflection`: "For `r > 0`, a compact set `E ⊂ {|z| ≥ r}` and a point `x` with `|x| ≥ r`, let
`h_x(E) := P_x{τ_E ≤ τ_r}` be the probability that Brownian motion from `x` meets `E` by the time it reaches `C_r`"
(line 1738). The proofs of `l.reflection` and of `t.beurling-projection` use `h_x(E)` as a function of `x`, integrate
it against the law of `Z` at a hitting time "by the strong Markov property" (lines 1787-1790, 1795-1799, 1827-1828,
1948-1951, 1954-1964), and use that reflection in the real axis and rotations about the origin preserve it (lines
1741-1742, 1779-1783). The book does not define `P_x` as a family of laws indexed by the starting point, and does not
discuss measurability in `x`: every result of this file is a FILL for those lines, except the definition `hitProb`,
which is marked DIFFERENCE OF FORM (E-061).

* `brownianLaw`: the law, on the space of paths `ℝ≥0 → ℂ` with the product σ-algebra, of the path of a planar Brownian
  motion from `0`. `map_sub_start_eq_brownianLaw`, `map_path_eq_map_brownianLaw`: every planar Brownian motion from `z`
  with measurable values has the law of `z + w`, `w` of law `brownianLaw`. The set of continuous paths is not
  measurable for the product σ-algebra, so "almost surely continuous" is stated in the form
  `ae_brownianLaw_of_continuous`: a measurable property that holds for every continuous path from `0` holds
  `brownianLaw`-almost surely.
* `hitProb r E x`: the book's `h_x(E)`. `measure_hittingAfter_le_sphere`, `measure_hittingAfter_sphere_lt`: it is
  `P{τ_E ≤ τ_r}` for every planar Brownian motion from `x` with measurable values and continuous paths, and
  `P{τ_r < τ_E} = 1 - h_x(E)`. `measurable_hitProb`, `hitProb_le_one`, `hitProb_mono`, `hitProb_of_mem`,
  `hitProb_of_norm_eq`, `hitProb_conj`, `hitProb_rotate`.
* `measure_inter_restart_mem`, `measure_inter_restart_hittingAfter`: the strong Markov property at a stopping time, with
  the law of the restarted path written through `brownianLaw` and the position at the stopping time.
* `setLIntegral_hitProb_le_measure`, `measure_eq_setLIntegral_hitProb`, `setLIntegral_hitProb_le_hitProb`,
  `hitProb_eq_setLIntegral`, `hitProb_eq_lintegral`: the forms of the strong Markov property at a hitting time `τ_F`
  that the book uses for `h_x(E)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z x : ℂ} {E F G : Set ℂ} {r : ℝ}

/-! ### The law of planar Brownian motion from `0` on the space of paths -/

/-- FILL (for `P_x` in "`h_x(E) := P_x{τ_E ≤ τ_r}`", line 1738 of the chapter on continuous potential theory, pin
65beea4): there is a measure on the space of paths that is the law of the path of a planar Brownian motion from `0`
with measurable values and continuous paths. From `exists_isPlanarBrownian`. -/
theorem exists_brownianLaw :
    ∃ μ : Measure (ℝ≥0 → ℂ), ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Z : ℝ≥0 → Ω → ℂ),
      @IsProbabilityMeasure Ω mΩ P ∧ @IsPlanarBrownian Ω mΩ P Z 0 ∧ (∀ t, @Measurable Ω ℂ mΩ _ (Z t)) ∧
        (∀ ω, Continuous fun t => Z t ω) ∧ μ = @Measure.map Ω (ℝ≥0 → ℂ) mΩ _ (fun ω t => Z t ω) P := by
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hc⟩ := exists_isPlanarBrownian 0
  exact ⟨_, Ω, mΩ, P, Z, hP, hZ, hm, hc, rfl⟩

/-- FILL (for `P_x` in "`h_x(E) := P_x{τ_E ≤ τ_r}`", line 1738 of the chapter on continuous potential theory, pin
65beea4; the book does not define `P_x` as a family of laws): the law, on the space of paths `ℝ≥0 → ℂ` with the product
σ-algebra, of the path of a planar Brownian motion from `0`. It does not depend on the motion
(`brownianLaw_eq_map`). The law of the motion from `x` is the image of `brownianLaw` under `w ↦ x + w`
(`map_path_eq_map_brownianLaw`). -/
def brownianLaw : Measure (ℝ≥0 → ℂ) :=
  exists_brownianLaw.choose

/-- FILL (line 1738, uniqueness of the law): `brownianLaw` is the law of the path of every planar Brownian motion from
`0` with measurable values. From `IsPlanarBrownian.map_path_eq`. -/
theorem brownianLaw_eq_map (hZ : IsPlanarBrownian P Z 0) (hm : ∀ t, Measurable (Z t)) :
    brownianLaw = P.map (fun ω t => Z t ω) := by
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, -, hZ₀, hm₀, -, e⟩ := exists_brownianLaw.choose_spec
  unfold brownianLaw
  rw [e]
  exact hZ₀.map_path_eq hZ hm₀ hm

/-- FILL (line 1738): `brownianLaw` is a probability measure. -/
instance isProbabilityMeasure_brownianLaw : IsProbabilityMeasure brownianLaw := by
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, hP, hZ₀, hm₀, -⟩ := exists_isPlanarBrownian 0
  rw [brownianLaw_eq_map hZ₀ hm₀]
  exact Measure.isProbabilityMeasure_map (measurable_pi_lambda _ hm₀).aemeasurable

/-- FILL (line 1738): for every planar Brownian motion `Z` from `z` with measurable values, the centred path
`Z_· - Z_0` has the law `brownianLaw`. From `IsPlanarBrownian.sub_start`. -/
theorem map_sub_start_eq_brownianLaw (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) :
    P.map (fun ω t => Z t ω - Z 0 ω) = brownianLaw :=
  (brownianLaw_eq_map hZ.sub_start fun t => (hm t).sub (hm 0)).symm

/-- FILL (measurability): the translation `w ↦ z + w` of paths is measurable for the product σ-algebra. -/
theorem measurable_add_path (z : ℂ) : Measurable fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => z + w t :=
  measurable_pi_lambda _ fun t => measurable_const.add (measurable_pi_apply t)

/-- FILL (measurability): the map `(y, w) ↦ y + w` from pairs (point, path) to paths is measurable. -/
theorem measurable_add_path_prod : Measurable fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t :=
  measurable_pi_lambda _ fun t => measurable_fst.add ((measurable_pi_apply t).comp measurable_snd)

/-- FILL (for `P_x` in "`h_x(E) := P_x{τ_E ≤ τ_r}`", line 1738 of the chapter on continuous potential theory, pin
65beea4): the law of the path of every planar Brownian motion from `z` with measurable values is the image of
`brownianLaw` under the translation `w ↦ z + w`. Almost surely `Z_0 = z`, so the path is `z` plus the centred path. -/
theorem map_path_eq_map_brownianLaw (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t)) :
    P.map (fun ω t => Z t ω) = brownianLaw.map (fun w t => z + w t) := by
  have hX : Measurable fun ω (t : ℝ≥0) => Z t ω - Z 0 ω := measurable_pi_lambda _ fun t => (hm t).sub (hm 0)
  rw [← map_sub_start_eq_brownianLaw hZ hm, Measure.map_map (measurable_add_path z) hX]
  refine Measure.map_congr ?_
  filter_upwards [hZ.ae_eval_zero] with ω hω
  funext t
  show Z t ω = z + (Z t ω - Z 0 ω)
  rw [hω]
  ring

/-- FILL (for `P_x` in "`h_x(E) := P_x{τ_E ≤ τ_r}`", line 1738 of the chapter on continuous potential theory, pin
65beea4): for every planar Brownian motion `Z` from `z` with measurable values and every measurable set `Γ` of paths,
the probability that the path of `Z` is in `Γ` is the `brownianLaw`-measure of the paths `w` with `z + w ∈ Γ`. -/
theorem measure_path_mem_eq_brownianLaw (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    P {ω | (fun t => Z t ω) ∈ Γ} = brownianLaw {w | (fun t => z + w t) ∈ Γ} := by
  have h : P.map (fun ω t => Z t ω) Γ = brownianLaw.map (fun w t => z + w t) Γ := by
    rw [map_path_eq_map_brownianLaw hZ hm]
  rw [Measure.map_apply (measurable_pi_lambda _ hm) hΓ, Measure.map_apply (measurable_add_path z) hΓ] at h
  exact h

/-- FILL (for `E_x` in the expectations of lines 1790, 1799 and 1828 of the chapter on continuous potential theory, pin
65beea4: the expectation of a function of the path depends only on the starting point): for every planar Brownian
motion `Z` from `z` with measurable values and every measurable function `Φ ≥ 0` of the path, the expectation of
`Φ(Z)` is the `brownianLaw`-integral of `Φ(z + w)`. -/
theorem lintegral_path_eq_brownianLaw (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    {Φ : (ℝ≥0 → ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun t => Z t ω) ∂P = ∫⁻ w, Φ (fun t => z + w t) ∂brownianLaw := by
  have hp : Measurable fun (ω : Ω) (t : ℝ≥0) => Z t ω := measurable_pi_lambda _ hm
  have h1 : ∫⁻ ω, Φ (fun t => Z t ω) ∂P = ∫⁻ w, Φ w ∂(P.map fun (ω : Ω) (t : ℝ≥0) => Z t ω) :=
    (lintegral_map hΦ hp).symm
  have h2 : ∫⁻ w, Φ w ∂(brownianLaw.map fun (w : ℝ≥0 → ℂ) (t : ℝ≥0) => z + w t) =
      ∫⁻ w, Φ (fun t => z + w t) ∂brownianLaw := lintegral_map hΦ (measurable_add_path z)
  rw [h1, map_path_eq_map_brownianLaw hZ hm, h2]

/-- FILL (line 1441, "`Z` is planar Brownian motion": the paths are continuous and start at the starting point; the
set of continuous paths is not measurable for the product σ-algebra, so this is the usable form of "`brownianLaw` is
carried by the continuous paths from `0`"): a property of paths that defines a measurable set and holds for every
continuous path `w` with `w 0 = 0` holds `brownianLaw`-almost surely. -/
theorem ae_brownianLaw_of_continuous {p : (ℝ≥0 → ℂ) → Prop} (hp : MeasurableSet {w | p w})
    (h : ∀ w : ℝ≥0 → ℂ, Continuous w → w 0 = 0 → p w) : ∀ᵐ w ∂brownianLaw, p w := by
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, -, hZ₀, hm₀, hc₀⟩ := exists_isPlanarBrownian 0
  have hX : Measurable fun ω (t : ℝ≥0) => Z₀ t ω - Z₀ 0 ω :=
    measurable_pi_lambda _ fun t => (hm₀ t).sub (hm₀ 0)
  rw [← map_sub_start_eq_brownianLaw hZ₀ hm₀, ae_map_iff hX.aemeasurable hp]
  exact Filter.Eventually.of_forall fun ω => h _ ((hc₀ ω).sub continuous_const) (sub_self _)

/-- FILL (line 1441): two measurable sets of paths that contain the same continuous paths from `0` have the same
`brownianLaw`-measure. -/
theorem brownianLaw_congr_of_continuous {A B : Set (ℝ≥0 → ℂ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ w : ℝ≥0 → ℂ, Continuous w → w 0 = 0 → (w ∈ A ↔ w ∈ B)) : brownianLaw A = brownianLaw B :=
  measure_congr (Filter.eventuallyEq_set.2 (ae_brownianLaw_of_continuous (p := fun w => w ∈ A ↔ w ∈ B)
    (MeasurableSet.iff (p := fun w => w ∈ A) (q := fun w => w ∈ B) hA hB) h))

/-- FILL (line 1441): a measurable set of paths that contains every continuous path from `0` has
`brownianLaw`-measure `1`. -/
theorem brownianLaw_eq_one_of_continuous {A : Set (ℝ≥0 → ℂ)} (hA : MeasurableSet A)
    (h : ∀ w : ℝ≥0 → ℂ, Continuous w → w 0 = 0 → w ∈ A) : brownianLaw A = 1 :=
  (mem_ae_iff_prob_eq_one hA).1 (ae_brownianLaw_of_continuous (p := fun w => w ∈ A) hA h)

/-- FILL (line 1441): a measurable set of paths that contains no continuous path from `0` has
`brownianLaw`-measure `0`. -/
theorem brownianLaw_eq_zero_of_continuous {A : Set (ℝ≥0 → ℂ)} (hA : MeasurableSet A)
    (h : ∀ w : ℝ≥0 → ℂ, Continuous w → w 0 = 0 → w ∉ A) : brownianLaw A = 0 := by
  rw [brownianLaw_congr_of_continuous hA MeasurableSet.empty fun w hw h0 =>
    ⟨fun hA' => absurd hA' (h w hw h0), fun hB' => False.elim hB'⟩]
  exact measure_empty

/-- FILL (line 1441, the motion from `0` starts at `0`): `brownianLaw` gives measure `1` to the paths `w` with
`w 0 = 0`. -/
theorem brownianLaw_eval_zero : brownianLaw {w : ℝ≥0 → ℂ | w 0 = 0} = 1 := by
  have hm : MeasurableSet ((fun w : ℝ≥0 → ℂ => w 0) ⁻¹' {0}) :=
    (measurableSet_singleton (0 : ℂ)).preimage (measurable_pi_apply (0 : ℝ≥0))
  exact brownianLaw_eq_one_of_continuous hm fun _ _ h0 => h0

/-- FILL (measurability in the starting point, not discussed in the book; line 1738): for a measurable set `Γ` of
paths, the probability that the motion from `y` is in `Γ` is a measurable function of `y`. -/
theorem measurable_brownianLaw_add {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    Measurable fun y : ℂ => brownianLaw {w | (fun t => y + w t) ∈ Γ} :=
  measurable_measure_prodMk_left (ν := brownianLaw) (measurable_add_path_prod hΓ)

/-! ### The hitting probability `h_x(E)` -/

/-- DIFFERENCE OF FORM (E-061): the book has no object P_x: it speaks of "Brownian
motion started at x" for any such Z. A number h_x(E) needs one law; the law of the path of x + (motion from 0) is that
law, and `measure_hittingAfter_le_sphere` proves it equals P{τ_E ≤ τ_r} for EVERY planar Brownian motion from x in the
class (closed E; the book's E is compact), which is the book's reading. No printed proof step is changed.

The definition, line 1738 of the chapter on continuous potential theory, pin 65beea4, in the form of E-061: "let
`h_x(E) := P_x{τ_E ≤ τ_r}` be the probability that Brownian motion from `x` meets `E` by the time it reaches `C_r`".
Here `P_x` is the image of `brownianLaw` under `w ↦ x + w`, and `τ_E`, `τ_r` are the hitting times `pathHit` of `E` and
of the circle `C_r = Metric.sphere 0 r` by the path. For closed `E` it is `P{τ_E ≤ τ_r}` for every planar Brownian
motion from `x` with measurable values and continuous paths (`measure_hittingAfter_le_sphere`). -/
def hitProb (r : ℝ) (E : Set ℂ) (x : ℂ) : ℝ≥0∞ :=
  brownianLaw {w | pathHit E (fun t => x + w t) ≤ pathHit (Metric.sphere 0 r) (fun t => x + w t)}

/-- FILL (line 1738 of the chapter on continuous potential theory, pin 65beea4, "`h_x(E) := P_x{τ_E ≤ τ_r}`"): for
every planar Brownian motion `Z` from `x` with measurable values and continuous paths and every closed set `E`, the
probability of `{τ_E ≤ τ_r}` is `hitProb r E x`. -/
theorem measure_hittingAfter_le_sphere (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hE : IsClosed E) (r : ℝ) :
    P {ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} = hitProb r E x := by
  rw [setOf_hittingAfter_le hc hE Metric.isClosed_sphere]
  exact measure_path_mem_eq_brownianLaw hZ hm (measurableSet_pathHit_le E (Metric.sphere 0 r))

/-- FILL for line 1926 of the chapter on continuous potential theory, pin 65beea4
("`P_a{τ_r < τ_E} = 1 - h_a(E)`"): for every planar Brownian motion `Z` from `x` with measurable values and continuous
paths and every closed set `E`, the probability of `{τ_r < τ_E}` is `1 - hitProb r E x`. The event is the complement
of `{τ_E ≤ τ_r}`. -/
theorem measure_hittingAfter_sphere_lt (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hE : IsClosed E) (r : ℝ) :
    P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z E 0 ω} = 1 - hitProb r E x := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  have e : {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z E 0 ω} =
      {ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [e, prob_compl_eq_one_sub (measurableSet_hittingAfter_le hm hc hE Metric.isClosed_sphere),
    measure_hittingAfter_le_sphere hZ hm hc hE r]

/-- FILL (measurability in the starting point, not discussed in the book; needed for the integrals of `h_y(E)` in
lines 1790, 1799, 1951, 1964 of the chapter on continuous potential theory, pin 65beea4): `x ↦ h_x(E)` is
measurable. -/
theorem measurable_hitProb (r : ℝ) (E : Set ℂ) : Measurable (hitProb r E) :=
  measurable_brownianLaw_add (measurableSet_pathHit_le E (Metric.sphere 0 r))

/-- FILL for line 1802 of the chapter on continuous potential theory, pin 65beea4 ("all the probabilities `h_w(K)` are
at most `1`"). -/
theorem hitProb_le_one (r : ℝ) (E : Set ℂ) (x : ℂ) : hitProb r E x ≤ 1 := by
  unfold hitProb
  exact prob_le_one

/-- FILL for lines 1925-1926 of the chapter on continuous potential theory, pin 65beea4 ("The probability `h_x(E)` ...
is increasing in `E`"): if `E ⊆ E'` then `h_x(E) ≤ h_x(E')`. From `pathHit_anti`. -/
theorem hitProb_mono {E E' : Set ℂ} (h : E ⊆ E') (r : ℝ) (x : ℂ) : hitProb r E x ≤ hitProb r E' x := by
  unfold hitProb
  refine measure_mono fun w hw => ?_
  have hw' : pathHit E (fun t => x + w t) ≤ pathHit (Metric.sphere 0 r) (fun t => x + w t) := hw
  exact (pathHit_anti h fun t => x + w t).trans hw'

/-- FILL (lines 1441-1442): a continuous path that starts in the closed set `F` has hitting time `0` of `F`. -/
theorem pathHit_eq_zero {u : ℝ≥0 → ℂ} (hF : IsClosed F) (hu : Continuous u) (h0 : u 0 ∈ F) : pathHit F u = 0 := by
  have h := pathHit_le_of_mem hF hu h0
  rw [ENNReal.coe_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-- FILL for lines 1784-1785 and 1793 of the chapter on continuous potential theory, pin 65beea4 ("The point `z` lies
in `K̃` ... so `h_z(K̃) = 1`"; "from that point `K` is hit at time `0`"): `h_x(E) = 1` for `x` in the closed set
`E`. -/
theorem hitProb_of_mem (hE : IsClosed E) (r : ℝ) (hx : x ∈ E) : hitProb r E x = 1 := by
  unfold hitProb
  refine brownianLaw_eq_one_of_continuous
    ((measurable_add_path x) (measurableSet_pathHit_le E (Metric.sphere 0 r))) fun w hw h0 => ?_
  show pathHit E (fun t => x + w t) ≤ pathHit (Metric.sphere 0 r) (fun t => x + w t)
  have hu : Continuous fun t => x + w t := continuous_const.add hw
  have hmem : (fun t => x + w t) 0 ∈ E := by
    show x + w 0 ∈ E
    rw [h0, add_zero]
    exact hx
  rw [pathHit_eq_zero hE hu hmem]
  exact zero_le

/-- FILL for line 1767 of the chapter on continuous potential theory, pin 65beea4 ("Note that `h_z(K) = 1_K(z)` ...
for `z ∈ C_r`"): for `x` on the circle `C_r` and `E` closed, `h_x(E)` is `1` if `x ∈ E` and `0` otherwise. From a
point of the circle `τ_r = 0`, so `τ_E ≤ τ_r` only if the path starts in `E`. -/
theorem hitProb_of_norm_eq (hE : IsClosed E) (hx : ‖x‖ = r) :
    hitProb r E x = E.indicator (1 : ℂ → ℝ≥0∞) x := by
  by_cases hxE : x ∈ E
  · rw [Set.indicator_of_mem hxE, Pi.one_apply, hitProb_of_mem hE r hxE]
  · rw [Set.indicator_of_notMem hxE]
    unfold hitProb
    refine brownianLaw_eq_zero_of_continuous
      ((measurable_add_path x) (measurableSet_pathHit_le E (Metric.sphere 0 r))) fun w hw h0 hle => ?_
    have hu : Continuous fun t => x + w t := continuous_const.add hw
    have hle' : pathHit E (fun t => x + w t) ≤ pathHit (Metric.sphere 0 r) (fun t => x + w t) := hle
    have hmem : (fun t => x + w t) 0 ∈ Metric.sphere (0 : ℂ) r := by
      show x + w 0 ∈ Metric.sphere (0 : ℂ) r
      rw [h0, add_zero]
      exact mem_sphere_zero_iff_norm.2 hx
    rw [pathHit_eq_zero Metric.isClosed_sphere hu hmem] at hle'
    have hle0 : pathHit E (fun t => x + w t) ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_zero]
      exact hle'
    obtain ⟨s, hs, hsE⟩ := (pathHit_le_iff hE hu 0).1 hle0
    have hs0 : s = 0 := le_antisymm hs zero_le
    rw [hs0] at hsE
    have hxE' : x + w 0 ∈ E := hsE
    rw [h0, add_zero] at hxE'
    exact hxE hxE'

/-- The circle `C_r` about the origin is mapped onto itself by the reflection `z ↦ z̄`. -/
theorem conj_image_sphere (r : ℝ) : (starRingEnd ℂ) '' Metric.sphere (0 : ℂ) r = Metric.sphere (0 : ℂ) r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu ⊢
    rw [Complex.norm_conj]
    exact hu
  · intro hy
    rw [mem_sphere_zero_iff_norm] at hy
    refine ⟨(starRingEnd ℂ) y, ?_, Complex.conj_conj y⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
    exact hy

/-- The circle `C_r` about the origin is mapped onto itself by the rotation `z ↦ c z`, `|c| = 1`. -/
theorem mul_image_sphere {c : ℂ} (hc : ‖c‖ = 1) (r : ℝ) :
    (fun y : ℂ => c * y) '' Metric.sphere (0 : ℂ) r = Metric.sphere (0 : ℂ) r := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu ⊢
    show ‖c * u‖ = r
    rw [norm_mul, hc, one_mul]
    exact hu
  · intro hy
    rw [mem_sphere_zero_iff_norm] at hy
    refine ⟨c⁻¹ * y, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hc, inv_one, one_mul]
      exact hy
    · show c * (c⁻¹ * y) = y
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

/-- FILL for lines 1779-1782 of the chapter on continuous potential theory, pin 65beea4 ("reflection across the real
axis maps Brownian motion from `z` to Brownian motion from `z̄` ... and fixes ... `C_r`"), applied to `h`: for a closed
set `E`, `h_{x̄}(Ē) = h_x(E)`, where `Ē` is the reflected set. -/
theorem hitProb_conj (hE : IsClosed E) (r : ℝ) (x : ℂ) :
    hitProb r ((starRingEnd ℂ) '' E) ((starRingEnd ℂ) x) = hitProb r E x := by
  obtain ⟨Ω₁, mΩ₁, P₁, Z₁, -, hZ₁, hm₁, hc₁⟩ := exists_isPlanarBrownian x
  obtain ⟨Ω₂, mΩ₂, P₂, Z₂, -, hZ₂, hm₂, hc₂⟩ := exists_isPlanarBrownian ((starRingEnd ℂ) x)
  have h := measure_hittingAfter_le_conj (G := Metric.sphere 0 r) hZ₁ hZ₂ hm₁ hm₂ hc₁ hc₂ hE
    Metric.isClosed_sphere
  rw [conj_image_sphere, measure_hittingAfter_le_sphere hZ₁ hm₁ hc₁ hE r,
    measure_hittingAfter_le_sphere hZ₂ hm₂ hc₂ (isClosed_conj_image hE) r] at h
  exact h.symm

/-- FILL for lines 1741-1742 of the chapter on continuous potential theory, pin 65beea4 ("Since every circle centered at
the origin is symmetric across every line through the origin, the case of reflection across a general line through the
origin follows by a rotation"), applied to `h`: for `|c| = 1` and a closed set `E`, `h_{cx}(cE) = h_x(E)`. -/
theorem hitProb_rotate {c : ℂ} (hcn : ‖c‖ = 1) (hE : IsClosed E) (r : ℝ) (x : ℂ) :
    hitProb r ((fun y => c * y) '' E) (c * x) = hitProb r E x := by
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  obtain ⟨Ω₁, mΩ₁, P₁, Z₁, -, hZ₁, hm₁, hc₁⟩ := exists_isPlanarBrownian x
  obtain ⟨Ω₂, mΩ₂, P₂, Z₂, -, hZ₂, hm₂, hc₂⟩ := exists_isPlanarBrownian (c * x)
  have h := measure_hittingAfter_le_rotate (G := Metric.sphere 0 r) hcn hZ₁ hZ₂ hm₁ hm₂ hc₁ hc₂ hE
    Metric.isClosed_sphere
  rw [mul_image_sphere hcn, measure_hittingAfter_le_sphere hZ₁ hm₁ hc₁ hE r,
    measure_hittingAfter_le_sphere hZ₂ hm₂ hc₂ (isClosed_mul_image hc0 hE) r] at h
  exact h.symm

/-! ### The strong Markov property at a stopping time, through `brownianLaw` -/

/-- STRONG MARKOV PROPERTY at a stopping time, with the law of the restarted path written through the position at the
stopping time (FILL for "by the strong Markov property", lines 1787, 1795, 1827, 1948-1949, 1954-1955 of the chapter on
continuous potential theory, pin 65beea4; the book takes the property as known). Let `Z` be a planar Brownian motion
from `z` with measurable values and continuous paths, `τ` a stopping time of its natural filtration, `A` an event of the
past at `τ` and `Γ` a measurable set of paths. Then the probability of `A ∩ {τ < ∞} ∩ {Z_{τ+·} ∈ Γ}` is the integral
over `A ∩ {τ < ∞}` of `P_{Z_τ}(Γ)`, where `P_y(Γ) = brownianLaw {w | y + w ∈ Γ}`.
From `IsPlanarBrownian.map_prod_restart_lt_top` (the pair (`Z_τ`, `Z_{τ+·} - Z_τ`) has a product law on
`A ∩ {τ < ∞}`) applied to the set of pairs `(y, w)` with `y + w ∈ Γ`. -/
theorem measure_inter_restart_mem (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (Filtration.natural Z hm) τ)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    P (A ∩ {ω | τ ω < ⊤} ∩ {ω | (fun t => Z ((τ ω).toNNReal + t) ω) ∈ Γ}) =
      ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, brownianLaw {w | (fun t => Z (τ ω).toNNReal ω + w t) ∈ Γ} ∂P := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  obtain ⟨Y, hY⟩ : ∃ Y : Ω → ℂ, Y = Set.indicator {ω | τ ω < ⊤} fun ω => Z (τ ω).toNNReal ω := ⟨_, rfl⟩
  have hYeq : ∀ ω, τ ω < ⊤ → Y ω = Z (τ ω).toNNReal ω := fun ω h => by
    rw [hY]
    exact Set.indicator_of_mem (s := {ω | τ ω < ⊤}) h _
  have hYp : Measurable[hτ.measurableSpace] Y := by
    rw [hY]
    exact measurable_indicator_stoppedAt hm hc hτ
  have hYm : Measurable Y := hYp.mono hτ.measurableSpace_le le_rfl
  have hG : MeasurableSet ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ) :=
    measurable_add_path_prod hΓ
  have hfin : MeasurableSet[hτ.measurableSpace] {ω | τ ω < ⊤} := hτ.measurable measurableSet_Iio
  have hS : MeasurableSet (A ∩ {ω | τ ω < ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter (hτ.measurableSpace_le _ hfin)
  have hW : Measurable fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω) :=
    hYm.prodMk (measurable_restart_toNNReal hm hc hτ)
  have hpath : ∀ ω, τ ω < ⊤ →
      (fun t : ℝ≥0 => Y ω + (Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) =
        fun t => Z ((τ ω).toNNReal + t) ω := fun ω h => by
    funext t
    rw [hYeq ω h]
    ring
  have hset : A ∩ {ω | τ ω < ⊤} ∩ {ω | (fun t => Z ((τ ω).toNNReal + t) ω) ∈ Γ} =
      (fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ⁻¹'
        ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ) ∩ (A ∩ {ω | τ ω < ⊤}) := by
    ext ω
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h1, h2⟩
      show (fun t : ℝ≥0 => Y ω + (Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∈ Γ
      rw [hpath ω h2]
      exact h3
    · rintro ⟨h3, h1, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h3' : (fun t : ℝ≥0 => Y ω + (Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω)) ∈ Γ := h3
      rw [hpath ω h2] at h3'
      exact h3'
  calc P (A ∩ {ω | τ ω < ⊤} ∩ {ω | (fun t => Z ((τ ω).toNNReal + t) ω) ∈ Γ})
      = Measure.map (fun ω => (Y ω, fun t : ℝ≥0 => Z ((τ ω).toNNReal + t) ω - Z (τ ω).toNNReal ω))
          (P.restrict (A ∩ {ω | τ ω < ⊤})) ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ) := by
        rw [Measure.map_apply hW hG, Measure.restrict_apply (hW hG), hset]
    _ = ((Measure.map Y (P.restrict (A ∩ {ω | τ ω < ⊤}))).prod brownianLaw)
          ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ) := by
        rw [hZ.map_prod_restart_lt_top hm hc hτ hYp hA,
          map_sub_start_eq_brownianLaw hZ fun t => (hm t).measurable]
    _ = ∫⁻ y, brownianLaw (Prod.mk y ⁻¹' ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ))
          ∂(Measure.map Y (P.restrict (A ∩ {ω | τ ω < ⊤}))) := Measure.prod_apply hG
    _ = ∫⁻ ω in A ∩ {ω | τ ω < ⊤},
          brownianLaw (Prod.mk (Y ω) ⁻¹' ((fun (p : ℂ × (ℝ≥0 → ℂ)) (t : ℝ≥0) => p.1 + p.2 t) ⁻¹' Γ)) ∂P :=
        lintegral_map (measurable_measure_prodMk_left hG) hYm
    _ = ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, brownianLaw {w | (fun t => Z (τ ω).toNNReal ω + w t) ∈ Γ} ∂P := by
        refine setLIntegral_congr_fun hS fun ω hω => ?_
        show brownianLaw {w : ℝ≥0 → ℂ | (fun t => Y ω + w t) ∈ Γ} =
          brownianLaw {w : ℝ≥0 → ℂ | (fun t => Z (τ ω).toNNReal ω + w t) ∈ Γ}
        rw [hYeq ω hω.2]

/-- STRONG MARKOV PROPERTY at the hitting time `τ_F` of a closed set (FILL for "by the strong Markov property", lines
1787, 1795, 1827, 1948-1949, 1954-1955 of the chapter on continuous potential theory, pin 65beea4). Let `Z` be a planar
Brownian motion from `z` with measurable values and continuous paths, `F` closed, `A` an event of the past at `τ_F` and
`Γ` a measurable set of paths. Then the probability of `A ∩ {τ_F < ∞} ∩ {Z_{τ_F+·} ∈ Γ}` is the integral over
`A ∩ {τ_F < ∞}` of `P_{Z_{τ_F}}(Γ)`, where `P_y(Γ) = brownianLaw {w | y + w ∈ Γ}`. This is
`measure_inter_restart_mem` at the stopping time `τ_F` (`isStoppingTime_hittingAfter`). -/
theorem measure_inter_restart_hittingAfter (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) {A : Set Ω}
    (hA : MeasurableSet[(isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hF).measurableSpace] A)
    {Γ : Set (ℝ≥0 → ℂ)} (hΓ : MeasurableSet Γ) :
    P (A ∩ {ω | hittingAfter Z F 0 ω < ⊤} ∩
        {ω | (fun t => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω) + t) ω) ∈ Γ}) =
      ∫⁻ ω in A ∩ {ω | hittingAfter Z F 0 ω < ⊤},
        brownianLaw {w | (fun t => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω + w t) ∈ Γ} ∂P :=
  measure_inter_restart_mem hZ (fun t => (hm t).stronglyMeasurable) hc
    (isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hF) hA hΓ

/-! ### The hitting times of the path restarted at `τ_F` -/

/-- FILL (lines 1794-1795 of the chapter on continuous potential theory, pin 65beea4: "reaching `K` after time `τ_R`
but by time `τ_r` is one way to hit `K` by time `τ_r`"): for a continuous path `u`, closed sets `E`, `G` and a time
`s ≤ τ_G`, if the path restarted at `s` has `τ_E ≤ τ_G`, then so has `u`. From `pathHit_eq_add_pathHit_shift`. -/
theorem pathHit_le_of_shift_le {u : ℝ≥0 → ℂ} (hE : IsClosed E) (hG : IsClosed G) (hu : Continuous u) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ pathHit G u) (h : pathHit E (fun t => u (s + t)) ≤ pathHit G (fun t => u (s + t))) :
    pathHit E u ≤ pathHit G u := by
  by_cases hsE : (s : ℝ≥0∞) ≤ pathHit E u
  · rw [pathHit_eq_add_pathHit_shift hE hu hsE, pathHit_eq_add_pathHit_shift hG hu hs]
    exact add_le_add le_rfl h
  · exact (not_le.1 hsE).le.trans hs

/-- FILL (lines 1785-1787 of the chapter on continuous potential theory, pin 65beea4: "a path from `z̄` can reach it
only at or after time `τ_R`"): for a continuous path `u`, closed sets `E`, `G` and a time `s ≤ τ_E`, `s ≤ τ_G`, if
`u` has `τ_E ≤ τ_G`, then so has the path restarted at `s`. From `pathHit_eq_add_pathHit_shift`. -/
theorem shift_le_of_pathHit_le {u : ℝ≥0 → ℂ} (hE : IsClosed E) (hG : IsClosed G) (hu : Continuous u) {s : ℝ≥0}
    (hsE : (s : ℝ≥0∞) ≤ pathHit E u) (hs : (s : ℝ≥0∞) ≤ pathHit G u) (h : pathHit E u ≤ pathHit G u) :
    pathHit E (fun t => u (s + t)) ≤ pathHit G (fun t => u (s + t)) := by
  have h' : (s : ℝ≥0∞) + pathHit E (fun t => u (s + t)) ≤ (s : ℝ≥0∞) + pathHit G (fun t => u (s + t)) := by
    rw [← pathHit_eq_add_pathHit_shift hE hu hsE, ← pathHit_eq_add_pathHit_shift hG hu hs]
    exact h
  exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 h'

/-- FILL for the display of lines 1957-1958 of the chapter on continuous potential theory, pin 65beea4
("`P_a{τ_E ≤ τ_r | (Z_{t ∧ τ_ℓ})} = 1{τ_E ≤ τ_ℓ} + 1{τ_E > τ_ℓ} h_{Z_{τ_ℓ}}(E)`" on `{τ_ℓ ≤ τ_r}`), the statement
about one path: for a continuous path `u` with `τ_F ≤ τ_G` and `τ_F < ∞`, and closed sets `E`, `G`, the path has
`τ_E ≤ τ_G` if and only if `τ_E ≤ τ_F` or the path restarted at `τ_F` has `τ_E ≤ τ_G`. -/
theorem pathHit_le_iff_shift {u : ℝ≥0 → ℂ} (hE : IsClosed E) (hG : IsClosed G) (hu : Continuous u)
    (hB : pathHit F u ≤ pathHit G u) (hlt : pathHit F u < ⊤) :
    pathHit E u ≤ pathHit G u ↔ pathHit E u ≤ pathHit F u ∨
      pathHit E (fun t => u ((pathHit F u).toNNReal + t)) ≤ pathHit G (fun t => u ((pathHit F u).toNNReal + t)) := by
  have hs : (((pathHit F u).toNNReal : ℝ≥0) : ℝ≥0∞) = pathHit F u := ENNReal.coe_toNNReal hlt.ne
  constructor
  · intro h
    by_cases hEF : pathHit E u ≤ pathHit F u
    · exact Or.inl hEF
    · exact Or.inr (shift_le_of_pathHit_le hE hG hu (hs.le.trans (not_le.1 hEF).le) (hs.le.trans hB) h)
  · rintro (h | h)
    · exact h.trans hB
    · exact pathHit_le_of_shift_le hE hG hu (hs.le.trans hB) h

/-- FILL (lines 1785-1787 of the chapter on continuous potential theory, pin 65beea4: "a path from `z̄` can reach it
only at or after time `τ_R`, so by the strong Markov property"): for a continuous path `u` with `τ_F ≤ τ_G`,
`τ_F < ∞` and `τ_F ≤ τ_E`, if `u` has `τ_E ≤ τ_G` then so has the path restarted at `τ_F`. -/
theorem pathHit_shift_le_of_le {u : ℝ≥0 → ℂ} (hE : IsClosed E) (hG : IsClosed G) (hu : Continuous u)
    (hB : pathHit F u ≤ pathHit G u) (hlt : pathHit F u < ⊤) (hFE : pathHit F u ≤ pathHit E u)
    (h : pathHit E u ≤ pathHit G u) :
    pathHit E (fun t => u ((pathHit F u).toNNReal + t)) ≤ pathHit G (fun t => u ((pathHit F u).toNNReal + t)) := by
  have hs : (((pathHit F u).toNNReal : ℝ≥0) : ℝ≥0∞) = pathHit F u := ENNReal.coe_toNNReal hlt.ne
  exact shift_le_of_pathHit_le hE hG hu (hs.le.trans hFE) (hs.le.trans hB) h

section Process

omit [MeasurableSpace Ω] in
/-- FILL for the display of lines 1957-1958 of the chapter on continuous potential theory, pin 65beea4
("`P_a{τ_E ≤ τ_r | (Z_{t ∧ τ_ℓ})} = 1{τ_E ≤ τ_ℓ} + 1{τ_E > τ_ℓ} h_{Z_{τ_ℓ}}(E)`" on `{τ_ℓ ≤ τ_r}`), the statement
about one path of a process with continuous paths: on `{τ_F ≤ τ_r} ∩ {τ_F < ∞}`, `τ_E ≤ τ_r` holds if and only if
`τ_E ≤ τ_F` or the path restarted at `τ_F` meets `E` by the time it reaches the circle `C_r`. -/
theorem hittingAfter_le_sphere_iff_restart (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F)
    (hE : IsClosed E) (r : ℝ) {ω : Ω}
    (hB : hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω) (hlt : hittingAfter Z F 0 ω < ⊤) :
    hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω ↔
      hittingAfter Z E 0 ω ≤ hittingAfter Z F 0 ω ∨
        (fun t => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω) + t) ω) ∈
          {w : ℝ≥0 → ℂ | pathHit E w ≤ pathHit (Metric.sphere 0 r) w} := by
  rw [hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hB
  rw [hittingAfter_eq_pathHit hc hF] at hlt
  rw [hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc hE,
    hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
  exact pathHit_le_iff_shift (F := F) (u := fun t => Z t ω) hE Metric.isClosed_sphere (hc ω) hB hlt

omit [MeasurableSpace Ω] in
/-- FILL (lines 1785-1787 and 1936-1937 of the chapter on continuous potential theory, pin 65beea4: the set "can be
reached only at or after time `τ_R`", "can meet `F_ℓ E` only at or after time `τ_ℓ`"), the statement about one path of
a process with continuous paths: on `{τ_F ≤ τ_r} ∩ {τ_F < ∞} ∩ {τ_F ≤ τ_E}`, if `τ_E ≤ τ_r` then the path restarted at
`τ_F` meets `E` by the time it reaches the circle `C_r`. -/
theorem restart_mem_of_hittingAfter_le (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F)
    (hE : IsClosed E) (r : ℝ) {ω : Ω}
    (hB : hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω) (hlt : hittingAfter Z F 0 ω < ⊤)
    (hFE : hittingAfter Z F 0 ω ≤ hittingAfter Z E 0 ω)
    (h : hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω) :
    (fun t => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω) + t) ω) ∈
      {w : ℝ≥0 → ℂ | pathHit E w ≤ pathHit (Metric.sphere 0 r) w} := by
  rw [hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hB
  rw [hittingAfter_eq_pathHit hc hF] at hlt
  rw [hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc hE] at hFE
  rw [hittingAfter_eq_pathHit hc hE, hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at h
  rw [hittingAfter_eq_pathHit hc hF]
  show pathHit E (fun t => Z ((pathHit F fun t => Z t ω).toNNReal + t) ω) ≤
    pathHit (Metric.sphere 0 r) (fun t => Z ((pathHit F fun t => Z t ω).toNNReal + t) ω)
  exact pathHit_shift_le_of_le (F := F) (u := fun t => Z t ω) hE Metric.isClosed_sphere (hc ω) hB hlt hFE h

omit [MeasurableSpace Ω] in
/-- FILL (lines 1441-1442; monotonicity of `τ_F` in `F`, for a process): if `G ⊆ F` are closed then `τ_F ≤ τ_G`. -/
theorem hittingAfter_anti (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hG : IsClosed G)
    (h : G ⊆ F) (ω : Ω) : hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω := by
  rw [hittingAfter_eq_pathHit hc hF, hittingAfter_eq_pathHit hc hG]
  exact pathHit_anti h _

/-- FILL (measurability, not discussed in the book; for the conditioning on the path up to time `τ_ℓ` in lines
1957-1958 of the chapter on continuous potential theory, pin 65beea4, on the event `{τ_ℓ ≤ τ_r}`): for closed sets
`F`, `G`, the event `{τ_F ≤ τ_G}` is in the past at `τ_F`. From Mathlib's
`IsStoppingTime.measurableSet_le_stopping_time`. -/
theorem measurableSet_hittingAfter_le_past (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) (hG : IsClosed G) :
    MeasurableSet[(isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hF).measurableSpace]
      {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z G 0 ω} :=
  (isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hF).measurableSet_le_stopping_time
    (isStoppingTime_hittingAfter (fun t => (hm t).stronglyMeasurable) hc hG)

/-- FILL (lines 1443-1444 of the chapter on continuous potential theory, pin 65beea4: "the hitting times `τ_r` are
almost surely finite"): for a planar Brownian motion with continuous paths and `r > 0`, almost surely `τ_r < ∞`.
From `IsPlanarBrownian.ae_exists_norm_sub_eq`. -/
theorem ae_hittingAfter_sphere_lt_top (hZ : IsPlanarBrownian P Z z) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hr : 0 < r) : ∀ᵐ ω ∂P, hittingAfter Z (Metric.sphere 0 r) 0 ω < ⊤ := by
  filter_upwards [hZ.ae_exists_norm_sub_eq 0 hr] with ω hω
  obtain ⟨t, ht⟩ := hω
  rw [sub_zero] at ht
  rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere]
  exact (pathHit_le_of_mem Metric.isClosed_sphere (hc ω) (t := t) (mem_sphere_zero_iff_norm.2 ht)).trans_lt
    ENNReal.coe_lt_top

/-! ### The strong Markov property at `τ_F` for `h_x(E)` -/

/-- STRONG MARKOV PROPERTY at `τ_F` for `h`, lower bound (FILL for lines 1954-1959 of the chapter on continuous
potential theory, pin 65beea4: "on `{τ_ℓ ≤ τ_r}`, by the strong Markov property at `τ_ℓ`,
`P_a{τ_E ≤ τ_r | (Z_{t ∧ τ_ℓ})} = 1{τ_E ≤ τ_ℓ} + 1{τ_E > τ_ℓ} h_{Z_{τ_ℓ}}(E) ≥ h_{Z_{τ_ℓ}}(E)`", and for lines
1794-1795). Let `Z` be a planar Brownian motion from `x` with measurable values and continuous paths and `F`, `E`
closed. Then the integral of `h_{Z_{τ_F}}(E)` over `{τ_F ≤ τ_r} ∩ {τ_F < ∞}` is at most the probability of
`{τ_F ≤ τ_r} ∩ {τ_F < ∞} ∩ {τ_E ≤ τ_r}`. From `measure_inter_restart_hittingAfter` and
`hittingAfter_le_sphere_iff_restart`. -/
theorem setLIntegral_hitProb_le_measure (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hE : IsClosed E) (r : ℝ) :
    ∫⁻ ω in {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩
        {ω | hittingAfter Z F 0 ω < ⊤}, hitProb r E (Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) ∂P ≤
      P ({ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩ {ω | hittingAfter Z F 0 ω < ⊤} ∩
        {ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω}) := by
  have h := measure_inter_restart_hittingAfter hZ hm hc hF
    (measurableSet_hittingAfter_le_past hm hc hF (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) r)))
    (measurableSet_pathHit_le E (Metric.sphere 0 r))
  refine (le_of_eq h.symm).trans (measure_mono ?_)
  rintro ω ⟨⟨hB, hlt⟩, hΓ⟩
  exact ⟨⟨hB, hlt⟩, (hittingAfter_le_sphere_iff_restart hc hF hE r hB hlt).2 (Or.inr hΓ)⟩

/-- STRONG MARKOV PROPERTY at `τ_F` for `h`, equality (FILL for lines 1785-1790 and 1936-1951 of the chapter on
continuous potential theory, pin 65beea4: the set "can be reached only at or after time `τ_R`, so by the strong Markov
property ..."). Let `Z` be a planar Brownian motion from `x` with measurable values and continuous paths and `F`, `E`
closed, with `τ_F ≤ τ_E` almost surely. Then the probability of `{τ_F ≤ τ_r} ∩ {τ_F < ∞} ∩ {τ_E ≤ τ_r}` is the
integral of `h_{Z_{τ_F}}(E)` over `{τ_F ≤ τ_r} ∩ {τ_F < ∞}`. -/
theorem measure_eq_setLIntegral_hitProb (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hE : IsClosed E) (r : ℝ)
    (hFE : ∀ᵐ ω ∂P, hittingAfter Z F 0 ω ≤ hittingAfter Z E 0 ω) :
    P ({ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩ {ω | hittingAfter Z F 0 ω < ⊤} ∩
        {ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω}) =
      ∫⁻ ω in {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩
        {ω | hittingAfter Z F 0 ω < ⊤}, hitProb r E (Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) ∂P := by
  have h := measure_inter_restart_hittingAfter hZ hm hc hF
    (measurableSet_hittingAfter_le_past hm hc hF (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) r)))
    (measurableSet_pathHit_le E (Metric.sphere 0 r))
  refine Eq.trans (measure_congr (Filter.eventuallyEq_set.2 ?_)) h
  filter_upwards [hFE] with ω hω
  constructor
  · rintro ⟨⟨hB, hlt⟩, hC⟩
    exact ⟨⟨hB, hlt⟩, restart_mem_of_hittingAfter_le hc hF hE r hB hlt hω hC⟩
  · rintro ⟨⟨hB, hlt⟩, hΓ⟩
    exact ⟨⟨hB, hlt⟩, (hittingAfter_le_sphere_iff_restart hc hF hE r hB hlt).2 (Or.inr hΓ)⟩

/-- FILL for the display of line 1964 of the chapter on continuous potential theory, pin 65beea4
("`h_a(E) ≥ ∫_ℓ h_y(E) dμ(y)`", `μ` "the law of `Z_{τ_ℓ}` on the event `{τ_ℓ ≤ τ_r}`", lines 1947-1948), and for the
expectation `E_{z̄}[h_{Z_{τ_R}}(K); τ_R ≤ τ_r]` of line 1799: for a planar Brownian motion `Z` from `x` with measurable
values and continuous paths, `F`, `E` closed and `r > 0`, the integral of `h_{Z_{τ_F}}(E)` over `{τ_F ≤ τ_r}` is at
most `h_x(E)`. From `setLIntegral_hitProb_le_measure`; `τ_r < ∞` almost surely. -/
theorem setLIntegral_hitProb_le_hitProb (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hE : IsClosed E) (hr : 0 < r) :
    ∫⁻ ω in {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω},
        hitProb r E (Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) ∂P ≤ hitProb r E x := by
  have hae : ({ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩
      {ω | hittingAfter Z F 0 ω < ⊤} : Set Ω) =ᵐ[P]
      {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_hittingAfter_sphere_lt_top hZ hc hr] with ω hω
    exact ⟨fun h => h.1, fun hB => ⟨hB, lt_of_le_of_lt hB hω⟩⟩
  rw [← Measure.restrict_congr_set hae, ← measure_hittingAfter_le_sphere hZ hm hc hE r]
  exact (setLIntegral_hitProb_le_measure hZ hm hc hF hE r).trans (measure_mono Set.inter_subset_right)

/-- FILL for the displays of lines 1789-1790 and 1951 of the chapter on continuous potential theory, pin 65beea4
("`h_{z̄}(K̃) = E_{z̄}[h_{Z_{τ_R}}(K̃); τ_R ≤ τ_r]`"; "By the strong Markov property at `τ_ℓ`, we have
`h_a(F_ℓ E) = ∫_ℓ h_y(F_ℓ E) dμ(y)`", `μ` "the law of `Z_{τ_ℓ}` on the event `{τ_ℓ ≤ τ_r}`", lines 1947-1948): for a
planar Brownian motion `Z` from `x` with measurable values and continuous paths, `F`, `E` closed with `τ_F ≤ τ_E`
almost surely, and `r > 0`, `h_x(E)` is the integral of `h_{Z_{τ_F}}(E)` over `{τ_F ≤ τ_r}`. From
`measure_eq_setLIntegral_hitProb`; `τ_r < ∞` almost surely. -/
theorem hitProb_eq_setLIntegral (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hE : IsClosed E) (hr : 0 < r)
    (hFE : ∀ᵐ ω ∂P, hittingAfter Z F 0 ω ≤ hittingAfter Z E 0 ω) :
    hitProb r E x = ∫⁻ ω in {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω},
      hitProb r E (Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) ∂P := by
  have hae : ({ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩
      {ω | hittingAfter Z F 0 ω < ⊤} : Set Ω) =ᵐ[P]
      {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_hittingAfter_sphere_lt_top hZ hc hr] with ω hω
    exact ⟨fun h => h.1, fun hB => ⟨hB, lt_of_le_of_lt hB hω⟩⟩
  have hae' : ({ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} : Set Ω) =ᵐ[P]
      ({ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} ∩ {ω | hittingAfter Z F 0 ω < ⊤} ∩
        {ω | hittingAfter Z E 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} : Set Ω) := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_hittingAfter_sphere_lt_top hZ hc hr, hFE] with ω hω hFEω
    exact ⟨fun hC => ⟨⟨le_trans hFEω hC, lt_of_le_of_lt (le_trans hFEω hC) hω⟩, hC⟩, fun h => h.2⟩
  rw [← Measure.restrict_congr_set hae, ← measure_hittingAfter_le_sphere hZ hm hc hE r, measure_congr hae']
  exact measure_eq_setLIntegral_hitProb hZ hm hc hF hE r hFE

/-- FILL for lines 1827-1828 of the chapter on continuous potential theory, pin 65beea4 ("by the strong Markov property
at time `T` we have `g(a) = E_a g(Z_T)`", `T` "the first time at which the path from `a` meets `K ∪ RK ∪ C_r`", lines
1816-1817, applied to each of the two terms of `g`): for a planar Brownian motion `Z` from `x` with measurable values
and continuous paths, `r > 0`, `E` closed and a closed set `F ⊇ E ∪ C_r`, `h_x(E) = E[h_{Z_{τ_F}}(E)]`. Here
`τ_F ≤ τ_E` and `τ_F ≤ τ_r` for every path, so this is `hitProb_eq_setLIntegral` with the sure event. -/
theorem hitProb_eq_lintegral (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (hE : IsClosed E) (hr : 0 < r)
    (hEF : E ∪ Metric.sphere 0 r ⊆ F) :
    hitProb r E x = ∫⁻ ω, hitProb r E (Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) ∂P := by
  have hFE : ∀ ω, hittingAfter Z F 0 ω ≤ hittingAfter Z E 0 ω :=
    hittingAfter_anti hc hF hE (Set.subset_union_left.trans hEF)
  have hFr : ∀ ω, hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω :=
    hittingAfter_anti hc hF Metric.isClosed_sphere (Set.subset_union_right.trans hEF)
  have huniv : {ω | hittingAfter Z F 0 ω ≤ hittingAfter Z (Metric.sphere 0 r) 0 ω} = Set.univ :=
    Set.eq_univ_of_forall hFr
  have h := hitProb_eq_setLIntegral hZ hm hc hF hE hr (Filter.Eventually.of_forall hFE)
  rw [huniv, Measure.restrict_univ] at h
  exact h

end Process

end LaplacianGrowth.Continuum.Brownian
