import LaplacianGrowth.Stack.Rotor
import LaplacianGrowth.MultipleSources.OvalTheorem
import LaplacianGrowth.MultipleSources.ComparisonAway

/-!
# `t.multiple-sources` (ii): the rotor aggregate from two sources fills the two-source shape

Theorem `t.multiple-sources` (ii) of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 79-81 and
89-94, proof lines 771-790), as a library theorem in the form of the rotor lemmas of Section `s.ms-rotor`:
"for all sufficiently large `n`, uniformly over the rotor stacks" is
`∃ N, ∀ n ≥ N, ∀ ρ, IsRotorStack ρ → …`; a site `x` lies in `√n E` iff `scaledSite n x ∈ E`; the sources
`σ_n = n δ_0 + n δ_{b_n}` (lines 65-66) are `Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)`; the rotor aggregate is
read as: a complete sequence of legal moves exists, and the set `A` occupied by every such sequence lies
between the two scaled neighborhoods.

The two lemmas of Section `s.ms-rotor` the proof uses are frozen and proved elsewhere; they enter as the hypotheses
`hinner` and `hdens`, whose statements are the bodies of `Statement.l_ms_rotor_inner` (`l.ms-rotor-inner`, lines
633-636) and `Statement.l_ms_rotor_density` (`l.ms-rotor-density`, lines 680-689) copied verbatim.

The steps of the proof (lines 771-790), in the book's order:

* Lines 772-773, the inner inclusion from `l.ms-rotor-inner` with `K = closure Ω(p)_ε`: `closure_innerNbhd_subset`,
  `isCompact_closure_innerNbhd` (FILL: `K` is a compact subset of `Ω(p)`).
* Lines 774-777, the choice of `δ > 0` with `|Ω(p)_{2δ}| > 2 - c ε²/128` by continuity of area from below, the sets
  `Ω(p)_{2δ}` increasing to `Ω(p)` as `δ ↓ 0`, of area two by `t.ms-oval`: `exists_volume_innerNbhd_gt`, from
  `innerNbhd_anti`, `iUnion_innerNbhd` (FILL: the union is `Ω(p)` because `Ω(p)` is open, lines 45-46,
  `isOpen_limitShape`) and the area two `Comparison.volume_limitShape` with `OvalTheorem.volume_oval`.
* Lines 778-781, "each point of `√n Ω(p)_{2δ}` lies in a cell centered in `√n Ω(p)_δ`" (FILL: the cell `Q_y` of the
  point is within distance `1` of `y`, `mem_cell_of_mem_smul`), hence `n |Ω(p)_{2δ}| ≤ #(√n Ω(p)_δ ∩ ℤ²)`
  (`mul_volume_innerNbhd_le_ncard`, FILL: the cells have area one and `|√n E| = n |E|`), and these sites are occupied
  by `l.ms-rotor-inner` with `K = closure Ω(p)_δ`.
* Lines 782-784, "`𝔹^∙(x, ε√n/4)` contains no source for large `n`, since the rescaled sources tend to points in
  `Ω(p)`": the sources `0` and `b_n`, with `0 ∈ Ω(p)` and `b_n/√n → p ∈ Ω(p)` (`zero_mem_limitShape_and_mem`).
* Lines 785-787, `l.ms-rotor-density` with `s = ε√n/8` at the two sources: `density_at_sources`; the ball
  `𝔹^∙(x, ε√n/8)` lies outside `√n Ω(p)`.
* Lines 769 and 787-789, "each aggregate has `2n` sites" and the count giving more than `2n` sites:
  `ncard_aggregate` (FILL: mass conservation, `move_total`, `moveList_total`, with the final configuration `0` or `1`
  at each site) and the contradiction in `t_multiple_sources_ii`.

`closure_innerNbhd_subset`, `isCompact_closure_innerNbhd`, `density_at_sources`, `move_total`,
`moveList_total` and `ncard_aggregate` give the inner inclusion,
`l.ms-rotor-density` at the sources, and the `2n` sites.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth LaplacianGrowth.Stack

namespace RotorLimit

/-! ### The shape `Ω(p)` and its inner neighborhoods (lines 45-53, 772-777) -/

/-- FILL (lines 45-46, "These are open sets"): `Ω(q)` is open. For `q = 0` it is an open disk; for `q ≠ 0` it is the
image of `𝒪_{|q|/2}` under the rotation and translation of lines 43-44, and `𝒪_a` is open (`OvalPositivity.isOpen_oval`
for `a < r₀`, a union of two open disks for `a ≥ r₀`). -/
theorem isOpen_limitShape (q : ℂ) : IsOpen (limitShape q) := by
  by_cases hq : q = 0
  · rw [limitShape, if_pos hq]
    exact isOpen_ball
  · rw [limitShape, if_neg hq]
    have hO : IsOpen (oval (‖q‖ / 2)) := by
      rcases lt_or_ge (‖q‖ / 2) r₀ with h | h
      · exact OvalPositivity.isOpen_oval (by positivity) h
      · rw [oval_of_le h]
        exact isOpen_ball.union isOpen_ball
    exact (Comparison.limitShapeHomeomorph hq).isOpenMap _ hO

/-- FILL (line 773): `closure Ω_ε ⊂ Ω` for `ε > 0`, since the points of `closure Ω_ε` are at distance `≥ ε` from
`ℝ² ∖ Ω`. -/
theorem closure_innerNbhd_subset (Ω : Set ℂ) {ε : ℝ} (hε : 0 < ε) : closure (innerNbhd Ω ε) ⊆ Ω := by
  have hcl : IsClosed {z : ℂ | ENNReal.ofReal ε ≤ Metric.infEDist z Ωᶜ} :=
    isClosed_le continuous_const Metric.continuous_infEDist
  have hsub : innerNbhd Ω ε ⊆ {z : ℂ | ENNReal.ofReal ε ≤ Metric.infEDist z Ωᶜ} := fun z hz => hz.2.le
  intro z hz
  have h1 : ENNReal.ofReal ε ≤ Metric.infEDist z Ωᶜ := hcl.closure_subset_iff.2 hsub hz
  by_contra hzΩ
  rw [Metric.infEDist_zero_of_mem (Set.mem_compl hzΩ)] at h1
  exact absurd h1 (not_le.2 (ENNReal.ofReal_pos.2 hε))

/-- The inner neighborhoods shrink as `ε` grows: `Ω_{ε'} ⊂ Ω_ε` for `ε ≤ ε'`. -/
theorem innerNbhd_anti (Ω : Set ℂ) {ε ε' : ℝ} (h : ε ≤ ε') : innerNbhd Ω ε' ⊆ innerNbhd Ω ε :=
  fun _ hz => ⟨hz.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hz.2⟩

/-- A point within distance `η` of a point of `Ω_{ε + η}` lies in `Ω_ε` (`ε, η ≥ 0`). -/
theorem mem_innerNbhd_of_dist_le {Ω : Set ℂ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) {w z : ℂ}
    (hw : w ∈ innerNbhd Ω (ε + η)) (hd : dist w z ≤ η) : z ∈ innerNbhd Ω ε := by
  have key : ENNReal.ofReal ε < Metric.infEDist z Ωᶜ := by
    by_contra h
    have h1 : Metric.infEDist w Ωᶜ ≤ ENNReal.ofReal (ε + η) := by
      calc Metric.infEDist w Ωᶜ ≤ Metric.infEDist z Ωᶜ + edist w z := Metric.infEDist_le_infEDist_add_edist
        _ ≤ ENNReal.ofReal ε + ENNReal.ofReal η := by
            gcongr
            · exact not_lt.1 h
            · rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd
        _ = ENNReal.ofReal (ε + η) := (ENNReal.ofReal_add hε hη).symm
    exact absurd hw.2 (not_lt.2 h1)
  refine ⟨?_, key⟩
  by_contra hz
  rw [Metric.infEDist_zero_of_mem (Set.mem_compl hz)] at key
  exact absurd key (not_lt.2 (by simp))

/-- FILL (lines 776-777, "as `δ ↓ 0` the sets `Ω(p)_{2δ}` increase to `Ω(p)`"): for an open set `Ω`, the sets
`Ω_{2/(k+1)}` increase to `Ω`. -/
theorem iUnion_innerNbhd {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    (⋃ k : ℕ, innerNbhd Ω (2 * (1 / ((k : ℝ) + 1)))) = Ω := by
  refine Subset.antisymm (iUnion_subset fun k => innerNbhd_subset _ _) fun z hz => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  have hr' : ENNReal.ofReal r ≤ Metric.infEDist z Ωᶜ := by
    refine Metric.le_infEDist.2 fun y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra h
    exact hy (hball (by rw [mem_ball, dist_comm]; exact not_le.1 h))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
  refine mem_iUnion.2 ⟨k, hz, lt_of_lt_of_le ?_ hr'⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)

/-- Lines 774-777: "Choose `δ > 0` so that `|Ω_{2δ}| > a`. This is possible by continuity of area from below, since
as `δ ↓ 0` the sets `Ω_{2δ}` increase to `Ω`", for an open set `Ω` of finite area and `a < |Ω|` (Mathlib's
`tendsto_measure_iUnion_atTop` along `δ = 1/(k+1)`). -/
theorem exists_volume_innerNbhd_gt {Ω : Set ℂ} (hΩ : IsOpen Ω) (hfin : volume Ω ≠ ∞) {a : ℝ}
    (ha : a < (volume Ω).toReal) : ∃ δ : ℝ, 0 < δ ∧ a < (volume (innerNbhd Ω (2 * δ))).toReal := by
  have hmono : Monotone fun k : ℕ => innerNbhd Ω (2 * (1 / ((k : ℝ) + 1))) := by
    intro k k' hkk'
    refine innerNbhd_anti Ω ?_
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
    gcongr
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hmono
  rw [iUnion_innerNbhd hΩ] at ht
  have ht' := ((ENNReal.tendsto_toReal hfin).comp ht).eventually_const_lt ha
  obtain ⟨k, hk⟩ := ht'.exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-! ### Sites and cells of the scaled shape (lines 778-781) -/

/-- The distance of the rescaled sites `y/√n` and `x/√n` is `|y - x|/√n`. -/
theorem dist_scaledSite (n : ℕ) (y x : Fin 2 → ℤ) :
    dist (scaledSite n y) (scaledSite n x) = zdNorm (y - x) / Real.sqrt n := by
  rw [dist_eq_norm, scaledSite, scaledSite, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Comparison.zdNorm_sub_eq]

/-- FILL (lines 778-779, "For large `n`, each point of `√n Ω_{2δ}` lies in a cell centered in `√n Ω_δ`"): when
`δ√n > 1`, the cell `Q_y` of a point `z` of `√n Ω_{2δ}` has its site `y` in `√n Ω_δ`, since `|z - y| ≤ 1`. -/
theorem mem_cell_of_mem_smul {Ω : Set ℂ} {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hδn : 1 < δ * Real.sqrt n) {z : ℂ}
    (hz : z ∈ Real.sqrt n • innerNbhd Ω (2 * δ)) : ∃ y : Fin 2 → ℤ, z ∈ cell y ∧ scaledSite n y ∈ innerNbhd Ω δ := by
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.1 hz
  have hsq : 0 < Real.sqrt n := by
    by_contra h
    have : Real.sqrt n = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    rw [this, mul_zero] at hδn
    linarith
  have hsqC : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  set z : ℂ := Real.sqrt n • w with hz
  set y : Fin 2 → ℤ := ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋]
  refine ⟨y, Comparison.mem_cell_floor z, ?_⟩
  have h1 : ‖z - latticeToPlane y‖ ≤ 1 := Comparison.norm_sub_le_one_of_mem_cell (Comparison.mem_cell_floor z)
  have hd : dist w (scaledSite n y) ≤ δ := by
    have e : w - scaledSite n y = (z - latticeToPlane y) / ((Real.sqrt n : ℝ) : ℂ) := by
      rw [hz, Complex.real_smul, scaledSite, eq_div_iff hsqC, sub_mul, div_mul_cancel₀ _ hsqC]
      ring
    rw [dist_eq_norm, e, norm_div, Complex.norm_real, Real.norm_of_nonneg hsq.le, div_le_iff₀ hsq]
    linarith
  refine mem_innerNbhd_of_dist_le hδ hδ ?_ hd
  rwa [two_mul] at hw

/-- FILL (lines 778-781, "at least `n |Ω_{2δ}|` sites of `√n Ω_δ`"): when `δ√n > 1` and the set of sites of
`√n Ω_δ` is finite, `n |Ω_{2δ}| ≤ #(√n Ω_δ ∩ ℤ²)`. The cells of these sites cover `√n Ω_{2δ}`
(`mem_cell_of_mem_smul`), have area one, and `|√n E| = n |E|` in the plane. -/
theorem mul_volume_innerNbhd_le_ncard {Ω : Set ℂ} {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hδn : 1 < δ * Real.sqrt n)
    (hS : {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ}.Finite) :
    (n : ℝ) * (volume (innerNbhd Ω (2 * δ))).toReal ≤ ({y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ}.ncard : ℝ) := by
  set S := {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ} with hSdef
  have hcover : Real.sqrt n • innerNbhd Ω (2 * δ) ⊆ ⋃ y ∈ hS.toFinset, cell y := by
    intro z hz
    obtain ⟨y, hzy, hy⟩ := mem_cell_of_mem_smul hδ hδn hz
    exact Set.mem_iUnion₂.2 ⟨y, hS.mem_toFinset.2 hy, hzy⟩
  have hle : volume (Real.sqrt n • innerNbhd Ω (2 * δ)) ≤ (hS.toFinset.card : ℝ≥0∞) := by
    calc volume (Real.sqrt n • innerNbhd Ω (2 * δ)) ≤ volume (⋃ y ∈ hS.toFinset, cell y) := measure_mono hcover
      _ ≤ ∑ y ∈ hS.toFinset, volume (cell y) := measure_biUnion_finset_le _ _
      _ = hS.toFinset.card := by simp [volume_cell]
  have hscale : (volume (Real.sqrt n • innerNbhd Ω (2 * δ))).toReal =
      (n : ℝ) * (volume (innerNbhd Ω (2 * δ))).toReal := by
    rw [Measure.addHaar_smul, Complex.finrank_real_complex, Real.sq_sqrt (Nat.cast_nonneg n),
      abs_of_nonneg (Nat.cast_nonneg n), ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
  rw [← hscale, Set.ncard_eq_toFinset_card S hS]
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
  simpa using this

/-! ### The aggregate of `σ_n`: `2n` sites (lines 72, 769) -/

/-- FILL (mass conservation): a stack move keeps the total number of particles. -/
theorem move_total (ρ : Stacks (zd 2)) (s : StackState (Fin 2 → ℤ)) (hs : (Function.support s.σ).Finite)
    (x : Fin 2 → ℤ) :
    (Function.support (move ρ s x).σ).Finite ∧ ∑ᶠ y, (move ρ s x).σ y = ∑ᶠ y, s.σ y := by
  set h := (zd 2).head x (ρ x (s.used x)) with hh
  have h1 : (Function.support (Pi.single x (1 : ℤ))).Finite :=
    (Set.finite_singleton x).subset Pi.support_single_subset
  have h2 : (Function.support (Pi.single h (1 : ℤ))).Finite :=
    (Set.finite_singleton h).subset Pi.support_single_subset
  have e : (move ρ s x).σ = s.σ - Pi.single x 1 + Pi.single h 1 := rfl
  have hsub : (Function.support (s.σ - Pi.single x 1)).Finite :=
    (hs.union h1).subset (Function.support_sub _ _)
  refine ⟨?_, ?_⟩
  · rw [e]; exact (hsub.union h2).subset (Function.support_add _ _)
  · rw [e]
    show ∑ᶠ y, ((s.σ - Pi.single x (1 : ℤ) : (Fin 2 → ℤ) → ℤ) y + (Pi.single h (1 : ℤ) : (Fin 2 → ℤ) → ℤ) y) = _
    rw [finsum_add_distrib hsub h2]
    show ∑ᶠ y, (s.σ y - (Pi.single x (1 : ℤ) : (Fin 2 → ℤ) → ℤ) y) + _ = _
    have e1 : ∑ᶠ y, (Pi.single x (1 : ℤ) : (Fin 2 → ℤ) → ℤ) y = 1 := by
      rw [finsum_eq_single _ x (fun y hy => Pi.single_eq_of_ne hy _)]; simp
    have e2 : ∑ᶠ y, (Pi.single h (1 : ℤ) : (Fin 2 → ℤ) → ℤ) y = 1 := by
      rw [finsum_eq_single _ h (fun y hy => Pi.single_eq_of_ne hy _)]; simp
    rw [finsum_sub_distrib hs h1, e1, e2]
    ring

/-- FILL (mass conservation): a sequence of stack moves keeps the total number of particles. -/
theorem moveList_total (ρ : Stacks (zd 2)) (l : List (Fin 2 → ℤ)) :
    ∀ s : StackState (Fin 2 → ℤ), (Function.support s.σ).Finite →
      (Function.support (moveList ρ s l).σ).Finite ∧ ∑ᶠ y, (moveList ρ s l).σ y = ∑ᶠ y, s.σ y := by
  induction l with
  | nil => intro s hs; exact ⟨hs, rfl⟩
  | cons x l ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := move_total ρ s hs x
    obtain ⟨h3, h4⟩ := ih (move ρ s x) h1
    exact ⟨h3, by rw [moveList_cons, h4, h2]⟩

/-- Line 769, "each aggregate has `2n` sites" (FILL: lines 72 and 769 state it; the total `2n` of `σ_n` is kept by
the moves, and a complete sequence of legal moves leaves `0` or `1` particle at each site): the aggregate of
`σ_n = n δ_0 + n δ_{b_n}` is finite with `2n` sites. -/
theorem ncard_aggregate (n : ℕ) (b : Fin 2 → ℤ) (ρ : Stacks (zd 2)) (A : Set (Fin 2 → ℤ))
    (v : (Fin 2 → ℤ) → ℕ) (h : IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ)) A v) :
    A.Finite ∧ A.ncard = 2 * n := by
  obtain ⟨l, hl, hc, hA, -⟩ := h
  have h0 : ∀ x, 0 ≤ (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ) : (Fin 2 → ℤ) → ℤ) x := fun x => by
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
  have hs0 : (Function.support (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ)).Finite :=
    (Set.finite_singleton 0).subset Pi.support_single_subset
  have hsb : (Function.support (Pi.single b (n : ℤ) : (Fin 2 → ℤ) → ℤ)).Finite :=
    (Set.finite_singleton b).subset Pi.support_single_subset
  have hfin0 : (Function.support (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ) : (Fin 2 → ℤ) → ℤ)).Finite :=
    (hs0.union hsb).subset (Function.support_add _ _)
  obtain ⟨hfinF, htot⟩ := moveList_total ρ l (StackState.init _) hfin0
  have h01 := moveList_σ_eq_zero_or_one ρ h0 hl hc
  set F := (moveList ρ (StackState.init (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ))) l).σ with hF
  have hsupp : Function.support F = A := by
    ext x
    rw [hA, Function.mem_support, Set.mem_setOf_eq]
    have := h01 x
    omega
  have hAfin : A.Finite := hsupp ▸ hfinF
  refine ⟨hAfin, ?_⟩
  have hinit : ∑ᶠ y, (StackState.init (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ))).σ y = 2 * n := by
    show ∑ᶠ y, ((Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) y + (Pi.single b (n : ℤ) : (Fin 2 → ℤ) → ℤ) y) = _
    rw [finsum_add_distrib hs0 hsb, finsum_eq_single _ 0 (fun y hy => Pi.single_eq_of_ne hy _),
      finsum_eq_single _ b (fun y hy => Pi.single_eq_of_ne hy _)]
    simp; ring
  have hsum : ∑ᶠ y, F y = ∑ y ∈ hAfin.toFinset, F y :=
    finsum_eq_sum_of_support_subset _ (by rw [hsupp]; simp)
  have hsum1 : ∑ y ∈ hAfin.toFinset, F y = ∑ _y ∈ hAfin.toFinset, (1 : ℤ) :=
    Finset.sum_congr rfl fun y hy => by
      have hyA : y ∈ A := hAfin.mem_toFinset.1 hy
      rw [hA] at hyA
      exact hyA
  rw [Set.ncard_eq_toFinset_card A hAfin]
  have hcard : ((hAfin.toFinset.card : ℕ) : ℤ) = 2 * n := by
    rw [← hinit, ← htot, hsum, hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

/-! ### `l.ms-rotor-density` at the two sources (lines 785-787) -/

/-- The configuration `σ_n` as an `ℕ`-valued function, entering the stack process as integers. -/
theorem cast_sources (n : ℕ) (b : Fin 2 → ℤ) :
    (fun y => (((Pi.single 0 n + Pi.single b n : (Fin 2 → ℤ) → ℕ) y : ℕ) : ℤ)) =
      Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ) := by
  funext y
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Lines 785-787: `l.ms-rotor-density` applied to `σ_n = n δ_0 + n δ_{b_n}`, with one constant `c` for every `n`,
`b_n` and rotor stack: if `𝔹^∙(x, 2s)` contains neither source `0` nor `b_n`, then `#(A ∩ 𝔹^∙(x, s)) ≥ c s²`. The
hypothesis `hdens` is the body of `Statement.l_ms_rotor_density`. -/
theorem density_at_sources
    (hdens : ∃ c : ℝ, 0 < c ∧
      ∀ σ : (Fin 2 → ℤ) → ℕ, (Function.support σ).Finite →
        ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
          (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v) ∧
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v →
            ∀ x ∈ A, ∀ s : ℝ, 1 ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), σ y = 0) →
              c * s ^ 2 ≤ ((A ∩ zdBallAt 2 x s).ncard : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (b : Fin 2 → ℤ) (ρ : Stacks (zd 2)), IsRotorStack ρ →
      ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
        IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ)) A v →
          ∀ x ∈ A, ∀ s : ℝ, 1 ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), y ≠ 0 ∧ y ≠ b) →
            c * s ^ 2 ≤ ((A ∩ zdBallAt 2 x s).ncard : ℝ) := by
  obtain ⟨c, hc, hall⟩ := hdens
  refine ⟨c, hc, fun n b ρ hρ A v hAv x hx s hs hball => ?_⟩
  have hfin : (Function.support (Pi.single 0 n + Pi.single b n : (Fin 2 → ℤ) → ℕ)).Finite :=
    ((Set.finite_singleton 0).union (Set.finite_singleton b)).subset
      ((Function.support_add _ _).trans (Set.union_subset_union Pi.support_single_subset Pi.support_single_subset))
  have hAv' : IsStackAggregate ρ
      (fun y => (((Pi.single 0 n + Pi.single b n : (Fin 2 → ℤ) → ℕ) y : ℕ) : ℤ)) A v := by
    rw [cast_sources]; exact hAv
  refine (hall _ hfin ρ hρ).2 A v hAv' x hx s hs (fun y hy => ?_)
  obtain ⟨h0, hb⟩ := hball y hy
  simp [h0, hb]

/-- Lines 782-784: "If an occupied site `x` has `dist(x, √n Ω(p)) ≥ ε√n`, then `𝔹^∙(x, ε√n/4)` contains no source for
large `n`, since the rescaled sources tend to points in `Ω(p)`": `0 ∈ Ω(p)`, `p ∈ Ω(p)` (`zero_mem_limitShape_and_mem`),
and `|b_n/√n - p| < ε/2`. -/
theorem ne_source_of_far {p : ℂ} {n : ℕ} {x b : Fin 2 → ℤ} {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ w ∈ limitShape p, ε ≤ dist (scaledSite n x) w) (hsqpos : 0 < Real.sqrt n)
    (hn₄ : pn n b ∈ ball p (ε / 2)) {y : Fin 2 → ℤ} (hy' : zdNorm (y - x) < ε * Real.sqrt n / 4) :
    y ≠ 0 ∧ y ≠ b := by
  have hdy : dist (scaledSite n y) (scaledSite n x) < ε / 4 := by
    rw [dist_scaledSite, div_lt_iff₀ hsqpos]
    linarith
  have hΩ0 := zero_mem_limitShape_and_mem p
  refine ⟨fun hy0 => ?_, fun hyb => ?_⟩
  · have h0 : scaledSite n y = 0 := by simp [hy0, scaledSite, latticeToPlane]
    have := hfar 0 hΩ0.1
    rw [← h0, dist_comm] at this
    linarith
  · have hbp : dist (scaledSite n b) p < ε / 2 := hn₄
    have := hfar p hΩ0.2
    have htri := dist_triangle (scaledSite n x) (scaledSite n b) p
    rw [← hyb, dist_comm (scaledSite n x) (scaledSite n y)] at htri
    rw [← hyb] at hbp
    linarith

/-- Lines 786-787, "`𝔹^∙(x, ε√n/8)`, which lies outside `√n Ω(p)`": if `dist(x/√n, Ω(p)) ≥ ε`, the sites of
`√n Ω(p)_δ ⊂ √n Ω(p)` and those of `𝔹^∙(x, ε√n/8)` are disjoint. -/
theorem disjoint_innerNbhd_ball {p : ℂ} {n : ℕ} {x : Fin 2 → ℤ} {ε δ s : ℝ} (hε : 0 < ε)
    (hfar : ∀ w ∈ limitShape p, ε ≤ dist (scaledSite n x) w) (hsqpos : 0 < Real.sqrt n)
    (hs : s = ε * Real.sqrt n / 8) :
    Disjoint {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd (limitShape p) δ} (zdBallAt 2 x s) := by
  rw [Set.disjoint_left]
  intro y hyS hyB
  have hyΩ : scaledSite n y ∈ limitShape p := innerNbhd_subset _ δ hyS
  have hy' : zdNorm (y - x) < s := hyB
  have hdy : dist (scaledSite n y) (scaledSite n x) < ε / 8 := by
    rw [dist_scaledSite, div_lt_iff₀ hsqpos]
    rw [hs] at hy'
    linarith
  have := hfar _ hyΩ
  rw [dist_comm] at this
  linarith

/-- Lines 787-789, "giving more than `2n` sites": if `A` has `2n` sites, contains the disjoint sets `S` and `B`, with
`|S| ≥ n V` where `V > 2 - c ε²/128` (lines 778-781) and `|B| ≥ c s²` with `s = ε√n/8` (lines 785-787), then
`|S| + |B| > n(2 - c ε²/128) + c ε² n/64 > 2n`, which is impossible. -/
theorem more_than_two_n {A S B : Set (Fin 2 → ℤ)} {n : ℕ} {c ε s V : ℝ} (hc : 0 < c)
    (hsqpos : 0 < Real.sqrt n) (hs : s = ε * Real.sqrt n / 8) (hAfin : A.Finite) (hAcard : A.ncard = 2 * n)
    (hSA : S ⊆ A) (hBA : B ⊆ A) (hdisj : Disjoint S B) (hV : 2 - c * ε ^ 2 / 128 < V)
    (hScard : (n : ℝ) * V ≤ S.ncard) (hSfin : S.Finite) (hB : c * s ^ 2 ≤ B.ncard) (hε : 0 < ε) : False := by
  have hBfin : B.Finite := hAfin.subset hBA
  have hunion : (S ∪ B).ncard = S.ncard + B.ncard := Set.ncard_union_eq hdisj hSfin hBfin
  have hle : (S ∪ B).ncard ≤ A.ncard := Set.ncard_le_ncard (union_subset hSA hBA) hAfin
  rw [hunion, hAcard] at hle
  have hle' : (S.ncard : ℝ) + (B.ncard : ℝ) ≤ 2 * n := by exact_mod_cast hle
  have hnpos : (0 : ℝ) < n := Real.sqrt_pos.1 hsqpos
  have hs2 : s ^ 2 = ε ^ 2 * n / 64 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hs2] at hB
  have hSlow : (n : ℝ) * (2 - c * ε ^ 2 / 128) < S.ncard := lt_of_lt_of_le (mul_lt_mul_of_pos_left hV hnpos) hScard
  have hpos : 0 < c * ε ^ 2 * n := by positivity
  linarith

end RotorLimit

open RotorLimit

/-- `t.multiple-sources` (ii) (65beea4 line 79, statement lines 80-81 and 89-94, proof lines 771-790): let `p ∈ ℝ²`
and `b_n ∈ ℤ²` with `b_n/√n → p`, and let `A^R_n` be the rotor aggregate of `σ_n = n δ_0 + n δ_{b_n}` (lines 65-66,
71-75). For every `ε > 0` and all sufficiently large `n`, uniformly over the rotor stacks,
`√n Ω(p)_ε ∩ ℤ² ⊂ A^R_n ⊂ √n Ω(p)^ε`.

(reading, as for the rotor lemmas: `∃ N, ∀ n ≥ N, ∀ ρ, IsRotorStack ρ → …`, with `N` after `p`,
`(b_n)` and `ε`; `x ∈ √n E` is `scaledSite n x ∈ E`; a complete sequence of legal moves from `σ_n` exists, and the set
`A` occupied by every such sequence lies between the two neighborhoods.)

The hypotheses `hinner` and `hdens` are the bodies of `Statement.l_ms_rotor_inner` (`l.ms-rotor-inner`) and
`Statement.l_ms_rotor_density` (`l.ms-rotor-density`), copied verbatim. The proof follows lines 771-790:

* lines 772-773: the inner inclusion and the existence of the aggregate from `hinner` with `K = closure Ω(p)_ε`;
* lines 773-777: `c` from `hdens`, and `δ > 0` with `|Ω(p)_{2δ}| > 2 - c ε²/128` (`exists_volume_innerNbhd_gt`,
  with `|Ω(p)| = 2` from `t.ms-oval`);
* lines 778-781: `hinner` with `K = closure Ω(p)_δ`, and at least `n |Ω(p)_{2δ}|` occupied sites of `√n Ω(p)_δ`
  (`mul_volume_innerNbhd_le_ncard`);
* lines 782-784: an occupied site `x` with `dist(x/√n, Ω(p)) ≥ ε`; `𝔹^∙(x, ε√n/4)` contains neither `0` nor `b_n`,
  as `0 ∈ Ω(p)` and `|b_n/√n - p| < ε/2` for large `n` (`ne_source_of_far`);
* lines 785-787: `hdens` with `s = ε√n/8` (`density_at_sources`) gives `c ε² n/64` occupied sites in
  `𝔹^∙(x, ε√n/8)`, which lies outside `√n Ω(p)` (`disjoint_innerNbhd_ball`);
* lines 787-789: together more than `2n` sites, against `ncard_aggregate` (`more_than_two_n`). -/
theorem t_multiple_sources_ii
    (hinner : ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ limitShape p →
        ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
          (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v) ∧
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v →
              ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → x ∈ A)
    (hdens : ∃ c : ℝ, 0 < c ∧
      ∀ σ : (Fin 2 → ℤ) → ℕ, (Function.support σ).Finite →
        ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
          (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v) ∧
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v →
            ∀ x ∈ A, ∀ s : ℝ, 1 ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), σ y = 0) →
              c * s ^ 2 ≤ ((A ∩ zdBallAt 2 x s).ncard : ℝ))
    (p : ℂ) (b : ℕ → Fin 2 → ℤ) (hb : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
      (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
        IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
        IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v →
          (∀ x : Fin 2 → ℤ, scaledSite n x ∈ innerNbhd (limitShape p) ε → x ∈ A) ∧
          (∀ x ∈ A, scaledSite n x ∈ outerNbhd (limitShape p) ε) := by
  set Ω := limitShape p with hΩ
  -- lines 772-773: `l.ms-rotor-inner` with `K = closure Ω(p)_ε`
  obtain ⟨N₁, hN₁⟩ := hinner p b hb _ (isCompact_closure_innerNbhd p ε) (closure_innerNbhd_subset _ hε)
  -- lines 773-777: the constant `c` of `l.ms-rotor-density`, and `δ > 0` with `|Ω(p)_{2δ}| > 2 - c ε²/128`
  obtain ⟨c, hc, hcd⟩ := density_at_sources hdens
  have hvol : volume Ω = 2 := Comparison.volume_limitShape (fun a ha => OvalTheorem.volume_oval ha) p
  have hvol' : 2 - c * ε ^ 2 / 128 < (volume Ω).toReal := by
    rw [hvol]
    have : 0 < c * ε ^ 2 / 128 := by positivity
    simp only [ENNReal.toReal_ofNat]
    linarith
  obtain ⟨δ, hδ, hδvol⟩ := exists_volume_innerNbhd_gt (isOpen_limitShape p) (by rw [hvol]; simp) hvol'
  -- lines 779-781: `l.ms-rotor-inner` with `K = closure Ω(p)_δ`
  obtain ⟨N₂, hN₂⟩ := hinner p b hb _ (isCompact_closure_innerNbhd p δ) (closure_innerNbhd_subset _ hδ)
  -- "for large `n`": `δ√n > 1`, `ε√n/8 ≥ 1`, and `|b_n/√n - p| < ε/2`
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h3 := hsq.eventually_gt_atTop (max (1 / δ) (8 / ε))
  have h4 := hb.eventually (ball_mem_nhds p (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop N₁).and ((eventually_ge_atTop N₂).and (h3.and h4)))
  refine ⟨N, fun n hn ρ hρ => ?_⟩
  obtain ⟨hn₁, hn₂, hn₃, hn₄⟩ := hN n hn
  obtain ⟨hex, hall⟩ := hN₁ n hn₁ ρ hρ
  refine ⟨hex, fun A v hAv => ⟨fun x hx => hall A v hAv x (subset_closure hx), fun x hxA => ?_⟩⟩
  -- lines 782-789: the outer inclusion, by contradiction
  by_contra hout
  have hfar : ∀ w ∈ Ω, ε ≤ dist (scaledSite n x) w := by
    intro w hw
    by_contra h
    exact hout (mem_outerNbhd_iff.2 ⟨w, hw, not_le.1 h⟩)
  have hsqpos : 0 < Real.sqrt n := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) hn₃)
  have hδn : 1 < δ * Real.sqrt n := by
    have := (le_max_left (1 / δ) (8 / ε)).trans_lt hn₃
    rw [div_lt_iff₀ hδ] at this
    linarith
  set s : ℝ := ε * Real.sqrt n / 8 with hs
  have hs1 : 1 ≤ s := by
    have := (le_max_right (1 / δ) (8 / ε)).trans_lt hn₃
    rw [div_lt_iff₀ hε] at this
    rw [hs]
    linarith
  -- lines 782-784: `𝔹^∙(x, ε√n/4)` contains no source
  have hnosrc : ∀ y ∈ zdBallAt 2 x (2 * s), y ≠ 0 ∧ y ≠ b n := fun y hy =>
    ne_source_of_far hε hfar hsqpos hn₄ (by
      have : zdNorm (y - x) < 2 * s := hy
      rw [hs] at this
      linarith)
  -- lines 785-787: `l.ms-rotor-density` with `s = ε√n/8`
  have hB := hcd n (b n) ρ hρ A v hAv x hxA s hs1 hnosrc
  -- lines 778-781: the occupied sites of `√n Ω(p)_δ`
  obtain ⟨hAfin, hAcard⟩ := ncard_aggregate n (b n) ρ A v hAv
  set S := {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ} with hSdef
  have hSA : S ⊆ A := fun y hy =>
    (hN₂ n hn₂ ρ hρ).2 A v hAv y (subset_closure (show scaledSite n y ∈ innerNbhd Ω δ from hy))
  have hSfin : S.Finite := hAfin.subset hSA
  have hScard := mul_volume_innerNbhd_le_ncard (Ω := Ω) hδ.le hδn hSfin
  -- lines 786-787: `𝔹^∙(x, ε√n/8)` lies outside `√n Ω(p)`
  have hdisj : Disjoint S (A ∩ zdBallAt 2 x s) :=
    (disjoint_innerNbhd_ball hε hfar hsqpos hs).mono_right inter_subset_right
  -- lines 787-789: more than `2n` sites
  exact more_than_two_n hc hsqpos hs hAfin hAcard hSA inter_subset_left hdisj hδvol hScard hSfin hB hε

end LaplacianGrowth.MultipleSources
