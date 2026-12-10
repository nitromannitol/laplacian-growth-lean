import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The exercises on lower semicontinuity of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

The steps of the solutions (`chapter-solutions.tex`, lines 126-202) of the exercises `x.liminf`, `x.openhalfline`,
`x.lowersemiinfimumattained`, `x.supremumoflsc` and `x.supremumofcontinuous` (chapter lines 2148-2184), one statement
per step, on the solutions' routes. The solutions argue with the book's definition of lower semicontinuity by
sequences (chapter line 125); the library's notion is Mathlib's `LowerSemicontinuousWithinAt`, and the first statement
below identifies the two, so that each step can be written with sequences as in the book.
-/

open Filter Topology Set Real

namespace LaplacianGrowth.Continuum.LscExercises

/-! ### The definition by sequences (chapter line 125) -/

/-- Chapter line 125 (65beea4), the book's definition of lower semicontinuity at a point: in a first countable space,
`u` is lower semicontinuous at `x` within `s` (Mathlib's notion) if and only if `u(x) ≤ liminf u(x_n)` for every
sequence `x_n → x` in `s`. FILL (identification of the definition): if `u(x) ≤ liminf` along the neighbourhood filter
then also along every sequence; conversely, if `u ≤ y < u(x)` at points arbitrarily near `x`, a sequence of such points
converges to `x` and has `liminf ≤ y`. -/
theorem lowerSemicontinuousWithinAt_iff_seq {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {γ : Type*} [CompleteLinearOrder γ] {u : E → γ} {s : Set E} {x : E} :
    LowerSemicontinuousWithinAt u s x ↔
      ∀ xs : ℕ → E, (∀ n, xs n ∈ s) → Tendsto xs atTop (𝓝 x) → u x ≤ liminf (fun n => u (xs n)) atTop := by
  constructor
  · intro h xs hxs hlim
    have hlim' : Tendsto xs atTop (𝓝[s] x) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hxs⟩
    have h2 : liminf u (𝓝[s] x) ≤ liminf (u ∘ xs) atTop := hlim'.liminf_le_liminf_comp
    exact h.le_liminf.trans h2
  · intro h y hy
    have hy' : y < u x := hy
    show ∀ᶠ z in 𝓝[s] x, y < u z
    by_contra hcon
    have hfreq : ∃ᶠ z in 𝓝[s] x, u z ≤ y ∧ z ∈ s :=
      ((not_eventually.1 hcon).mono fun z hz => not_lt.1 hz).and_eventually self_mem_nhdsWithin
    obtain ⟨xs, hxs, hle⟩ := exists_seq_forall_of_frequently hfreq
    have h1 := h xs (fun n => (hle n).2) (tendsto_nhdsWithin_iff.1 hxs).1
    have h2 : liminf (fun n => u (xs n)) atTop ≤ y :=
      liminf_le_of_frequently_le' (Eventually.of_forall fun n => (hle n).1).frequently
    exact absurd hy' (not_lt.2 (h1.trans h2))

/-! ### `x.liminf` -/

/-- `x.liminf` (65beea4 chapter line 2148; solution lines 127-130), first half: if the real function `u` on the open
set `Ω` is lower semicontinuous at `x ∈ Ω` (by sequences), then for every `ε > 0` there is a neighbourhood `U ⊂ Ω` of
`x` with `u ≥ u(x) - ε` on `U`. The solution's argument: otherwise choose `x_n ∈ 𝔹(x, 1/n)` (here `𝔹(x, 1/(n+1)) ∩ Ω`)
with `u(x_n) < u(x) - ε`, contradicting `u(x) ≤ liminf u(x_n)`. -/
theorem exists_nhds_of_seq_le_liminf {E : Type*} [PseudoMetricSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    {x : E} (hx : x ∈ Ω)
    (h : ∀ xs : ℕ → E, (∀ n, xs n ∈ Ω) → Tendsto xs atTop (𝓝 x) →
      (u x : EReal) ≤ liminf (fun n => (u (xs n) : EReal)) atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, U ⊆ Ω ∧ U ∈ 𝓝 x ∧ ∀ y ∈ U, u x - ε ≤ u y := by
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ y, y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩ Ω ∧ u y < u x - ε := by
    intro n
    by_contra hn
    refine hcon ⟨Metric.ball x (1 / ((n : ℝ) + 1)) ∩ Ω, inter_subset_right,
      Filter.inter_mem (Metric.ball_mem_nhds x (by positivity)) (hΩ.mem_nhds hx), fun y hy => ?_⟩
    by_contra hy'
    exact hn ⟨y, hy, not_le.1 hy'⟩
  choose xs hxs hlt using hex
  have hlim : Tendsto xs atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact (Metric.mem_ball.1 (hxs n).1).le
  have h1 := h xs (fun n => (hxs n).2) hlim
  have h2 : liminf (fun n => (u (xs n) : EReal)) atTop ≤ ((u x - ε : ℝ) : EReal) :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun n => EReal.coe_le_coe_iff.2 (hlt n).le).frequently
  have h3 : u x ≤ u x - ε := EReal.coe_le_coe_iff.1 (h1.trans h2)
  linarith

/-- `x.liminf` (65beea4 chapter line 2148; solution lines 132-139), second half: if for every `ε > 0` there is a
neighbourhood of `x` on which `u ≥ u(x) - ε`, then `u(x) ≤ liminf u(x_n)` for every sequence `x_n → x`. The solution's
argument: the points `x_n` eventually belong to the neighbourhood, hence `liminf u(x_n) ≥ u(x) - ε`; let `ε ↓ 0`. -/
theorem seq_le_liminf_of_forall_nhds {E : Type*} [TopologicalSpace E] {u : E → ℝ} {x : E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ U : Set E, U ∈ 𝓝 x ∧ ∀ y ∈ U, u x - ε ≤ u y) {xs : ℕ → E}
    (hlim : Tendsto xs atTop (𝓝 x)) : (u x : EReal) ≤ liminf (fun n => (u (xs n) : EReal)) atTop := by
  have hε : ∀ ε : ℝ, 0 < ε → ((u x - ε : ℝ) : EReal) ≤ liminf (fun n => (u (xs n) : EReal)) atTop := by
    intro ε hε
    obtain ⟨U, hU, hUu⟩ := h ε hε
    have hev : ∀ᶠ n in atTop, xs n ∈ U := hlim hU
    exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn => EReal.coe_le_coe_iff.2 (hUu _ hn))
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨a, hca, hau⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hau' : a < u x := EReal.coe_lt_coe_iff.1 hau
  have h1 := hε (u x - a) (sub_pos.2 hau')
  rw [sub_sub_cancel] at h1
  exact hca.trans_le h1

/-! ### `x.openhalfline` -/

/-- `x.openhalfline` (65beea4 chapter line 2159; solution lines 143-146), first half of Lemma `l.openhalfline`: if `u`
is lower semicontinuous (by sequences) in the open set `Ω`, then `L_a = {x ∈ Ω : u(x) > a}` is open. The solution's
argument: if `u(x) > a` but `L_a` contained no neighbourhood of `x`, there would be a sequence `x_n → x` (in `Ω`, which
is open) with `u(x_n) ≤ a`, contradicting lower semicontinuity at `x`. -/
theorem isOpen_halfline_of_seq {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → EReal}
    (h : ∀ x ∈ Ω, ∀ xs : ℕ → E, (∀ n, xs n ∈ Ω) → Tendsto xs atTop (𝓝 x) →
      u x ≤ liminf (fun n => u (xs n)) atTop) (a : ℝ) : IsOpen {x | x ∈ Ω ∧ (a : EReal) < u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hax⟩
  by_contra hcon
  have h0 : ∃ᶠ y in 𝓝 x, ¬ (y ∈ Ω ∧ (a : EReal) < u y) := not_eventually.1 hcon
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ Ω ∧ u y ≤ a :=
    (h0.and_eventually (hΩ.mem_nhds hx)).mono fun y hy => ⟨hy.2, not_lt.1 fun hlt => hy.1 ⟨hy.2, hlt⟩⟩
  obtain ⟨xs, hxs, hle⟩ := exists_seq_forall_of_frequently hfreq
  have h1 := h x hx xs (fun n => (hle n).1) hxs
  have h2 : liminf (fun n => u (xs n)) atTop ≤ a :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun n => (hle n).2).frequently
  exact absurd hax (not_lt.2 (h1.trans h2))

/-- `x.openhalfline` (65beea4 chapter line 2159; solution lines 148-152), second half of Lemma `l.openhalfline`: if
every `L_a = {x ∈ Ω : u(x) > a}` is open and `x_n → x ∈ Ω`, then `u(x) ≤ liminf u(x_n)`. The solution's argument: for
every `a < u(x)`, `x ∈ L_a`, so `x_n ∈ L_a` for all large `n` and `liminf u(x_n) ≥ a`; take the supremum over
`a < u(x)` (also when `u(x) = +∞`). -/
theorem seq_le_liminf_of_isOpen_halfline {E : Type*} [TopologicalSpace E] {Ω : Set E} {u : E → EReal}
    (h : ∀ a : ℝ, IsOpen {x | x ∈ Ω ∧ (a : EReal) < u x}) {x : E} (hx : x ∈ Ω) {xs : ℕ → E}
    (hlim : Tendsto xs atTop (𝓝 x)) : u x ≤ liminf (fun n => u (xs n)) atTop := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨a, hca, hau⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hev : ∀ᶠ n in atTop, xs n ∈ {x | x ∈ Ω ∧ (a : EReal) < u x} := hlim ((h a).mem_nhds ⟨hx, hau⟩)
  exact hca.trans_le (le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn => hn.2.le))

/-- `x.openhalfline` (65beea4 chapter line 2159; solution lines 142-153), Lemma `l.openhalfline`: on an open set `Ω`,
`u` is lower semicontinuous in `Ω` if and only if `L_a = {x ∈ Ω : u(x) > a}` is open for all `a ∈ ℝ`; from the two
halves `isOpen_halfline_of_seq` and `seq_le_liminf_of_isOpen_halfline` and the definition by sequences. -/
theorem openhalfline {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → EReal} : LowerSemicontinuousOn u Ω ↔ ∀ a : ℝ, IsOpen {x | x ∈ Ω ∧ (a : EReal) < u x} :=
  ⟨fun hu a => isOpen_halfline_of_seq hΩ (fun x hx => lowerSemicontinuousWithinAt_iff_seq.1 (hu x hx)) a,
    fun h _ hx => lowerSemicontinuousWithinAt_iff_seq.2 fun _ _ hlim => seq_le_liminf_of_isOpen_halfline h hx hlim⟩

/-! ### `x.lowersemiinfimumattained` -/

/-- Solution lines 163-164 (65beea4), the last sentence of the solution of `x.lowersemiinfimumattained`: once
`u(x) = m` for a point `x` with `u(x) > -∞`, "in particular `m > -∞`". -/
theorem iInf_ne_bot_of_eq {E : Type*} {K : Set E} {u : E → EReal} {x : E} (hbot : u x ≠ ⊥)
    (heq : u x = ⨅ y ∈ K, u y) : (⨅ y ∈ K, u y) ≠ ⊥ :=
  heq ▸ hbot

/-- `x.lowersemiinfimumattained` (65beea4 chapter line 2165; solution lines 156-164): if `u > -∞` is lower
semicontinuous (in the relative topology) on a nonempty compact set `K`, then `u(x) = inf_K u` for some `x ∈ K`, and
`inf_K u > -∞`. The solution's argument: let `m = inf_K u ∈ [-∞, ∞]` and choose `x_n ∈ K` with `u(x_n) → m` (FILL:
`exists_seq_tendsto_sInf`); by compactness a subsequence converges to a point `x ∈ K`, and by lower semicontinuity
`u(x) ≤ liminf u(x_n) = m`; since `m ≤ u(x)` by definition, equality holds, and in particular `m > -∞`
(`iInf_ne_bot_of_eq`). -/
theorem exists_eq_iInf_of_isCompact {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {K : Set E}
    (hK : IsCompact K) (hne : K.Nonempty) {u : E → EReal} (hbot : ∀ x ∈ K, u x ≠ ⊥)
    (hu : LowerSemicontinuousOn u K) : (∃ x ∈ K, u x = ⨅ y ∈ K, u y) ∧ (⨅ y ∈ K, u y) ≠ ⊥ := by
  obtain ⟨v, -, hvlim, hvmem⟩ := exists_seq_tendsto_sInf (S := u '' K) (hne.image u) (OrderBot.bddBelow _)
  rw [sInf_image] at hvlim
  choose y hyK hyv using hvmem
  have hyv' : (fun n => u (y n)) = v := funext hyv
  have hylim : Tendsto (fun n => u (y n)) atTop (𝓝 (⨅ y ∈ K, u y)) := hyv' ▸ hvlim
  obtain ⟨x, hxK, φ, hφ, hφlim⟩ := hK.tendsto_subseq hyK
  have h1 := lowerSemicontinuousWithinAt_iff_seq.1 (hu x hxK) (y ∘ φ) (fun n => hyK _) hφlim
  have h2 : liminf (fun n => u ((y ∘ φ) n)) atTop = ⨅ y ∈ K, u y :=
    (hylim.comp hφ.tendsto_atTop).liminf_eq
  have heq : u x = ⨅ y ∈ K, u y := le_antisymm (h1.trans h2.le) (iInf₂_le x hxK)
  exact ⟨⟨x, hxK, heq⟩, iInf_ne_bot_of_eq (hbot x hxK) heq⟩

/-! ### `x.supremumoflsc` -/

/-- `x.supremumoflsc` (65beea4 chapter line 2171; solution lines 168-174): if each `f ∈ 𝓕` is lower semicontinuous at
`x₀`, then so is `s(x) = sup_{f ∈ 𝓕} f(x)`. The solution's argument: let `x_n → x₀`; for each `f ∈ 𝓕`, lower
semicontinuity of `f` at `x₀` and `f ≤ s` give `f(x₀) ≤ liminf f(x_n) ≤ liminf s(x_n)`; take the supremum over
`f ∈ 𝓕`. -/
theorem lowerSemicontinuousWithinAt_biSup_seq {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {s : Set E} {x₀ : E} {F : Set (E → EReal)} (h : ∀ f ∈ F, LowerSemicontinuousWithinAt f s x₀) :
    LowerSemicontinuousWithinAt (fun x => ⨆ f ∈ F, f x) s x₀ := by
  refine lowerSemicontinuousWithinAt_iff_seq.2 fun xs hxs hlim => ?_
  show (⨆ f ∈ F, f x₀) ≤ liminf (fun n => ⨆ f ∈ F, f (xs n)) atTop
  refine iSup₂_le fun f hf => ?_
  have h1 := lowerSemicontinuousWithinAt_iff_seq.1 (h f hf) xs hxs hlim
  have h2 : liminf (fun n => f (xs n)) atTop ≤ liminf (fun n => ⨆ f ∈ F, f (xs n)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n => le_iSup₂ (f := fun (g : E → EReal) (_ : g ∈ F) => g (xs n)) f hf)
  exact h1.trans h2

/-! ### `x.supremumofcontinuous` -/

/-- Solution line 179 (65beea4): `arctan` on `[-∞, +∞]`, with `arctan(+∞) = π/2` (and `arctan(-∞) = -π/2`). -/
noncomputable def arctanE : EReal → ℝ
  | ⊥ => -(π / 2)
  | ⊤ => π / 2
  | (a : ℝ) => Real.arctan a

@[simp] theorem arctanE_top : arctanE ⊤ = π / 2 := rfl

@[simp] theorem arctanE_bot : arctanE ⊥ = -(π / 2) := rfl

@[simp] theorem arctanE_coe (a : ℝ) : arctanE (a : EReal) = Real.arctan a := rfl

/-- Solution line 181 (65beea4): `arctan a > -π/2` for `a ∈ (-∞, +∞]`. -/
theorem neg_pi_div_two_lt_arctanE {a : EReal} (ha : a ≠ ⊥) : -(π / 2) < arctanE a := by
  induction a with
  | bot => exact absurd rfl ha
  | coe a => exact Real.neg_pi_div_two_lt_arctan a
  | top =>
    show -(π / 2) < π / 2
    linarith [Real.pi_pos]

/-- Solution line 181 (65beea4): `arctan a ≤ π/2` for `a ∈ [-∞, +∞]`. -/
theorem arctanE_le_pi_div_two (a : EReal) : arctanE a ≤ π / 2 := by
  induction a with
  | bot =>
    show -(π / 2) ≤ π / 2
    linarith [Real.pi_pos]
  | coe a => exact (Real.arctan_lt_pi_div_two a).le
  | top => exact le_refl _

/-- Solution line 181 (65beea4): `arctan a ≥ -π/2` for `a ∈ [-∞, +∞]`. -/
theorem neg_pi_div_two_le_arctanE (a : EReal) : -(π / 2) ≤ arctanE a := by
  induction a with
  | bot => exact le_refl _
  | coe a => exact (Real.neg_pi_div_two_lt_arctan a).le
  | top =>
    show -(π / 2) ≤ π / 2
    linarith [Real.pi_pos]

/-- Solution line 180 (65beea4): `arctan` is increasing on `[-∞, +∞]` (FILL: `arctan` is increasing on `ℝ`, with
`arctan(+∞) = π/2` above and `arctan(-∞) = -π/2` below its values). -/
theorem arctanE_monotone : Monotone arctanE := by
  intro a b hab
  induction a with
  | bot => exact neg_pi_div_two_le_arctanE b
  | top =>
    rw [top_le_iff.1 hab]
  | coe a =>
    induction b with
    | bot => exact absurd (le_bot_iff.1 hab) (EReal.coe_ne_bot a)
    | coe b => exact Real.arctan_strictMono.monotone (EReal.coe_le_coe_iff.1 hab)
    | top => exact (Real.arctan_lt_pi_div_two a).le

/-- Solution line 180 (65beea4): `arctan` is continuous on `(-∞, +∞]` (FILL: at a real point it is the continuous
`arctan` of `ℝ`, `ℝ` being open in `[-∞, +∞]`; at `+∞` it is `arctan x → π/2` as `x → +∞`). -/
theorem continuousAt_arctanE {a : EReal} (ha : a ≠ ⊥) : ContinuousAt arctanE a := by
  induction a with
  | bot => exact absurd rfl ha
  | coe a =>
    have h : ContinuousAt (arctanE ∘ ((↑) : ℝ → EReal)) a := Real.continuous_arctan.continuousAt
    exact EReal.isOpenEmbedding_coe.continuousAt_iff.1 h
  | top =>
    show Tendsto arctanE (𝓝 ⊤) (𝓝 (π / 2))
    refine EReal.nhds_top_basis.tendsto_left_iff.2 fun V hV => ?_
    obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.1
      (tendsto_def.1 (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) V hV)
    refine ⟨R, trivial, fun y hy => ?_⟩
    induction y with
    | bot => exact absurd (show (R : EReal) < ⊥ from hy) not_lt_bot
    | coe y => exact hR y (EReal.coe_lt_coe_iff.1 hy).le
    | top => exact mem_of_mem_nhds hV

/-- Solution lines 179-180 (65beea4), `arctan` is increasing on `[-∞, +∞]` with inverse `tan`, strict form: for
`t ∈ (-π/2, π/2)`, `t < arctan a` if and only if `tan t < a`. -/
theorem lt_arctanE_iff {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) {a : EReal} :
    t < arctanE a ↔ ((Real.tan t : ℝ) : EReal) < a := by
  induction a with
  | bot => exact ⟨fun h => absurd h (not_lt.2 ht.1.le), fun h => absurd h not_lt_bot⟩
  | coe a =>
    rw [EReal.coe_lt_coe_iff]
    constructor
    · intro h
      have h1 := Real.strictMonoOn_tan ht ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩ h
      rwa [Real.tan_arctan] at h1
    · intro h
      have h1 := Real.arctan_strictMono h
      rwa [Real.arctan_tan ht.1 ht.2] at h1
  | top => exact ⟨fun _ => EReal.coe_lt_top _, fun _ => ht.2⟩

/-- Solution lines 179-180 (65beea4), `arctan` is increasing on `[-∞, +∞]` with inverse `tan`, weak form: for
`t ∈ (-π/2, π/2)`, `t ≤ arctan a` if and only if `tan t ≤ a`. -/
theorem le_arctanE_iff {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) {a : EReal} :
    t ≤ arctanE a ↔ ((Real.tan t : ℝ) : EReal) ≤ a := by
  induction a with
  | bot => exact ⟨fun h => absurd h (not_le.2 ht.1), fun h => absurd h (not_le.2 (EReal.bot_lt_coe _))⟩
  | coe a =>
    rw [EReal.coe_le_coe_iff]
    constructor
    · intro h
      have h1 := Real.strictMonoOn_tan.monotoneOn ht
        ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩ h
      rwa [Real.tan_arctan] at h1
    · intro h
      have h1 := Real.arctan_strictMono.monotone h
      rwa [Real.arctan_tan ht.1 ht.2] at h1
  | top => exact ⟨fun _ => le_top, fun _ => ht.2.le⟩

section Family

variable {X : Type*} [PseudoMetricSpace X] {K : Set X}

/-- Solution line 179 (65beea4): `ψ = arctan ∘ u`. -/
noncomputable def psi (u : X → EReal) (x : X) : ℝ := arctanE (u x)

omit [PseudoMetricSpace X] in
/-- Solution line 181 (65beea4): `ψ > -π/2` on `K`, where `u > -∞`. -/
theorem neg_pi_div_two_lt_psi {u : X → EReal} (hbot : ∀ x ∈ K, u x ≠ ⊥) :
    ∀ y ∈ K, -(π / 2) < psi u y := fun y hy => neg_pi_div_two_lt_arctanE (hbot y hy)

omit [PseudoMetricSpace X] in
/-- Solution line 181 (65beea4): `ψ ≤ π/2`. -/
theorem psi_le_pi_div_two (u : X → EReal) : ∀ y ∈ K, psi u y ≤ π / 2 := fun _ _ => arctanE_le_pi_div_two _

/-- Solution lines 179-182 (65beea4): since `arctan` is continuous and increasing on `(-∞, +∞]`
(`continuousAt_arctanE`, `arctanE_monotone`), the function `ψ = arctan ∘ u : K → (-π/2, π/2]` is lower semicontinuous
in the relative topology (a continuous increasing function of a lower semicontinuous function,
`ContinuousAt.comp_lowerSemicontinuousWithinAt`; `u(x) ∈ (-∞, +∞]` on `K`). -/
theorem lowerSemicontinuousOn_psi {u : X → EReal} (hu : LowerSemicontinuousOn u K) (hbot : ∀ x ∈ K, u x ≠ ⊥) :
    LowerSemicontinuousOn (psi u) K := fun x hx =>
  (continuousAt_arctanE (hbot x hx)).comp_lowerSemicontinuousWithinAt (hu x hx) arctanE_monotone

/-- Solution lines 188-189 (65beea4): for `ψ` lower semicontinuous on `K` (relative topology), `x ∈ K` and `ε > 0`,
there is `δ > 0` with `ψ ≥ ψ(x) - ε` on `K ∩ 𝔹(x, δ)` (the form of `x.liminf`). -/
theorem exists_delta {ψ : X → ℝ} (hψ : LowerSemicontinuousOn ψ K) {x : X} (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, dist y x < δ → ψ x - ε ≤ ψ y := by
  have h1 : ∀ᶠ y in 𝓝[K] x, ψ x - ε < ψ y := hψ x hx (ψ x - ε) (show ψ x - ε < ψ x by linarith)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  exact ⟨δ, hδ, fun y hy hd => le_of_lt (hsub ⟨Metric.mem_ball.2 hd, hy⟩)⟩

/-- Solution lines 182-186 (65beea4; solution of `x.supremumofcontinuous`): `f_n(x) = inf_{y ∈ K} {ψ(y) + n|x - y|}`.
DIFFERENCE OF FORM (E-052): line 184, the infimum is `ciInf` in ℝ (conditionally
complete): nonempty `K` and the printed lower bound `-π/2` (`fSeq_bddBelow`) are its side conditions; `n = 0` is defined
but not used (the printed `n ≥ 1`). -/
noncomputable def fSeq (K : Set X) (ψ : X → ℝ) (n : ℕ) (x : X) : ℝ := ⨅ y : K, (ψ y + n * dist x y)

/-- Solution line 187 (65beea4): the terms `ψ(y) + n|x - y|`, `y ∈ K`, are bounded below by `-π/2`. -/
theorem fSeq_bddBelow {ψ : X → ℝ} (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) (x : X) :
    BddBelow (range fun y : K => ψ y + n * dist x y) := by
  refine ⟨-(π / 2), ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 := hlow y y.2
  have h2 : 0 ≤ (n : ℝ) * dist x (y : X) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  show -(π / 2) ≤ ψ y + n * dist x y
  linarith

/-- Solution lines 184-187 (65beea4): `f_n(x) ≤ ψ(y) + n|x - y|` for `y ∈ K`. -/
theorem fSeq_le_add {ψ : X → ℝ} (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) (x : X) {y : X} (hy : y ∈ K) :
    fSeq K ψ n x ≤ ψ y + n * dist x y :=
  ciInf_le (fSeq_bddBelow hlow n x) (⟨y, hy⟩ : K)

/-- Solution line 187 (65beea4): `-π/2 ≤ f_n`. -/
theorem neg_pi_div_two_le_fSeq {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) (x : X) :
    -(π / 2) ≤ fSeq K ψ n x := by
  haveI := hne.to_subtype
  show -(π / 2) ≤ ⨅ y : K, (ψ y + n * dist x y)
  refine le_ciInf fun y => ?_
  have h1 := hlow y y.2
  have h2 : 0 ≤ (n : ℝ) * dist x (y : X) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  linarith

/-- Solution line 187 (65beea4): `f_n ≤ ψ` on `K` (the term `y = x`). -/
theorem fSeq_le {ψ : X → ℝ} (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) {x : X} (hx : x ∈ K) :
    fSeq K ψ n x ≤ ψ x := by
  have h := fSeq_le_add hlow n x hx
  rwa [dist_self, mul_zero, add_zero] at h

/-- Solution line 187 (65beea4): each `f_n` is `n`-Lipschitz, in the form `f_n(x) ≤ f_n(x') + n|x - x'|` (FILL: by
the triangle inequality, term by term). -/
theorem fSeq_le_fSeq_add {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) (x x' : X) :
    fSeq K ψ n x ≤ fSeq K ψ n x' + n * dist x x' := by
  haveI := hne.to_subtype
  have h : fSeq K ψ n x - n * dist x x' ≤ fSeq K ψ n x' := by
    show fSeq K ψ n x - n * dist x x' ≤ ⨅ y : K, (ψ y + n * dist x' y)
    refine le_ciInf fun y => ?_
    have h1 := fSeq_le_add hlow n x y.2
    have h2 : (n : ℝ) * dist x (y : X) ≤ n * (dist x x' + dist x' y) :=
      mul_le_mul_of_nonneg_left (dist_triangle x x' y) (Nat.cast_nonneg n)
    rw [mul_add] at h2
    linarith
  linarith

/-- Solution line 187 (65beea4): each `f_n` is continuous, being `n`-Lipschitz. -/
theorem fSeq_continuous {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (n : ℕ) :
    Continuous (fSeq K ψ n) :=
  (LipschitzWith.of_le_add_mul' (n : ℝ) (fSeq_le_fSeq_add hne hlow n)).continuous

/-- Solution lines 188-190 (65beea4): if `ψ ≥ c` on `K ∩ 𝔹(x, δ)`, then, since the terms with `|y - x| ≥ δ` are at
least `-π/2 + nδ`, `f_n(x) ≥ c` once `c ≤ -π/2 + nδ`. -/
theorem le_fSeq_of_near {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y) {n : ℕ} {x : X}
    {c δ : ℝ} (hc : ∀ y ∈ K, dist y x < δ → c ≤ ψ y) (hcδ : c ≤ -(π / 2) + n * δ) : c ≤ fSeq K ψ n x := by
  haveI := hne.to_subtype
  show c ≤ ⨅ y : K, (ψ y + n * dist x y)
  refine le_ciInf fun y => ?_
  have h0 : 0 ≤ (n : ℝ) * dist x (y : X) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  by_cases h : dist (y : X) x < δ
  · have h1 := hc y y.2 h
    linarith
  · have h1 : δ ≤ dist x (y : X) := by
      rw [dist_comm]
      exact not_lt.1 h
    have h2 : (n : ℝ) * δ ≤ n * dist x (y : X) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    have h3 := hlow y y.2
    linarith

/-- Solution lines 187-191 (65beea4): given `x ∈ K` and `ε > 0`, `f_n(x) ≥ ψ(x) - ε` once `nδ ≥ π`, with `δ > 0`
such that `ψ ≥ ψ(x) - ε` on `K ∩ 𝔹(x, δ)`; with `f_n ≤ ψ` this is `f_n(x) → ψ(x)`. -/
theorem exists_le_fSeq {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y)
    (hup : ∀ y ∈ K, ψ y ≤ π / 2) (hψ : LowerSemicontinuousOn ψ K) {x : X} (hx : x ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ψ x - ε ≤ fSeq K ψ n x := by
  obtain ⟨δ, hδ, hδψ⟩ := exists_delta hψ hx hε
  obtain ⟨N, hN⟩ := exists_nat_ge (π / δ)
  refine ⟨N, fun n hn => le_fSeq_of_near hne hlow hδψ ?_⟩
  have h1 : π ≤ N * δ := (div_le_iff₀ hδ).1 hN
  have h2 : (N : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hδ.le
  have h3 := hup x hx
  linarith

/-- Solution line 191 (65beea4), "`f_n(x) ↑ ψ(x)`", the increase: `f_n(x) ≤ f_{n+1}(x)` (FILL: `n|x - y|`
increases with `n`, term by term). -/
theorem fSeq_mono {ψ : X → ℝ} (hlow : ∀ y ∈ K, -(π / 2) < ψ y) (x : X) : Monotone fun n => fSeq K ψ n x := by
  intro n m hnm
  show (⨅ y : K, (ψ y + n * dist x y)) ≤ ⨅ y : K, (ψ y + m * dist x y)
  refine ciInf_mono (fSeq_bddBelow hlow n x) fun y => ?_
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnm : (n : ℝ) ≤ m) (dist_nonneg (x := x) (y := (y : X)))
  linarith

/-- Solution line 191 (65beea4), "hence `f_n(x) ↑ ψ(x)`", the limit: `f_n(x) → ψ(x)` for `x ∈ K`, from
`ψ(x) - ε ≤ f_n(x)` for large `n` (`exists_le_fSeq`) and `f_n ≤ ψ` (`fSeq_le`). -/
theorem tendsto_fSeq {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y)
    (hup : ∀ y ∈ K, ψ y ≤ π / 2) (hψ : LowerSemicontinuousOn ψ K) {x : X} (hx : x ∈ K) :
    Tendsto (fun n => fSeq K ψ n x) atTop (𝓝 (ψ x)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => Eventually.of_forall fun n => (fSeq_le hlow n hx).trans_lt hc⟩
  obtain ⟨N, hN⟩ := exists_le_fSeq hne hlow hup hψ hx (ε := (ψ x - c) / 2) (by linarith)
  exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; linarith⟩

/-- Solution lines 192-193 (65beea4): if `f_n(x) ≤ -π/2`, "there are points `y_k ∈ K` with
`ψ(y_k) + n|x - y_k| → -π/2`" (FILL: by the definition of the infimum, `y_k` with
`ψ(y_k) + n|x - y_k| < -π/2 + 1/(k+1)`; these terms are `≥ -π/2`). -/
theorem exists_seq_of_fSeq_le {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y) {n : ℕ} {x : X}
    (hle : fSeq K ψ n x ≤ -(π / 2)) :
    ∃ y : ℕ → X, (∀ k, y k ∈ K) ∧ Tendsto (fun k => ψ (y k) + n * dist x (y k)) atTop (𝓝 (-(π / 2))) := by
  haveI := hne.to_subtype
  have h : ∀ k : ℕ, ∃ y : K, ψ y + n * dist x y < -(π / 2) + 1 / ((k : ℝ) + 1) := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact exists_lt_of_ciInf_lt (lt_of_le_of_lt hle (by linarith))
  choose y hy using h
  refine ⟨fun k => y k, fun k => (y k).2, ?_⟩
  have hup : Tendsto (fun k : ℕ => -(π / 2) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (-(π / 2))) := by
    have h1 := (tendsto_const_nhds (x := -(π / 2))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) (fun k => (hy k).le)
  have h1 := hlow _ (y k).2
  have h2 : 0 ≤ (n : ℝ) * dist x (y k : X) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  show -(π / 2) ≤ ψ (y k) + n * dist x (y k)
  linarith

/-- Solution lines 193-194 (65beea4): for `n ≥ 1`, `ψ(y_k) + n|x - y_k| → -π/2` "forces `y_k → x` and
`ψ(y_k) → -π/2`" (FILL: `|x - y_k| ≤ n|x - y_k| ≤ ψ(y_k) + n|x - y_k| + π/2` as `ψ > -π/2`, and
`-π/2 < ψ(y_k) ≤ ψ(y_k) + n|x - y_k|`). -/
theorem tendsto_of_tendsto_add {ψ : X → ℝ} (hlow : ∀ y ∈ K, -(π / 2) < ψ y) {n : ℕ} (hn : 1 ≤ n) {x : X}
    {y : ℕ → X} (hy : ∀ k, y k ∈ K)
    (h : Tendsto (fun k => ψ (y k) + n * dist x (y k)) atTop (𝓝 (-(π / 2)))) :
    Tendsto y atTop (𝓝 x) ∧ Tendsto (fun k => ψ (y k)) atTop (𝓝 (-(π / 2))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : Tendsto (fun k => ψ (y k) + n * dist x (y k) - -(π / 2)) atTop (𝓝 0) := by
    have h1 := h.sub_const (-(π / 2))
    rwa [sub_self] at h1
  refine ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsub), ?_⟩
  · have h1 := hlow _ (hy k)
    have h0 : 0 ≤ dist x (y k) := dist_nonneg
    have h2 : dist x (y k) ≤ n * dist x (y k) := le_mul_of_one_le_left h0 hn'
    rw [dist_comm]
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun k => (hlow _ (hy k)).le) fun k => ?_
    have h0 : 0 ≤ (n : ℝ) * dist x (y k) := mul_nonneg (Nat.cast_nonneg n) dist_nonneg
    show ψ (y k) ≤ ψ (y k) + n * dist x (y k)
    linarith

/-- Solution lines 194-195 (65beea4), lower semicontinuity at `x` along the sequence `y_k`: if `y_k ∈ K`, `y_k → x`
and `ψ(y_k) → L`, then `ψ(x) ≤ L`. This is the book's definition by sequences (chapter line 125),
`ψ(x) ≤ liminf ψ(y_k) = L`, through `lowerSemicontinuousWithinAt_iff_seq` for `ψ` read in `[-∞, +∞]`. -/
theorem le_of_tendsto_seq {ψ : X → ℝ} {x : X} (hψ : LowerSemicontinuousWithinAt ψ K x) {y : ℕ → X}
    (hy : ∀ k, y k ∈ K) (hlim : Tendsto y atTop (𝓝 x)) {L : ℝ} (hL : Tendsto (fun k => ψ (y k)) atTop (𝓝 L)) :
    ψ x ≤ L := by
  have h1 : LowerSemicontinuousWithinAt (fun z => (ψ z : EReal)) K x :=
    continuous_coe_real_ereal.continuousAt.comp_lowerSemicontinuousWithinAt hψ EReal.coe_strictMono.monotone
  have h2 := lowerSemicontinuousWithinAt_iff_seq.1 h1 y hy hlim
  have h3 : liminf (fun k => (ψ (y k) : EReal)) atTop = (L : EReal) :=
    ((continuous_coe_real_ereal.tendsto L).comp hL).liminf_eq
  exact EReal.coe_le_coe_iff.1 (h2.trans h3.le)

/-- Solution lines 191-195 (65beea4): `f_n(x) > -π/2` for `x ∈ K` and `n ≥ 1`. The solution's argument: otherwise
there are points `y_k ∈ K` with `ψ(y_k) + n|x - y_k| → -π/2` (`exists_seq_of_fSeq_le`), which forces `y_k → x` and
`ψ(y_k) → -π/2` (`tendsto_of_tendsto_add`) `< ψ(x)`, contradicting lower semicontinuity at `x`
(`le_of_tendsto_seq`). -/
theorem neg_pi_div_two_lt_fSeq {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y)
    (hψ : LowerSemicontinuousOn ψ K) {x : X} (hx : x ∈ K) {n : ℕ} (hn : 1 ≤ n) : -(π / 2) < fSeq K ψ n x := by
  by_contra hcon
  obtain ⟨y, hyK, hy⟩ := exists_seq_of_fSeq_le hne hlow (not_lt.1 hcon)
  obtain ⟨hyx, hψy⟩ := tendsto_of_tendsto_add hlow hn hyK hy
  exact absurd (hlow x hx) (not_lt.2 (le_of_tendsto_seq (hψ x hx) hyK hyx hψy))

/-- Solution line 197 (65beea4): `min{a, π/2 - 1/n} ∈ (-π/2, π/2)` for `a > -π/2` and `n ≥ 1`. -/
theorem min_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : -(π / 2) < a) :
    min a (π / 2 - 1 / n) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 : (0 : ℝ) < 1 / n := one_div_pos.2 hn0
  have h2 : (1 : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hn)
  have h3 := Real.pi_gt_three
  exact ⟨lt_min ha (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

/-- Solution lines 196-198 (65beea4): `g_n = tan(min{f_n, π/2 - 1/n})`. -/
noncomputable def gSeq (K : Set X) (ψ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  Real.tan (min (fSeq K ψ n x) (π / 2 - 1 / n))

/-- Solution lines 196-199 (65beea4): `g_n` is continuous (and real valued) on `K`, for `n ≥ 1`: `min{f_n, π/2 - 1/n}`
is continuous with values in `(-π/2, π/2)` on `K`, where `tan` is continuous. -/
theorem gSeq_continuousOn {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y)
    (hψ : LowerSemicontinuousOn ψ K) {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (gSeq K ψ n) K := by
  have hcont : Continuous fun x => min (fSeq K ψ n x) (π / 2 - 1 / n) :=
    (fSeq_continuous hne hlow n).min continuous_const
  have hmaps : MapsTo (fun x => min (fSeq K ψ n x) (π / 2 - 1 / n)) K (Ioo (-(π / 2)) (π / 2)) :=
    fun x hx => min_mem_Ioo hn (neg_pi_div_two_lt_fSeq hne hlow hψ hx hn)
  exact Real.continuousOn_tan_Ioo.comp hcont.continuousOn hmaps

/-- Solution line 199 (65beea4): `g_n ≤ u` on `K`, for `n ≥ 1`, since `min{f_n, π/2 - 1/n} ≤ f_n ≤ ψ = arctan ∘ u`. -/
theorem gSeq_le {u : X → EReal} (hne : K.Nonempty) (hu : LowerSemicontinuousOn u K) (hbot : ∀ x ∈ K, u x ≠ ⊥)
    {x : X} (hx : x ∈ K) {n : ℕ} (hn : 1 ≤ n) : ((gSeq K (psi u) n x : ℝ) : EReal) ≤ u x := by
  have hlow := neg_pi_div_two_lt_psi hbot
  have ht := min_mem_Ioo hn (neg_pi_div_two_lt_fSeq hne hlow (lowerSemicontinuousOn_psi hu hbot) hx hn)
  show ((Real.tan (min (fSeq K (psi u) n x) (π / 2 - 1 / n)) : ℝ) : EReal) ≤ u x
  refine (le_arctanE_iff ht).1 ?_
  exact (min_le_left _ _).trans (fSeq_le hlow n hx)

/-- Solution lines 199-200 (65beea4): `min{f_n(x), π/2 - 1/n} → ψ(x)` for `x ∈ K` (FILL: `f_n(x) → ψ(x)`
(`tendsto_fSeq`), `π/2 - 1/n → π/2` and `ψ(x) ≤ π/2`). -/
theorem tendsto_min_fSeq {ψ : X → ℝ} (hne : K.Nonempty) (hlow : ∀ y ∈ K, -(π / 2) < ψ y)
    (hup : ∀ y ∈ K, ψ y ≤ π / 2) (hψ : LowerSemicontinuousOn ψ K) {x : X} (hx : x ∈ K) :
    Tendsto (fun n : ℕ => min (fSeq K ψ n x) (π / 2 - 1 / n)) atTop (𝓝 (ψ x)) := by
  have h1 : Tendsto (fun n : ℕ => π / 2 - 1 / (n : ℝ)) atTop (𝓝 (π / 2)) := by
    have h := (tendsto_const_nhds (x := π / 2)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [sub_zero] at h
  have h2 := (tendsto_fSeq hne hlow hup hψ hx).min h1
  rwa [min_eq_left (hup x hx)] at h2

/-- Solution lines 199-200 (65beea4): `g_n(x) → u(x)` for every `x ∈ K`, with `tan(π/2) = +∞` (the limit in
`[-∞, +∞]`). FILL: for real `a < u(x)`, `arctan a < ψ(x)`, so `arctan a < min{f_n(x), π/2 - 1/n}` for large `n`
(`tendsto_min_fSeq`) and then `a < g_n(x)` as `tan` is increasing on `(-π/2, π/2)`; above, `g_n ≤ u` (`gSeq_le`). -/
theorem tendsto_gSeq {u : X → EReal} (hne : K.Nonempty) (hu : LowerSemicontinuousOn u K)
    (hbot : ∀ x ∈ K, u x ≠ ⊥) {x : X} (hx : x ∈ K) :
    Tendsto (fun n => ((gSeq K (psi u) n x : ℝ) : EReal)) atTop (𝓝 (u x)) := by
  have hlow := neg_pi_div_two_lt_psi hbot
  have hψ := lowerSemicontinuousOn_psi hu hbot
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => eventually_atTop.2 ⟨1, fun n hn =>
    (gSeq_le hne hu hbot hx hn).trans_lt hc⟩⟩
  obtain ⟨a, hca, hau⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hta : Real.arctan a ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩
  have hlt : Real.arctan a < psi u x := (lt_arctanE_iff hta).2 (by rw [Real.tan_arctan]; exact hau)
  filter_upwards [(tendsto_min_fSeq hne hlow (psi_le_pi_div_two u) hψ hx).eventually (lt_mem_nhds hlt),
    eventually_ge_atTop 1] with n hn hn1
  have ht := min_mem_Ioo hn1 (neg_pi_div_two_lt_fSeq hne hlow hψ hx hn1)
  have h1 := Real.strictMonoOn_tan hta ht hn
  rw [Real.tan_arctan] at h1
  exact hca.trans (EReal.coe_lt_coe_iff.2 h1)

/-- `x.supremumofcontinuous` (65beea4 chapter line 2177; solution lines 178-201), both parts, without compactness: if
`u : K → ℝ ∪ {+∞}` is lower semicontinuous (in the relative topology) on a subset `K` of a metric space, there is a
family `𝓕` of continuous functions `K → ℝ` with `u(x) = sup_{f ∈ 𝓕} f(x)` for all `x ∈ K`. The solution's family
`{g_n : n ≥ 1}`: each `g_n` is continuous on `K` (`gSeq_continuousOn`), `g_n ≤ u` (`gSeq_le`) and `g_n(x) → u(x)`
(`tendsto_gSeq`), so `u(x) = sup_n g_n(x)`. FILL: for `K = ∅` the same family serves, every function being continuous
on `∅`. -/
theorem exists_family {u : X → EReal} (hu : LowerSemicontinuousOn u K) (hbot : ∀ x ∈ K, u x ≠ ⊥) :
    ∃ F : Set (X → ℝ), (∀ f ∈ F, ContinuousOn f K) ∧ ∀ x ∈ K, u x = ⨆ f ∈ F, (f x : EReal) := by
  refine ⟨{g | ∃ n : ℕ, 1 ≤ n ∧ g = gSeq K (psi u) n}, ?_, fun x hx => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rcases K.eq_empty_or_nonempty with hK | hne
    · rw [hK]
      exact continuousOn_empty _
    · exact gSeq_continuousOn hne (neg_pi_div_two_lt_psi hbot) (lowerSemicontinuousOn_psi hu hbot) hn
  · have hne : K.Nonempty := ⟨x, hx⟩
    refine le_antisymm ?_ (iSup₂_le ?_)
    · refine le_of_tendsto (tendsto_gSeq hne hu hbot hx) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
      exact le_iSup₂ (f := fun (g : X → ℝ) (_ : g ∈ {g | ∃ n : ℕ, 1 ≤ n ∧ g = gSeq K (psi u) n}) =>
        ((g x : ℝ) : EReal)) (gSeq K (psi u) n) ⟨n, hn, rfl⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact gSeq_le hne hu hbot hx hn

end Family

end LaplacianGrowth.Continuum.LscExercises
