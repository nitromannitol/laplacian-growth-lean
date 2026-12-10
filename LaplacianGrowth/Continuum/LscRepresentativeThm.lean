import LaplacianGrowth.Continuum.LscRepresentative
import LaplacianGrowth.Continuum.LscExercises

/-!
# `t.lscrepresentative` and `c.allballs-superharmonic` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Theorem `t.lscrepresentative` (statement lines 681-697, proof lines 699-739) and Corollary `c.allballs-superharmonic`
(statement lines 743-746, proof lines 748-752). The proofs follow the book's, in the book's order (FILL = a step the book
leaves to the reader; the analytic lemmas on averages are in `Continuum/LscRepresentative.lean`). Map of the Lean names to
the book:

* `eBallAvg_antitone`, (a) (lines 700-711). "By the remark after `d.ballaverage`, `Avg_ε u` is continuous in `Ω_ε`"
  (lines 700-701): `continuousAt_eBallAvg_of_superharmonic`; "and it is superharmonic there by `l.averagesaresuperharmonic`(a)"
  (line 701): `SmallBalls.isSuperharmonicAt_eBallAvg`. `l.monotonicityofaverages` (line 702) for the continuous superharmonic
  function `Avg_ε u` on `Ω_ε` (the set of the points whose closed ball of radius `ε` lies in `Ω`) gives `eq:twoavgs-change`
  (lines 703-707), `Avg_R Avg_ε u ≤ Avg_r Avg_ε u` on `Ω_{R+ε}`: `Averages.ballAvg_le_ballAvg`. "By Fubini's theorem, the two
  sides equal `Avg_ε(Avg_R u)` and `Avg_ε(Avg_r u)`" (lines 708-709): `setAverage_eBallAvg_comm`. "Since `Avg_R u` and `Avg_r u`
  are continuous, taking `ε ↓ 0` we obtain `Avg_R u ≤ Avg_r u` on `Ω_R`" (lines 709-711): `tendsto_setAverage_eBallAvg` and
  `le_of_tendsto_of_tendsto`.
* `tildeU` (lines 693 and 713, `ũ(x) = lim_{ε↓0} Avg_ε u(x)`). FILL: the limit is the increasing limit, hence the supremum
  `sup_ε Avg_ε u(x)` over the radii `ε` with `𝔹̄(x, ε) ⊂ Ω` (the function equals `⊥` off `Ω`); `tendsto_tildeU` is the book's
  "so the limit `ũ(x)` exists" (line 713) from (a).
* `lowerSemicontinuous_tildeU` (lines 713-714, "as an increasing limit of continuous functions, `ũ` is lower semicontinuous
  (Exercise `x.supremumoflsc`)"): the exercise, in the library form `LscExercises.lowerSemicontinuousWithinAt_biSup_seq`
  (lower semicontinuity at a point; its proof is the printed Solution `supremumoflsc`, `chapter-solutions.tex` lines
  167-175), applied at a fixed `x ∈ Ω` to the family `{Avg_ε u extended by ⊥ off Ω_ε : 0 < ε < ε₀}` (`avgExt`), with
  `𝔹̄(x, 2ε₀) ⊂ Ω`. Each member is continuous at `x` (`continuousAt_avgExt`: `Ω_ε` is a neighbourhood of `x`). FILL
  (`iSup_avgExt_eq`): the supremum of the family agrees with `ũ` near `x`, as `Avg_ε u` increases as `ε ↓ 0` (line 713).
* `tildeU_le` (lines 714-715, "the mean value inequality `eq:meanvalueineq` gives `ũ ≤ u`"): `Avg_ε u(x) ≤ u(x)` for small `ε`
  and `le_of_tendsto`.
* `isEL1On_tildeU` (lines 715-718, "the function `Avg_δ u` is continuous and `Avg_δ u ≤ ũ ≤ u`; hence `ũ` is locally
  integrable"). FILL: the integrable function `|Avg_δ u| + |u|` bounds `ũ` (finite almost everywhere), and `ũ` is measurable,
  being lower semicontinuous.
* `tildeU_ae_eq_ball` (lines 720-734, `ũ = u` almost everywhere on `𝔹(x, R)`): the chain
  `Avg_ε(Avg_R u)(x) = Avg_R(Avg_ε u)(x) ≤ Avg_R ũ(x) ≤ Avg_R u(x)` for small `ε` (lines 725-729: `setAverage_eBallAvg_comm`,
  `setAverage_mono_ae`), the left side tends to `Avg_R u(x)` as `Avg_R u` is continuous at `x` (line 731:
  `tendsto_setAverage_eBallAvg`), so `Avg_R ũ(x) = Avg_R u(x)` (line 732), and the nonnegative difference `u - ũ` has integral
  zero, so it vanishes almost everywhere (`integral_eq_zero_iff_of_nonneg_ae`, lines 732-734). `tildeU_ae_eq` is "countably
  many such balls cover `Ω`" (line 734, `TopologicalSpace.countable_cover_nhdsWithin`).
* `isSuperharmonicOn_tildeU` (lines 736-738): `Avg_R ũ = Avg_R u` as `ũ = u` almost everywhere, `Avg_R u ≤ Avg_r u` for
  `0 < r < R` by (a), and `Avg_r u(y) → ũ(y)`, so `Avg_R ũ ≤ ũ`. FILL: the definition `IsSuperharmonicAt` asks the mean value
  inequality only for the balls in a neighbourhood `W` of the point, with `ũ ∈ L¹(W)`; take `W = 𝔹(x, ρ)` with `𝔹̄(x, 2ρ) ⊂ Ω`.
* `allballs_superharmonic` (lines 748-752): `Avg_r u(x) ≤ u(x)` for small `r` (definition `d.superharmonic`), and (a).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.LscRepresentativeThm

open LscRepresentative

variable {d : ℕ}

/-! ### (a) -/

/-- `t.lscrepresentative`(a) (lines 685-690 and 700-711): for `u` superharmonic in the open set `Ω ⊂ ℝ^d`, `0 < r < R`
and `𝔹̄(x, R) ⊂ Ω` (`x ∈ Ω_R`), `Avg_R u(x) ≤ Avg_r u(x)`. -/
theorem eBallAvg_antitone (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hxR : closedBall x R ⊆ Ω) : eBallAvg u x R ≤ eBallAvg u x r := by
  have hR : 0 < R := hr.trans hrR
  obtain ⟨R', hRR', hxR'⟩ := AllBalls.exists_lt_closedBall_subset hΩ hR.le hxR
  have hxr : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hrR.le).trans hxR
  -- lines 700-709, for each `0 < ε < R' - R`: `Avg_ε(Avg_R u)(x) ≤ Avg_ε(Avg_r u)(x)`
  have key : ∀ ε : ℝ, 0 < ε → ε < R' - R →
      ⨍ z in ball x ε, eBallAvg u z R ≤ ⨍ z in ball x ε, eBallAvg u z r := by
    intro ε hε hεR'
    have hsubR : closedBall x (R + ε) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hxR'
    have hsubr : closedBall x (r + ε) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hsubR
    -- lines 700-701: `Avg_ε u` is continuous and superharmonic in `Ω_ε`
    have hsup : IsSuperharmonicOn {y | closedBall y ε ⊆ Ω} (fun y => (eBallAvg u y ε : EReal)) :=
      ⟨fun _ _ => EReal.coe_ne_bot _, fun y hy => SmallBalls.isSuperharmonicAt_eBallAvg hd hΩ hε hy hu⟩
    have hcont : ContinuousOn (fun y => eBallAvg u y ε) {y | closedBall y ε ⊆ Ω} := fun y hy =>
      (continuousAt_eBallAvg_of_superharmonic hd hΩ hu hε hy).continuousWithinAt
    have hxRε : closedBall x R ⊆ {y | closedBall y ε ⊆ Ω} := fun y hy =>
      (closedBall_subset_closedBall' (by have := mem_closedBall.1 hy; linarith)).trans hsubR
    -- lines 702-707, `eq:twoavgs-change`, `l.monotonicityofaverages`
    have hmono := Averages.ballAvg_le_ballAvg hd hsup hcont hr hrR hxRε
    -- lines 708-709, Fubini's theorem
    rw [← setAverage_eBallAvg_comm hu hsubR, ← setAverage_eBallAvg_comm hu hsubr]
    exact hmono
  -- lines 709-711, taking `ε ↓ 0`
  refine le_of_tendsto_of_tendsto (tendsto_setAverage_eBallAvg hd hΩ hu hR hxR)
    (tendsto_setAverage_eBallAvg hd hΩ hu hr hxr) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hRR')] with ε hε using key ε hε.1 hε.2

/-! ### (b): the lower semicontinuous representative -/

/-- `ũ(x) = lim_{ε↓0} Avg_ε u(x)` (lines 693 and 713). FILL: by (a) the limit is increasing, so it is the supremum of the
averages `Avg_ε u(x)` over the radii `ε > 0` with `𝔹̄(x, ε) ⊂ Ω` (`tendsto_tildeU` shows that it is the limit). -/
noncomputable def tildeU (Ω : Set (EucSpace d)) (u : EucSpace d → EReal) (x : EucSpace d) : EReal :=
  ⨆ ε : {ε : ℝ // 0 < ε ∧ closedBall x ε ⊆ Ω}, (eBallAvg u x ε.1 : EReal)

/-- `Avg_ε u(x) ≤ ũ(x)` for `𝔹̄(x, ε) ⊂ Ω`. -/
theorem le_tildeU {Ω : Set (EucSpace d)} {u : EucSpace d → EReal} {x : EucSpace d} {ε : ℝ} (hε : 0 < ε)
    (hxε : closedBall x ε ⊆ Ω) : (eBallAvg u x ε : EReal) ≤ tildeU Ω u x :=
  le_iSup (fun ε : {ε : ℝ // 0 < ε ∧ closedBall x ε ⊆ Ω} => (eBallAvg u x ε.1 : EReal)) ⟨ε, hε, hxε⟩

/-- FILL: `ũ(x) > -∞` for `x ∈ Ω`, `Ω` open. -/
theorem tildeU_ne_bot {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal} {x : EucSpace d}
    (hx : x ∈ Ω) : tildeU Ω u x ≠ ⊥ := by
  obtain ⟨ε, hε, hxε⟩ := Metric.isOpen_iff.1 hΩ x hx
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (le_tildeU (half_pos hε) ((closedBall_subset_ball (half_lt_self hε)).trans hxε))

/-- Line 713, "By (a), `Avg_ε u(x)` increases as `ε ↓ 0`, so the limit `ũ(x)` exists": for `x ∈ Ω`, `Avg_ε u(x) → ũ(x)`. -/
theorem tendsto_tildeU (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} (hx : x ∈ Ω) :
    Tendsto (fun ε : ℝ => (eBallAvg u x ε : EReal)) (𝓝[>] 0) (𝓝 (tildeU Ω u x)) := by
  obtain ⟨ε₀, hε₀, hxε₀⟩ := Metric.isOpen_iff.1 hΩ x hx
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨⟨ε₁, hε₁, hxε₁⟩, hlt⟩ := lt_iSup_iff.1 ha
    filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
    exact hlt.trans_le (EReal.coe_le_coe_iff.2 (eBallAvg_antitone hd hΩ hu hε.1 hε.2 hxε₁))
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (le_tildeU hε.1 ((closedBall_subset_ball hε.2).trans hxε₀)).trans_lt ha

/-- Lines 714-715, "the mean value inequality `eq:meanvalueineq` gives `ũ ≤ u`". -/
theorem tildeU_le (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} (hx : x ∈ Ω) : tildeU Ω u x ≤ u x := by
  obtain ⟨W, hW, -, hmv⟩ := hu.2 x hx
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  refine le_of_tendsto (tendsto_tildeU hd hΩ hu hx) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact hmv x ε hε.1 ((ball_subset_ball hε.2.le).trans hδW)

open Classical in
/-- The members of the family of line 713 as functions on all of `ℝ^d`: `Avg_ε u` on `Ω_ε` (the points `y` with
`𝔹̄(y, ε) ⊂ Ω`), extended by `⊥` off `Ω_ε`. -/
noncomputable def avgExt (Ω : Set (EucSpace d)) (u : EucSpace d → EReal) (ε : ℝ) (y : EucSpace d) : EReal :=
  if closedBall y ε ⊆ Ω then (eBallAvg u y ε : EReal) else ⊥

theorem avgExt_of_subset {Ω : Set (EucSpace d)} {u : EucSpace d → EReal} {ε : ℝ} {y : EucSpace d}
    (h : closedBall y ε ⊆ Ω) : avgExt Ω u ε y = eBallAvg u y ε := if_pos h

/-- Line 713, the members are "continuous functions": for `0 < ε < ε₀` and `𝔹̄(x, 2ε₀) ⊂ Ω`, the member `avgExt Ω u ε`
is continuous at `x`. It equals `Avg_ε u` on the neighbourhood `𝔹(x, ε₀)` of `x`, and `Avg_ε u` is continuous in `Ω_ε`
(lines 700-701, the remark after `d.ballaverage`). -/
theorem continuousAt_avgExt (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {ε ε₀ : ℝ} (hε : 0 < ε) (hεε₀ : ε < ε₀)
    (hx : closedBall x (2 * ε₀) ⊆ Ω) : ContinuousAt (avgExt Ω u ε) x := by
  have hxε : closedBall x ε ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hx
  have hc : ContinuousAt (fun y => (eBallAvg u y ε : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp (continuousAt_eBallAvg_of_superharmonic hd hΩ hu hε hxε)
  refine hc.congr ?_
  filter_upwards [ball_mem_nhds x (hε.trans hεε₀)] with y hy
  exact (avgExt_of_subset ((closedBall_subset_closedBall' (by have := mem_ball.1 hy; linarith)).trans hx)).symm

/-- FILL (line 713, "`Avg_ε u(x)` increases as `ε ↓ 0`"): for `𝔹̄(x, 2ε₀) ⊂ Ω` and `y ∈ 𝔹(x, ε₀)`, the supremum of the
family `{avgExt Ω u ε : 0 < ε < ε₀}` at `y` is `ũ(y)`: every radius `ε` with `𝔹̄(y, ε) ⊂ Ω` is beaten by the radius
`min(ε, ε₀/2)` of the family, by (a). -/
theorem iSup_avgExt_eq (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hx : closedBall x (2 * ε₀) ⊆ Ω)
    {y : EucSpace d} (hy : y ∈ ball x ε₀) :
    ⨆ ε : Ioo (0 : ℝ) ε₀, avgExt Ω u ε.1 y = tildeU Ω u y := by
  have hyε : ∀ ε : ℝ, ε < ε₀ → closedBall y ε ⊆ Ω := fun ε hε =>
    (closedBall_subset_closedBall' (by have := mem_ball.1 hy; linarith)).trans hx
  refine le_antisymm (iSup_le fun ε => ?_) (iSup_le fun ε => ?_)
  · rw [avgExt_of_subset (hyε ε.1 ε.2.2)]
    exact le_tildeU ε.2.1 (hyε ε.1 ε.2.2)
  · obtain ⟨ε, hε, hyε'⟩ := ε
    have hr : 0 < min ε (ε₀ / 2) := lt_min hε (half_pos hε₀)
    have hrε₀ : min ε (ε₀ / 2) < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
    refine le_trans ?_ (le_iSup (fun ε : Ioo (0 : ℝ) ε₀ => avgExt Ω u ε.1 y) ⟨min ε (ε₀ / 2), hr, hrε₀⟩)
    show (eBallAvg u y ε : EReal) ≤ avgExt Ω u (min ε (ε₀ / 2)) y
    rw [avgExt_of_subset (hyε _ hrε₀)]
    rcases (min_le_left ε (ε₀ / 2)).lt_or_eq with h | h
    · exact EReal.coe_le_coe_iff.2 (eBallAvg_antitone hd hΩ hu hr h hyε')
    · exact (congrArg (fun t : ℝ => (eBallAvg u y t : EReal)) h).ge

/-- Lines 713-714, "as an increasing limit of continuous functions, `ũ` is lower semicontinuous (Exercise
`x.supremumoflsc`)": `ũ` is lower semicontinuous, on all of `ℝ^d` (it is `⊥` off `Ω`). At `x ∈ Ω`: Exercise
`x.supremumoflsc` (`LscExercises.lowerSemicontinuousWithinAt_biSup_seq`) for the family
`{avgExt Ω u ε : 0 < ε < ε₀}` of continuous functions (`continuousAt_avgExt`), whose supremum is `ũ` near `x`
(`iSup_avgExt_eq`, FILL). FILL: at `x ∉ Ω`, `ũ(x) = ⊥`. -/
theorem lowerSemicontinuous_tildeU (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) : LowerSemicontinuous (tildeU Ω u) := by
  intro x
  change LowerSemicontinuousAt (tildeU Ω u) x
  by_cases hx : x ∈ Ω
  swap
  · intro a ha
    obtain ⟨⟨ε, hε, hxε⟩, -⟩ := lt_iSup_iff.1 ha
    exact absurd (hxε (mem_closedBall_self hε.le)) hx
  obtain ⟨ρ, hρ, hxρ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hε₀ : 0 < ρ / 3 := by positivity
  have hx2 : closedBall x (2 * (ρ / 3)) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hxρ
  -- the family `{Avg_ε u extended by ⊥ off Ω_ε : 0 < ε < ε₀}`, each member continuous at `x`
  have hF : ∀ f ∈ range (fun ε : Ioo (0 : ℝ) (ρ / 3) => avgExt Ω u ε.1),
      LowerSemicontinuousWithinAt f univ x := by
    rintro f ⟨ε, rfl⟩
    exact (continuousAt_avgExt hd hΩ hu ε.2.1 ε.2.2 hx2).lowerSemicontinuousAt.lowerSemicontinuousWithinAt univ
  -- Exercise `x.supremumoflsc`
  have hs := LscExercises.lowerSemicontinuousWithinAt_biSup_seq hF
  rw [← lowerSemicontinuousWithinAt_univ_iff]
  refine hs.congr_of_eventuallyEq (mem_univ x) ?_
  rw [nhdsWithin_univ]
  -- FILL: the supremum of the family is `ũ` near `x`
  filter_upwards [ball_mem_nhds x hε₀] with y hy
  simp only [iSup_range]
  exact iSup_avgExt_eq hd hΩ hu hε₀ hx2 hy

/-- Lines 715-718, "`ũ` is locally integrable": `ũ ∈ L¹(𝔹(x, ρ))` if `𝔹̄(x, ρ + ε) ⊂ Ω` for some `ε > 0`, as
`Avg_ε u ≤ ũ ≤ u` there, `Avg_ε u` is continuous and `u ∈ L¹`. -/
theorem isEL1On_tildeU (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {ρ ε : ℝ} (hε : 0 < ε) (hxρε : closedBall x (ρ + ε) ⊆ Ω) :
    IsEL1On (tildeU Ω u) (ball x ρ) := by
  have hKΩ : closedBall x ρ ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hxρε
  have hKc : IsCompact (closedBall x ρ) := isCompact_closedBall x ρ
  obtain ⟨hI, hfin⟩ := SmallBalls.integrableOn_ae_ne_top hu hKc hKΩ
  have hvalid : ∀ y ∈ closedBall x ρ, closedBall y ε ⊆ Ω := fun y hy =>
    (closedBall_subset_closedBall' (by have := mem_closedBall.1 hy; linarith)).trans hxρε
  have hcont : ContinuousOn (fun y => eBallAvg u y ε) (closedBall x ρ) := fun y hy =>
    (continuousAt_eBallAvg_of_superharmonic hd hΩ hu hε (hvalid y hy)).continuousWithinAt
  have hAI : IntegrableOn (fun y => eBallAvg u y ε) (closedBall x ρ) := hcont.integrableOn_compact hKc
  have hlow : ∀ y ∈ ball x ρ, (eBallAvg u y ε : EReal) ≤ tildeU Ω u y := fun y hy =>
    le_tildeU hε (hvalid y (ball_subset_closedBall hy))
  have hup : ∀ y ∈ ball x ρ, tildeU Ω u y ≤ u y := fun y hy =>
    tildeU_le hd hΩ hu (hKΩ (ball_subset_closedBall hy))
  have hfinW : ∀ᵐ y ∂(volume.restrict (ball x ρ)), u y ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hfin
  have hmem : ∀ᵐ y ∂(volume.restrict (ball x ρ)), y ∈ ball x ρ := ae_restrict_mem measurableSet_ball
  have hT : ∀ᵐ y ∂(volume.restrict (ball x ρ)), tildeU Ω u y ≠ ⊤ ∧ tildeU Ω u y ≠ ⊥ := by
    filter_upwards [hfinW, hmem] with y h1 h2
    exact ⟨ne_top_of_le_ne_top h1 (hup y h2), ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlow y h2)⟩
  refine ⟨hT, ?_⟩
  have hmeas : Measurable (tildeU Ω u) := (lowerSemicontinuous_tildeU hd hΩ hu).measurable
  refine Integrable.mono' ((hAI.mono_set ball_subset_closedBall).norm.add (hI.mono_set ball_subset_closedBall).norm)
    hmeas.ereal_toReal.aestronglyMeasurable ?_
  filter_upwards [hfinW, hmem, hT] with y h1 h2 h3
  have a1 : eBallAvg u y ε ≤ (tildeU Ω u y).toReal := by
    have := EReal.toReal_le_toReal (hlow y h2) (EReal.coe_ne_bot _) h3.1
    simpa using this
  have a2 : (tildeU Ω u y).toReal ≤ (u y).toReal := EReal.toReal_le_toReal (hup y h2) h3.2 h1
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;>
    linarith [neg_abs_le (eBallAvg u y ε), le_abs_self ((u y).toReal), abs_nonneg (eBallAvg u y ε),
      abs_nonneg ((u y).toReal)]

/-- Lines 720-734: if `𝔹̄(x, R) ⊂ Ω` then `ũ = u` almost everywhere on `𝔹(x, R)`. -/
theorem tildeU_ae_eq_ball (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {R : ℝ} (hR : 0 < R) (hxR : closedBall x R ⊆ Ω) :
    ∀ᵐ y ∂(volume.restrict (ball x R)), tildeU Ω u y = u y := by
  obtain ⟨R', hRR', hxR'⟩ := AllBalls.exists_lt_closedBall_subset hΩ hR.le hxR
  have hη : 0 < R' - R := sub_pos.2 hRR'
  have hTI : IntegrableOn (fun y => (tildeU Ω u y).toReal) (ball x R) :=
    (isEL1On_tildeU hd hΩ hu (ρ := R) (ε := (R' - R) / 2) (half_pos hη)
      ((closedBall_subset_closedBall (by linarith)).trans hxR')).2
  obtain ⟨hI, hfin⟩ := SmallBalls.integrableOn_ae_ne_top hu (isCompact_closedBall x R) hxR
  have hI' : IntegrableOn (fun y => (u y).toReal) (ball x R) := hI.mono_set ball_subset_closedBall
  have hfin' : ∀ᵐ y ∂(volume.restrict (ball x R)), u y ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hfin
  have hmem : ∀ᵐ y ∂(volume.restrict (ball x R)), y ∈ ball x R := ae_restrict_mem measurableSet_ball
  have hup : ∀ y ∈ ball x R, tildeU Ω u y ≤ u y := fun y hy =>
    tildeU_le hd hΩ hu (hxR (ball_subset_closedBall hy))
  have hbot : ∀ y ∈ ball x R, tildeU Ω u y ≠ ⊥ := fun y hy =>
    tildeU_ne_bot hΩ (hxR (ball_subset_closedBall hy))
  -- line 728, `Avg_R ũ(x) ≤ Avg_R u(x)`
  have hupper : ⨍ y in ball x R, (tildeU Ω u y).toReal ≤ eBallAvg u x R := by
    refine setAverage_mono_ae hTI hI' ?_
    filter_upwards [hfin', hmem] with y h1 h2
    exact EReal.toReal_le_toReal (hup y h2) (hbot y h2) h1
  -- lines 725-727, for small `ε`: `Avg_ε(Avg_R u)(x) = Avg_R(Avg_ε u)(x) ≤ Avg_R ũ(x)`
  have hlower : ∀ ε : ℝ, 0 < ε → ε < R' - R →
      ⨍ y in ball x ε, eBallAvg u y R ≤ ⨍ y in ball x R, (tildeU Ω u y).toReal := by
    intro ε hε hεη
    have hsub : closedBall x (R + ε) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hxR'
    rw [← setAverage_eBallAvg_comm hu hsub]
    have hcont : ContinuousOn (fun y => eBallAvg u y ε) (closedBall x R) := fun y hy =>
      (continuousAt_eBallAvg_of_superharmonic hd hΩ hu hε
        ((closedBall_subset_closedBall' (by have := mem_closedBall.1 hy; linarith)).trans hsub)).continuousWithinAt
    refine setAverage_mono_ae ((hcont.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall) hTI ?_
    filter_upwards [hfin', hmem] with y h1 h2
    have hvalid : closedBall y ε ⊆ Ω :=
      (closedBall_subset_closedBall' (by have := mem_ball.1 h2; linarith)).trans hsub
    have := EReal.toReal_le_toReal (le_tildeU hε hvalid) (EReal.coe_ne_bot _) (ne_top_of_le_ne_top h1 (hup y h2))
    simpa using this
  -- lines 731-732, `ε ↓ 0`: `Avg_R ũ(x) = Avg_R u(x)`
  have hge : eBallAvg u x R ≤ ⨍ y in ball x R, (tildeU Ω u y).toReal :=
    le_of_tendsto (tendsto_setAverage_eBallAvg hd hΩ hu hR hxR) (by
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε using hlower ε hε.1 hε.2)
  have heq : ⨍ y in ball x R, (tildeU Ω u y).toReal = ⨍ y in ball x R, (u y).toReal := le_antisymm hupper hge
  have hvol : volume.real (ball x R) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_lt_top.ne).ne'
  have hint : ∫ y in ball x R, (tildeU Ω u y).toReal = ∫ y in ball x R, (u y).toReal := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul] at heq
    exact mul_left_cancel₀ (inv_ne_zero hvol) heq
  -- lines 732-734, the nonnegative difference `u - ũ` vanishes almost everywhere
  have hdiff : 0 ≤ᵐ[volume.restrict (ball x R)] fun y => (u y).toReal - (tildeU Ω u y).toReal := by
    filter_upwards [hfin', hmem] with y h1 h2
    have := EReal.toReal_le_toReal (hup y h2) (hbot y h2) h1
    simp only [Pi.zero_apply]
    linarith
  have hzero : (fun y => (u y).toReal - (tildeU Ω u y).toReal) =ᵐ[volume.restrict (ball x R)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff (hI'.sub hTI)).1 (by rw [integral_sub hI' hTI, hint, sub_self])
  filter_upwards [hzero, hfin', hmem] with y h0 h1 h2
  have h4 : (tildeU Ω u y).toReal = (u y).toReal := by
    have : (u y).toReal - (tildeU Ω u y).toReal = 0 := h0
    linarith
  have hT2 : tildeU Ω u y ≠ ⊤ := ne_top_of_le_ne_top h1 (hup y h2)
  have hu1 : u y ≠ ⊥ := hu.1 y (hxR (ball_subset_closedBall h2))
  calc tildeU Ω u y = ((tildeU Ω u y).toReal : EReal) := (EReal.coe_toReal hT2 (hbot y h2)).symm
    _ = ((u y).toReal : EReal) := by rw [h4]
    _ = u y := EReal.coe_toReal h1 hu1

/-- Line 734, "countably many such balls cover `Ω`": `ũ = u` almost everywhere in `Ω`. -/
theorem tildeU_ae_eq (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) : ∀ᵐ y ∂(volume.restrict Ω), tildeU Ω u y = u y := by
  have hex : ∀ z ∈ Ω, ∃ R : ℝ, 0 < R ∧ closedBall z R ⊆ Ω := fun z hz => by
    obtain ⟨ε, hε, hzε⟩ := Metric.isOpen_iff.1 hΩ z hz
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hzε⟩
  choose! R hRpos hRsub using hex
  obtain ⟨t, htΩ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun z => ball z (R z)) (s := Ω)
    fun z hz => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hRpos z hz))
  have hball : ∀ᵐ y ∂(volume.restrict (⋃ z ∈ t, ball z (R z))), tildeU Ω u y = u y := by
    rw [ae_restrict_biUnion_iff _ htc]
    exact fun z hz => tildeU_ae_eq_ball hd hΩ hu (hRpos z (htΩ hz)) (hRsub z (htΩ hz))
  exact ae_restrict_of_ae_restrict_of_subset hcov hball

/-- Lines 736-738, `ũ` is superharmonic in `Ω`. -/
theorem isSuperharmonicOn_tildeU (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) : IsSuperharmonicOn Ω (tildeU Ω u) := by
  refine ⟨fun x hx => tildeU_ne_bot hΩ hx, fun x hx => ?_⟩
  obtain ⟨ε₀, hε₀, hxε₀⟩ := Metric.isOpen_iff.1 hΩ x hx
  -- FILL: `W = 𝔹(x, ρ)` with `ρ = ε₀ / 4`, so `𝔹̄(x, ρ + ρ) ⊂ Ω`
  have hρ : 0 < ε₀ / 4 := by positivity
  have hxρρ : closedBall x (ε₀ / 4 + ε₀ / 4) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hxε₀
  have hKΩ : closedBall x (ε₀ / 4) ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hxρρ
  refine ⟨ball x (ε₀ / 4), ball_mem_nhds x hρ, isEL1On_tildeU hd hΩ hu hρ hxρρ, ?_⟩
  intro y R hR hyR
  have hcl : closedBall y R ⊆ Ω := by
    rw [← closure_ball y hR.ne']
    exact (closure_mono hyR).trans (closure_ball_subset_closedBall.trans hKΩ)
  have hbΩ : ball y R ⊆ Ω := ball_subset_closedBall.trans hcl
  -- line 737, `Avg_R ũ = Avg_R u`
  have h1 : eBallAvg (tildeU Ω u) y R = eBallAvg u y R := by
    refine average_congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hbΩ (tildeU_ae_eq hd hΩ hu)] with z hz
    rw [hz]
  rw [h1]
  -- lines 737-738, `Avg_R u(y) ≤ Avg_r u(y)` for `0 < r < R` by (a), and `Avg_r u(y) → ũ(y)`
  refine ge_of_tendsto (tendsto_tildeU hd hΩ hu (hcl (mem_closedBall_self hR.le))) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  exact EReal.coe_le_coe_iff.2 (eBallAvg_antitone hd hΩ hu hr.1 hr.2 hcl)

/-! ### `c.allballs-superharmonic` -/

/-- `c.allballs-superharmonic` (lines 743-752): for `u` superharmonic in the open set `Ω` and `𝔹̄(x, R) ⊂ Ω`,
`Avg_R u(x) ≤ u(x)`. By `d.superharmonic`, `Avg_r u(x) ≤ u(x)` for all small `r > 0`; and `Avg_R u(x) ≤ Avg_r u(x)` by
`t.lscrepresentative`(a). -/
theorem allballs_superharmonic (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) {x : EucSpace d} {R : ℝ} (hR : 0 < R) (hxR : closedBall x R ⊆ Ω) :
    (eBallAvg u x R : EReal) ≤ u x := by
  obtain ⟨W, hW, -, hmv⟩ := hu.2 x (hxR (mem_closedBall_self hR.le))
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.1 hW
  have hr : 0 < min (δ / 2) (R / 2) := lt_min (half_pos hδ) (half_pos hR)
  calc (eBallAvg u x R : EReal) ≤ eBallAvg u x (min (δ / 2) (R / 2)) :=
        EReal.coe_le_coe_iff.2 (eBallAvg_antitone hd hΩ hu hr
          ((min_le_right _ _).trans_lt (half_lt_self hR)) hxR)
    _ ≤ u x := hmv x _ hr ((ball_subset_ball ((min_le_left _ _).trans (half_lt_self hδ).le)).trans hδW)

end LaplacianGrowth.Continuum.LscRepresentativeThm
