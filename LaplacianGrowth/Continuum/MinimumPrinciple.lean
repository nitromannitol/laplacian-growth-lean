import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.LscExercises
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The minimum principles of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, section `s.superharmonic`)

The first part of section `s.superharmonic` (lines 120-299): the open half-lines of a lower semicontinuous function
(`l.openhalfline`), the strong minimum principle (`l.strongmin`), the boundary of a connected component
(`l.boundaryofcomponent`), the unbounded minimum principle and its corollary (`l.unboundedminimumprinciple`,
`c.unboundedsupermajorize`), the minimum principle (`l.minimumprinciple`), the distance function (`E.distancefunction`)
and the linear and quadratic functions (`l.linearquadratic`). Each proof follows the book's proof; the steps the book
leaves out are marked FILL with the book lines they serve.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum

/-! ### `l.openhalfline` -/

/-! ### `l.boundaryofcomponent` -/

/-- `l.boundaryofcomponent` (65beea4 line 226), the first step of the proof: for a connected component `Y` of an open
set `Ω`, `Ȳ ∩ Ω = Y`. FILL (the book states it): a point `z ∈ Ȳ ∩ Ω` has its component in `Ω` as an open
neighbourhood, which meets `Y`, so it is `Y`. -/
theorem closure_inter_connectedComponentIn {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (x : E) : closure (connectedComponentIn Ω x) ∩ Ω = connectedComponentIn Ω x := by
  apply Subset.antisymm
  · rintro z ⟨hzY, hzΩ⟩
    have hZ : connectedComponentIn Ω z ∈ 𝓝 z :=
      hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzΩ)
    obtain ⟨w, hwZ, hwY⟩ := mem_closure_iff_nhds.1 hzY _ hZ
    rw [connectedComponentIn_eq hwY, ← connectedComponentIn_eq hwZ]
    exact mem_connectedComponentIn hzΩ
  · exact subset_inter subset_closure (connectedComponentIn_subset Ω x)

/-- `l.boundaryofcomponent` (65beea4 lines 220-227): if `Y` is the connected component of an open set `Ω` containing
`x`, then `∂Y ⊂ ∂Ω`. The book's proof: `Ȳ ∩ Ω = Y` (`closure_inter_connectedComponentIn`), so `∂Y ∩ Ω = ∅` and
`∂Y ⊂ Ω̄ ∖ Ω = ∂Ω`. -/
theorem frontier_connectedComponentIn_subset {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) (x : E) : frontier (connectedComponentIn Ω x) ⊆ frontier Ω := by
  intro z hz
  rw [(hΩ.connectedComponentIn (x := x)).frontier_eq] at hz
  rw [hΩ.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset Ω x) hz.1, fun hzΩ => hz.2 ?_⟩
  rw [← closure_inter_connectedComponentIn hΩ x]
  exact ⟨hz.1, hzΩ⟩

/-! ### Superharmonic functions: restriction, integrability -/

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

omit [NormedAddCommGroup E] in
/-- `u ∈ L¹(W)` (65beea4 line 157) passes to subsets of `W`. -/
theorem IsEL1On.mono {u : E → EReal} {W W' : Set E} (h : IsEL1On u W) (hW : W' ⊆ W) : IsEL1On u W' :=
  ⟨ae_restrict_of_ae_restrict_of_subset hW h.1, h.2.mono_set hW⟩

/-- `d.superharmonic` (65beea4 lines 157 and 162): superharmonic on `Ω` implies superharmonic on every subset of `Ω`
(the definition is pointwise). -/
theorem IsSuperharmonicOn.mono {Ω Ω' : Set E} {u : E → EReal} (h : IsSuperharmonicOn Ω u) (hΩ : Ω' ⊆ Ω) :
    IsSuperharmonicOn Ω' u :=
  ⟨fun x hx => h.1 x (hΩ hx), fun x hx => h.2 x (hΩ hx)⟩

/-- FILL for `c.unboundedsupermajorize` and `l.minimumprinciple` (b) (65beea4 lines 245 and 266, "apply ... to
`u - h`"): the sum of two superharmonic functions is superharmonic. On the intersection `W₁ ∩ W₂` of the two
neighbourhoods both functions are finite almost everywhere, the real part of the sum is the sum of the real parts there,
and the ball averages are linear. -/
theorem IsSuperharmonicOn.add {Ω : Set E} {u v : E → EReal} (hu : IsSuperharmonicOn Ω u)
    (hv : IsSuperharmonicOn Ω v) : IsSuperharmonicOn Ω (fun x => u x + v x) := by
  refine ⟨fun x hx => EReal.add_ne_bot_iff.2 ⟨hu.1 x hx, hv.1 x hx⟩, fun x hx => ?_⟩
  obtain ⟨W₁, hW₁, hL₁, hmv₁⟩ := hu.2 x hx
  obtain ⟨W₂, hW₂, hL₂, hmv₂⟩ := hv.2 x hx
  have hae : ∀ᵐ z ∂(volume.restrict (W₁ ∩ W₂)), (u z + v z ≠ ⊤ ∧ u z + v z ≠ ⊥) ∧
      (u z + v z).toReal = (u z).toReal + (v z).toReal := by
    filter_upwards [(hL₁.mono inter_subset_left).1, (hL₂.mono inter_subset_right).1] with z h1 h2
    rw [← EReal.coe_toReal h1.1 h1.2, ← EReal.coe_toReal h2.1 h2.2, ← EReal.coe_add, EReal.toReal_coe,
      EReal.toReal_coe, EReal.toReal_coe]
    exact ⟨⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, rfl⟩
  have hint₁ := hL₁.2.mono_set (inter_subset_left (t := W₂))
  have hint₂ := hL₂.2.mono_set (inter_subset_right (s := W₁))
  refine ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, ⟨hae.mono fun z hz => hz.1, ?_⟩, ?_⟩
  · exact (hint₁.add hint₂).congr (hae.mono fun z hz => hz.2.symm)
  · intro y r hr hsub
    have h1 := hmv₁ y r hr (hsub.trans inter_subset_left)
    have h2 := hmv₂ y r hr (hsub.trans inter_subset_right)
    have hsum : eBallAvg (fun x => u x + v x) y r = eBallAvg u y r + eBallAvg v y r := by
      unfold eBallAvg
      rw [average_congr ((ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun z hz => hz.2), setAverage_eq,
        setAverage_eq, setAverage_eq, integral_add (hint₁.mono_set hsub) (hint₂.mono_set hsub), smul_add]
    rw [hsum, EReal.coe_add]
    exact add_le_add h1 h2

/-- `d.harmonic` (65beea4 line 37): if `h` is harmonic on `Ω`, so is `-h` (the average of `-h` is minus the average
of `h`). FILL for `l.minimumprinciple` (b), 65beea4 line 266. -/
theorem IsMVHarmonicOn.neg {Ω : Set E} {h : E → ℝ} (hh : IsMVHarmonicOn Ω h) :
    IsMVHarmonicOn Ω (fun x => -h x) := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hh x hx
  refine ⟨U, hU, hint.neg, fun y r hr hsub => ?_⟩
  show -h y = ⨍ z in ball y r, -h z
  rw [hmv y r hr hsub, average_neg]

end General

/-- `u` upper semicontinuous on `s` (with values in `[-∞, +∞]`) makes `-u` lower semicontinuous on `s` (65beea4
line 150, the definition of upper semicontinuity). -/
theorem UpperSemicontinuousOn.neg_lowerSemicontinuousOn {E : Type*} [TopologicalSpace E] {s : Set E}
    {h : E → EReal} (hh : UpperSemicontinuousOn h s) : LowerSemicontinuousOn (fun x => -h x) s := by
  intro x hx y hy
  filter_upwards [hh x hx (-y) (EReal.lt_neg_comm.1 hy)] with z hz
  exact EReal.lt_neg_comm.2 hz

/-! ### `l.strongmin` -/

section Strong

variable {d : ℕ}

/-- The ball average estimate of `l.strongmin` (65beea4 line 207): if `u ∈ L¹(𝔹(x, ε))`, `u ≥ m` on `𝔹(x, ε)`
and `u > c > m` on a ball `𝔹(y, ρ) ⊂ 𝔹(x, ε)`, then `Avg_ε u(x) > m` (`u` is finite almost everywhere on `𝔹(x, ε)`, so
its real part is `≥ m` there and `≥ c` on `𝔹(y, ρ)`). -/
theorem lt_eBallAvg_of_lt_on_ball {u : EucSpace d → EReal} {x y : EucSpace d} {ε ρ : ℝ} {m c : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hL1 : IsEL1On u (ball x ε)) (hm : ∀ z ∈ ball x ε, (m : EReal) ≤ u z)
    (hmc : m < c) (hyρ : ball y ρ ⊆ ball x ε) (hc : ∀ z ∈ ball y ρ, (c : EReal) < u z) :
    m < eBallAvg u x ε := by
  set f : EucSpace d → ℝ := fun z => (u z).toReal with hf_def
  have hfin : ∀ᵐ z ∂(volume.restrict (ball x ε)), z ∈ ball x ε ∧ u z ≠ ⊤ ∧ u z ≠ ⊥ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hL1.1] with z hz h
    exact ⟨hz, h⟩
  -- `f ≥ m` almost everywhere on `𝔹(x, ε)`
  have hfm : ∀ᵐ z ∂(volume.restrict (ball x ε)), m ≤ f z := by
    filter_upwards [hfin] with z ⟨hz, h1, h2⟩
    have := hm z hz
    rwa [← EReal.coe_toReal h1 h2, EReal.coe_le_coe_iff] at this
  -- `f ≥ c` almost everywhere on `𝔹(y, ρ)`
  have hfc : ∀ᵐ z ∂(volume.restrict (ball y ρ)), c ≤ f z := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae_restrict_of_subset hyρ hL1.1]
      with z hz ⟨h1, h2⟩
    have := hc z hz
    rw [← EReal.coe_toReal h1 h2, EReal.coe_lt_coe_iff] at this
    exact this.le
  have hint : IntegrableOn f (ball x ε) := hL1.2
  have hVpos : 0 < volume.real (ball x ε) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x hε).ne' measure_ball_lt_top.ne
  have hV'pos : 0 < volume.real (ball y ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume y hρ).ne' measure_ball_lt_top.ne
  have hconst : ∀ (a : ℝ) (s : Set (EucSpace d)), s ⊆ ball x ε → IntegrableOn (fun _ => a) s :=
    fun a s hs => integrableOn_const ((measure_mono hs).trans_lt measure_ball_lt_top).ne
  -- `∫_{𝔹(x, ε)} (f - m) ≥ ∫_{𝔹(y, ρ)} (f - m) ≥ (c - m) |𝔹(y, ρ)| > 0`
  have hg : 0 < ∫ z in ball x ε, (f z - m) := by
    have h1 : ∫ z in ball y ρ, (f z - m) ≤ ∫ z in ball x ε, (f z - m) :=
      setIntegral_mono_set (hint.sub (hconst m _ subset_rfl))
        (hfm.mono fun z hz => sub_nonneg.2 hz) hyρ.eventuallyLE
    have h2 : ∫ z in ball y ρ, (c - m) ≤ ∫ z in ball y ρ, (f z - m) :=
      setIntegral_mono_ae_restrict (hconst _ _ hyρ) ((hint.mono_set hyρ).sub (hconst m _ hyρ))
        (hfc.mono fun z hz => by simp only; linarith)
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : 0 < volume.real (ball y ρ) * (c - m) := mul_pos hV'pos (sub_pos.2 hmc)
    linarith
  have hsplit : ∫ z in ball x ε, (f z - m) = (∫ z in ball x ε, f z) - volume.real (ball x ε) * m := by
    have h : ∫ z in ball x ε, (f z - m) = (∫ z in ball x ε, f z) - ∫ _ in ball x ε, m :=
      integral_sub hint (hconst m _ subset_rfl)
    rw [h, setIntegral_const, smul_eq_mul]
  rw [hsplit] at hg
  unfold eBallAvg
  rw [setAverage_eq, smul_eq_mul, lt_inv_mul_iff₀ hVpos]
  exact sub_pos.1 hg

/-- `l.strongmin` (65beea4 lines 188-208), the strong minimum principle: let `Ω` be a connected open set. If `u` is
superharmonic and lower semicontinuous in `Ω` and `inf_Ω u` is attained at `x₀`, then `u = u(x₀)` in `Ω`.

The book's proof: `Ω_min = {x ∈ Ω : u(x) = m}` is closed in `Ω` (its complement `{x ∈ Ω : u(x) > m}` is open by
`l.openhalfline`) and open (at `x ∈ Ω_min`, with `𝔹(x, ε)` inside a neighbourhood where the mean value inequality holds
and inside `Ω`: a point `y ∈ 𝔹(x, ε)` with `u(y) > m + δ` has, by lower semicontinuity, a neighbourhood (a ball
`𝔹(y, ρ) ⊂ 𝔹(x, ε)`) on which `u > m + δ`, so `Avg_ε u(x) > m = u(x)`, `lt_eBallAvg_of_lt_on_ball`); `Ω` being
connected and `Ω_min` nonempty, `Ω_min = Ω`. FILL: the case `m = +∞` (then `u = +∞` on `Ω`); a real `c = m + δ` with
`m < c < u(y)` exists by density. -/
theorem strongMin {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {u : EucSpace d → EReal}
    (hsup : IsSuperharmonicOn Ω u) (hlsc : LowerSemicontinuousOn u Ω) {x₀ : EucSpace d} (hx₀ : x₀ ∈ Ω)
    (hmin : ∀ y ∈ Ω, u x₀ ≤ u y) : ∀ y ∈ Ω, u y = u x₀ := by
  by_cases htop : u x₀ = ⊤
  · intro y hy
    have := hmin y hy
    rw [htop] at this ⊢
    exact top_le_iff.1 this
  set m : ℝ := (u x₀).toReal with hm_def
  have hm : u x₀ = (m : EReal) := (EReal.coe_toReal htop (hsup.1 x₀ hx₀)).symm
  set Ωmin : Set (EucSpace d) := {x | x ∈ Ω ∧ u x = m} with hΩmin
  -- the complement of `Ω_min` in `Ω` is open (`l.openhalfline`)
  have hA : IsOpen {x | x ∈ Ω ∧ (m : EReal) < u x} :=
    (Continuum.LscExercises.openhalfline hΩ).1 hlsc m
  -- `Ω_min` is open
  have hB : IsOpen Ωmin := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxΩ, hxm⟩
    obtain ⟨W, hW, hWL1, hmv⟩ := hsup.2 x hxΩ
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hΩ.mem_nhds hxΩ))
    refine Filter.mem_of_superset (ball_mem_nhds x hε) fun y hy => ⟨(hεsub hy).2, ?_⟩
    by_contra hne
    have hmy : (m : EReal) < u y := lt_of_le_of_ne (hm ▸ hmin y (hεsub hy).2) (Ne.symm hne)
    obtain ⟨c, hmc, hcy⟩ := EReal.lt_iff_exists_real_btwn.1 hmy
    have hev : ∀ᶠ z in 𝓝 y, (c : EReal) < u z := by
      have := hlsc y (hεsub hy).2 _ hcy
      rwa [hΩ.nhdsWithin_eq (hεsub hy).2] at this
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hev (isOpen_ball.mem_nhds hy))
    have hkey : m < eBallAvg u x ε :=
      lt_eBallAvg_of_lt_on_ball hε hρ (hWL1.mono fun z hz => (hεsub hz).1)
        (fun z hz => hm ▸ hmin z (hεsub hz).2) (EReal.coe_lt_coe_iff.1 hmc) (fun z hz => (hρsub hz).2)
        (fun z hz => (hρsub hz).1)
    have hmvx := hmv x ε hε fun z hz => (hεsub hz).1
    rw [hxm, EReal.coe_le_coe_iff] at hmvx
    exact absurd hmvx (not_le.2 hkey)
  -- `Ω` is connected
  have hsub : Ω ⊆ Ωmin ∪ {x | x ∈ Ω ∧ (m : EReal) < u x} := by
    intro y hy
    rcases (hm ▸ hmin y hy).lt_or_eq with h | h
    · exact Or.inr ⟨hy, h⟩
    · exact Or.inl ⟨hy, h.symm⟩
  have hdisj : Disjoint Ωmin {x | x ∈ Ω ∧ (m : EReal) < u x} :=
    Set.disjoint_left.2 fun z hz1 hz2 => (ne_of_lt hz2.2) hz1.2.symm
  have hall := hconn.subset_left_of_subset_union hB hA hdisj hsub ⟨x₀, hx₀, hx₀, hm⟩
  intro y hy
  rw [(hall hy).2, hm]

/-! ### `l.unboundedminimumprinciple` and `c.unboundedsupermajorize` -/

/-- `ℝ^d` is unbounded for `d ≥ 1`. -/
theorem not_isBounded_univ (hd : 1 ≤ d) : ¬ Bornology.IsBounded (univ : Set (EucSpace d)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact NormedSpace.unbounded_univ ℝ (EucSpace d)

/-- `l.unboundedminimumprinciple` (65beea4 lines 230-237), the unbounded minimum principle: let `Ω ⊂ ℝ^d` (`d ≥ 1`) be
open and nonempty, `u` superharmonic and lower semicontinuous in `Ω`. There is a sequence `(x_n)` in `Ω` converging to a
point of `∂Ω` or to `∞` with `u(x_n) ↓ inf_Ω u`.

The book's proof: take `(y_n)` in `Ω` with `u(y_n) ↓ m = inf_Ω u` (FILL: `exists_seq_tendsto_sInf`). If a subsequence
converges to a point of `∂Ω` or to `∞`, take it. Otherwise (FILL: a sequence with no subsequence tending to `∞` is
frequently in a ball, so a subsequence converges, by Bolzano-Weierstrass, to a point of `Ω̄`) a subsequence converges to
`y ∈ Ω`, and `u(y) = m` by lower semicontinuity; by `l.strongmin` `u` is constant on the component `Y` of `Ω` containing
`y`, (FILL: `u` restricted to `Y` is superharmonic and lower
semicontinuous there, `IsSuperharmonicOn.mono`, `LowerSemicontinuousOn.mono`), and by `l.boundaryofcomponent` `∂Y ⊂ ∂Ω`; take a sequence in `Y` converging to a point of `∂Y` or to `∞` (FILL: if
`∂Y = ∅`, `Y` is clopen and nonempty, so `Y = ℝ^d`, and `n 𝐞₁ → ∞`; otherwise a sequence in `Y` tends to a point of
`∂Y ⊂ Ȳ`). -/
theorem unboundedMinimumPrinciple (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {u : EucSpace d → EReal} (hsup : IsSuperharmonicOn Ω u) (hlsc : LowerSemicontinuousOn u Ω) :
    ∃ x : ℕ → EucSpace d, (∀ n, x n ∈ Ω) ∧
      ((∃ y ∈ frontier Ω, Tendsto x atTop (𝓝 y)) ∨ Tendsto x atTop (Bornology.cobounded (EucSpace d))) ∧
      Antitone (fun n => u (x n)) ∧ Tendsto (fun n => u (x n)) atTop (𝓝 (⨅ y ∈ Ω, u y)) := by
  -- a minimizing sequence `u(y_n) ↓ m`
  obtain ⟨v, hvanti, hvlim, hvmem⟩ :=
    exists_seq_tendsto_sInf (S := u '' Ω) (hne.image u) (OrderBot.bddBelow _)
  rw [sInf_image] at hvlim
  choose y hyΩ hyv using hvmem
  have hyv' : (fun n => u (y n)) = v := funext hyv
  have hyanti : Antitone (fun n => u (y n)) := hyv' ▸ hvanti
  have hylim : Tendsto (fun n => u (y n)) atTop (𝓝 (⨅ y ∈ Ω, u y)) := hyv' ▸ hvlim
  -- a subsequence converging to a point of `∂Ω` or to `∞` will do
  have hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ((∃ z ∈ frontier Ω, Tendsto (y ∘ φ) atTop (𝓝 z)) ∨
        Tendsto (y ∘ φ) atTop (Bornology.cobounded (EucSpace d))) →
      ∃ x : ℕ → EucSpace d, (∀ n, x n ∈ Ω) ∧
        ((∃ y ∈ frontier Ω, Tendsto x atTop (𝓝 y)) ∨ Tendsto x atTop (Bornology.cobounded (EucSpace d))) ∧
        Antitone (fun n => u (x n)) ∧ Tendsto (fun n => u (x n)) atTop (𝓝 (⨅ y ∈ Ω, u y)) :=
    fun φ hφ h => ⟨y ∘ φ, fun n => hyΩ _, h, hyanti.comp_monotone hφ.monotone, hylim.comp hφ.tendsto_atTop⟩
  by_cases hunb : ∀ R : ℝ, ∃ᶠ n in atTop, R < ‖y n‖
  · obtain ⟨φ, hφ, hφR⟩ :=
      extraction_forall_of_frequently (P := fun n k => (n : ℝ) < ‖y k‖) fun n => hunb n
    refine hsubseq φ hφ (Or.inr ?_)
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun n => (hφR n).le) tendsto_natCast_atTop_atTop
  push Not at hunb
  obtain ⟨R, hR⟩ := hunb
  have hfreq : ∃ᶠ n in atTop, y n ∈ closedBall (0 : EucSpace d) R :=
    (hR.mono fun n hn => mem_closedBall_zero_iff.2 hn).frequently
  obtain ⟨z, -, φ, hφ, hφlim⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hfreq
  have hzcl : z ∈ closure Ω := mem_closure_of_tendsto hφlim (Eventually.of_forall fun n => hyΩ _)
  by_cases hzΩ : z ∉ Ω
  · exact hsubseq φ hφ (Or.inl ⟨z, by rw [hΩ.frontier_eq]; exact ⟨hzcl, hzΩ⟩, hφlim⟩)
  push Not at hzΩ
  -- `u(z) = m` by lower semicontinuity
  have hzm : u z = ⨅ y ∈ Ω, u y := by
    refine le_antisymm ?_ (iInf₂_le z hzΩ)
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hmc, hcz⟩ := exists_between hlt
    have h1 : ∀ᶠ n in atTop, c < u ((y ∘ φ) n) :=
      (tendsto_nhdsWithin_iff.2 ⟨hφlim, Eventually.of_forall fun n => hyΩ _⟩).eventually (hlsc z hzΩ c hcz)
    have h2 : ∀ᶠ n in atTop, u ((y ∘ φ) n) < c :=
      (hylim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hmc)
    obtain ⟨n, h1n, h2n⟩ := (h1.and h2).exists
    exact lt_asymm h1n h2n
  -- `u` is constant on the component `Y` of `Ω` containing `z` (`l.strongmin`)
  have hYsub : connectedComponentIn Ω z ⊆ Ω := connectedComponentIn_subset Ω z
  have hconst : ∀ a ∈ connectedComponentIn Ω z, u a = u z :=
    strongMin hΩ.connectedComponentIn isPreconnected_connectedComponentIn (hsup.mono hYsub) (hlsc.mono hYsub)
      (mem_connectedComponentIn hzΩ) fun a ha => hzm ▸ iInf₂_le a (hYsub ha)
  have hconst_seq : ∀ x : ℕ → EucSpace d, (∀ n, x n ∈ connectedComponentIn Ω z) →
      Antitone (fun n => u (x n)) ∧ Tendsto (fun n => u (x n)) atTop (𝓝 (⨅ y ∈ Ω, u y)) := by
    intro x hx
    have : (fun n => u (x n)) = fun _ => ⨅ y ∈ Ω, u y := funext fun n => (hconst _ (hx n)).trans hzm
    rw [this]
    exact ⟨antitone_const, tendsto_const_nhds⟩
  -- a sequence in `Y` converging to a point of `∂Y ⊂ ∂Ω` (`l.boundaryofcomponent`) or to `∞`
  rcases (frontier (connectedComponentIn Ω z)).eq_empty_or_nonempty with hfr | ⟨p, hp⟩
  · have hYuniv : connectedComponentIn Ω z = univ :=
      (isClopen_iff_frontier_eq_empty.2 hfr).eq_univ ⟨z, mem_connectedComponentIn hzΩ⟩
    have hmem : ∀ a : EucSpace d, a ∈ connectedComponentIn Ω z := fun a => hYuniv ▸ mem_univ a
    refine ⟨fun n => (n : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), fun n => hYsub (hmem _),
      Or.inr ?_, hconst_seq _ fun n => hmem _⟩
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_natCast]
    exact tendsto_natCast_atTop_atTop
  · obtain ⟨x, hxY, hxlim⟩ := mem_closure_iff_seq_limit.1 (frontier_subset_closure hp)
    exact ⟨x, fun n => hYsub (hxY n), Or.inl ⟨p, frontier_connectedComponentIn_subset hΩ z hp, hxlim⟩,
      hconst_seq x hxY⟩

/-- `c.unboundedsupermajorize` (65beea4 lines 239-246): let `Ω ⊂ ℝ^d` (`d ≥ 1`) be open, `u` superharmonic and lower
semicontinuous in `Ω`, `h` subharmonic and upper semicontinuous in `Ω`, with `liminf (u(x_n) - h(x_n)) ≥ 0` along every
sequence in `Ω` converging to a point of `∂Ω` or to `∞`. Then `u ≥ h` in `Ω`. The book's proof: apply
`l.unboundedminimumprinciple` to `u - h`. FILL: `u - h = u + (-h)` is superharmonic (`IsSuperharmonicOn.add`) and lower
semicontinuous (a sum of lower semicontinuous functions, `u ≠ -∞` and `-h ≠ -∞` in `Ω`); along the sequence of
`l.unboundedminimumprinciple` the liminf is the limit `inf_Ω (u - h)` (FILL, `Tendsto.liminf_eq`). -/
theorem unboundedSupermajorize (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u h : EucSpace d → EReal}
    (hu : IsSuperharmonicOn Ω u) (hul : LowerSemicontinuousOn u Ω) (hh : IsSubharmonicOn Ω h)
    (hhu : UpperSemicontinuousOn h Ω)
    (hbd : ∀ x : ℕ → EucSpace d, (∀ n, x n ∈ Ω) →
      ((∃ y ∈ frontier Ω, Tendsto x atTop (𝓝 y)) ∨ Tendsto x atTop (Bornology.cobounded (EucSpace d))) →
        0 ≤ liminf (fun n => u (x n) - h (x n)) atTop) :
    ∀ x ∈ Ω, h x ≤ u x := by
  intro x₀ hx₀
  have hw : IsSuperharmonicOn Ω (fun x => u x + -h x) := hu.add hh
  have hwl : LowerSemicontinuousOn (fun x => u x + -h x) Ω :=
    hul.add' (UpperSemicontinuousOn.neg_lowerSemicontinuousOn hhu) fun x hx =>
      EReal.continuousAt_add (Or.inr (hh.1 x hx)) (Or.inl (hu.1 x hx))
  obtain ⟨x, hxΩ, hxlim, -, hwlim⟩ := unboundedMinimumPrinciple hd hΩ ⟨x₀, hx₀⟩ hw hwl
  have h0 : 0 ≤ ⨅ y ∈ Ω, (u y + -h y) := by
    have := hbd x hxΩ hxlim
    simp only [sub_eq_add_neg] at this
    rwa [hwlim.liminf_eq] at this
  have h1 := h0.trans (iInf₂_le x₀ hx₀)
  have hhtop : h x₀ ≠ ⊤ := fun ht => hh.1 x₀ hx₀ (EReal.neg_eq_bot_iff.2 ht)
  rwa [← sub_eq_add_neg, EReal.sub_nonneg (Or.inr hhtop) (Or.inl (hu.1 x₀ hx₀))] at h1

/-! ### `l.minimumprinciple` -/

/-- `l.minimumprinciple` (a) (65beea4 lines 251-267): let `Ω ⊂ ℝ^d` (`d ≥ 1`) be bounded and open, `u` lower
semicontinuous on `Ω̄` (`u ≠ -∞`) and superharmonic in `Ω`. If `Ω̄ ≠ ∅`, the minimum of `u` over `Ω̄` is attained at a
point of `∂Ω`.

The book's proof (CPT 265): `Ω̄` is compact, so the infimum `m` is attained (Exercise `x.lowersemiinfimumattained`,
CPT 2164-2167, by its printed solution SOLNS 155-165: `LscExercises.exists_eq_iInf_of_isCompact`, with the
exercise's hypothesis `u > -∞`, here `hbot` on `Ω̄`) at some `x`; FILL:
`u(x) = inf_{Ω̄} u` gives `u(x) ≤ u(y)` for all `y ∈ Ω̄` (`iInf₂_le`), the form used next. If `x ∈ ∂Ω`, done;
otherwise `x ∈ Ω`, `u ≡ m` on the component `X` of `Ω` containing `x` (`l.strongmin`; FILL: the hypotheses restricted to `X`, `IsSuperharmonicOn.mono`,
`LowerSemicontinuousOn.mono`), `u ≡ m` on `X̄` by lower semicontinuity, and `∂X ⊂ ∂Ω`
(`l.boundaryofcomponent`). FILL: `∂X ≠ ∅` (`X` is nonempty and bounded, so `X ≠ ℝ^d`, and a nonempty proper subset of
`ℝ^d` has a boundary point); a point of `∂X ⊂ X̄ ∩ ∂Ω` is a minimum point on `∂Ω`. -/
theorem minimumPrinciple_attained (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsOpen Ω) {u : EucSpace d → EReal} (hbot : ∀ x ∈ closure Ω, u x ≠ ⊥)
    (hlsc : LowerSemicontinuousOn u (closure Ω)) (hsup : IsSuperharmonicOn Ω u) (hne : (closure Ω).Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x := by
  obtain ⟨x, hxcl, hxinf⟩ := (LscExercises.exists_eq_iInf_of_isCompact hbdd.isCompact_closure hne hbot hlsc).1
  -- FILL: `u(x) = inf_{Ω̄} u` means `x` is a minimum point of `u` on `Ω̄`
  have hxmin : IsMinOn u (closure Ω) x := fun y hy => hxinf.le.trans (iInf₂_le y hy)
  by_cases hxfr : x ∈ frontier Ω
  · exact ⟨x, hxfr, fun y hy => hxmin hy⟩
  have hxΩ : x ∈ Ω := by
    have : x ∈ closure Ω \ frontier Ω := ⟨hxcl, hxfr⟩
    rwa [closure_sdiff_frontier, hΩ.interior_eq] at this
  have hXsub : connectedComponentIn Ω x ⊆ Ω := connectedComponentIn_subset Ω x
  -- `u ≡ m` on the component `X` (`l.strongmin`)
  have hconst : ∀ a ∈ connectedComponentIn Ω x, u a = u x :=
    strongMin hΩ.connectedComponentIn isPreconnected_connectedComponentIn (hsup.mono hXsub)
      ((hlsc.mono subset_closure).mono hXsub) (mem_connectedComponentIn hxΩ)
      fun a ha => hxmin (subset_closure (hXsub ha))
  -- `u ≡ m` on `X̄` by lower semicontinuity
  have hclconst : ∀ p ∈ closure (connectedComponentIn Ω x), u p = u x := by
    intro p hp
    have hpcl : p ∈ closure Ω := closure_mono hXsub hp
    refine le_antisymm ?_ (hxmin hpcl)
    by_contra hlt
    push Not at hlt
    have h1 : ∀ᶠ z in 𝓝[closure Ω] p, u x < u z := hlsc p hpcl _ hlt
    have h2 : ∀ᶠ z in 𝓝[connectedComponentIn Ω x] p, u x < u z :=
      nhdsWithin_mono p (hXsub.trans subset_closure) h1
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hp
    obtain ⟨z, hz1, hz2⟩ := (h2.and self_mem_nhdsWithin).exists
    rw [hconst z hz2] at hz1
    exact lt_irrefl _ hz1
  -- `∂X` is nonempty, and `∂X ⊂ ∂Ω` (`l.boundaryofcomponent`)
  have hXne : connectedComponentIn Ω x ≠ univ := fun hX =>
    not_isBounded_univ hd (hX ▸ hbdd.subset hXsub)
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hxΩ⟩, hXne⟩
  refine ⟨p, frontier_connectedComponentIn_subset hΩ x hp, fun y hy => ?_⟩
  rw [hclconst p (frontier_subset_closure hp)]
  exact hxmin hy

/-- `l.minimumprinciple` (b) (65beea4 lines 251-267): with `Ω`, `u` as in (a), if `h` is harmonic in `Ω`, continuous
in `Ω̄`, and `u ≥ h` on `∂Ω`, then `u ≥ h` in `Ω̄`. The book's proof: apply (a) to `u - h`. FILL: `u - h = u + (-h)` is
superharmonic in `Ω` (`-h` is harmonic, `IsMVHarmonicOn.neg`, hence superharmonic, and `IsSuperharmonicOn.add`) and lower
semicontinuous on `Ω̄` (`h` is continuous there); its minimum over `Ω̄`, attained on `∂Ω`, is `≥ 0`. -/
theorem minimumPrinciple_majorize (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsOpen Ω) {u : EucSpace d → EReal} (hbot : ∀ x ∈ closure Ω, u x ≠ ⊥)
    (hlsc : LowerSemicontinuousOn u (closure Ω)) (hsup : IsSuperharmonicOn Ω u) {h : EucSpace d → ℝ}
    (hh : IsMVHarmonicOn Ω h) (hhc : ContinuousOn h (closure Ω)) (hbd : ∀ x ∈ frontier Ω, (h x : EReal) ≤ u x) :
    ∀ x ∈ closure Ω, (h x : EReal) ≤ u x := by
  intro x₀ hx₀
  have hwsup : IsSuperharmonicOn Ω (fun x => u x + ((-h x : ℝ) : EReal)) :=
    hsup.add hh.neg.isSuperharmonicOn
  have hcont : ContinuousOn (fun x => ((-h x : ℝ) : EReal)) (closure Ω) :=
    continuous_coe_real_ereal.comp_continuousOn hhc.neg
  have hwlsc : LowerSemicontinuousOn (fun x => u x + ((-h x : ℝ) : EReal)) (closure Ω) :=
    hlsc.add' hcont.lowerSemicontinuousOn fun x _ =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  obtain ⟨y, hy, hymin⟩ := minimumPrinciple_attained hd hbdd hΩ
    (fun x hx => EReal.add_ne_bot_iff.2 ⟨hbot x hx, EReal.coe_ne_bot _⟩) hwlsc hwsup ⟨x₀, hx₀⟩
  have hkey : ∀ x ∈ closure Ω, (0 ≤ u x + ((-h x : ℝ) : EReal) ↔ (h x : EReal) ≤ u x) := fun x hx => by
    rw [EReal.coe_neg, ← sub_eq_add_neg,
      EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inl (hbot x hx))]
  have h0y : 0 ≤ u y + ((-h y : ℝ) : EReal) := (hkey y (frontier_subset_closure hy)).2 (hbd y hy)
  exact (hkey x₀ hx₀).1 (h0y.trans (hymin x₀ hx₀))

end Strong

/-! ### Integrals over balls: translation, symmetry, moments -/

section Ball

variable {d : ℕ}

/-- A continuous function is integrable on every ball. -/
theorem integrableOn_ball_of_continuous {F : Type*} [NormedAddCommGroup F] {f : EucSpace d → F}
    (hf : Continuous f) (x : EucSpace d) (r : ℝ) : IntegrableOn f (ball x r) :=
  (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

/-- The volume of a ball, `|𝔹(x, r)| = ω_d r^d` (65beea4 line 291, "the volume of `𝔹(0, s)` is `ω_d s^d`"). -/
theorem volume_real_ball (hd : 1 ≤ d) (x : EucSpace d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = unitBallVolume d * r ^ d := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [measureReal_def, Measure.addHaar_ball volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), finrank_euclideanSpace_fin, unitBallVolume, mul_comm]

/-- Translation: `∫_{𝔹(x, r)} f = ∫_{𝔹(0, r)} f(x + ·)` (Lebesgue measure is translation invariant; 65beea4 lines 173 and
291, "averaging over `x ∈ 𝔹(0, r)`"). -/
theorem setIntegral_ball_eq_zero_center {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EucSpace d → F) (x : EucSpace d) (r : ℝ) :
    ∫ z in ball x r, f z = ∫ w in ball (0 : EucSpace d) r, f (x + w) := by
  have hpre : (fun w : EucSpace d => x + w) ⁻¹' ball x r = ball 0 r := by
    ext w
    simp [dist_eq_norm]
  have hemb : MeasurableEmbedding (fun w : EucSpace d => x + w) := (MeasurableEquiv.addLeft x).measurableEmbedding
  rw [← (measurePreserving_add_left volume x).setIntegral_preimage_emb hemb f (ball x r), hpre]

/-- Symmetry (65beea4 line 291, "by symmetry"): a linear isometry `e` of `ℝ^d` preserves `𝔹(0, r)` and Lebesgue
measure, so `∫_{𝔹(0, r)} f ∘ e = ∫_{𝔹(0, r)} f`. -/
theorem setIntegral_ball_zero_comp_isometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (f : EucSpace d → F) (r : ℝ) :
    ∫ w in ball (0 : EucSpace d) r, f (e w) = ∫ w in ball (0 : EucSpace d) r, f w := by
  have hpre : e ⁻¹' ball 0 r = ball 0 r := by rw [e.preimage_ball, map_zero]
  rw [← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding f (ball 0 r), hpre]

/-- Symmetry: the integral over `𝔹(0, r)` of a function that an isometry `e` turns into its negative is `0`. -/
theorem setIntegral_ball_zero_eq_zero_of_odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : EucSpace d ≃ₗᵢ[ℝ] EucSpace d) (f : EucSpace d → F) (r : ℝ) (hf : ∀ w, f (e w) = -f w) :
    ∫ w in ball (0 : EucSpace d) r, f w = 0 := by
  have h := setIntegral_ball_zero_comp_isometry e f r
  simp only [hf, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ w in ball (0 : EucSpace d) r, f w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The reflection `x_i ↦ -x_i` of `ℝ^d` in the `i`-th coordinate hyperplane, a linear isometry. -/
noncomputable def coordReflection (i : Fin d) : EucSpace d ≃ₗᵢ[ℝ] EucSpace d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ (E := ℝ) else LinearIsometryEquiv.refl ℝ ℝ

theorem coordReflection_apply (i k : Fin d) (x : EucSpace d) :
    coordReflection i x k = if k = i then -x k else x k := by
  by_cases h : k = i <;> simp [coordReflection, h]

/-- `l.linearquadratic`, the first moment (65beea4 line 291): `∫_{𝔹(0, r)} x_i dx = 0`, by the symmetry
`x_i ↦ -x_i`. -/
theorem integral_ball_coord (i : Fin d) (r : ℝ) : ∫ w in ball (0 : EucSpace d) r, w i = 0 :=
  setIntegral_ball_zero_eq_zero_of_odd (coordReflection i) (fun w => w i) r fun w => by
    simp [coordReflection_apply]

/-- `l.linearquadratic`, the mixed second moments (65beea4 line 291): `∫_{𝔹(0, r)} x_i x_j dx = 0` for `i ≠ j`, by
the symmetry `x_i ↦ -x_i`. -/
theorem integral_ball_coord_mul_coord {i j : Fin d} (hij : i ≠ j) (r : ℝ) :
    ∫ w in ball (0 : EucSpace d) r, w i * w j = 0 :=
  setIntegral_ball_zero_eq_zero_of_odd (coordReflection i) (fun w => w i * w j) r fun w => by
    simp [coordReflection_apply, Ne.symm hij]

/-- `l.linearquadratic` (65beea4 line 291): all the `x_i²` have the same integral over `𝔹(0, r)`, by the symmetry
exchanging the coordinates `i` and `j`. -/
theorem integral_ball_coord_sq_eq (i j : Fin d) (r : ℝ) :
    ∫ w in ball (0 : EucSpace d) r, w j ^ 2 = ∫ w in ball (0 : EucSpace d) r, w i ^ 2 := by
  have h := setIntegral_ball_zero_comp_isometry
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) (fun w : EucSpace d => w i ^ 2) r
  simpa [Equiv.piCongrLeft'] using h

/-- `l.linearquadratic` (65beea4 line 291), the radial integral: `∫_{𝔹(0, r)} |x|² dx = ∫_0^r s² d(ω_d s^d)
= d ω_d r^{d+2}/(d+2)`. The Stieltjes integral against `d(ω_d s^d) = d ω_d s^{d-1} ds` is Mathlib's polar coordinates
formula `integral_fun_norm_addHaar` (`∫ f(|x|) dx = d ω_d ∫_0^∞ s^{d-1} f(s) ds`), with `f(s) = s² 1_{s < r}`. -/
theorem integral_ball_norm_sq (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 2 = d * unitBallVolume d * (r ^ (d + 2) / (d + 2)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 2 =
      ∫ w : EucSpace d, (Iio r).indicator (fun s : ℝ => s ^ 2) ‖w‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext w
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ 2) s =
      r ^ (d + 2) / (d + 2) := by
    have h3 : EqOn (fun s : ℝ => s ^ (d - 1) • (Iio r).indicator (fun s : ℝ => s ^ 2) s)
        ((Iio r).indicator fun s : ℝ => s ^ (d + 1)) (Ioi 0) := by
      intro s _
      by_cases hsr : s < r
      · simp only [indicator, mem_Iio, hsr, if_true, smul_eq_mul, ← pow_add]
        congr 1
        omega
      · simp [indicator, hsr]
    rw [setIntegral_congr_fun measurableSet_Ioi h3, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow]
    push_cast
    ring_nf
  rw [h1, integral_fun_norm_addHaar volume (fun s => (Iio r).indicator (fun s : ℝ => s ^ 2) s),
    finrank_euclideanSpace_fin, h2, nsmul_eq_mul, smul_eq_mul, measureReal_def, unitBallVolume]
  ring

/-- `l.linearquadratic` (65beea4 line 291): the integral of each `x_i²` over `𝔹(0, r)` is `ω_d r^{d+2}/(d+2)`
(the average of `|x|²` is `d r²/(d+2)`, and the `d` coordinates have the same average, so the average of each `x_i²`
is `r²/(d+2)`). -/
theorem integral_ball_coord_sq (hd : 1 ≤ d) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    ∫ w in ball (0 : EucSpace d) r, w i ^ 2 = unitBallVolume d * (r ^ (d + 2) / (d + 2)) := by
  have hsum : ∫ w in ball (0 : EucSpace d) r, ‖w‖ ^ 2 =
      ∑ j : Fin d, ∫ w in ball (0 : EucSpace d) r, w j ^ 2 := by
    have h := integral_finsetSum (μ := volume.restrict (ball (0 : EucSpace d) r)) Finset.univ
      (f := fun (j : Fin d) (w : EucSpace d) => w j ^ 2)
      fun j _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
    rw [← h]
    congr 1
    funext w
    exact EuclideanSpace.real_norm_sq_eq w
  rw [Finset.sum_congr rfl fun j _ => integral_ball_coord_sq_eq i j r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, integral_ball_norm_sq hd hr] at hsum
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_left_cancel₀ hd0 (hsum.symm.trans (by ring))

/-- `l.linearquadratic`: `∫_{𝔹(0, r)} x_i x_j dx = δ_{ij} ω_d r^{d+2}/(d+2)`. -/
theorem integral_ball_coord_mul_coord' (hd : 1 ≤ d) (i j : Fin d) {r : ℝ} (hr : 0 < r) :
    ∫ w in ball (0 : EucSpace d) r, w i * w j =
      if i = j then unitBallVolume d * (r ^ (d + 2) / (d + 2)) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [if_true, ← integral_ball_coord_sq hd i hr, sq]
  · rw [if_neg hij, integral_ball_coord_mul_coord hij r]

/-- `l.linearquadratic` (65beea4 lines 291-298): `Avg_r L(y) = L(y)`, expanding `L(y + x)` and averaging over
`x ∈ 𝔹(0, r)` (`∫_{𝔹(0, r)} x_i = 0`). -/
theorem setAverage_ball_linear (hd : 1 ≤ d) (b : Fin d → ℝ) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, ∑ i, b i * z i = ∑ i, b i * y i := by
  have hexp : ∀ w : EucSpace d, ∑ i, b i * (y + w) i = (∑ i, b i * y i) + ∑ i, b i * w i := by
    intro w
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  have hI : ∫ w in ball (0 : EucSpace d) r, ((∑ i, b i * y i) + ∑ i, b i * w i) =
      volume.real (ball (0 : EucSpace d) r) * ∑ i, b i * y i := by
    rw [integral_add, setIntegral_const, smul_eq_mul, integral_finsetSum]
    · simp only [integral_const_mul, integral_ball_coord, mul_zero, Finset.sum_const_zero, add_zero]
    · exact fun i _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
    · exact integrableOn_ball_of_continuous continuous_const 0 r
    · exact integrableOn_ball_of_continuous (by fun_prop) 0 r
  have hV := volume_real_ball hd y hr.le
  rw [setAverage_eq, setIntegral_ball_eq_zero_center, Finset.sum_congr rfl fun i _ => rfl]
  simp only [hexp]
  rw [hI, volume_real_ball hd 0 hr.le, hV, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact (mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)).ne'

/-- `l.linearquadratic` (65beea4 lines 291-298): `Avg_r Q(y) = Q(y) + r²/(d+2) ∑_i M_ii`, expanding `Q(y + x)` and
averaging over `x ∈ 𝔹(0, r)` (`∫ x_i = ∫ x_i x_j = 0` for `i ≠ j`, `∫ x_i² = ω_d r^{d+2}/(d+2)`). -/
theorem setAverage_ball_quadratic (hd : 1 ≤ d) (M : Fin d → Fin d → ℝ) (y : EucSpace d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball y r, ∑ i, ∑ j, M i j * z i * z j =
      (∑ i, ∑ j, M i j * y i * y j) + r ^ 2 / (d + 2) * ∑ i, M i i := by
  set K : ℝ := unitBallVolume d * (r ^ (d + 2) / (d + 2)) with hK
  set V : ℝ := unitBallVolume d * r ^ d with hV
  have hVpos : 0 < V := mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)
  have hexp : ∀ w : EucSpace d, ∑ i, ∑ j, M i j * (y + w) i * (y + w) j =
      ∑ i, ∑ j, (M i j * y i * y j + M i j * y i * w j + M i j * y j * w i + M i j * (w i * w j)) := by
    intro w
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.add_apply]
    ring
  have hterm : ∀ i j, ∫ w in ball (0 : EucSpace d) r,
      (M i j * y i * y j + M i j * y i * w j + M i j * y j * w i + M i j * (w i * w j)) =
        V * (M i j * y i * y j) + M i j * (if i = j then K else 0) := by
    intro i j
    rw [integral_add, integral_add, integral_add, setIntegral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_ball_coord, integral_ball_coord, integral_ball_coord_mul_coord' hd i j hr,
      volume_real_ball hd 0 hr.le, smul_eq_mul]
    · ring
    all_goals exact integrableOn_ball_of_continuous (by fun_prop) 0 r
  have hI : ∫ w in ball (0 : EucSpace d) r,
      ∑ i, ∑ j, (M i j * y i * y j + M i j * y i * w j + M i j * y j * w i + M i j * (w i * w j)) =
        V * (∑ i, ∑ j, M i j * y i * y j) + K * ∑ i, M i i := by
    have hinner : ∀ i, ∫ w in ball (0 : EucSpace d) r,
        ∑ j, (M i j * y i * y j + M i j * y i * w j + M i j * y j * w i + M i j * (w i * w j)) =
          ∑ j, (V * (M i j * y i * y j) + M i j * (if i = j then K else 0)) := by
      intro i
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => hterm i j
      · exact fun j _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
    rw [integral_finsetSum, Finset.sum_congr rfl fun i _ => hinner i]
    · simp only [Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact fun i _ => integrableOn_ball_of_continuous (by fun_prop) 0 r
  rw [setAverage_eq, setIntegral_ball_eq_zero_center]
  simp only [hexp]
  rw [hI, volume_real_ball hd y hr.le, ← hV, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hVpos.ne',
    one_mul, hK, hV]
  have hω : unitBallVolume d ≠ 0 := (GreenContinuum.unitBallVolume_pos d).ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  congr 1
  field_simp
  ring

/-- `l.linearquadratic` (65beea4 lines 275-299): let `L(x) = ∑_i b_i x_i` and `Q(x) = ∑_{i,j} M_{ij} x_i x_j` on
`ℝ^d` (`d ≥ 1`). (a) `L` is harmonic on `ℝ^d`. (b) `Q` is harmonic on `ℝ^d` iff `∑_i M_{ii} = 0`. (c) `Q` is
superharmonic on `ℝ^d` iff `∑_i M_{ii} ≤ 0`. The book's proof: `Avg_r L(y) = L(y)` and
`Avg_r Q(y) = Q(y) + r²/(d+2) ∑_i M_{ii}` (`setAverage_ball_linear`, `setAverage_ball_quadratic`); "all three parts
follow" (FILL: for the converses, the mean value property at `0` on a small ball `𝔹(0, r)` gives
`r²/(d+2) ∑_i M_{ii} = 0`, resp. `≤ 0`; the neighbourhood is `𝔹(x, 1)`, on which `L` and `Q` are integrable). -/
theorem linearQuadratic (hd : 1 ≤ d) (b : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => ∑ i, b i * x i) ∧
    (IsMVHarmonicOn (univ : Set (EucSpace d)) (fun x => ∑ i, ∑ j, M i j * x i * x j) ↔ ∑ i, M i i = 0) ∧
    (IsSuperharmonicOn (univ : Set (EucSpace d)) (fun x => ((∑ i, ∑ j, M i j * x i * x j : ℝ) : EReal)) ↔
      ∑ i, M i i ≤ 0) := by
  have hcQ : Continuous fun x : EucSpace d => ∑ i, ∑ j, M i j * x i * x j := by fun_prop
  have hcL : Continuous fun x : EucSpace d => ∑ i, b i * x i := by fun_prop
  have hpos : ∀ r : ℝ, 0 < r → 0 < r ^ 2 / (d + 2) := fun r hr => by positivity
  refine ⟨fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hcL x 1,
    fun y r hr _ => (setAverage_ball_linear hd b y hr).symm⟩, ⟨fun hQ => ?_, fun hM x _ => ?_⟩,
    ⟨fun hQ => ?_, fun hM => ?_⟩⟩
  · obtain ⟨U, hU, -, hmv⟩ := hQ 0 (mem_univ _)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    have h1 := hmv 0 r hr hrU
    rw [setAverage_ball_quadratic hd M 0 hr] at h1
    have h2 : r ^ 2 / (d + 2) * ∑ i, M i i = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (hpos r hr).ne'
  · refine ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hcQ x 1, fun y r hr _ => ?_⟩
    rw [setAverage_ball_quadratic hd M y hr, hM, mul_zero, add_zero]
  · obtain ⟨W, hW, -, hmv⟩ := hQ.2 0 (mem_univ _)
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
    have h1 := hmv 0 r hr hrW
    simp only [eBallAvg, EReal.toReal_coe] at h1
    rw [setAverage_ball_quadratic hd M 0 hr, EReal.coe_le_coe_iff] at h1
    by_contra h2
    push Not at h2
    have := mul_pos (hpos r hr) h2
    linarith
  · refine ⟨fun _ _ => EReal.coe_ne_bot _, fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos,
      ⟨ae_of_all _ fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun y r hr _ => ?_⟩⟩
    · simpa only [EReal.toReal_coe] using integrableOn_ball_of_continuous hcQ x 1
    · simp only [eBallAvg, EReal.toReal_coe]
      rw [setAverage_ball_quadratic hd M y hr, EReal.coe_le_coe_iff]
      have := mul_nonpos_of_nonneg_of_nonpos (hpos r hr).le hM
      linarith

/-! ### `E.distancefunction` -/

/-- The barycentre of a ball is its centre: `⨍_{𝔹(x, r)} y dy = x` (FILL for `E.distancefunction`, 65beea4 line 173:
`∫_{𝔹(0, r)} w dw = 0` by the symmetry `w ↦ -w`, and translation). -/
theorem setAverage_ball_id (hd : 1 ≤ d) (x : EucSpace d) {r : ℝ} (hr : 0 < r) : ⨍ z in ball x r, z = x := by
  have h0 : ∫ w in ball (0 : EucSpace d) r, w = 0 :=
    setIntegral_ball_zero_eq_zero_of_odd (LinearIsometryEquiv.neg ℝ) (fun w => w) r fun w => rfl
  have hVpos : 0 < unitBallVolume d * r ^ d := mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hr d)
  rw [setAverage_eq, setIntegral_ball_eq_zero_center (fun z => z), integral_add, setIntegral_const, h0, add_zero,
    smul_smul, volume_real_ball hd x hr.le, volume_real_ball hd 0 hr.le, inv_mul_cancel₀ hVpos.ne', one_smul]
  · exact integrableOn_ball_of_continuous continuous_const 0 r
  · exact integrableOn_ball_of_continuous continuous_id 0 r

/-- `E.distancefunction` (65beea4 lines 171-176): `|x|` is subharmonic in `ℝ^d` (`d ≥ 1`). The book's proof:
`Avg_r |x| = ⨍_{𝔹(x, r)} |y| dy ≥ |⨍_{𝔹(x, r)} y dy| = |x|`, the triangle inequality for integrals
(`norm_integral_le_integral_norm`) and the barycentre `setAverage_ball_id`. The neighbourhood is `𝔹(x, 1)`, on which `|x|`
is integrable. -/
theorem distanceFunction (hd : 1 ≤ d) :
    IsSubharmonicOn (univ : Set (EucSpace d)) (fun x => ((‖x‖ : ℝ) : EReal)) := by
  have hc : Continuous fun z : EucSpace d => -‖z‖ := by fun_prop
  refine ⟨fun x _ => ?_, fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, ⟨ae_of_all _ fun z => ?_, ?_⟩,
    fun y r hr _ => ?_⟩⟩
  · simp only [← EReal.coe_neg]
    exact EReal.coe_ne_bot _
  · simp only [← EReal.coe_neg]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · simp only [← EReal.coe_neg, EReal.toReal_coe]
    exact integrableOn_ball_of_continuous hc x 1
  · simp only [eBallAvg, ← EReal.coe_neg, EReal.toReal_coe, average_neg, EReal.coe_le_coe_iff, neg_le_neg_iff]
    calc ‖y‖ = ‖⨍ z in ball y r, z‖ := by rw [setAverage_ball_id hd y hr]
      _ ≤ ⨍ z in ball y r, ‖z‖ := by
        rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
          smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 measureReal_nonneg)

end Ball

end LaplacianGrowth.Continuum
