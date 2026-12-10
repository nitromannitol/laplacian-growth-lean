import LaplacianGrowth.Continuum.AtMostQuadratic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Exercise `x.harnackotherdomains` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`, line 2585)

The Harnack inequality on a pair of domains `Ω̄₁ ⊂ Ω₂`. The proof follows the solution (`chapter-solutions.tex`, lines
986-1009). Map of the Lean names to the solution's lines:

* line 987 ("let `x₀ ∈ Ω₁`") and lines 987-989 ("for each `x ∈ Ω̄₁`, consider a path in `Ω₂` from `x₀` to `x`, and
  choose `ρ > 0` so that the closed `4ρ`-neighborhood of the path lies in `Ω₂`"): the first lines of
  `exists_ball_comparable` (FILL: an open connected set is path connected; the path is compact, `ρ = δ/4` for a closed
  `δ`-neighbourhood in `Ω₂`);
* lines 989-994 ("by uniform continuity there are finitely many successive points along the path, consecutive ones at
  distance less than `ρ/2`; the ball of radius `2ρ` about each point lies in `Ω₂` and the next point lies in its
  concentric ball of radius `ρ/2`"): `exists_ball_comparable` (the points `γ(i/(n+1))`);
* lines 994-996 ("applying Theorem `t.harnack` (scaled, with ratio `1/4`) to each ball along the path, the values of
  `h` at successive points are comparable"): `harnack_quarter` (FILL: the scaling and the translation,
  `isMVHarmonicOn_comp_add_left`) and `chain_comparable`;
* lines 996-1003 ("one more application in the ball of radius `2ρ` about `x` gives a neighborhood `U_x` of `x` and a
  constant `C_x < ∞` such that `C_x⁻¹ h(x₀) ≤ h(y) ≤ C_x h(x₀)` for `y ∈ U_x`"): the end of `exists_ball_comparable`
  (`U_x = 𝔹(x, ρ/2)`, `C_x = (5/3)^{d(n+1)} (5/3)^d`);
* lines 1004-1008 ("finitely many of the neighborhoods `U_x` cover `Ω̄₁`, and taking the largest corresponding
  constant gives `C₀ < ∞`, depending only on the two domains ... Therefore `sup_{Ω₁} h ≤ C₀² inf_{Ω₁} h`"):
  `harnack_domains`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesHarnack

variable {d : ℕ}

/-- FILL (solution line 994, "Theorem `t.harnack` (scaled ...)" on a ball not centred at the origin): harmonicity is
invariant under translation. If `h` is harmonic in `Ω`, then `z ↦ h(c + z)` is harmonic in `Ω - c`: Lebesgue measure
is translation invariant, so integrability and the ball averages are carried over. -/
theorem isMVHarmonicOn_comp_add_left {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ} (hh : IsMVHarmonicOn Ω h)
    (c : EucSpace d) : IsMVHarmonicOn ((fun z : EucSpace d => c + z) ⁻¹' Ω) (fun z => h (c + z)) := by
  intro x hx
  obtain ⟨U, hU, hint, hmv⟩ := hh (c + x) hx
  have hcont : Continuous fun z : EucSpace d => c + z := continuous_const.add continuous_id
  have hemb : MeasurableEmbedding (fun w : EucSpace d => c + w) := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hmp := measurePreserving_add_left (volume : Measure (EucSpace d)) c
  refine ⟨(fun z : EucSpace d => c + z) ⁻¹' U, hcont.continuousAt.preimage_mem_nhds hU,
    (hmp.integrableOn_comp_preimage hemb).2 hint, fun y r hr hsub => ?_⟩
  have hpre : (fun w : EucSpace d => c + w) ⁻¹' ball (c + y) r = ball y r := by
    ext w
    simp [dist_eq_norm]
  have hsub' : ball (c + y) r ⊆ U := by
    intro w hw
    have h1 : w - c ∈ ball y r := by
      rw [mem_ball, dist_eq_norm, sub_sub]
      rwa [mem_ball, dist_eq_norm] at hw
    have h2 : c + (w - c) ∈ U := hsub h1
    rwa [add_sub_cancel] at h2
  have hint_eq : ∫ z in ball y r, h (c + z) = ∫ w in ball (c + y) r, h w := by
    rw [← hmp.setIntegral_preimage_emb hemb h (ball (c + y) r), hpre]
  have hvol : volume.real (ball y r) = volume.real (ball (c + y) r) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  show h (c + y) = ⨍ z in ball y r, h (c + z)
  rw [setAverage_eq, hint_eq, hvol, ← setAverage_eq]
  exact hmv (c + y) r hr hsub'

/-- `x.harnackotherdomains` (solution lines 994-996, "Theorem `t.harnack` (scaled, with ratio `1/4`)"): if `h` is
positive and harmonic in `Ω`, the ball of radius `2ρ` about `p` lies in `Ω`, and `q, q'` lie in the concentric closed
ball of radius `ρ/2`, then `h(q) ≤ (5/3)^d h(q')`: `t.harnack` (`Harnack.harnack`) with `r = 1/4`, for the function
`z ↦ h(p + 2ρz)` on the unit ball; `((1 + 1/4)/(1 - 1/4))^d = (5/3)^d`. -/
theorem harnack_quarter (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ} (hpos : ∀ x ∈ Ω, 0 < h x)
    (hh : IsMVHarmonicOn Ω h) {p : EucSpace d} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball p (2 * ρ) ⊆ Ω)
    {q q' : EucSpace d} (hq : dist q p ≤ ρ / 2) (hq' : dist q' p ≤ ρ / 2) :
    h q ≤ (5 / 3 : ℝ) ^ d * h q' := by
  have h2ρ : 0 < 2 * ρ := by positivity
  have hmem : ∀ z ∈ ball (0 : EucSpace d) 1, p + (2 * ρ) • z ∈ Ω := by
    intro z hz
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h2ρ.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  have hg1 : IsMVHarmonicOn (ball (0 : EucSpace d) (2 * ρ)) (fun z => h (p + z)) := fun z hz =>
    isMVHarmonicOn_comp_add_left hh p z (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 hz))
  have hgh : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun z => h (p + (2 * ρ) • z)) :=
    AtMostQuadratic.isMVHarmonicOn_comp_smul_ball hd h2ρ hg1
  have key1 : ∀ w : EucSpace d, dist w p ≤ ρ / 2 → (2 * ρ)⁻¹ • (w - p) ∈ closedBall (0 : EucSpace d) (1 / 4) := by
    intro w hw
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h2ρ.le, ← dist_eq_norm,
      inv_mul_le_iff₀ h2ρ]
    linarith
  have key2 : ∀ w : EucSpace d, h (p + (2 * ρ) • ((2 * ρ)⁻¹ • (w - p))) = h w := by
    intro w
    rw [smul_inv_smul₀ h2ρ.ne', add_sub_cancel]
  have H : h (p + (2 * ρ) • ((2 * ρ)⁻¹ • (q - p))) ≤
      ((1 + 1 / 4) / (1 - 1 / 4)) ^ d * h (p + (2 * ρ) • ((2 * ρ)⁻¹ • (q' - p))) :=
    Harnack.harnack hd (r := 1 / 4) (by norm_num) (h := fun z => h (p + (2 * ρ) • z))
      (fun z hz => (hpos _ (hmem z hz)).le) hgh (key1 q hq) (key1 q' hq')
  have e : ((1 + 1 / 4 : ℝ) / (1 - 1 / 4)) = 5 / 3 := by norm_num
  rwa [key2 q, key2 q', e] at H

/-- `x.harnackotherdomains` (solution lines 994-996, "applying Theorem `t.harnack` (scaled, with ratio `1/4`) to each
ball along the path, the values of `h` at successive points are comparable"): if the ball of radius `2ρ` about each of
the points `z_0, …, z_{N-1}` lies in `Ω` and each next point lies in the concentric closed ball of radius `ρ/2`, then
`h(z_0) ≤ (5/3)^{dN} h(z_N)` and `h(z_N) ≤ (5/3)^{dN} h(z_0)`. -/
theorem chain_comparable (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {h : EucSpace d → ℝ} (hpos : ∀ x ∈ Ω, 0 < h x)
    (hh : IsMVHarmonicOn Ω h) {ρ : ℝ} (hρ : 0 < ρ) (z : ℕ → EucSpace d) (N : ℕ)
    (hz : ∀ i < N, ball (z i) (2 * ρ) ⊆ Ω ∧ dist (z (i + 1)) (z i) ≤ ρ / 2) :
    h (z 0) ≤ ((5 / 3 : ℝ) ^ d) ^ N * h (z N) ∧ h (z N) ≤ ((5 / 3 : ℝ) ^ d) ^ N * h (z 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => hz i (Nat.lt_succ_of_lt hi)
    obtain ⟨hb, hdist⟩ := hz n (Nat.lt_succ_self n)
    have hself : dist (z n) (z n) ≤ ρ / 2 := by
      rw [dist_self]
      positivity
    have a : h (z n) ≤ (5 / 3 : ℝ) ^ d * h (z (n + 1)) := harnack_quarter hd hpos hh hρ hb hself hdist
    have b : h (z (n + 1)) ≤ (5 / 3 : ℝ) ^ d * h (z n) := harnack_quarter hd hpos hh hρ hb hdist hself
    have hK : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ d := by positivity
    have hKn : (0 : ℝ) ≤ ((5 / 3 : ℝ) ^ d) ^ n := by positivity
    constructor
    · calc h (z 0) ≤ ((5 / 3 : ℝ) ^ d) ^ n * h (z n) := ih1
        _ ≤ ((5 / 3 : ℝ) ^ d) ^ n * ((5 / 3 : ℝ) ^ d * h (z (n + 1))) := mul_le_mul_of_nonneg_left a hKn
        _ = ((5 / 3 : ℝ) ^ d) ^ (n + 1) * h (z (n + 1)) := by ring
    · calc h (z (n + 1)) ≤ (5 / 3 : ℝ) ^ d * h (z n) := b
        _ ≤ (5 / 3 : ℝ) ^ d * (((5 / 3 : ℝ) ^ d) ^ n * h (z 0)) := mul_le_mul_of_nonneg_left ih2 hK
        _ = ((5 / 3 : ℝ) ^ d) ^ (n + 1) * h (z 0) := by ring

/-- `x.harnackotherdomains` (solution lines 987-1003): let `Ω` be a domain and `x₀, x ∈ Ω`. There are a neighbourhood
`U_x = 𝔹(x, r)` of `x` and a constant `C_x`, not depending on `h`, with `h(x₀) ≤ C_x h(y)` and `h(y) ≤ C_x h(x₀)`
for `y ∈ U_x` and every positive harmonic function `h` on `Ω`. The solution's proof: a path in `Ω` from `x₀` to `x`
(FILL: an open connected set is path connected); `ρ > 0` with the closed `4ρ`-neighbourhood of the path in `Ω` (here
`ρ = δ/4`, the path being compact); by uniform continuity finitely many successive points `γ(i/(n+1))` of the path,
consecutive ones at distance less than `ρ/2`; `t.harnack` with ratio `1/4` along the chain (`chain_comparable`) and
once more in the ball of radius `2ρ` about `x` (`harnack_quarter`), with `U_x = 𝔹(x, ρ/2)`. -/
theorem exists_ball_comparable (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {x₀ x : EucSpace d} (hx₀ : x₀ ∈ Ω) (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ h : EucSpace d → ℝ, (∀ y ∈ Ω, 0 < h y) → IsMVHarmonicOn Ω h →
      ∀ y ∈ ball x r, h x₀ ≤ C * h y ∧ h y ≤ C * h x₀ := by
  have hpc : IsPathConnected Ω := hΩ.isConnected_iff_isPathConnected.1 ⟨⟨x₀, hx₀⟩, hconn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn x₀ hx₀ x hx
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_range γ.continuous).exists_cthickening_subset_open hΩ (range_subset_iff.2 hγ)
  have hballs : ∀ t : ℝ, closedBall (γ.extend t) δ ⊆ Ω := fun t =>
    (closedBall_subset_cthickening (show γ.extend t ∈ range γ from ⟨projIcc 0 1 zero_le_one t, rfl⟩) δ).trans hδΩ
  have hsmall : ∀ t : ℝ, ball (γ.extend t) (2 * (δ / 4)) ⊆ Ω := fun t =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hballs t)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous γ.continuous_extend.continuousOn)
    (δ / 8) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → EucSpace d, ∀ i : ℕ, z i = γ.extend ((i : ℝ) / ((n : ℝ) + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmemIcc : ∀ i : ℕ, i ≤ n + 1 → (i : ℝ) / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn1]
    exact_mod_cast hi
  have hz0 : z 0 = x₀ := by
    rw [hzdef, Nat.cast_zero, zero_div, γ.extend_zero]
  have hzN : z (n + 1) = x := by
    rw [hzdef, Nat.cast_add, Nat.cast_one, div_self hn1.ne', γ.extend_one]
  have hz : ∀ i < n + 1, ball (z i) (2 * (δ / 4)) ⊆ Ω ∧ dist (z (i + 1)) (z i) ≤ δ / 4 / 2 := by
    intro i hi
    refine ⟨by rw [hzdef]; exact hsmall _, ?_⟩
    have hdiff : ((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) - (i : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      push_cast
      ring
    have hd' : dist (((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) ((i : ℝ) / ((n : ℝ) + 1)) < η := by
      rw [Real.dist_eq, hdiff, abs_of_pos (by positivity)]
      exact hn
    have h1 := huc _ (hmemIcc (i + 1) hi) _ (hmemIcc i hi.le) hd'
    rw [hzdef, hzdef]
    linarith
  have hρ : 0 < δ / 4 := by positivity
  refine ⟨δ / 8, by positivity, ((5 / 3 : ℝ) ^ d) ^ (n + 1) * (5 / 3 : ℝ) ^ d, fun h hpos hh y hy => ?_⟩
  obtain ⟨c1, c2⟩ := chain_comparable hd hpos hh hρ z (n + 1) hz
  rw [hz0, hzN] at c1 c2
  have hbx : ball x (2 * (δ / 4)) ⊆ Ω := by
    have := hsmall 1
    rwa [γ.extend_one] at this
  have hyx : dist y x ≤ δ / 4 / 2 := by
    have := mem_ball.1 hy
    linarith
  have hxx : dist x x ≤ δ / 4 / 2 := by
    rw [dist_self]
    positivity
  have a : h x ≤ (5 / 3 : ℝ) ^ d * h y := harnack_quarter hd hpos hh hρ hbx hxx hyx
  have b : h y ≤ (5 / 3 : ℝ) ^ d * h x := harnack_quarter hd hpos hh hρ hbx hyx hxx
  have hK : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ d := by positivity
  have hKn : (0 : ℝ) ≤ ((5 / 3 : ℝ) ^ d) ^ (n + 1) := by positivity
  constructor
  · calc h x₀ ≤ ((5 / 3 : ℝ) ^ d) ^ (n + 1) * h x := c1
      _ ≤ ((5 / 3 : ℝ) ^ d) ^ (n + 1) * ((5 / 3 : ℝ) ^ d * h y) := mul_le_mul_of_nonneg_left a hKn
      _ = ((5 / 3 : ℝ) ^ d) ^ (n + 1) * (5 / 3 : ℝ) ^ d * h y := by ring
  · calc h y ≤ (5 / 3 : ℝ) ^ d * h x := b
      _ ≤ (5 / 3 : ℝ) ^ d * (((5 / 3 : ℝ) ^ d) ^ (n + 1) * h x₀) := mul_le_mul_of_nonneg_left c2 hK
      _ = ((5 / 3 : ℝ) ^ d) ^ (n + 1) * (5 / 3 : ℝ) ^ d * h x₀ := by ring

/-- `x.harnackotherdomains` (65beea4 line 2585; solution lines 986-1009): let `Ω₁` be bounded and `Ω₂` a domain of
`ℝ^d` with `Ω̄₁ ⊂ Ω₂`. There is `C`, depending only on `Ω₁` and `Ω₂`, with `h(x) ≤ C h(y)` for all `x, y ∈ Ω₁` and
every positive harmonic function `h` on `Ω₂`. The solution's proof: let `x₀ ∈ Ω₁`; each `x ∈ Ω̄₁` has a neighbourhood
`U_x = 𝔹(x, r_x)` and a constant `C_x` with `C_x⁻¹ h(x₀) ≤ h ≤ C_x h(x₀)` on `U_x` (`exists_ball_comparable`);
finitely many of the `U_x` cover the compact set `Ω̄₁` (lines 1004-1005: `IsCompact.elim_nhds_subcover`, a finite set
`t` of centres; FILL: `Ω̄₁` is compact, being closed and bounded), and taking the largest corresponding constant
(lines 1005-1006: `C₀ = max_{x ∈ t} C_x`, `Finset.sup'`) gives `C₀⁻¹ h(x₀) ≤ h ≤ C₀ h(x₀)` on `Ω₁`, hence
`sup_{Ω₁} h ≤ C₀² inf_{Ω₁} h` (FILL: `C₀ ≥ 0`). FILL: for `Ω₁` empty there is nothing to prove; otherwise `t` is
nonempty since it covers `x₀`. -/
theorem harnack_domains (hd : 1 ≤ d) {Ω₁ Ω₂ : Set (EucSpace d)} (hb : Bornology.IsBounded Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hconn : IsPreconnected Ω₂) (hcl : closure Ω₁ ⊆ Ω₂) :
    ∃ C : ℝ, ∀ h : EucSpace d → ℝ, (∀ x ∈ Ω₂, 0 < h x) → IsMVHarmonicOn Ω₂ h →
      ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, h x ≤ C * h y := by
  rcases Ω₁.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ _ _ x hx => absurd hx (by rw [hempty]; exact notMem_empty x)⟩
  have hx₀2 : x₀ ∈ Ω₂ := hcl (subset_closure hx₀)
  choose! r hr C hC using fun x (hx : x ∈ closure Ω₁) => exists_ball_comparable hd hΩ₂ hconn hx₀2 (hcl hx)
  obtain ⟨t, htK, hcover⟩ :=
    hb.isCompact_closure.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  have hne : t.Nonempty := by
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hcover (subset_closure hx₀))
    exact ⟨z, hz⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C : ℝ, ∀ h : EucSpace d → ℝ, (∀ y ∈ Ω₂, 0 < h y) → IsMVHarmonicOn Ω₂ h →
      ∀ y ∈ closure Ω₁, y ∈ Ω₂ → h x₀ ≤ C * h y ∧ h y ≤ C * h x₀ := by
    refine ⟨t.sup' hne C, fun h hpos hh y hy hy2 => ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcover hy)
    have hle : C z ≤ t.sup' hne C := Finset.le_sup' C hz
    have hy0 : 0 ≤ h y := (hpos y hy2).le
    have hx0 : 0 ≤ h x₀ := (hpos x₀ hx₀2).le
    obtain ⟨a, b⟩ := hC z (htK z hz) h hpos hh y hyz
    exact ⟨a.trans (mul_le_mul_of_nonneg_right hle hy0), b.trans (mul_le_mul_of_nonneg_right hle hx0)⟩
  refine ⟨C₀ * C₀, fun h hpos hh x hx y hy => ?_⟩
  have hx2 : x ∈ Ω₂ := hcl (subset_closure hx)
  have hy2 : y ∈ Ω₂ := hcl (subset_closure hy)
  have h1 := (hC₀ h hpos hh x (subset_closure hx) hx2).2
  have h2 := (hC₀ h hpos hh y (subset_closure hy) hy2).1
  have hxpos := hpos x hx2
  have hx0pos := hpos x₀ hx₀2
  have hC0 : 0 ≤ C₀ := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hx0pos
    linarith
  calc h x ≤ C₀ * h x₀ := h1
    _ ≤ C₀ * (C₀ * h y) := mul_le_mul_of_nonneg_left h2 hC0
    _ = C₀ * C₀ * h y := by ring

end LaplacianGrowth.Continuum.ExercisesHarnack
