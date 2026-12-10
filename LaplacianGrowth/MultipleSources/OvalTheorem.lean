import LaplacianGrowth.MultipleSources.OvalMoments
import LaplacianGrowth.MultipleSources.OvalExterior
import LaplacianGrowth.MultipleSources.OvalPositivity

/-!
# `t.ms-oval` for every `a ≥ 0` (`chapter-multiple-sources.tex`, book pin `65beea4`)

Theorem `t.ms-oval` (statement lines 157-167, proof lines 215-304), in the form of the frozen `Statement.t_ms_oval`,
assembled from the three steps of the book's proof, which splits at `a = r₀` (lines 219 and 232):

* Lines 219-230, Step 1, `a ≥ r₀`: `OvalDisks.t_ms_oval_of_le` (`OvalDisks.lean`), with the differentiability of
  line 185 from `l.ms-potential-c1` (lines 187-194, the library's `PotentialC1.contDiff_cPotential`). The quartic
  conjunct (line 161, "If `a < r₀`") has a hypothesis that fails for `a ≥ r₀`.
* Lines 232-265, Step 2, `a < r₀`: the moments `eq:ms-moments` (lines 235-252, `OvalMoments.integral_oval_pow`),
  with the zeroth moment `2` (line 252), give the area two (line 158, `OvalMoments.volume_oval_of_lt`) and the
  vanishing of `w_a` and `∇w_a` on `ℂ ∖ 𝒪_a` (lines 253-265,
  `OvalExterior.potentialW_eq_zero_and_hasFDerivAt_of_lt`, which also takes the measurability of `𝒪_a`,
  `MultipleSources.DomainContinuity.measurableSet_oval`).
* Lines 267-303, Step 3, `a < r₀`, from Step 2: `OvalPositivity.t_ms_oval_of_lt` gives that the sources lie in `𝒪_a`
  (lines 233-234), that `w_a` is nonnegative and positive exactly on `𝒪_a` away from the sources (lines 267-301), and
  that the boundary of `𝒪_a` is the quartic `eq:ms-quartic` (lines 301-303). The differentiability of line 185 is
  `OvalPositivity.contDiffOn_potentialW_of_lt` (from `l.ms-potential-c1`).

`t_ms_oval` is the theorem for every `a ≥ 0`. `volume_oval`, `potentialW_nonneg_and_pos_iff` and
`potentialW_eq_zero_and_hasFDerivAt` are its conjuncts used by `l.ms-domain-continuity` and `l.ms-comparison`
(lines 325-326, "By Theorem `t.ms-oval`, after rotation and translation, `U_q` is nonnegative, and `U_q` and `∇U_q`
vanish outside `Ω(q)`").
-/

open MeasureTheory

namespace LaplacianGrowth.MultipleSources.OvalTheorem

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-- `t.ms-oval` (65beea4 line 157, statement lines 157-167, proof lines 215-304) for every `a ≥ 0`: `𝒪_a` has area two,
the sources lie in `𝒪_a`, `w_a` is nonnegative and positive exactly on `𝒪_a` away from the sources, `C¹` away from the
sources, `w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`, and for `a < r₀` the boundary of `𝒪_a` is the quartic `eq:ms-quartic`.
For `a ≥ r₀` this is Step 1 (lines 219-230, `OvalDisks.t_ms_oval_of_le` with `PotentialC1.contDiff_cPotential`);
for `a < r₀` it is Step 2 (lines 232-265: `OvalMoments.volume_oval_of_lt`, and
`OvalExterior.potentialW_eq_zero_and_hasFDerivAt_of_lt` from the moments `OvalMoments.integral_oval_pow`) and Step 3
(lines 267-303, `OvalPositivity.t_ms_oval_of_lt`), with the differentiability of line 185
(`OvalPositivity.contDiffOn_potentialW_of_lt`). -/
theorem t_ms_oval {a : ℝ} (ha : 0 ≤ a) :
    volume (oval a) = 2 ∧
    ((a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a) ∧
    (∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)) ∧
    ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} ∧
    (∀ z : ℂ, z ∉ oval a → potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z) ∧
    (a < r₀ → frontier (oval a) =
      {z : ℂ | z ≠ 0 ∧
        (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) = 0}) := by
  rcases lt_or_ge a r₀ with h | h
  · -- Steps 2 and 3 (lines 232-303)
    have hext := OvalExterior.potentialW_eq_zero_and_hasFDerivAt_of_lt ha h (MultipleSources.DomainContinuity.measurableSet_oval a)
      (OvalMoments.integral_oval_pow ha h)
    obtain ⟨hsrc, hsign, hquartic⟩ := OvalPositivity.t_ms_oval_of_lt hext ha h
    exact ⟨OvalMoments.volume_oval_of_lt ha h, hsrc, hsign, OvalPositivity.contDiffOn_potentialW_of_lt ha h, hext,
      fun _ => hquartic⟩
  · -- Step 1 (lines 219-230); the quartic conjunct is for `a < r₀` only
    obtain ⟨hvol, hsrc, hsign, hc1, hext⟩ := OvalDisks.t_ms_oval_of_le
      (fun _ hσ ⟨_, hM⟩ hs => PotentialC1.contDiff_cPotential hσ hM hs) h
    exact ⟨hvol, hsrc, hsign, hc1, hext, fun h' => absurd h' (not_lt.2 h)⟩

/-- `t.ms-oval` (line 158): `𝒪_a` has area two, for every `a ≥ 0` (`t_ms_oval`). -/
theorem volume_oval {a : ℝ} (ha : 0 ≤ a) : volume (oval a) = 2 :=
  (t_ms_oval ha).1

/-- `t.ms-oval` (lines 158-159): away from the sources, `w_a` is nonnegative and positive exactly on `𝒪_a`, for every
`a ≥ 0` (`t_ms_oval`). -/
theorem potentialW_nonneg_and_pos_iff {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (h1 : z ≠ (a : ℂ)) (h2 : z ≠ -(a : ℂ)) :
    0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a) :=
  (t_ms_oval ha).2.2.1 z h1 h2

/-- `t.ms-oval` (lines 160-161): `w_a` and `∇w_a` vanish on `ℂ ∖ 𝒪_a`, for every `a ≥ 0` (`t_ms_oval`). -/
theorem potentialW_eq_zero_and_hasFDerivAt {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∉ oval a) :
    potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z :=
  (t_ms_oval ha).2.2.2.2.1 z hz

end LaplacianGrowth.MultipleSources.OvalTheorem
