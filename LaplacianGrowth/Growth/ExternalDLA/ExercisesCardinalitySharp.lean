import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinality
import LaplacianGrowth.Growth.ExternalDLA.ExercisesCardinalityLazy
import LaplacianGrowth.Growth.ExternalDLA.HighDimLawler
import LaplacianGrowth.Growth.IDLA.WeakCount

/-!
# `x.hd-cardinality-sharp`: the capacity of a ball, and a ball with a long segment, `d ≥ 4`

`chapter-external-dla.tex` (pin `65beea4`) lines 1409-1425; solution `chapter-solutions.tex` lines 3899-3931.

* lines 3899-3902 (T1): `eq:hd-last-exit` at `y = 0` and `eq:hd-green-bounds` give
  `1 ≥ c(1 + s)^{2-d} cap(𝔹_s)` (`zdCap_ballFinset_le`);
* lines 3902-3905 (T2): `esc_{E ∪ F} ≤ esc_E` on `E` and `esc_{E ∪ F} ≤ 1` on `F ∖ E` (`zdCap_union_le`; library
  `HighDimLawler.zdEsc_anti`);
* line 3906 (T3): `cap(K) ≤ C s^{d-2} + Ls + 1 ≤ C_L s^{d-2}` (`zdCap_K_le`);
* line 3907 (T4): `c s^d ≤ |K|` (`le_card_ballFinset`; library `IDLA.Weak.le_ncard_zdBall`, the lattice points of a
  ball; FILL: for `s < 2√d`, `|K| ≥ 1`);
* lines 3907-3914 (T5): `exists_avoid_line` (file `ExercisesCardinalityLazy`);
* lines 3914-3919 (T6): `P_x{τ_{𝔹_s} < ∞} ≤ 2d cap(𝔹_s) max_{z ∈ 𝔹_s} 𝒢(x - z) ≤ C(L - 1)^{2-d}`
  (`zdHitFiniteProb_ball_le`);
* lines 3920-3921 (T7): `esc_K(x) ≥ c_1 - C(L - 1)^{2-d} ≥ c_1/2` (`sub_le_zdEsc`, `sharp_escape`);
* lines 3921-3923 (T8): `ℋ_K(x) = esc_K(x)/cap(K) ≥ c s^{2-d} ≥ c |K|^{-(d-2)/d}` (`sharp_escape`).

FILL: `𝒢 ≥ 0`, `C₀ ≥ 0`, `1 + s ≤ 3s/2`, `|x| = Ls`, the real-power arithmetic, `Ls + 1 ≤ (L + 1) s^{d-2}`, the choice
`L = 2 + ⌈4dC₀C_B/c_1⌉` (so that `(L - 1)^{d-2} ≥ L - 1 ≥ 4dC₀C_B/c_1`), the sets `𝔹_s` and `K` as `Finset`s.
-/

namespace LaplacianGrowth.ExternalDLA.ExercisesCardinality

open MeasureTheory
open scoped ENNReal
open LaplacianGrowth HighDimHarmonic HighDimKesten HighDimLawler

variable {d : ℕ}

/-- The ball `𝔹_r` as the `Finset` `ballFinset d r`. -/
theorem coe_ballFinset (r : ℝ) : (ballFinset d r : Set (Fin d → ℤ)) = zdBall d r := by
  ext z
  rw [Finset.mem_coe, mem_ballFinset]
  rfl

/-- FILL: the constant of the upper bound of `eq:hd-green-bounds` is nonnegative (at `x = 0`, `0 ≤ 𝒢(0) ≤ C₀`). -/
theorem green_const_nonneg (hd : 3 ≤ d) {C₀ : ℝ} (hC₀ : ∀ x, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ))) :
    0 ≤ C₀ := by
  have h := hC₀ 0
  have hz : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
  rw [hz, add_zero, Real.one_rpow, mul_one] at h
  exact (zdGreen_nonneg hd 0).trans h

/-- Lines 3899-3902 (T1): `cap(𝔹_s) ≤ C s^{d-2}` for `s ≥ 2`. By `eq:hd-last-exit` at `y = 0 ∈ 𝔹_s`, where its left side
is one, and the lower bound of `eq:hd-green-bounds`, `1 = 2d ∑_{z ∈ 𝔹_s} 𝒢(z) esc(z) ≥ 2d c₀ (1 + s)^{2-d} cap(𝔹_s)`,
and `1 + s ≤ 3s/2`. -/
theorem zdCap_ballFinset_le (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, 2 ≤ s →
    zdCap d (ballFinset d s : Set (Fin d → ℤ)) ≤ C * (s : ℝ) ^ ((d : ℝ) - 2) := by
  obtain ⟨c₀, hc₀, hG⟩ := zdGreen_lower_bound hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨(3 / 2 : ℝ) ^ ((d : ℝ) - 2) / (2 * d * c₀), by positivity, fun s hs => ?_⟩
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hz0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
  have h0 : (0 : Fin d → ℤ) ∈ ballFinset d s := mem_ballFinset.2 (by rw [hz0]; linarith)
  have h1 := zdHitFiniteProb_eq_sum hd (ballFinset d s) 0
  rw [zdHitFiniteProb_of_mem (Finset.mem_coe.2 h0)] at h1
  set P : ℝ := (1 + (s : ℝ)) ^ ((d : ℝ) - 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  have hrp : (1 + (s : ℝ)) ^ (2 - (d : ℝ)) = P⁻¹ := by
    rw [show (2 : ℝ) - d = -((d : ℝ) - 2) by ring, Real.rpow_neg (by positivity)]
  -- `2d c₀ (1 + s)^{2-d} cap(𝔹_s) ≤ 1`
  have hcap : 2 * d * (c₀ * P⁻¹) * zdCap d (ballFinset d s : Set (Fin d → ℤ)) ≤ 1 := by
    rw [h1, zdCap_coe_finset, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hzs : zdNorm z < s := mem_ballFinset.1 hz
    have hGz : c₀ * P⁻¹ ≤ zdGreen d (z - 0) := by
      rw [sub_zero, ← hrp]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₀.le) (hG z)
      exact Real.rpow_le_rpow_of_nonpos (by linarith [BallExit.zdNorm_nonneg z]) (by linarith) (by linarith)
    have he := zdEsc_nonneg (ballFinset d s : Set (Fin d → ℤ)) z
    have h2d : (0 : ℝ) ≤ 2 * d := by positivity
    calc 2 * d * (c₀ * P⁻¹) * zdEsc d (ballFinset d s : Set (Fin d → ℤ)) z
        = 2 * d * ((c₀ * P⁻¹) * zdEsc d (ballFinset d s : Set (Fin d → ℤ)) z) := by ring
      _ ≤ 2 * d * (zdGreen d (z - 0) * zdEsc d (ballFinset d s : Set (Fin d → ℤ)) z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGz he) h2d
  have hcap' : zdCap d (ballFinset d s : Set (Fin d → ℤ)) ≤ P / (2 * d * c₀) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hcap hP0.le
    calc zdCap d (ballFinset d s : Set (Fin d → ℤ)) * (2 * d * c₀)
        = 2 * d * (c₀ * P⁻¹) * zdCap d (ballFinset d s : Set (Fin d → ℤ)) * P := by field_simp
      _ ≤ 1 * P := this
      _ = P := one_mul P
  -- `(1 + s)^{d-2} ≤ (3s/2)^{d-2}`
  have hPle : P ≤ (3 / 2 : ℝ) ^ ((d : ℝ) - 2) * (s : ℝ) ^ ((d : ℝ) - 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  calc zdCap d (ballFinset d s : Set (Fin d → ℤ)) ≤ P / (2 * d * c₀) := hcap'
    _ ≤ (3 / 2 : ℝ) ^ ((d : ℝ) - 2) * (s : ℝ) ^ ((d : ℝ) - 2) / (2 * d * c₀) :=
        div_le_div_of_nonneg_right hPle (by positivity)
    _ = _ := by ring

/-- Lines 3902-3905 (T2): `cap(E ∪ F) ≤ cap(E) + |F ∖ E|`. A walk that does not return to `E ∪ F` does not return to
`E`, so `esc_{E ∪ F} ≤ esc_E` on `E` (library `zdEsc_anti`), and `esc_{E ∪ F} ≤ 1` on `F ∖ E`. -/
theorem zdCap_union_le (E F : Finset (Fin d → ℤ)) :
    zdCap d ((E ∪ F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ≤
      zdCap d (E : Set (Fin d → ℤ)) + ((F \ E).card : ℝ) := by
  classical
  rw [zdCap_coe_finset, zdCap_coe_finset, ← Finset.union_sdiff_self_eq_union,
    Finset.sum_union Finset.disjoint_sdiff]
  refine add_le_add (Finset.sum_le_sum fun z hz =>
    zdEsc_anti (Finset.coe_subset.2 Finset.subset_union_left) (Finset.mem_coe.2 hz)) ?_
  calc ∑ z ∈ F \ E, zdEsc d ((E ∪ F \ E : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) z
      ≤ ∑ _z ∈ F \ E, (1 : ℝ) := Finset.sum_le_sum fun z _ => zdEsc_le_one _ _
    _ = ((F \ E).card : ℝ) := by simp

/-- Line 3907 (T4): `c s^d ≤ |𝔹_s|` for `s ≥ 2`. For `s ≥ 2√d` this is library `IDLA.Weak.le_ncard_zdBall`,
`ω_d (s - √d)^d ≤ |𝔹_s|`, with `s - √d ≥ s/2`; for `s < 2√d` it is `|𝔹_s| ≥ 1` (FILL). -/
theorem le_card_ballFinset (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
    c * (s : ℝ) ^ d ≤ (ballFinset d s).card := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨min (unitBallVolume d / 2 ^ d) (1 / (2 * Real.sqrt d) ^ d), lt_min (by positivity) (by positivity),
    fun s hs => ?_⟩
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hcard : ((zdBall d s).ncard : ℝ) = (ballFinset d s).card := by
    rw [← coe_ballFinset, Set.ncard_coe_finset]
  rcases le_or_gt (2 * Real.sqrt d) s with h | h
  · have h1 := IDLA.Weak.le_ncard_zdBall hd (R := s) (by linarith)
    rw [hcard] at h1
    calc min (unitBallVolume d / 2 ^ d) (1 / (2 * Real.sqrt d) ^ d) * (s : ℝ) ^ d
        ≤ unitBallVolume d / 2 ^ d * (s : ℝ) ^ d := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = unitBallVolume d * ((s : ℝ) / 2) ^ d := by rw [div_pow]; ring
      _ ≤ unitBallVolume d * ((s : ℝ) - Real.sqrt d) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hω.le
      _ ≤ _ := h1
  · have hz0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    have h0 : (0 : Fin d → ℤ) ∈ ballFinset d s := mem_ballFinset.2 (by rw [hz0]; linarith)
    have h1 : (1 : ℝ) ≤ (ballFinset d s).card := by exact_mod_cast Finset.card_pos.2 ⟨0, h0⟩
    calc min (unitBallVolume d / 2 ^ d) (1 / (2 * Real.sqrt d) ^ d) * (s : ℝ) ^ d
        ≤ 1 / (2 * Real.sqrt d) ^ d * (s : ℝ) ^ d := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((s : ℝ) / (2 * Real.sqrt d)) ^ d := by rw [div_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact h.le)
      _ ≤ _ := h1

/-- The site `j e_1` of `ℤ^{m+1}`. -/
def linePoint (m j : ℕ) : Fin (m + 1) → ℤ := fun i => if i.val = 0 then (j : ℤ) else 0

/-- The segment `{j e_1 : 0 ≤ j ≤ n}` of `ℤ^{m+1}`. -/
def lineSeg (m n : ℕ) : Finset (Fin (m + 1) → ℤ) := (Finset.range (n + 1)).image (linePoint m)

/-- FILL: `|j e_1| = j`. -/
theorem zdNorm_linePoint (m j : ℕ) : zdNorm (linePoint m j) = j := by
  rw [zdNorm, Fin.sum_univ_succ]
  simp [linePoint, Real.sqrt_sq (Nat.cast_nonneg j)]

/-- The last `m` coordinates of `j e_1` vanish. -/
theorem tail_linePoint (m j : ℕ) : Fin.tail (linePoint m j) = 0 := by
  funext i
  simp [Fin.tail, linePoint]

/-- Lines 3914-3919 (T6): every site of `𝔹_s` is at distance more than `(L - 1)s` from `x`, `|x| = Ls`, so by
`eq:hd-last-exit` and `eq:hd-green-bounds`, `P_x{τ_{𝔹_s} < ∞} ≤ 2d cap(𝔹_s) max_{z ∈ 𝔹_s} 𝒢(x - z) ≤ C (L - 1)^{2-d}`
with `C = 2d C₀ C_B` (T1 gives `cap(𝔹_s) ≤ C_B s^{d-2}`). -/
theorem zdHitFiniteProb_ball_le (hd : 3 ≤ d) {C₀ C_B : ℝ}
    (hC₀ : ∀ x, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ)))
    (hCB : ∀ s : ℕ, 2 ≤ s → zdCap d (ballFinset d s : Set (Fin d → ℤ)) ≤ C_B * (s : ℝ) ^ ((d : ℝ) - 2))
    {L s : ℕ} (hL : 2 ≤ L) (hs : 2 ≤ s) {x : Fin d → ℤ} (hx : zdNorm x = ((L * s : ℕ) : ℝ)) :
    zdHitFiniteProb d (ballFinset d s : Set (Fin d → ℤ)) x ≤ 2 * d * C₀ * C_B * ((L : ℝ) - 1) ^ (2 - (d : ℝ)) := by
  have hC₀0 := green_const_nonneg hd hC₀
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hexp : 2 - (d : ℝ) ≤ 0 := by linarith
  have hD : 0 < ((L : ℝ) - 1) * s := by nlinarith
  -- `𝒢(z - x) ≤ C₀ ((L - 1)s)^{2-d}` on `𝔹_s`
  have hz : ∀ z ∈ ballFinset d s, zdGreen d (z - x) ≤ C₀ * (((L : ℝ) - 1) * s) ^ (2 - (d : ℝ)) := by
    intro z hz
    have hzs : zdNorm z < s := mem_ballFinset.1 hz
    have htri := PolynomialGrowth.zdNorm_add_le' (x - z) z
    rw [sub_add_cancel, hx] at htri
    push_cast at htri
    rw [zdGreen_sub_comm (by omega) z x]
    refine (hC₀ _).trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
    exact Real.rpow_le_rpow_of_nonpos hD (by nlinarith) hexp
  have hcap := hCB s hs
  rw [zdHitFiniteProb_eq_sum hd]
  have h2d : (0 : ℝ) ≤ 2 * d := by positivity
  calc 2 * d * ∑ z ∈ ballFinset d s, zdGreen d (z - x) * zdEsc d (ballFinset d s : Set (Fin d → ℤ)) z
      ≤ 2 * d * ∑ z ∈ ballFinset d s, C₀ * (((L : ℝ) - 1) * s) ^ (2 - (d : ℝ)) *
          zdEsc d (ballFinset d s : Set (Fin d → ℤ)) z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hzB =>
          mul_le_mul_of_nonneg_right (hz z hzB) (zdEsc_nonneg _ z)) h2d
    _ = 2 * d * (C₀ * (((L : ℝ) - 1) * s) ^ (2 - (d : ℝ))) * zdCap d (ballFinset d s : Set (Fin d → ℤ)) := by
        rw [zdCap_coe_finset, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ ≤ 2 * d * (C₀ * (((L : ℝ) - 1) * s) ^ (2 - (d : ℝ))) * (C_B * (s : ℝ) ^ ((d : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = 2 * d * C₀ * C_B * ((L : ℝ) - 1) ^ (2 - (d : ℝ)) * ((s : ℝ) ^ (2 - (d : ℝ)) * (s : ℝ) ^ ((d : ℝ) - 2)) := by
        rw [Real.mul_rpow (by linarith) (by positivity)]
        ring
    _ = 2 * d * C₀ * C_B * ((L : ℝ) - 1) ^ (2 - (d : ℝ)) := by
        rw [← Real.rpow_add (by positivity), show 2 - (d : ℝ) + ((d : ℝ) - 2) = 0 by ring, Real.rpow_zero,
          mul_one]

/-- Lines 3907-3910 and 3920-3921 (T7, first inequality): if every site of `K` lies in `B` or on the line `{t e_1}`, then
for `x ∈ K` on the line, `esc_K(x) ≥ c_1 - P_x{τ_B < ∞}`: on the event of `exists_avoid_line` (probability at least
`c_1`), a walk that never hits `B` never returns to `K`. -/
theorem sub_le_zdEsc (m : ℕ) {c₁ : ℝ}
    (hc₁ : ∀ x : Fin (m + 1) → ℤ, Fin.tail x = 0 →
      c₁ ≤ (driverLaw {ω | ∀ k, 1 ≤ k → Fin.tail ((zd (m + 1)).walkPath x ω k) ≠ 0}).toReal)
    {K B : Finset (Fin (m + 1) → ℤ)} (hKB : ∀ y ∈ K, y ∈ B ∨ Fin.tail y = 0) {x : Fin (m + 1) → ℤ}
    (hxK : x ∈ K) (hx : Fin.tail x = 0) :
    c₁ - zdHitFiniteProb (m + 1) (B : Set (Fin (m + 1) → ℤ)) x ≤ zdEsc (m + 1) (K : Set (Fin (m + 1) → ℤ)) x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set A : Set (ℕ → ℝ) := {ω | ∀ k, 1 ≤ k → Fin.tail ((zd (m + 1)).walkPath x ω k) ≠ 0} with hA
  set H : Set (ℕ → ℝ) := {ω | Digraph.hitTime (B : Set (Fin (m + 1) → ℤ)) ((zd (m + 1)).walkPath x ω) = ⊤} with hH
  set R : Set (ℕ → ℝ) := {ω | Digraph.returnTime (K : Set (Fin (m + 1) → ℤ)) ((zd (m + 1)).walkPath x ω) = ⊤}
    with hR
  -- `A ∩ H ⊆ R`
  have hsub : A ∩ H ⊆ R := by
    rintro ω ⟨hωA, hωH⟩
    simp only [hR, Set.mem_setOf_eq, Digraph.returnTime_eq_top_iff]
    intro n hn hmem
    rcases hKB _ (Finset.mem_coe.1 hmem) with hB | hl
    · have := Digraph.hitT_le_of_mem (B : Set (Fin (m + 1) → ℤ)) ((zd (m + 1)).walkPath x ω) n (Finset.mem_coe.2 hB)
      simp only [hH, Set.mem_setOf_eq] at hωH
      rw [hωH, top_le_iff] at this
      exact ENat.coe_ne_top n this
    · exact hωA n hn hl
  have hHc : Hᶜ = {ω | Digraph.hitTime (B : Set (Fin (m + 1) → ℤ)) ((zd (m + 1)).walkPath x ω) ≠ ⊤} := by
    ext ω
    simp [hH]
  -- `P(A) ≤ P(A ∩ H) + P(Hᶜ)`
  have h1 : driverLaw A ≤ driverLaw R + driverLaw Hᶜ := by
    calc driverLaw A ≤ driverLaw ((A ∩ H) ∪ Hᶜ) := measure_mono fun ω hω => by
          by_cases h : ω ∈ H
          · exact Or.inl ⟨hω, h⟩
          · exact Or.inr h
      _ ≤ driverLaw (A ∩ H) + driverLaw Hᶜ := measure_union_le _ _
      _ ≤ driverLaw R + driverLaw Hᶜ := add_le_add (measure_mono hsub) le_rfl
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  rw [zdEsc_of_mem (Finset.mem_coe.2 hxK), zdHitFiniteProb, ← hHc]
  linarith [hc₁ x hx]

/-- Line 3906 (T3): with `K = 𝔹_s ∪ {j e_1 : 0 ≤ j ≤ Ls}`, by T2 and T1, `cap(K) ≤ C_B s^{d-2} + Ls + 1 ≤
(C_B + L + 1) s^{d-2}` (FILL: `Ls + 1 ≤ (L + 1)s ≤ (L + 1)s^{d-2}`, since `d - 2 ≥ 1`). -/
theorem zdCap_K_le (m : ℕ) (hm : 2 ≤ m) {C_B : ℝ}
    (hCB : ∀ s : ℕ, 2 ≤ s →
      zdCap (m + 1) (ballFinset (m + 1) s : Set (Fin (m + 1) → ℤ)) ≤ C_B * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2))
    (L : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    zdCap (m + 1) ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) ≤
      (C_B + L + 1) * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := zdCap_union_le (ballFinset (m + 1) s) (lineSeg m (L * s))
  have h2 : ((lineSeg m (L * s) \ ballFinset (m + 1) s).card : ℝ) ≤ L * s + 1 := by
    have h2a : (lineSeg m (L * s) \ ballFinset (m + 1) s).card ≤ (lineSeg m (L * s)).card :=
      Finset.card_le_card Finset.sdiff_subset
    have h2b : (lineSeg m (L * s)).card ≤ L * s + 1 := by
      unfold lineSeg
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    exact_mod_cast h2a.trans h2b
  have hpow : (s : ℝ) ≤ (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) := by
    conv_lhs => rw [← Real.rpow_one (s : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc _ ≤ C_B * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) + (L * s + 1) := by
        linarith [hCB s hs]
    _ ≤ C_B * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) + (L + 1) * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) := by
        nlinarith
    _ = _ := by ring

/-- Lines 3914-3923 (T6-T8): for `d = m + 1 ≥ 4` there are `L ≥ 2` and `c > 0` such that for every `s ≥ 2`, with
`K = 𝔹_s ∪ {j e_1 : 0 ≤ j ≤ Ls}` and `x = Ls e_1`, `esc_K(x) ≥ c` and `ℋ_K(x) ≥ c |K|^{-(d-2)/d}`. `L` is chosen so that
`C(L - 1)^{2-d} ≤ c_1/2` (T6, T7), so `esc_K(x) ≥ c_1 - C(L - 1)^{2-d} ≥ c_1/2` (`sub_le_zdEsc`,
`zdHitFiniteProb_ball_le`); then `ℋ_K(x) = esc_K(x)/cap(K) ≥ (c_1/2)/(C_L s^{d-2})` (`p.hd-harmonic` (b), T3) and
`|K| ≥ c s^d` (T4). -/
theorem sharp_escape (m : ℕ) (hm : 3 ≤ m) : ∃ L : ℕ, 2 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
    c ≤ zdEsc (m + 1) ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) :
      Set (Fin (m + 1) → ℤ)) (linePoint m (L * s)) ∧
    c * (((ballFinset (m + 1) s ∪ lineSeg m (L * s)).card : ℕ) : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) - 2) / ((m + 1 : ℕ) : ℝ)) ≤
      zdHarmonicMeasureInf (m + 1) ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) :
        Set (Fin (m + 1) → ℤ)) (linePoint m (L * s)) := by
  have hd : 3 ≤ m + 1 := by omega
  have hdR : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ m + 1 by omega)
  obtain ⟨C₀, hC₀⟩ := zdGreen_upper_bound hd
  have hC₀0 := green_const_nonneg hd hC₀
  obtain ⟨C_B, hCB0, hCB⟩ := zdCap_ballFinset_le hd
  obtain ⟨c₁, hc₁, hc₁x⟩ := exists_avoid_line m hm
  obtain ⟨c₄, hc₄, hc₄s⟩ := le_card_ballFinset (d := m + 1) (by omega)
  -- the choice of `L` (FILL): `(L - 1)^{d-2} ≥ L - 1 ≥ 4dC₀C_B/c_1`
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 2 + ⌈4 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B / c₁⌉₊ := ⟨_, rfl⟩
  have hL2 : 2 ≤ L := by omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    linarith
  have hLA : 4 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B / c₁ ≤ ((L : ℝ) - 1) ^ (((m + 1 : ℕ) : ℝ) - 2) := by
    have h1 := Nat.le_ceil (4 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B / c₁)
    have h2 : ((L : ℝ) - 1) = 1 + (⌈4 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B / c₁⌉₊ : ℝ) := by
      rw [hLdef]
      push_cast
      ring
    have h3 : ((L : ℝ) - 1) ≤ ((L : ℝ) - 1) ^ (((m + 1 : ℕ) : ℝ) - 2) := by
      conv_lhs => rw [← Real.rpow_one ((L : ℝ) - 1)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith
  have hQ : 0 < ((L : ℝ) - 1) ^ (((m + 1 : ℕ) : ℝ) - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsmall : 2 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B * ((L : ℝ) - 1) ^ (2 - ((m + 1 : ℕ) : ℝ)) ≤ c₁ / 2 := by
    rw [show (2 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(((m + 1 : ℕ) : ℝ) - 2) by ring, Real.rpow_neg (by linarith),
      ← div_eq_mul_inv, div_le_iff₀ hQ]
    have h1 : c₁ / 2 * (4 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B / c₁) = 2 * ((m + 1 : ℕ) : ℝ) * C₀ * C_B := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left hLA (by linarith : (0 : ℝ) ≤ c₁ / 2)]
  -- the constants of T3, T4, T8
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = -(((m + 1 : ℕ) : ℝ) - 2) / ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have he : e ≤ 0 := by
    rw [hedef, neg_div]
    exact neg_nonpos.2 (div_nonneg (by linarith) (by linarith))
  have hCL : 0 < C_B + L + 1 := by positivity
  have hc₄e : 0 < c₄ ^ e := Real.rpow_pos_of_pos hc₄ e
  obtain ⟨c₈, hc₈def⟩ : ∃ c₈ : ℝ, c₈ = (c₁ / 2) / ((C_B + L + 1) * c₄ ^ e) := ⟨_, rfl⟩
  have hc₈ : 0 < c₈ := by rw [hc₈def]; positivity
  refine ⟨L, hL2, min (c₁ / 2) c₈, lt_min (by linarith) hc₈, fun s hs => ?_⟩
  rw [← hedef]
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := by linarith
  have hxK : linePoint m (L * s) ∈ ballFinset (m + 1) s ∪ lineSeg m (L * s) :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨L * s, Finset.mem_range.2 (by omega), rfl⟩)
  have hKB : ∀ y ∈ ballFinset (m + 1) s ∪ lineSeg m (L * s), y ∈ ballFinset (m + 1) s ∨ Fin.tail y = 0 := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Or.inl h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr (tail_linePoint m j)
  -- T7
  have hesc1 := sub_le_zdEsc m hc₁x hKB hxK (tail_linePoint m _)
  have hhit := zdHitFiniteProb_ball_le hd hC₀ hCB hL2 hs (zdNorm_linePoint m (L * s))
  have hesc : c₁ / 2 ≤ zdEsc (m + 1) ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) :
      Set (Fin (m + 1) → ℤ)) (linePoint m (L * s)) := by linarith
  -- T3, T4
  have hcap := zdCap_K_le m (by omega) hCB L hs
  have hcap0 : 0 < zdCap (m + 1) ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) :
      Set (Fin (m + 1) → ℤ)) := HighDimBudget.zdCap_pos hd (one_div_le_zdCap hd _ ⟨_, hxK⟩)
  have hcard : c₄ * (s : ℝ) ^ (m + 1) ≤ (((ballFinset (m + 1) s ∪ lineSeg m (L * s)).card : ℕ) : ℝ) :=
    (hc₄s s hs).trans (by exact_mod_cast Finset.card_le_card Finset.subset_union_left)
  -- T8
  have hH := HighDimBudget.zdHarmonicMeasureInf_eq (by omega) ((hd_harmonic (m + 1) hd _ ⟨_, hxK⟩).2 _ hxK)
  refine ⟨(min_le_left _ _).trans hesc, ?_⟩
  rw [hH]
  have hS : 0 < (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) := Real.rpow_pos_of_pos hspos _
  have hde : ((m + 1 : ℕ) : ℝ) * e = -(((m + 1 : ℕ) : ℝ) - 2) := by
    rw [hedef]
    field_simp
  calc min (c₁ / 2) c₈ * (((ballFinset (m + 1) s ∪ lineSeg m (L * s)).card : ℕ) : ℝ) ^ e
      ≤ c₈ * (((ballFinset (m + 1) s ∪ lineSeg m (L * s)).card : ℕ) : ℝ) ^ e :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ c₈ * (c₄ * (s : ℝ) ^ (m + 1)) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hcard he) hc₈.le
    _ = (c₁ / 2) / ((C_B + L + 1) * (s : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2)) := by
        rw [Real.mul_rpow hc₄.le (by positivity), ← Real.rpow_natCast (s : ℝ) (m + 1), ← Real.rpow_mul hspos.le,
          hde, Real.rpow_neg hspos.le, hc₈def]
        field_simp
    _ ≤ _ := div_le_div₀ (zdEsc_nonneg _ _) hesc hcap0 hcap

/-- `x.hd-cardinality-sharp` (65beea4 lines 1409-1425, solution `chapter-solutions.tex` lines 3899-3931). Part (a):
`zdCap_ballFinset_le` (`𝔹_s` as the `Finset` `ballFinset d s`), `zdCap_union_le`. Part (b): `sharp_escape` with
`d = m + 1`, `K` as the `Finset` `ballFinset (m + 1) s ∪ lineSeg m (Ls)` and `x = linePoint m (Ls)`. -/
theorem x_hd_cardinality_sharp :
    ∀ d : ℕ, 4 ≤ d →
      (∃ C : ℝ, ∀ s : ℕ, 2 ≤ s → zdCap d (zdBall d s) ≤ C * (s : ℝ) ^ ((d : ℝ) - 2)) ∧
      (∀ E F : Finset (Fin d → ℤ), E.Nonempty → F.Nonempty →
        zdCap d ((E ∪ F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ≤
          zdCap d (E : Set (Fin d → ℤ)) + ((F \ E).card : ℝ)) ∧
      ∃ L : ℕ, 2 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
        let K : Set (Fin d → ℤ) :=
          zdBall d s ∪ {y | ∃ j : ℕ, j ≤ L * s ∧ y = fun i => if i.val = 0 then (j : ℤ) else 0}
        let x : Fin d → ℤ := fun i => if i.val = 0 then ((L * s : ℕ) : ℤ) else 0
        c ≤ zdEsc d K x ∧ c * (K.ncard : ℝ) ^ (-((d : ℝ) - 2) / d) ≤ zdHarmonicMeasureInf d K x := by
  intro d hd
  refine ⟨?_, fun E F _ _ => zdCap_union_le E F, ?_⟩
  · obtain ⟨C, -, hC⟩ := zdCap_ballFinset_le (d := d) (by omega)
    exact ⟨C, fun s hs => by rw [← coe_ballFinset]; exact hC s hs⟩
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    obtain ⟨L, hL, c, hc, h⟩ := sharp_escape m (by omega)
    refine ⟨L, hL, c, hc, fun s hs => ?_⟩
    have hK : zdBall (m + 1) s ∪ {y | ∃ j : ℕ, j ≤ L * s ∧ y = fun i => if i.val = 0 then (j : ℤ) else 0} =
        ((ballFinset (m + 1) s ∪ lineSeg m (L * s) : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) := by
      ext y
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.coe_union, Finset.mem_coe, mem_ballFinset, lineSeg,
        Finset.mem_image, Finset.mem_range, zdBall]
      exact or_congr Iff.rfl ⟨fun ⟨j, hj, hy⟩ => ⟨j, by omega, hy.symm⟩, fun ⟨j, hj, hy⟩ => ⟨j, by omega, hy.symm⟩⟩
    obtain ⟨h1, h2⟩ := h s hs
    rw [← Set.ncard_coe_finset, ← hK] at h2
    rw [← hK] at h1
    exact ⟨h1, h2⟩

end LaplacianGrowth.ExternalDLA.ExercisesCardinality
