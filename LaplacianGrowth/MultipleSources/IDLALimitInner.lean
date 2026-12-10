import LaplacianGrowth.MultipleSources.DivisibleLimit
import LaplacianGrowth.MultipleSources.OvalTheorem
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.InnerBound

/-!
# `t.multiple-sources` (iii), Steps 1 and 2: a site of `S_n` is vacant with small probability

Theorem `t.multiple-sources` (iii) of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 79-81 and
95-100, proof lines 827-911). Line numbers below are lines of that file. This file covers Steps 1 and 2 of the proof
(lines 830-873): the paused process of `l.idla-product` with `B = S_n`, the two bounds of Step 1 and the inner bound
`eq:ms-idla-inner`. Step 3 and the theorem are in `MultipleSources/IDLALimit.lean`.

The setting (lines 65-75, 831-834): the `2n` starting sites, listed with multiplicity, are `s_i = 0` for `i < n` and
`s_i = b_n` for `n ≤ i < 2n` (`startingSites`; particles are numbered from `0`, the book numbers them from `1`); the
paused process of `l.idla-product` with `B = S_n` is the library's `pausedRun 2 S_n (startingSites n b_n) ω (2n)` under
`walksLaw` (independent walks). The odometer `u_n` of the divisible sandpile from `σ_n = n δ₀ + n δ_{b_n}` is
`(zd 2).divOdometerLim σ_n v` along a fixed thorough toppling sequence `v` (`thoroughSeq`; `t.LAP` makes the odometer
the least element of `𝓕_σ`, so it does not depend on `v`), read in `ℝ` (`odom`), and `S_n = {u_n > 0}` (line 69) is
`toppled` (a `Finset`, `l.odom-support`).

## Book-line map

* Lines 624-631, `eq:ms-green-gap`, `u_n(z) = n 𝒢_{S_n}(0, z) + n 𝒢_{S_n}(b_n, z) - ∑_{y ∈ S_n} 𝒢_{S_n}(y, z)` for
  `n > 1` ("both sides vanish off `S_n` and have Laplacian `1 - σ_n` on `S_n`, so they are equal by the minimum
  principle"): `odom_eq_greenGap`. The section is used at line 856 ("By `eq:ms-green-gap`").
* Lines 575-579, `eq:ms-toppled-outer`, as used at lines 839-840 and 889: `toppled_outer`.
* Step 1, lines 838-844: `L = max_{y ∈ S_n} 𝒢_{S_n}(y, y) ≤ C log n` by `eq:ms-toppled-outer`, domain monotonicity,
  translation invariance and `l.ballgreens`(b) in a disk of radius `2C√n` centered at each `y ∈ S_n`:
  `killedGreen_self_le_disk`, `exists_maxGreen_le_log`.
* Step 1, lines 844-851: `∑_{y ∈ S_n} φ(y) = ¼ E_z[τ_{∂S_n}] ≤ Cn` by symmetry, the normalization and
  `l.ballexittime` for a disk containing `S_n`: `sum_killedGreen_eq_exit`, `sum_killedGreen_le_of_subset_ball`,
  `exists_sum_killedGreen_le`.
* Step 2, lines 853-863: `l.idla-product` with `B = S_n`, `N = 2n`, the starting sites of Step 1 and
  `0 < λ ≤ 1/(2L)`, and `∑_i φ(s_i) - ∑_{y ∈ S_n} φ(y) = u_n(z)` by `eq:ms-green-gap`:
  `sum_startingSites_sub_eq_odom`, `prob_vacant_le`; `I_{2n}` is `settledSet`.
* Step 2, lines 864-872: `λ = c_K/(2C log n)` and `eq:ms-odometer-inner` (`exists_odom_inner`) give
  `eq:ms-idla-inner`: `idla_inner`, with the count of line 872 (`exists_card_scaled_le`).

FILL (steps the book leaves to the reader): the identity `eq:ms-green-gap` is proved in the book by one sentence
(lines 629-631); its two Laplacians are computed here (`laplacian_greenGap`) and the minimum principle is applied to the
difference and its negative. `S_n` is nonempty and contains both sources for `n > 1` (`sources_mem_toppled`); every
site of `S_n` lies in the disk of radius `2C√n` about each site of `S_n` (triangle inequality); the walk from `z` leaves
`S_n` no later than a disk containing `S_n`, so its expected exit time from `S_n` is at most that from the disk;
`(2π)⁻¹ log(2C√n) + κ + O(1) ≤ C' log n` for `n ≥ 2`; the count `#(√n K ∩ ℤ²) ≤ Cn` (line 872: `K` lies in a disk).
The summability of the bound `eq:ms-idla-inner` (lines 872-873) is in `MultipleSources/IDLALimit.lean`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth Digraph

namespace IDLALimit

/-! ### The setting (lines 65-75, 831-834) -/

/-- The `2n` starting sites listed with multiplicity, `s_1, …, s_{2n}` (lines 831-832; `σ_n = n δ₀ + n δ_{b_n}`,
lines 65-66): `s_i = 0` for `i < n` and `s_i = b` for `i ≥ n` (particles numbered from `0`; only `i < 2n` is used). -/
def startingSites (n : ℕ) (b : Fin 2 → ℤ) : ℕ → Fin 2 → ℤ := fun i => if i < n then 0 else b

/-- A fixed thorough toppling sequence of `ℤ²` (`exists_isThorough`), along which the odometer is read. -/
noncomputable def thoroughSeq : ℕ → Fin 2 → ℤ := Classical.choose (exists_isThorough (V := Fin 2 → ℤ))

theorem isThorough_thoroughSeq : IsThorough thoroughSeq := Classical.choose_spec (exists_isThorough (V := Fin 2 → ℤ))

/-- The odometer `u_n` of the divisible sandpile from `σ_n = n δ₀ + n δ_b` (line 67), in `ℝ` (it is finite, `t.LAP`). -/
noncomputable def odom (n : ℕ) (b : Fin 2 → ℤ) (x : Fin 2 → ℤ) : ℝ :=
  ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) thoroughSeq x).toReal

/-- `S_n = {u_n > 0}` (line 69) is finite (`l.odom-support`). -/
theorem finite_toppledSet (n : ℕ) (b : Fin 2 → ℤ) :
    {x | 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) thoroughSeq x}.Finite := by
  haveI : Infinite (Fin 2 → ℤ) := zd_infinite 2 (by norm_num)
  exact ((zd 2).divStabilizes_of_finite_support (zd_isSimple 2) (zd_isSymmetric 2) (zd_isStronglyConnected 2) _
    (DivisibleLimit.twoSources_support_finite n b)).2 _ isThorough_thoroughSeq

/-- The toppled set `S_n = {u_n > 0}` (line 69), a `Finset` (`finite_toppledSet`). -/
noncomputable def toppled (n : ℕ) (b : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) := (finite_toppledSet n b).toFinset

theorem mem_toppled {n : ℕ} {b x : Fin 2 → ℤ} :
    x ∈ toppled n b ↔ 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) thoroughSeq x := by
  simp [toppled]

theorem odom_nonneg (n : ℕ) (b x : Fin 2 → ℤ) : 0 ≤ odom n b x := ENNReal.toReal_nonneg

theorem odom_pos_iff {n : ℕ} {b x : Fin 2 → ℤ} : 0 < odom n b x ↔ x ∈ toppled n b := by
  rw [mem_toppled, odom]
  exact DivisibleLimit.toReal_pos_iff (DivisibleLimit.twoSources_support_finite n b) isThorough_thoroughSeq x

theorem odom_eq_zero_of_notMem {n : ℕ} {b x : Fin 2 → ℤ} (hx : x ∉ toppled n b) : odom n b x = 0 :=
  le_antisymm (not_lt.1 (odom_pos_iff.not.2 hx)) (odom_nonneg n b x)

/-- For `n > 1` both sources topple (lines 853-854: "For `n > 1` both sources lie in `S_n`"). -/
theorem sources_mem_toppled {n : ℕ} (hn : 1 < n) (b : Fin 2 → ℤ) : 0 ∈ toppled n b ∧ b ∈ toppled n b :=
  ⟨mem_toppled.2 (DivisibleLimit.odometer_pos_of_le hn isThorough_thoroughSeq (DivisibleLimit.le_twoSources_zero n b)),
    mem_toppled.2 (DivisibleLimit.odometer_pos_of_le hn isThorough_thoroughSeq (DivisibleLimit.le_twoSources_b n b))⟩

/-- For `n > 1` every starting site lies in `S_n`. -/
theorem startingSites_mem_toppled {n : ℕ} (hn : 1 < n) (b : Fin 2 → ℤ) (i : ℕ) :
    startingSites n b i ∈ toppled n b := by
  unfold startingSites
  split_ifs
  · exact (sources_mem_toppled hn b).1
  · exact (sources_mem_toppled hn b).2

/-! ### `eq:ms-green-gap` (lines 624-631) -/

/-- The right side of `eq:ms-green-gap`: `n 𝒢_S(0, z) + n 𝒢_S(b, z) - ∑_{y ∈ S} 𝒢_S(y, z)` for a finite set `S`. -/
noncomputable def greenGap (S : Finset (Fin 2 → ℤ)) (n : ℕ) (b z : Fin 2 → ℤ) : ℝ :=
  n * (zdKilledGreen 2 ↑S 0 z).toReal + n * (zdKilledGreen 2 ↑S b z).toReal - ∑ y ∈ S, (zdKilledGreen 2 ↑S y z).toReal

/-- The Laplacian of the right side of `eq:ms-green-gap` on `S` is `1 - σ_n` (lines 629-630, FILL: by the Poisson
equation `Δ_z 𝒢_S(y, z) = -δ_y(z)` on `S`, book `eq:discrete-killed-green-laplacian`, and linearity). -/
theorem laplacian_greenGap (S : Finset (Fin 2 → ℤ)) (n : ℕ) (b : Fin 2 → ℤ) {x : Fin 2 → ℤ} (hx : x ∈ S) :
    (zd 2).laplacian (greenGap S n b) x =
      1 - (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) x := by
  have hS : (↑S : Set (Fin 2 → ℤ)).Finite := S.finite_toSet
  have hx' : x ∈ (↑S : Set (Fin 2 → ℤ)) := hx
  have hlin : (zd 2).laplacian (greenGap S n b) x =
      n * (zd 2).laplacian (fun w => (zdKilledGreen 2 ↑S 0 w).toReal) x +
        n * (zd 2).laplacian (fun w => (zdKilledGreen 2 ↑S b w).toReal) x -
        ∑ y ∈ S, (zd 2).laplacian (fun w => (zdKilledGreen 2 ↑S y w).toReal) x := by
    unfold Digraph.laplacian greenGap
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm (s := S), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib]
    ring
  have hs : ∑ y ∈ S, (zd 2).laplacian (fun w => (zdKilledGreen 2 ↑S y w).toReal) x = -1 := by
    rw [Finset.sum_congr rfl fun y _ => KilledGreen.killedGreen_poisson (by norm_num) _ hS y x hx',
      Finset.sum_neg_distrib, Finset.sum_ite_eq, if_pos hx]
  rw [hlin, hs, KilledGreen.killedGreen_poisson (by norm_num) _ hS 0 x hx',
    KilledGreen.killedGreen_poisson (by norm_num) _ hS b x hx', DivisibleLimit.twoSources_apply]
  ring

/-- `eq:ms-green-gap` (lines 624-631): for `n > 1`,
`u_n(z) = n 𝒢_{S_n}(0, z) + n 𝒢_{S_n}(b_n, z) - ∑_{y ∈ S_n} 𝒢_{S_n}(y, z)`. As printed: both sides vanish off `S_n`
(`u_n = 0` there by the definition of `S_n`, and `𝒢_{S_n}(·, z) = 0` for `z ∉ S_n`) and have Laplacian `1 - σ_n` on
`S_n` (`DivisibleLimit.laplacian_odometer` with `ξ_n = 1` on `S_n` by `l.odom-support`, and `laplacian_greenGap`), so
their difference is harmonic on the finite set `S_n` and vanishes off it; the minimum principle (`zd_discreteMP`),
applied to the difference and to its negative, gives equality. -/
theorem odom_eq_greenGap {n : ℕ} (hn : 1 < n) (b z : Fin 2 → ℤ) : odom n b z = greenGap (toppled n b) n b z := by
  set S := toppled n b with hSdef
  have hfin := DivisibleLimit.twoSources_support_finite n b
  set f : (Fin 2 → ℤ) → ℝ := fun w => odom n b w - greenGap S n b w with hf
  -- `f = 0` off `S`
  have hoff : ∀ w, w ∉ (↑S : Set (Fin 2 → ℤ)) → f w = 0 := by
    intro w hw
    have h1 := odom_eq_zero_of_notMem (show w ∉ toppled n b from hw)
    simp only [hf, h1, greenGap, KilledGreenFacts.killedGreen_of_not_mem_right _ _ w hw, ENNReal.toReal_zero,
      mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  -- `Δf = 0` on `S`
  have hharm : ∀ x ∈ (↑S : Set (Fin 2 → ℤ)), (zd 2).laplacian f x = 0 := by
    intro x hx
    have h1 : (zd 2).laplacian f x = (zd 2).laplacian (odom n b) x - (zd 2).laplacian (greenGap S n b) x := by
      unfold Digraph.laplacian
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hf]
      ring
    have h2 : (zd 2).laplacian (odom n b) x =
        (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) thoroughSeq x -
          (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) x :=
      DivisibleLimit.laplacian_odometer x
    rw [h1, h2, laplacian_greenGap S n b hx,
      DivisibleLimit.divFinal_eq_one hfin isThorough_thoroughSeq (mem_toppled.1 hx)]
    ring
  have hne : (↑S : Set (Fin 2 → ℤ)).Nonempty := ⟨0, (sources_mem_toppled hn b).1⟩
  have hSf : (↑S : Set (Fin 2 → ℤ)).Finite := S.finite_toSet
  -- the minimum principle applied to `f` and `-f`
  have hge : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ (↑S : Set (Fin 2 → ℤ))
    · obtain ⟨y, hy, hyx⟩ := (zd_discreteMP 2 (by norm_num) _ hSf hne f fun x hx => (hharm x hx).le).2 x
        (Or.inl hx)
      rw [hoff y hy.1] at hyx
      exact hyx
    · exact (hoff x hx).ge
  have hle : ∀ x, f x ≤ 0 := by
    intro x
    by_cases hx : x ∈ (↑S : Set (Fin 2 → ℤ))
    · have hneg : ∀ x ∈ (↑S : Set (Fin 2 → ℤ)), (zd 2).laplacian (fun w => -f w) x ≤ 0 := by
        intro x hx
        rw [Digraph.fmax_lap_neg, hharm x hx, neg_zero]
      obtain ⟨y, hy, hyx⟩ := (zd_discreteMP 2 (by norm_num) _ hSf hne (fun w => -f w) hneg).2 x (Or.inl hx)
      rw [hoff y hy.1, neg_zero] at hyx
      linarith
    · exact (hoff x hx).le
  have := le_antisymm (hle z) (hge z)
  simp only [hf] at this
  linarith

/-! ### Step 1: the two bounds (lines 838-851) -/

/-- `eq:ms-toppled-outer` (lines 575-579), as used in Step 1 (lines 839-840) and in Step 3 (line 889): there is
`C ≥ 1` such that every `x ∈ S_n`, `n ≥ 1`, has `dist(x, √n Ω(p_n)) ≤ C n^{1/4}` and `|x| < C√n`
(`DivisibleLimit.exists_toppled_outer` with Theorem `t.ms-oval`, `OvalTheorem.t_ms_oval`). -/
theorem toppled_outer {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ toppled n (b n),
      Real.sqrt n * infDist (scaledSite n x) (limitShape (pn n (b n))) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
        zdNorm x < C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := DivisibleLimit.exists_toppled_outer (fun a ha => OvalTheorem.volume_oval ha)
    (fun a ha z h1 h2 => (OvalTheorem.potentialW_nonneg_and_pos_iff ha h1 h2).1)
    (fun a ha z hz => OvalTheorem.potentialW_eq_zero_and_hasFDerivAt ha hz) hp
  refine ⟨max C 1, le_max_right _ _, fun n hn x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hC n hn thoroughSeq isThorough_thoroughSeq x (mem_toppled.1 hx)
  have h2' : zdNorm x < C * Real.sqrt n := h2
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3),
    lt_of_lt_of_le h2' (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩

/-- Step 1 (lines 839-844): if the finite set `S` lies in the disk `𝔹^∙(0, R/2)`, then
`𝒢_S(y, y) ≤ 𝒢_{𝔹^∙(0, R)}(0, 0)` for `y ∈ S`. As printed: `S` lies in the disk of radius `R` centered at `y` (FILL: the
triangle inequality), the killed Green function increases with the domain
(`KilledGreenFacts.killedGreen_toReal_mono`), and translation invariance (`KilledGreenFacts.killedGreen_translate`,
FILL) moves the disk centered at `y` to the disk centered at `0`, where `l.ballgreens`(b) applies. -/
theorem killedGreen_self_le_disk {S : Finset (Fin 2 → ℤ)} {R : ℝ} (hS : ∀ w ∈ S, zdNorm w < R / 2)
    {y : Fin 2 → ℤ} (hy : y ∈ S) :
    (zdKilledGreen 2 ↑S y y).toReal ≤ (zdKilledGreen 2 (zdBall 2 R) 0 0).toReal := by
  have hsub : (↑S : Set (Fin 2 → ℤ)) ⊆ {w | w - y ∈ zdBall 2 R} := by
    intro w hw
    have h1 := hS w (Finset.mem_coe.1 hw)
    have h2 := hS y hy
    have h3 := PolynomialGrowth.zdNorm_sub_le' w y
    show zdNorm (w - y) < R
    linarith
  have hfin : ({w | w - y ∈ zdBall 2 R} : Set (Fin 2 → ℤ)).Finite := PolynomialGrowth.finite_zdBallAt y R
  calc (zdKilledGreen 2 ↑S y y).toReal
      ≤ (zdKilledGreen 2 {w | w - y ∈ zdBall 2 R} y y).toReal :=
        KilledGreenFacts.killedGreen_toReal_mono one_le_two hsub hfin y y
    _ = (zdKilledGreen 2 (zdBall 2 R) 0 0).toReal := by
        rw [← KilledGreenFacts.killedGreen_translate (zdBall 2 R) y 0 0, zero_add]

/-- Step 1 (lines 838-844), `L = max_{y ∈ S_n} 𝒢_{S_n}(y, y) ≤ C log n` for `n ≥ 2`: "By the containment in
`eq:ms-toppled-outer`, domain monotonicity of the killed Green function, and Lemma `l.ballgreens`(b) (the value of the
killed Green function of a disk at its center), applied in a disk of radius `2C√n` centered at each `y ∈ S_n`"
(`toppled_outer`, `killedGreen_self_le_disk`, `BallGreens.ballgreens_two`). FILL: `l.ballgreens`(b) gives
`(2π)⁻¹ log(2C√n) + κ + O(1) = (4π)⁻¹ log n + O(1)`, and a constant is at most a multiple of `log n` for `n ≥ 2`. -/
theorem exists_maxGreen_le_log {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ y ∈ toppled n (b n),
      (zdKilledGreen 2 ↑(toppled n (b n)) y y).toReal ≤ C * Real.log n := by
  obtain ⟨C₃, hC₃1, hC₃⟩ := toppled_outer hp
  obtain ⟨Cg, hCg⟩ := BallGreens.ballgreens_two
  have hC₃0 : 0 < C₃ := by linarith
  have hπ := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA0 : 0 ≤ 1 / (2 * Real.pi) * |Real.log (2 * C₃)| + |potentialKappa| + |Cg| := by positivity
  set A := 1 / (2 * Real.pi) * |Real.log (2 * C₃)| + |potentialKappa| + |Cg| with hA
  refine ⟨1 / (4 * Real.pi) + A / Real.log 2,
    add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hA0 hl2.le), fun n hn y hy => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hs1 : 1 ≤ Real.sqrt n := DivisibleLimit.one_le_sqrt_of_one_le hn1
  have hs0 : 0 < Real.sqrt n := by linarith
  have hR2 : 2 ≤ 2 * C₃ * Real.sqrt n := by nlinarith
  have h1 : (zdKilledGreen 2 ↑(toppled n (b n)) y y).toReal ≤
      (zdKilledGreen 2 (zdBall 2 (2 * C₃ * Real.sqrt n)) 0 0).toReal :=
    killedGreen_self_le_disk (fun w hw => by have := (hC₃ n hn1 w hw).2; linarith) hy
  have h2 := (abs_le.1 (hCg (2 * C₃ * Real.sqrt n) hR2).2).2
  have hlogR : Real.log (2 * C₃ * Real.sqrt n) = Real.log (2 * C₃) + Real.log n / 2 := by
    rw [Real.log_mul (by positivity) hs0.ne', Real.log_sqrt (Nat.cast_nonneg n)]
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  have hRinv : (2 * C₃ * Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hCR : Cg * (2 * C₃ * Real.sqrt n)⁻¹ ≤ |Cg| :=
    calc Cg * (2 * C₃ * Real.sqrt n)⁻¹ ≤ |Cg| * (2 * C₃ * Real.sqrt n)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cg| * 1 := mul_le_mul_of_nonneg_left hRinv (abs_nonneg _)
      _ = |Cg| := mul_one _
  have h3 : 1 / (2 * Real.pi) * Real.log (2 * C₃ * Real.sqrt n) ≤
      1 / (2 * Real.pi) * |Real.log (2 * C₃)| + 1 / (4 * Real.pi) * Real.log n := by
    rw [hlogR, mul_add]
    have h5 : 1 / (2 * Real.pi) * Real.log (2 * C₃) ≤ 1 / (2 * Real.pi) * |Real.log (2 * C₃)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have e : 1 / (2 * Real.pi) * (Real.log n / 2) = 1 / (4 * Real.pi) * Real.log n := by
      field_simp
      ring
    linarith
  have h4 : A ≤ A / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlogn hA0
  have hκ := le_abs_self potentialKappa
  calc (zdKilledGreen 2 ↑(toppled n (b n)) y y).toReal
      ≤ (zdKilledGreen 2 (zdBall 2 (2 * C₃ * Real.sqrt n)) 0 0).toReal := h1
    _ ≤ 1 / (2 * Real.pi) * Real.log (2 * C₃ * Real.sqrt n) + potentialKappa +
          Cg * (2 * C₃ * Real.sqrt n)⁻¹ := by linarith
    _ ≤ 1 / (4 * Real.pi) * Real.log n + A := by rw [hA]; linarith
    _ ≤ (1 / (4 * Real.pi) + A / Real.log 2) * Real.log n := by rw [add_mul]; linarith

/-- Step 1 (lines 844-848): `∑_{y ∈ S} φ(y) = ¼ E_z[τ_{∂S}]` for `φ = 𝒢_S(·, z)`, a finite set `S ⊂ ℤ²` and `z ∈ S`,
"By symmetry and the normalization `eq:thegreenkernel`" (`KilledGreen.killedGreen_symm`,
`KilledGreenFacts.sum_killedGreen_toReal_bdry`). -/
theorem sum_killedGreen_eq_exit {S : Finset (Fin 2 → ℤ)} {z : Fin 2 → ℤ} (hz : z ∈ S) :
    ∑ y ∈ S, (zdKilledGreen 2 ↑S y z).toReal =
      1 / 4 * ((zd 2).expHitTime ((zd 2).outerBoundary ↑S) z).toReal := by
  have hS : (↑S : Set (Fin 2 → ℤ)).Finite := S.finite_toSet
  have h := KilledGreenFacts.sum_killedGreen_toReal_bdry (d := 2) one_le_two ↑S hS (Finset.mem_coe.2 hz)
  rw [Finset.finite_toSet_toFinset] at h
  have hsymm : ∑ y ∈ S, (zdKilledGreen 2 ↑S y z).toReal = ∑ y ∈ S, (zdKilledGreen 2 ↑S z y).toReal :=
    Finset.sum_congr rfl fun y _ => by rw [KilledGreen.killedGreen_symm (d := 2) one_le_two]
  rw [hsymm, h]
  norm_num

/-- Step 1 (lines 847-851): if the finite set `S` lies in the disk `𝔹^∙(0, R)` and `z ∈ S`, then
`∑_{y ∈ S} φ(y) = ¼ E_z[τ_{∂S}] ≤ (R + 1)²/4`, "where the last bound follows from Lemma `l.ballexittime` for a disk
containing `S_n`" (`BallExit.ballexittime`). FILL: the walk from `z` leaves `S` no later than it leaves the disk
(`FiniteVolume.hitTime_mono`), so `E_z[τ_{∂S}] ≤ E_z[τ_{∂𝔹}]`. -/
theorem sum_killedGreen_le_of_subset_ball {S : Finset (Fin 2 → ℤ)} {R : ℝ} (hR : 0 < R)
    (hS : ∀ w ∈ S, zdNorm w < R) {z : Fin 2 → ℤ} (hz : z ∈ S) :
    ∑ y ∈ S, (zdKilledGreen 2 ↑S y z).toReal ≤ (R + 1) ^ 2 / 4 := by
  rw [sum_killedGreen_eq_exit hz]
  have hzD : z ∈ zdBall 2 R := hS z hz
  have hmono : (zd 2).expHitTime ((zd 2).outerBoundary ↑S) z ≤
      (zd 2).expHitTime ((zd 2).outerBoundary (zdBall 2 R)) z := by
    unfold Digraph.expHitTime
    refine lintegral_mono fun ω => ?_
    rw [ExitDistribution.hitTime_bdry_eq_compl one_le_two ↑S (Finset.mem_coe.2 hz) ω,
      ExitDistribution.hitTime_bdry_eq_compl one_le_two (zdBall 2 R) hzD ω]
    exact ENat.toENNReal_le.2 (FiniteVolume.hitTime_mono
      (Set.compl_subset_compl.2 fun w hw => hS w (Finset.mem_coe.1 hw)) _)
  have hE := (BallExit.ballexittime 2 one_le_two R hR z hzD).2
  have hz1 : zdNorm z < R := hzD
  have hz0 := BallExit.zdNorm_nonneg z
  have h0 : 0 ≤ (R + 1) ^ 2 - zdNorm z ^ 2 := by nlinarith
  have h1 := ENNReal.toReal_le_of_le_ofReal h0 (hmono.trans hE.le)
  nlinarith [sq_nonneg (zdNorm z)]

/-- Step 1 (lines 844-851): `∑_{y ∈ S_n} φ(y) ≤ Cn` for `φ = 𝒢_{S_n}(·, z)`, `z ∈ S_n`, `n ≥ 1`, from
`sum_killedGreen_le_of_subset_ball` with the disk `𝔹^∙(0, C√n) ⊃ S_n` of `eq:ms-toppled-outer` (`toppled_outer`). -/
theorem exists_sum_killedGreen_le {p : ℂ} {b : ℕ → Fin 2 → ℤ}
    (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ toppled n (b n),
      ∑ y ∈ toppled n (b n), (zdKilledGreen 2 ↑(toppled n (b n)) y z).toReal ≤ C * n := by
  obtain ⟨C₃, hC₃1, hC₃⟩ := toppled_outer hp
  have hC₃0 : 0 < C₃ := by linarith
  refine ⟨C₃ ^ 2, by positivity, fun n hn z hz => ?_⟩
  have hs1 : 1 ≤ Real.sqrt n := DivisibleLimit.one_le_sqrt_of_one_le hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hR1 : 1 ≤ C₃ * Real.sqrt n := by nlinarith
  have h := sum_killedGreen_le_of_subset_ball (R := C₃ * Real.sqrt n) (by linarith)
    (fun w hw => (hC₃ n hn w hw).2) hz
  refine h.trans ?_
  have h2 : (C₃ * Real.sqrt n + 1) ^ 2 ≤ (2 * (C₃ * Real.sqrt n)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (2 * (C₃ * Real.sqrt n)) ^ 2 = 4 * (C₃ ^ 2 * n) :=
    calc (2 * (C₃ * Real.sqrt n)) ^ 2 = 4 * (C₃ ^ 2 * Real.sqrt n ^ 2) := by ring
      _ = 4 * (C₃ ^ 2 * n) := by rw [hsq]
  linarith

/-! ### Step 2: a site of `S_n` is vacant with small probability (lines 853-873) -/

theorem startingSites_of_lt {n i : ℕ} (b : Fin 2 → ℤ) (h : i < n) : startingSites n b i = 0 := if_pos h

theorem startingSites_of_le {n i : ℕ} (b : Fin 2 → ℤ) (h : n ≤ i) : startingSites n b i = b :=
  if_neg (not_lt.2 h)

/-- The set `I_{2n}` of sites where particles settle (lines 831-834): the paused process of `l.idla-product` with
`B = S_n` and the `2n` starting sites of Step 1. -/
noncomputable abbrev settledSet (n : ℕ) (b : Fin 2 → ℤ) (ω : ℕ → ℕ → ℝ) : Finset (Fin 2 → ℤ) :=
  pausedRun 2 ↑(toppled n b) (startingSites n b) ω (2 * n)

/-- Step 2 (lines 856-857): "By `eq:ms-green-gap`, `∑_{i=1}^{2n} φ(s_i) - ∑_{y ∈ S_n} φ(y) = u_n(z)`" for
`φ = 𝒢_{S_n}(·, z)` and `n > 1` (`odom_eq_greenGap`; `n` of the starting sites are `0` and `n` are `b_n`). -/
theorem sum_startingSites_sub_eq_odom {n : ℕ} (hn : 1 < n) (b z : Fin 2 → ℤ) :
    ∑ i ∈ Finset.range (2 * n), (zdKilledGreen 2 ↑(toppled n b) (startingSites n b i) z).toReal -
        ∑ y ∈ toppled n b, (zdKilledGreen 2 ↑(toppled n b) y z).toReal = odom n b z := by
  rw [odom_eq_greenGap hn, greenGap]
  congr 1
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range n, (zdKilledGreen 2 ↑(toppled n b) (startingSites n b i) z).toReal =
      (zdKilledGreen 2 ↑(toppled n b) 0 z).toReal := fun i hi => by
    rw [startingSites_of_lt b (Finset.mem_range.1 hi)]
  have h2 : ∀ i ∈ Finset.range n, (zdKilledGreen 2 ↑(toppled n b) (startingSites n b (n + i)) z).toReal =
      (zdKilledGreen 2 ↑(toppled n b) b z).toReal := fun i _ => by
    rw [startingSites_of_le b (Nat.le_add_right n i)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]

/-- Step 2 (lines 853-863): for `n > 1`, `z ∈ S_n`, `L ≥ max_{y ∈ S_n} 𝒢_{S_n}(y, y)` positive, `M ≥ ∑_{y ∈ S_n} φ(y)`
and `0 < λ ≤ 1/(2L)`, `log P{z ∉ I_{2n}} ≤ -λ u_n(z) + λ² L M`: Lemma `l.idla-product` (`IDLA.idla_product`) "with
`d = 2`, `B = S_n`, `N = 2n`, the starting sites of Step 1, and `0 < λ ≤ 1/(2L)`", and
`∑_i φ(s_i) - ∑_{y ∈ S_n} φ(y) = u_n(z)` (`sum_startingSites_sub_eq_odom`). With the bounds `L ≤ C log n` and `M ≤ Cn`
of Step 1 this is the display of lines 859-863. -/
theorem prob_vacant_le {n : ℕ} (hn : 1 < n) (b : Fin 2 → ℤ) {z : Fin 2 → ℤ} (hz : z ∈ toppled n b) {L M lam : ℝ}
    (hL : 0 < L) (hGL : ∀ y ∈ toppled n b, (zdKilledGreen 2 ↑(toppled n b) y y).toReal ≤ L)
    (hM : ∑ y ∈ toppled n b, (zdKilledGreen 2 ↑(toppled n b) y z).toReal ≤ M)
    (hlam : 0 < lam) (hlamL : lam ≤ 1 / (2 * L)) :
    (walksLaw {ω | z ∉ settledSet n b ω}).toReal ≤ Real.exp (-lam * odom n b z + lam ^ 2 * L * M) := by
  have h := IDLA.idla_product (d := 2) one_le_two (2 * n) (toppled n b) z (startingSites n b) hL (hGL z hz) hlam
    hlamL
  rw [sum_startingSites_sub_eq_odom hn] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have h1 : lam ^ 2 * L * ∑ y ∈ toppled n b, (zdKilledGreen 2 ↑(toppled n b) y z).toReal ≤ lam ^ 2 * L * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  linarith

/-- `eq:ms-odometer-inner` (lines 596-600) for the odometer `odom`: for a compact `K ⊂ Ω(p)` there is `c_K > 0` with
`u_n(x) ≥ c_K n` for `x ∈ √n K ∩ ℤ²` and `n` sufficiently large (`DivisibleLimit.exists_odometer_inner` with Theorem
`t.ms-oval`). -/
theorem exists_odom_inner {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ limitShape p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → c * n ≤ odom n (b n) x := by
  obtain ⟨c, hc, N, hN⟩ := DivisibleLimit.exists_odometer_inner (fun a ha => OvalTheorem.volume_oval ha)
    (fun a ha z h1 h2 => OvalTheorem.potentialW_nonneg_and_pos_iff ha h1 h2)
    (fun a ha z hz => OvalTheorem.potentialW_eq_zero_and_hasFDerivAt ha hz) hp hK hKΩ
  exact ⟨c, hc, N, fun n hn x hx => hN n hn thoroughSeq isThorough_thoroughSeq x hx⟩

/-- Line 872, "Here `Cn` bounds the number of sites of `√n K`" (FILL): a bounded `K` lies in a disk of radius `R`, the
sites of `√n K` lie in `𝔹^∙(0, R√n + 1)`, which has at most `(3(R√n + 1))² ≤ 9(R + 1)² n` sites
(`IDLA.card_zdBall_le`). -/
theorem exists_card_scaled_le {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ F : Finset (Fin 2 → ℤ),
      (∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → x ∈ F) ∧ (F.card : ℝ) ≤ C * n := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  refine ⟨9 * (|R| + 1) ^ 2, by positivity, fun n hn => ?_⟩
  have hs1 := DivisibleLimit.one_le_sqrt_of_one_le hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hR0 := abs_nonneg R
  have hA : (zdBall 2 (|R| * Real.sqrt n + 1)).Finite := PolynomialGrowth.finite_zdBall _
  refine ⟨hA.toFinset, fun x hx => hA.mem_toFinset.2 ?_, ?_⟩
  · have h1 := hR _ hx
    rw [DivisibleLimit.norm_scaledSite, div_le_iff₀ (by linarith)] at h1
    have h2 : R * Real.sqrt n ≤ |R| * Real.sqrt n := mul_le_mul_of_nonneg_right (le_abs_self R) (by linarith)
    show zdNorm x < |R| * Real.sqrt n + 1
    linarith
  · have h0 : 0 ≤ |R| * Real.sqrt n := mul_nonneg hR0 (by linarith)
    have h := IDLA.card_zdBall_le (d := 2) (le_refl (|R| * Real.sqrt n + 1)) (by linarith) hA
    refine h.trans ?_
    have h1 : 3 * (|R| * Real.sqrt n + 1) ≤ 3 * ((|R| + 1) * Real.sqrt n) := by nlinarith
    calc (3 * (|R| * Real.sqrt n + 1)) ^ 2 ≤ (3 * ((|R| + 1) * Real.sqrt n)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = 9 * (|R| + 1) ^ 2 * Real.sqrt n ^ 2 := by ring
      _ = 9 * (|R| + 1) ^ 2 * n := by rw [hsq]

/-- `eq:ms-idla-inner` (lines 864-872): for a compact `K ⊂ Ω(p)` there are `C` and `c_K > 0` with
`P{√n K ∩ ℤ² ⊄ I_{2n}} ≤ Cn exp(-c_K² n/(4C log n))` for all large `n`. As printed: `c_K` is the constant of
`eq:ms-odometer-inner` (`exists_odom_inner`), a site `z ∈ √n K` has `u_n(z) ≥ c_K n > 0`, so `z ∈ S_n`; Step 2
(`prob_vacant_le`) with `L = C₁ log n`, `∑ φ ≤ C₂ n` (Step 1) and `λ = c_K/(2C log n)`, "after increasing `C`"
(here `C = C₁C₂ + c_K C₁ + C₃`, so that `λ ≤ 1/(2L)`, `C₁C₂ ≤ C` and `C₃ ≤ C`), gives
`log P{z ∉ I_{2n}} ≤ -λ c_K n + C λ² n log n = -c_K² n/(4C log n)`; "`Cn` bounds the number of sites of `√n K`"
(`exists_card_scaled_le`, with the constant `C₃`), and the union bound. -/
theorem idla_inner {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ limitShape p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (walksLaw {ω | ∃ x : Fin 2 → ℤ, scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal ≤
        C * n * Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) := by
  obtain ⟨c, hc, N, hN⟩ := exists_odom_inner hp hK hKΩ
  obtain ⟨C₁, hC₁, hG⟩ := exists_maxGreen_le_log hp
  obtain ⟨C₂, hC₂, hS⟩ := exists_sum_killedGreen_le hp
  obtain ⟨C₃, hC₃, hF⟩ := exists_card_scaled_le hK.isBounded
  have hC : 0 < C₁ * C₂ + c * C₁ + C₃ := by positivity
  have hC12 : C₁ * C₂ ≤ C₁ * C₂ + c * C₁ + C₃ := by nlinarith [mul_pos hc hC₁]
  have hCc : c * C₁ ≤ C₁ * C₂ + c * C₁ + C₃ := by nlinarith [mul_pos hC₁ hC₂]
  have hC3 : C₃ ≤ C₁ * C₂ + c * C₁ + C₃ := by nlinarith [mul_pos hc hC₁, mul_pos hC₁ hC₂]
  set C := C₁ * C₂ + c * C₁ + C₃ with hCdef
  refine ⟨C, c, hC, hc, max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hn1 : 1 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  obtain ⟨F, hFmem, hFcard⟩ := hF n (by omega)
  -- Step 2 at each site of `√n K` (lines 853-866)
  have hsite : ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K →
      (walksLaw {ω | x ∉ settledSet n (b n) ω}).toReal ≤ Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) := by
    intro x hx
    have hu := hN n hnN x hx
    have hxS : x ∈ toppled n (b n) := odom_pos_iff.1 (lt_of_lt_of_le (mul_pos hc hnR) hu)
    have hL : 0 < C₁ * Real.log n := mul_pos hC₁ hlog
    have hlam : 0 < c / (2 * C * Real.log n) := by positivity
    have hlamL : c / (2 * C * Real.log n) ≤ 1 / (2 * (C₁ * Real.log n)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hCc hlog.le]
    refine (prob_vacant_le hn1 (b n) hxS hL (fun y hy => hG n hn2 y hy) (hS n (by omega) x hxS) hlam hlamL).trans
      (Real.exp_le_exp.2 ?_)
    have h1 : c / (2 * C * Real.log n) * (c * n) ≤ c / (2 * C * Real.log n) * odom n (b n) x :=
      mul_le_mul_of_nonneg_left hu hlam.le
    have h2 : (c / (2 * C * Real.log n)) ^ 2 * (C₁ * Real.log n) * (C₂ * n) ≤
        (c / (2 * C * Real.log n)) ^ 2 * (C * Real.log n) * n :=
      calc (c / (2 * C * Real.log n)) ^ 2 * (C₁ * Real.log n) * (C₂ * n)
          = (c / (2 * C * Real.log n)) ^ 2 * Real.log n * n * (C₁ * C₂) := by ring
        _ ≤ (c / (2 * C * Real.log n)) ^ 2 * Real.log n * n * C :=
            mul_le_mul_of_nonneg_left hC12 (by positivity)
        _ = (c / (2 * C * Real.log n)) ^ 2 * (C * Real.log n) * n := by ring
    have h3 : (c / (2 * C * Real.log n)) ^ 2 * (C * Real.log n) * n = c ^ 2 * n / (4 * C * Real.log n) := by
      field_simp
      ring
    have h4 : c / (2 * C * Real.log n) * (c * n) = 2 * (c ^ 2 * n / (4 * C * Real.log n)) := by
      field_simp
      ring
    have h5 : -(c / (2 * C * Real.log n)) * odom n (b n) x = -(c / (2 * C * Real.log n) * odom n (b n) x) := by
      ring
    rw [h5]
    linarith
  -- the union bound over the sites of `√n K` (lines 867-872)
  have hsub : {ω | ∃ x : Fin 2 → ℤ, scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω} ⊆
      ⋃ x ∈ F, {ω | scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω} := by
    rintro ω ⟨x, hx, hxI⟩
    exact Set.mem_iUnion₂.2 ⟨x, hFmem x hx, hx, hxI⟩
  have hbound : ∀ x ∈ F, (walksLaw {ω | scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal ≤
      Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) := by
    intro x _
    by_cases hx : scaledSite n x ∈ K
    · exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => hω.2)) (hsite x hx)
    · have he : {ω : ℕ → ℕ → ℝ | scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hx hω.1
      rw [he, measure_empty, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  calc (walksLaw {ω | ∃ x : Fin 2 → ℤ, scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal
      ≤ (∑ x ∈ F, walksLaw {ω | scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun x _ => measure_lt_top _ _).ne
          ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
    _ = ∑ x ∈ F, (walksLaw {ω | scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal :=
        ENNReal.toReal_sum fun x _ => measure_ne_top _ _
    _ ≤ ∑ x ∈ F, Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) := Finset.sum_le_sum hbound
    _ = F.card * Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * n * Real.exp (-(c ^ 2 * n / (4 * C * Real.log n))) :=
        mul_le_mul_of_nonneg_right (hFcard.trans (mul_le_mul_of_nonneg_right hC3 hnR.le)) (Real.exp_pos _).le

end IDLALimit

end LaplacianGrowth.MultipleSources
