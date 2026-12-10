import LaplacianGrowth.Growth.IDLA.Weak
import LaplacianGrowth.Growth.IDLA.WeakCount
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.FirstDifferences

/-!
# The geometric estimates of the weak limit theorem (`x.fat-event`)

`chapter-solutions.tex`, lines 3397-3427 (the solution of `x.fat-event`, `chapter-idla-single-source.tex` lines
971-988). The first paragraph is written out as printed (with the library's comparison `Weak.le_ncard_zdBall` of a ball
with the unit cubes at its sites); the second uses `Weak.floor_facts` and `Weak.zdNorm_le_sqrt_mul`.
-/

namespace LaplacianGrowth.IDLA.FatEvent

open LaplacianGrowth.PolynomialGrowth

variable {d : ℕ}

/-- First paragraph of the solution (lines 3398-3408), for `r - ρ ≥ √d`: the union of the unit cubes centered at the
points of `𝔹_{r-ρ}` contains the ball of radius `r - ρ - √d` (`Weak.le_ncard_zdBall`), so
`n - #𝔹_{r-ρ} ≤ ω_d (r^d - (r - ρ - √d)^d) ≤ ω_d d (ρ + √d) r^{d-1} ≤ ω_d d (1 + √d) ρ r^{d-1}`. -/
theorem count_le_large (k : ℕ) {r ρ : ℝ} (hρ : 1 ≤ ρ) (hq : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ r - ρ) :
    unitBallVolume (k + 1) * r ^ (k + 1) - ((zdBall (k + 1) (r - ρ)).ncard : ℝ) ≤
      unitBallVolume (k + 1) * (k + 1) * (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) * ρ * r ^ k := by
  set q : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ) with hqdef
  have hs : 0 ≤ q := Real.sqrt_nonneg _
  have hω := GreenContinuum.unitBallVolume_pos (k + 1)
  have h1 := Weak.le_ncard_zdBall (d := k + 1) (by omega) hq
  have hb0 : 0 ≤ r - ρ - q := by linarith
  have hbr : r - ρ - q ≤ r := by linarith
  have hr : 0 ≤ r := by linarith
  have h2 := Weak.pow_succ_sub_pow_succ_le hb0 hbr k
  have h3 : r - (r - ρ - q) ≤ (1 + q) * ρ := by nlinarith
  have h4 : (k + 1 : ℝ) * (r - (r - ρ - q)) * r ^ k ≤ (k + 1) * ((1 + q) * ρ) * r ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (pow_nonneg hr k)
  calc unitBallVolume (k + 1) * r ^ (k + 1) - ((zdBall (k + 1) (r - ρ)).ncard : ℝ)
      ≤ unitBallVolume (k + 1) * (r ^ (k + 1) - (r - ρ - q) ^ (k + 1)) := by linarith
    _ ≤ unitBallVolume (k + 1) * ((k + 1) * ((1 + q) * ρ) * r ^ k) :=
      mul_le_mul_of_nonneg_left (h2.trans h4) hω.le
    _ = unitBallVolume (k + 1) * (k + 1) * (1 + q) * ρ * r ^ k := by ring

/-- First paragraph of the solution (lines 3398-3408): since `I ⊃ 𝔹_{r-ρ}`,
`n - #I ≤ n - #𝔹_{r-ρ} ≤ C ρ r^{d-1}`, by `count_le_large` when `r - ρ ≥ √d`, and "after increasing `C` to cover
bounded `r`": when `r - ρ < √d`, `ρ ≤ r/2` gives `r < 2√d`, and `n - #I ≤ n = ω_d r^d ≤ 2√d ω_d ρ r^{d-1}`. The
constant is `C = ω_d d (1 + √d) + 2√d ω_d`, depending on `d` only. -/
theorem count_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ r : ℝ, r = pointSourceRadius d n →
    ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ r / 2 → ∀ I : Finset (Fin d → ℤ), zdBall d (r - ρ) ⊆ ↑I →
      (n : ℝ) - I.card ≤ C * ρ * r ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hω := GreenContinuum.unitBallVolume_pos (k + 1)
  set q : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ) with hqdef
  have hs : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨unitBallVolume (k + 1) * (k + 1) * (1 + q) + 2 * q * unitBallVolume (k + 1), by positivity,
    fun n r hr ρ hρ hρr I hI => ?_⟩
  rw [Nat.add_sub_cancel]
  have hr0 : 0 ≤ r := by linarith
  have hn : unitBallVolume (k + 1) * r ^ (k + 1) = n := by
    rw [hr]
    exact unitBallVolume_mul_pointSourceRadius_pow (by omega) (Nat.cast_nonneg n)
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hρrk : 0 ≤ ρ * r ^ k := mul_nonneg (by linarith) hrk
  -- `n - #I ≤ n - #𝔹_{r-ρ}`
  have h5 : (zdBall (k + 1) (r - ρ)).ncard ≤ I.card := by
    rw [← Set.ncard_coe_finset I]
    exact Set.ncard_le_ncard hI I.finite_toSet
  have h5' : ((zdBall (k + 1) (r - ρ)).ncard : ℝ) ≤ I.card := by exact_mod_cast h5
  rcases le_or_gt q (r - ρ) with hq | hq
  · -- the comparison with unit cubes
    have h6 := count_le_large k hρ hq
    have h7 : 0 ≤ 2 * q * unitBallVolume (k + 1) * (ρ * r ^ k) := by positivity
    nlinarith
  · -- bounded `r`: `r < 2√d`
    have hr2 : r < 2 * q := by linarith
    have h8 : unitBallVolume (k + 1) * r ^ (k + 1) ≤ 2 * q * unitBallVolume (k + 1) * ρ * r ^ k := by
      have e : unitBallVolume (k + 1) * r ^ (k + 1) = unitBallVolume (k + 1) * r * r ^ k := by ring
      rw [e]
      have h9 : unitBallVolume (k + 1) * r ≤ 2 * q * unitBallVolume (k + 1) * ρ := by
        have ha := mul_le_mul_of_nonneg_left hr2.le hω.le
        have hb := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ unitBallVolume (k + 1) * (2 * q))
        nlinarith [ha, hb]
      exact mul_le_mul_of_nonneg_right h9 hrk
    have h10 : 0 ≤ unitBallVolume (k + 1) * (k + 1) * (1 + q) * (ρ * r ^ k) := by positivity
    have hI0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    nlinarith

/-- Second paragraph of the solution (lines 3410-3422): `3s√d ≤ m - 1`, so every point of `𝒬(z, 3s)` is within
distance `m - 1` of `z`; if `x ∈ 𝔹_{r-η} ∪ ∂𝔹_{r-η}` then `|x| < r - η + 1`, and since `|z| ≥ r + m`,
`|z - x| > (r + m) - (r - η + 1) = m + η - 1`, which is greater than `m - 1`. Hence `𝒬(z, 3s)` is disjoint from
`𝔹_{r-η} ∪ ∂𝔹_{r-η}`. (`|x - z| ≤ √d · 3s` for `x` in the cube is `Weak.zdNorm_le_sqrt_mul`.) -/
theorem cube_disjoint {r η : ℝ} (hη : 2 ≤ η) (hrη : 0 < r - η) {m : ℝ} {s : ℕ}
    (hs : 3 * (s : ℝ) * Real.sqrt d ≤ m - 1) {z : Fin d → ℤ} (hz : z ∈ (zd d).outerBoundary (zdBall d (r + m)))
    {x : Fin d → ℤ} (hx : x ∈ zdCube d z (3 * s)) :
    x ∉ zdBall d (r - η) ∧ x ∉ (zd d).outerBoundary (zdBall d (r - η)) := by
  have hzn : r + m ≤ zdNorm z := not_lt.1 hz.1
  -- every point of the cube is within distance `m - 1` of `z`
  have hcube : zdNorm (x - z) ≤ m - 1 := by
    have h1 : zdNorm (x - z) ≤ Real.sqrt d * (3 * s) := by
      refine Weak.zdNorm_le_sqrt_mul (by positivity) fun i => ?_
      have := mem_zdCube.1 hx i
      have h' : |((x i - z i : ℤ) : ℝ)| ≤ ((3 * s : ℕ) : ℝ) := by exact_mod_cast this
      simpa using h'
    linarith
  -- a point with `|x| < r - η + 1` is at distance more than `m + η - 1` from `z`
  have hfar : ∀ y : Fin d → ℤ, zdNorm y < r - η + 1 → m + η - 1 < zdNorm (y - z) := fun y hy => by
    have h2 := zdNorm_sub_le' y (y - z)
    rw [sub_sub_cancel] at h2
    linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : zdNorm x < r - η := h
    have := hfar x (by linarith)
    linarith
  · have h1 : zdNorm x < r - η + 1 := (BallGreens.bdry_norm (r - η) hrη x h).2
    have := hfar x h1
    linarith

/-- Third paragraph of the solution (lines 3424-3426): since `s^d ≥ m^d / q^d` (`q = 6√d`), the bound
`N ≤ C ρ R` of the first part gives `N ≤ b s^d` whenever `m^d ≥ C q^d b⁻¹ ρ R`. -/
theorem count_le_cube {b C q : ℝ} (hb : 0 < b) (hq : 0 < q) (d : ℕ) {N ρ R m s : ℝ} (h1 : N ≤ C * ρ * R)
    (hs : m / q ≤ s) (hm0 : 0 ≤ m) (hm : C * q ^ d * b⁻¹ * ρ * R ≤ m ^ d) : N ≤ b * s ^ d := by
  have hqd : 0 < q ^ d := pow_pos hq d
  have h2 : C * ρ * R ≤ b * (m / q) ^ d := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hqd]
    have h3 := mul_le_mul_of_nonneg_left hm hb.le
    have e : b * (C * q ^ d * b⁻¹ * ρ * R) = (b * b⁻¹) * (C * ρ * R * q ^ d) := by ring
    rw [e, mul_inv_cancel₀ hb.ne', one_mul] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hm0 hq.le) hs d) hb.le
  linarith

/-- `x.fat-event` (solution lines 3397-3427): (1) is `FatEvent.count_le`; (2) is `Weak.floor_facts`
(`⌊u⌋ ≥ u - 1`) and `FatEvent.cube_disjoint`; (3) is `FatEvent.count_le_cube` with the constant
`C (6√d)^d b⁻¹`, `C` the constant of (1). -/
theorem x_fat_event :
    ∀ d : ℕ, 2 ≤ d →
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
        ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
          (n : ℝ) - I.card ≤ C * ρ * r ^ (d - 1)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
        ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
        ∀ m : ℕ, 1 ≤ m → 12 * Real.sqrt d ≤ m → ∀ z ∈ (zd d).outerBoundary (zdBall d (r + m)),
        ∀ s : ℕ, s = ⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ →
          (m : ℝ) / (6 * Real.sqrt d) ≤ s ∧
          ∀ x ∈ zdCube d z (3 * s), x ∉ zdBall d (r - η) ∧ x ∉ (zd d).outerBoundary (zdBall d (r - η))) ∧
      (∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → ∀ η : ℝ, 2 ≤ η →
        ∀ ρ : ℕ, 1 ≤ ρ → η ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        ∀ I : Finset (Fin d → ℤ), (↑I : Set (Fin d → ℤ)) ⊆ zdBall d (r - η) → zdBall d (r - ρ) ⊆ ↑I →
        ∀ m : ℕ, 1 ≤ m → 12 * Real.sqrt d ≤ m → ∀ z ∈ (zd d).outerBoundary (zdBall d (r + m)),
        ∀ s : ℕ, s = ⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ →
          C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d → (n : ℝ) - I.card ≤ b * (s : ℝ) ^ d) := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, -, hcount⟩ := IDLA.FatEvent.count_le hd1
  have hq1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd1
  refine ⟨⟨C, fun n _ r hr η hη ρ _ hηρ hρr I _ hI =>
    hcount n r hr ρ (by linarith) hρr I hI⟩, ?_, ?_⟩
  · intro n _ r _ η hη ρ _ hηρ hρr I _ _ m _ hm z hz s hs
    obtain ⟨-, h2, h3⟩ := IDLA.Weak.floor_facts hq1 hm
    rw [← hs] at h2 h3
    exact ⟨h3, fun x hx => IDLA.FatEvent.cube_disjoint hη (by linarith) h2 hz hx⟩
  · intro b hb
    refine ⟨C * (6 * Real.sqrt d) ^ d * b⁻¹, fun n _ r hr η hη ρ _ hηρ hρr I _ hI m _ hm z _ s hs hmd => ?_⟩
    obtain ⟨-, -, h3⟩ := IDLA.Weak.floor_facts hq1 hm
    rw [← hs] at h3
    exact IDLA.FatEvent.count_le_cube hb (by linarith) d
      (hcount n r hr ρ (by linarith) hρr I hI) h3 (Nat.cast_nonneg m) hmd

end LaplacianGrowth.IDLA.FatEvent
