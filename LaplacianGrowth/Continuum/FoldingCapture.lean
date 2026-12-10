import LaplacianGrowth.Continuum.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finitely many folds capture the circular projection (`l.folding-capture`)

Lemma `l.folding-capture` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, lines 1867-1877, proof lines
1886-1918), with the fold of lines 1851-1857. This is plane geometry. `circProj`, `foldHalfPlane`, `foldAcross` are in
`LaplacianGrowth.Continuum` (`Continuum/Basic.lean`).

The book's proof, step by step, and the Lean names:

* The fold `𝓕_ℓ E = (E ∖ ℍ_ℓ) ∪ 𝓡_ℓ(E ∩ ℍ_ℓ)` (line 1856) is the image of `E` under the pointwise fold `foldPt θ`
  (`z ↦ 𝓡_ℓ z` on `ℍ_ℓ`, `z ↦ z` elsewhere): `foldAcross_eq_image`. A finite composition of folds is the image under the
  composition of the pointwise folds, `foldMapList`: `foldl_foldAcross_eq_image`.
* The moduli identity `{|z| : z ∈ 𝓕_ℓ E} = {|z| : z ∈ E}` (lines 1859-1862; the book states it without proof) is
  `circProj_foldAcross`. FILL: the reflection `z ↦ e^{2iθ} z̄` is an isometry fixing the origin (`norm_foldPt`).
* The choice of the lines (lines 1887-1890): `ℓ_1` the imaginary axis, `ℓ_{2j}`, `ℓ_{2j+1}` at the angles `π/2^{j+1}`,
  `-π/2^{j+1}` for `1 ≤ j ≤ N`: the list `foldAngles N` of the angles `θ_1, …, θ_{2N+1}` (`foldAngles_length`,
  `sin_ne_zero_of_mem_foldAngles`: no line is the real axis).
* The induction on `m` (lines 1892-1903): `foldMapList_ray` says that `𝓕_{ℓ_{2m+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1}` maps the ray of angle
  `θ` to the ray of angle `φ` with `|φ| = dist(θ, (π/2^m)ℤ)`. Its pieces: the action of one fold on a ray
  (`foldPt_ray`, `foldAngle`); the case `m = 0` "follows from the definition of `𝓕_{ℓ_1}`" (line 1898): the fold across
  the imaginary axis maps the ray of angle `θ` to the ray of angle `arcsin (sin θ)`, of absolute value `dist(θ, πℤ)`
  (`foldMapList_ray`, FILL: the book does not compute it); the inductive step (lines 1898-1903): by the induction
  hypothesis the image has angle in `[-π/2^{m+1}, π/2^{m+1}]` (`infDist_zmultiples_le_half`), the two folds across the
  lines at the angles `π/2^{m+2}` and `-π/2^{m+2}` replace the absolute value `s` of the angle by
  `min {s, π/2^{m+1} - s}` (`abs_foldAngle_pair`), which is the distance from `θ` to `(π/2^{m+1})ℤ`
  (`infDist_zmultiples_half`, FILL: the book states the equality without proof).
* The end of the proof (lines 1908-1917): `folding_capture`. The point `0` is in `K^δ` and fixed by every fold
  (`foldMapList_zero`); for positive `x ∈ K*`, `x e^{iθ} ∈ K`, the integer `k` is `round (θ / (π/2^N))`, and
  `x e^{ikπ/2^N} ∈ K^δ` is mapped to `x` by the case `m = N`.

Compactness of `K` is not used.
-/

open scoped Real

namespace LaplacianGrowth.Continuum.FoldingCapture

/-! ### The fold of a set is the image under the pointwise fold (lines 1854-1857) -/

open scoped Classical in
/-- The pointwise fold across `ℓ = ℝ e^{iθ}`: the reflection `𝓡_ℓ z = e^{2iθ} z̄` on `ℍ_ℓ`, the identity elsewhere.
The fold `𝓕_ℓ E` of line 1856 is its image of `E` (`foldAcross_eq_image`). -/
noncomputable def foldPt (θ : ℝ) (z : ℂ) : ℂ :=
  if z ∈ foldHalfPlane θ then Complex.exp (2 * (θ : ℂ) * Complex.I) * (starRingEnd ℂ) z else z

/-- The fold `𝓕_ℓ E = (E ∖ ℍ_ℓ) ∪ 𝓡_ℓ(E ∩ ℍ_ℓ)` (line 1856) is the image of `E` under the pointwise fold: `E` is the
union of `E ∖ ℍ_ℓ`, on which `foldPt θ` is the identity, and `E ∩ ℍ_ℓ`, on which it is `𝓡_ℓ`. -/
theorem foldAcross_eq_image (θ : ℝ) (E : Set ℂ) : foldAcross θ E = foldPt θ '' E := by
  classical
  unfold foldAcross
  conv_rhs => rw [← Set.sdiff_union_inter E (foldHalfPlane θ), Set.image_union]
  congr 1
  · ext w
    constructor
    · intro hw
      exact ⟨w, hw, by simp [foldPt, hw.2]⟩
    · rintro ⟨z, hz, rfl⟩
      simpa [foldPt, hz.2] using hz
  · exact Set.image_congr fun z hz => by simp [foldPt, hz.2]

/-- The pointwise fold preserves the modulus: the reflection `z ↦ e^{2iθ} z̄` is an isometry fixing the origin. FILL
for the moduli identity of lines 1859-1862. -/
theorem norm_foldPt (θ : ℝ) (z : ℂ) : ‖foldPt θ z‖ = ‖z‖ := by
  classical
  unfold foldPt
  split_ifs
  · have h : Complex.exp (2 * (θ : ℂ) * Complex.I) = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; rfl
    rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  · rfl

/-- The identity `{|z| : z ∈ 𝓕_ℓ E} = {|z| : z ∈ E}` (lines 1859-1862), which the book states without proof. FILL. -/
theorem circProj_foldAcross (θ : ℝ) (E : Set ℂ) : circProj (foldAcross θ E) = circProj E := by
  unfold circProj
  rw [foldAcross_eq_image, Set.image_image]
  exact Set.image_congr fun z _ => by rw [norm_foldPt]

/-- The origin is fixed by every fold (line 1908). -/
theorem foldPt_zero (θ : ℝ) : foldPt θ 0 = 0 := by
  classical
  simp [foldPt, foldHalfPlane]

/-! ### The composition of folds along a list of angles -/

/-- The composition of the pointwise folds across the lines `ℝ e^{iθ_1}, …, ℝ e^{iθ_n}` for `l = [θ_1, …, θ_n]`, the
fold across `ℓ_1` applied first: the map `𝓕_{ℓ_n} ∘ ⋯ ∘ 𝓕_{ℓ_1}` of line 1892. -/
noncomputable def foldMapList (l : List ℝ) (z : ℂ) : ℂ := l.foldl (fun w t => foldPt t w) z

theorem foldMapList_nil (z : ℂ) : foldMapList [] z = z := rfl

theorem foldMapList_cons (t : ℝ) (l : List ℝ) (z : ℂ) : foldMapList (t :: l) z = foldMapList l (foldPt t z) := rfl

theorem foldMapList_append (l l' : List ℝ) (z : ℂ) : foldMapList (l ++ l') z = foldMapList l' (foldMapList l z) := by
  simp [foldMapList, List.foldl_append]

theorem foldMapList_zero (l : List ℝ) : foldMapList l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [foldMapList_cons, foldPt_zero, ih]

/-- The iterated fold `𝓕_{ℓ_n} ∘ ⋯ ∘ 𝓕_{ℓ_1} E` of line 1874 (the fold across `ℓ_1` first) is the image of `E` under the
composition of the pointwise folds. -/
theorem foldl_foldAcross_eq_image (l : List ℝ) (E : Set ℂ) :
    l.foldl (fun E t => foldAcross t E) E = foldMapList l '' E := by
  induction l generalizing E with
  | nil => simp [foldMapList_nil]
  | cons t l ih =>
    rw [List.foldl_cons, ih, foldAcross_eq_image, Set.image_image]
    rfl

/-! ### One fold acts on a ray (the induction of lines 1892-1903) -/

/-- The angle of the image of the ray of angle `ψ` under the fold across `ℓ = ℝ e^{iθ}`: the angle `ψ` itself, or
`2θ - ψ` (the reflection `𝓡_ℓ`) when the ray lies in `ℍ_ℓ`, that is, when `sin(ψ - θ) sin θ > 0`. -/
noncomputable def foldAngle (θ ψ : ℝ) : ℝ :=
  if 0 < Real.sin (ψ - θ) * Real.sin θ then 2 * θ - ψ else ψ

/-- One fold maps the ray of angle `ψ` to the ray of angle `foldAngle θ ψ`, with the same moduli. -/
theorem foldPt_ray (θ ψ : ℝ) {r : ℝ} (hr : 0 < r) :
    foldPt θ ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp ((foldAngle θ ψ : ℂ) * Complex.I) := by
  classical
  have him : (((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I))).im =
      r * Real.sin (ψ - θ) := by
    have h : Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.exp (((ψ - θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_assoc, h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hmem : ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) ∈ foldHalfPlane θ ↔
      0 < Real.sin (ψ - θ) * Real.sin θ := by
    show 0 < (((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I))).im *
      Real.sin θ ↔ _
    rw [him, mul_assoc]
    exact mul_pos_iff_of_pos_left hr
  unfold foldPt foldAngle
  by_cases h : 0 < Real.sin (ψ - θ) * Real.sin θ
  · rw [if_pos (hmem.2 h), if_pos h]
    have hc : (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp (-((ψ : ℂ) * Complex.I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    rw [hc, ← mul_assoc, mul_comm _ (r : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]

/-- For `0 < β` and `3β < π`, the fold across the line at the angle `β` maps the angle `ψ ∈ [-2β, 2β]` to `2β - ψ` if
`ψ > β` and to `ψ` otherwise. -/
theorem foldAngle_pos {β ψ : ℝ} (hβ : 0 < β) (hβ' : 3 * β < π) (hψ₁ : -(2 * β) ≤ ψ) (hψ₂ : ψ ≤ 2 * β) :
    foldAngle β ψ = if β < ψ then 2 * β - ψ else ψ := by
  have hs : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  unfold foldAngle
  by_cases h : β < ψ
  · have : 0 < Real.sin (ψ - β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [if_pos (mul_pos this hs), if_pos h]
  · have : Real.sin (ψ - β) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [if_neg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg this hs.le)), if_neg h]

/-- For `0 < β` and `3 β < π`, the fold across the line at the angle `-β` maps the angle `ψ ∈ [-2β, 2β]` to `-2β - ψ` if
`ψ < -β` and to `ψ` otherwise. -/
theorem foldAngle_neg {β ψ : ℝ} (hβ : 0 < β) (hβ' : 3 * β < π) (hψ₁ : -(2 * β) ≤ ψ) (hψ₂ : ψ ≤ 2 * β) :
    foldAngle (-β) ψ = if ψ < -β then -(2 * β) - ψ else ψ := by
  have hs : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  unfold foldAngle
  rw [Real.sin_neg, sub_neg_eq_add]
  by_cases h : ψ < -β
  · have : Real.sin (ψ + β) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [if_pos (by nlinarith), if_pos h]
    ring
  · have : 0 ≤ Real.sin (ψ + β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [if_neg (by nlinarith), if_neg h]

/-- The two folds across the lines at the angles `β` and `-β` replace the absolute value `s` of an angle in
`[-2β, 2β]` by `min {s, 2β - s}` (lines 1900-1902, with `β = π/2^{m+2}`). -/
theorem abs_foldAngle_pair {β φ : ℝ} (hβ : 0 < β) (hβ' : 3 * β < π) (hφ : |φ| ≤ 2 * β) :
    |foldAngle (-β) (foldAngle β φ)| = min |φ| (2 * β - |φ|) := by
  obtain ⟨hφ₁, hφ₂⟩ := abs_le.1 hφ
  rw [foldAngle_pos hβ hβ' hφ₁ hφ₂]
  by_cases h1 : β < φ
  · rw [if_pos h1, foldAngle_neg hβ hβ' (by linarith) (by linarith), if_neg (by linarith)]
    rw [abs_of_pos (by linarith : 0 < φ), abs_of_nonneg (by linarith : 0 ≤ 2 * β - φ)]
    exact (min_eq_right (by linarith)).symm
  · rw [if_neg h1]
    by_cases h2 : φ < -β
    · rw [foldAngle_neg hβ hβ' hφ₁ (by linarith), if_pos h2]
      rw [abs_of_nonpos (by linarith : -(2 * β) - φ ≤ 0), abs_of_neg (by linarith : φ < 0),
        min_eq_right (by linarith)]
      ring
    · rw [foldAngle_neg hβ hβ' hφ₁ hφ₂, if_neg h2]
      have : |φ| ≤ β := abs_le.2 ⟨by linarith, by linarith⟩
      exact (min_eq_left (by linarith)).symm

/-! ### The distance from `θ` to `(π/2^m)ℤ` (lines 1892-1903) -/

/-- The distance from `θ` to the lattice `Lℤ` is `|θ - n L|` for `n` the integer nearest to `θ / L`. -/
theorem infDist_zmultiples_eq {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    Metric.infDist θ (AddSubgroup.zmultiples L : Set ℝ) = |θ - round (θ / L) * L| := by
  have habs : ∀ n : ℤ, |θ - n * L| = |θ / L - n| * L := fun n => by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 1
    field_simp
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (y := (round (θ / L) : ℝ) * L) ?_).trans_eq (Real.dist_eq _ _)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨round (θ / L), by simp [zsmul_eq_mul]⟩
  · rw [Metric.le_infDist ⟨0, (AddSubgroup.zmultiples L).zero_mem⟩]
    intro y hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    rw [Real.dist_eq, zsmul_eq_mul, habs, habs]
    exact mul_le_mul_of_nonneg_right (round_le (θ / L) k) hL.le

/-- The image of every ray lies in `|arg z| ≤ π/2^{m+1}` (line 1904): the distance from `θ` to `Lℤ` is at most `L/2`. -/
theorem infDist_zmultiples_le_half {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    Metric.infDist θ (AddSubgroup.zmultiples L : Set ℝ) ≤ L / 2 := by
  rw [infDist_zmultiples_eq hL]
  have h : |θ - round (θ / L) * L| = |θ / L - round (θ / L)| * L := by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 1
    field_simp
  rw [h]
  nlinarith [abs_sub_round (θ / L)]

/-- FILL (line 1902, "which equals the distance from `θ` to `(π/2^{m+1})ℤ`"): with `s` the distance from `θ` to `Lℤ`,
the distance from `θ` to `(L/2)ℤ` is `min {s, L/2 - s}`. -/
theorem infDist_zmultiples_half {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    Metric.infDist θ (AddSubgroup.zmultiples (L / 2) : Set ℝ) =
      min (Metric.infDist θ (AddSubgroup.zmultiples L : Set ℝ))
        (L / 2 - Metric.infDist θ (AddSubgroup.zmultiples L : Set ℝ)) := by
  have hL2 : 0 < L / 2 := by positivity
  set n := round (θ / L) with hn
  set t := θ - n * L with ht
  have hs : Metric.infDist θ (AddSubgroup.zmultiples L : Set ℝ) = |t| := infDist_zmultiples_eq hL θ
  have hbound : |t| ≤ L / 2 := hs ▸ infDist_zmultiples_le_half hL θ
  rw [hs]
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 hbound
  apply le_antisymm
  · -- the lattice points `n L = (2n)(L/2)` and `n L ± L/2`
    have hmem : ∀ j : ℤ, (j : ℝ) * (L / 2) ∈ (AddSubgroup.zmultiples (L / 2) : Set ℝ) := fun j =>
      AddSubgroup.mem_zmultiples_iff.2 ⟨j, by simp [zsmul_eq_mul]⟩
    have h1 : Metric.infDist θ (AddSubgroup.zmultiples (L / 2) : Set ℝ) ≤ |t| := by
      refine (Metric.infDist_le_dist_of_mem (hmem (2 * n))).trans_eq ?_
      rw [Real.dist_eq, ht]
      congr 1
      push_cast
      ring
    have h2 : Metric.infDist θ (AddSubgroup.zmultiples (L / 2) : Set ℝ) ≤ L / 2 - |t| := by
      rcases le_total 0 t with h0 | h0
      · refine (Metric.infDist_le_dist_of_mem (hmem (2 * n + 1))).trans_eq ?_
        rw [Real.dist_eq, abs_of_nonneg h0, abs_of_nonpos (by push_cast; nlinarith)]
        push_cast
        nlinarith
      · refine (Metric.infDist_le_dist_of_mem (hmem (2 * n - 1))).trans_eq ?_
        rw [Real.dist_eq, abs_of_nonpos h0, abs_of_nonneg (by push_cast; nlinarith)]
        push_cast
        nlinarith
    exact le_min h1 h2
  · rw [Metric.le_infDist ⟨0, (AddSubgroup.zmultiples (L / 2)).zero_mem⟩]
    intro y hy
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    rw [Real.dist_eq, zsmul_eq_mul]
    have hrew : θ - (j : ℝ) * (L / 2) = t + ((2 * n - j : ℤ) : ℝ) * (L / 2) := by
      rw [ht]; push_cast; ring
    rw [hrew]
    generalize (2 * n - j : ℤ) = i
    rcases lt_trichotomy i 0 with hi | hi | hi
    · have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hi
      refine le_trans (min_le_right _ _) ?_
      refine le_trans ?_ (neg_le_abs _)
      nlinarith [le_abs_self t]
    · subst hi
      simp
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      refine le_trans (min_le_right _ _) ?_
      refine le_trans ?_ (le_abs_self _)
      nlinarith [neg_abs_le t]

/-! ### The lines `ℓ_1, …, ℓ_{2N+1}` (lines 1887-1890) -/

/-- The angles `θ_1, …, θ_{2m+1}` of the lines `ℓ_1, …, ℓ_{2m+1}` (lines 1887-1890): `ℓ_1` is the imaginary axis
(`θ_1 = π/2`), and `ℓ_{2j}`, `ℓ_{2j+1}` are the lines at the angles `π/2^{j+1}` and `-π/2^{j+1}`. The step from `m` to
`m + 1` appends `ℓ_{2m+2}`, `ℓ_{2m+3}`, at the angles `π/2^{m+2}` and `-π/2^{m+2}`. -/
noncomputable def foldAngles : ℕ → List ℝ
  | 0 => [π / 2]
  | m + 1 => foldAngles m ++ [π / 2 ^ (m + 2), -(π / 2 ^ (m + 2))]

theorem foldAngles_length (m : ℕ) : (foldAngles m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [foldAngles, ih]; ring

theorem pi_div_two_pow_pos (k : ℕ) : 0 < π / 2 ^ k := by positivity

/-- The angle `π/2^{m+2}` is small enough for `foldAngle_pos`, `foldAngle_neg` and `abs_foldAngle_pair`. -/
theorem three_mul_pi_div_two_pow_lt (m : ℕ) : 3 * (π / 2 ^ (m + 2)) < π := by
  have h4 : (4 : ℝ) ≤ 2 ^ (m + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- None of the lines `ℓ_j` is the real axis (line 1868): `sin θ_j ≠ 0`. -/
theorem sin_ne_zero_of_mem_foldAngles (m : ℕ) {t : ℝ} (ht : t ∈ foldAngles m) : Real.sin t ≠ 0 := by
  induction m with
  | zero =>
    simp only [foldAngles, List.mem_singleton] at ht
    subst ht
    simp
  | succ m ih =>
    simp only [foldAngles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    have hpos : 0 < Real.sin (π / 2 ^ (m + 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (pi_div_two_pow_pos _)
        (by linarith [three_mul_pi_div_two_pow_lt m, pi_div_two_pow_pos (m + 2)])
    rcases ht with ht | rfl | rfl
    · exact ih ht
    · exact hpos.ne'
    · rw [Real.sin_neg]
      exact neg_ne_zero.2 hpos.ne'

/-! ### The induction on `m` (lines 1892-1903) -/

theorem foldMapList_foldAngles_succ (m : ℕ) (z : ℂ) :
    foldMapList (foldAngles (m + 1)) z =
      foldPt (-(π / 2 ^ (m + 2))) (foldPt (π / 2 ^ (m + 2)) (foldMapList (foldAngles m) z)) := by
  rw [foldAngles, foldMapList_append]
  rfl

/-- The case `m = 0` (line 1898), the angle: the fold across the imaginary axis maps the ray of angle `θ` to the ray of
angle `arcsin (sin θ)`, whose modulus-one point is `(|cos θ|, sin θ)`. FILL: the book says only that the case
follows from the definition of `𝓕_{ℓ_1}`. -/
theorem exp_foldAngle_pi_div_two (θ : ℝ) :
    Complex.exp ((foldAngle (π / 2) θ : ℂ) * Complex.I) = Complex.exp ((Real.arcsin (Real.sin θ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by rw [Real.cos_sq']
    rw [h1, Real.sqrt_sq_eq_abs]
    unfold foldAngle
    simp only [Real.sin_pi_div_two, mul_one, Real.sin_sub_pi_div_two]
    split_ifs with h
    · have h2 : 2 * (π / 2) - θ = π - θ := by ring
      rw [h2, Real.cos_pi_sub, abs_of_neg (by linarith)]
    · rw [abs_of_nonneg (by linarith)]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_arcsin (Real.neg_one_le_sin θ) (Real.sin_le_one θ)]
    unfold foldAngle
    split_ifs
    · have h2 : 2 * (π / 2) - θ = π - θ := by ring
      rw [h2, Real.sin_pi_sub]
    · rfl

/-- The case `m = 0` (line 1898), the absolute value of the angle: `|arcsin (sin θ)| = dist(θ, πℤ)`. FILL. -/
theorem abs_arcsin_sin (θ : ℝ) :
    |Real.arcsin (Real.sin θ)| = Metric.infDist θ (AddSubgroup.zmultiples π : Set ℝ) := by
  set n := round (θ / π) with hn
  set t := θ - n * π with ht
  have hs : Metric.infDist θ (AddSubgroup.zmultiples π : Set ℝ) = |t| := infDist_zmultiples_eq Real.pi_pos θ
  have hbound : |t| ≤ π / 2 := hs ▸ infDist_zmultiples_le_half Real.pi_pos θ
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 hbound
  have hsin : Real.sin t = (-1) ^ n * Real.sin θ := Real.sin_sub_int_mul_pi θ n
  rw [hs]
  rcases Int.even_or_odd n with he | ho
  · rw [he.neg_one_zpow, one_mul] at hsin
    rw [← hsin, Real.arcsin_sin (by linarith) ht₂]
  · rw [ho.neg_one_zpow] at hsin
    have h2 : Real.sin θ = Real.sin (-t) := by rw [Real.sin_neg, hsin]; ring
    rw [h2, Real.arcsin_sin (by linarith) (by linarith), abs_neg]

/-- The Lean form of lines 1892-1903: `𝓕_{ℓ_{2m+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1}` maps the ray of angle `θ` to a ray (of angle `φ`,
the same for all moduli `r > 0`) whose angle has absolute value `dist(θ, (π/2^m)ℤ)`. -/
theorem foldMapList_ray (m : ℕ) (θ : ℝ) :
    ∃ φ : ℝ, |φ| = Metric.infDist θ (AddSubgroup.zmultiples (π / 2 ^ m) : Set ℝ) ∧
      ∀ r : ℝ, 0 < r → foldMapList (foldAngles m) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  induction m with
  | zero =>
    -- the case `m = 0` (line 1898): the fold across the imaginary axis
    refine ⟨Real.arcsin (Real.sin θ), ?_, ?_⟩
    · rw [pow_zero, div_one]
      exact abs_arcsin_sin θ
    · intro r hr
      show foldPt (π / 2) _ = _
      rw [foldPt_ray _ _ hr, exp_foldAngle_pi_div_two]
  | succ m ih =>
    obtain ⟨φ, hφ, hray⟩ := ih
    have hL : 0 < π / 2 ^ m := pi_div_two_pow_pos m
    have hβ := pi_div_two_pow_pos (m + 2)
    have hβ' := three_mul_pi_div_two_pow_lt m
    have h2β : 2 * (π / 2 ^ (m + 2)) = π / 2 ^ m / 2 := by
      rw [pow_add, pow_two]; field_simp
    have hφle : |φ| ≤ 2 * (π / 2 ^ (m + 2)) := by
      rw [hφ, h2β]
      exact infDist_zmultiples_le_half hL θ
    refine ⟨foldAngle (-(π / 2 ^ (m + 2))) (foldAngle (π / 2 ^ (m + 2)) φ), ?_, ?_⟩
    · rw [abs_foldAngle_pair hβ hβ' hφle, hφ, h2β]
      have : π / 2 ^ m / 2 = π / 2 ^ (m + 1) := by
        rw [pow_succ]; field_simp
      rw [← infDist_zmultiples_half hL θ, this]
    · intro r hr
      rw [foldMapList_foldAngles_succ, hray r hr, foldPt_ray _ _ hr, foldPt_ray _ _ hr]

/-! ### The end of the proof (lines 1908-1917) -/

/-- `l.folding-capture` (line 1867): for every `K ⊂ ℂ` and `δ > 0` there are `N ≥ 0` and angles `θ_1, …, θ_{2N+1}` with
`sin θ_j ≠ 0` (lines `ℓ_j = ℝ e^{iθ_j}`, none the real axis) such that `K* ⊂ 𝓕_{ℓ_{2N+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1} K^δ`, the fold
across `ℓ_1` applied first, `K^δ = {e^{iφ} z : z ∈ K, |φ| ≤ δ}`. The angles are `foldAngles N`, with `N` such that
`π/2^{N+1} < δ` (line 1887). -/
theorem folding_capture (K : Set ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ θ : Fin (2 * N + 1) → ℝ, (∀ j, Real.sin (θ j) ≠ 0) ∧
      circProj K ⊆ (List.ofFn θ).foldl (fun E t => foldAcross t E)
        {w | ∃ z ∈ K, ∃ φ : ℝ, |φ| ≤ δ ∧ w = Complex.exp ((φ : ℂ) * Complex.I) * z} := by
  -- `N` with `π/2^{N+1} < δ` (line 1887)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (π / δ) (one_lt_two : (1 : ℝ) < 2)
  have hLδ : π / 2 ^ N < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hL : 0 < π / 2 ^ N := pi_div_two_pow_pos N
  -- the angles `θ_1, …, θ_{2N+1}` (lines 1887-1890)
  have hlen := foldAngles_length N
  refine ⟨N, fun i => (foldAngles N).get (Fin.cast hlen.symm i), ?_, ?_⟩
  · intro j
    exact sin_ne_zero_of_mem_foldAngles N (List.get_mem _ _)
  · have hofFn : List.ofFn (fun i : Fin (2 * N + 1) => (foldAngles N).get (Fin.cast hlen.symm i)) = foldAngles N :=
      (List.ofFn_congr hlen (foldAngles N).get).symm.trans (List.ofFn_get _)
    rw [hofFn, foldl_foldAcross_eq_image]
    rintro _ ⟨z, hz, rfl⟩
    by_cases hz0 : z = 0
    · -- the point `0` lies in `K^δ` and is fixed by every fold (line 1908)
      subst hz0
      refine ⟨0, ⟨0, hz, 0, by simpa using hδ.le, by simp⟩, ?_⟩
      simp [foldMapList_zero]
    · -- `x = |z| > 0`, `x e^{iθ} = z ∈ K` (line 1909)
      have hx : 0 < ‖z‖ := norm_pos_iff.2 hz0
      set θ := Complex.arg z with hθ
      have hzθ : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
      -- the integer `k` with `|θ - kπ/2^N| ≤ π/2^{N+1} < δ` (lines 1909-1911)
      set L := π / 2 ^ N with hLdef
      set k := round (θ / L) with hk
      have hkθ : |k * L - θ| ≤ L / 2 := by
        have h : |k * L - θ| = |θ / L - k| * L := by
          rw [abs_sub_comm, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
          congr 1
          field_simp
        rw [h]
        nlinarith [abs_sub_round (θ / L)]
      have hmem : (‖z‖ : ℂ) * Complex.exp ((k * L : ℝ) * Complex.I) ∈
          {w | ∃ z ∈ K, ∃ φ : ℝ, |φ| ≤ δ ∧ w = Complex.exp ((φ : ℂ) * Complex.I) * z} := by
        refine ⟨z, hz, k * L - θ, by linarith, ?_⟩
        conv_rhs => rw [hzθ]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      -- by the case `m = N`, the composition maps `x e^{ikπ/2^N}` to `x` (line 1912)
      obtain ⟨φ, hφ, hray⟩ := foldMapList_ray N (k * L)
      have hφ0 : φ = 0 := by
        rw [← abs_eq_zero, hφ]
        refine Metric.infDist_zero_of_mem (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by rw [zsmul_eq_mul, hLdef]⟩)
      refine ⟨_, hmem, ?_⟩
      rw [hray _ hx, hφ0]
      simp

end LaplacianGrowth.Continuum.FoldingCapture
