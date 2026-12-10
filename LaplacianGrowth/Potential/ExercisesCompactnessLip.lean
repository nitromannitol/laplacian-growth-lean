import LaplacianGrowth.Potential.ExercisesCompactnessInterp
import Mathlib.Topology.MetricSpace.Thickening

/-!
# `x.harmonic-compactness`, second step: the interpolations are Lipschitz (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, line 2533: "Hence the interpolations are Lipschitz on `K`, uniformly in `n`".
FILL (the solution says "hence"): from the bound `|f(c + δe_i) - f(c)| ≤ Lδ` on the lattice differences near a set `U`
and `|f| ≤ M` near `U`:

* `lip_coord`: along one coordinate, `|𝓜_δ f(x + s'e_i) - 𝓜_δ f(x + se_i)| ≤ L(s' - s)` (the linear interpolation of the
  slices, `CompactnessInterp.mInterp_line`, `CompactnessInterp.lip_1d`);
* `abs_mInterp_sub_le_sum`: `|𝓜_δ f(y) - 𝓜_δ f(x)| ≤ L ∑_j |y_j - x_j|`, changing one coordinate at a time;
* `abs_mInterp_sub_le`: on `U`, `|𝓜_δ f(x) - 𝓜_δ f(y)| ≤ max(dL, 2M/r) |x - y|` (points closer than `r` by the previous
  bound, farther points by `|𝓜_δ f| ≤ M`).
-/

open Finset Metric

namespace LaplacianGrowth.CompactnessInterp

open LaplacianGrowth

variable {d : ℕ}

theorem add_smul_eucBasis_apply (x : EucSpace d) (t : ℝ) (i j : Fin d) :
    (x + t • eucBasis d i) j = x j + if j = i then t else 0 := by
  by_cases h : j = i
  · subst h
    simp [eucBasis]
  · simp [eucBasis, h]

theorem floor_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : δ * ⌊t / δ⌋ ≤ t ∧ t < δ * ⌊t / δ⌋ + δ := by
  have h := frac_mem δ t hδ
  have ht := t_eq δ t hδ
  constructor <;> nlinarith

/-- The corners of `x` lie within `δ` of `x` in every coordinate. -/
theorem abs_corner_sub_le {δ : ℝ} (hδ : 0 < δ) (x : EucSpace d) (b : Fin d → Fin 2) (j : Fin d) :
    |corner δ x b j - x j| ≤ δ := by
  have h := floor_bounds hδ (x j)
  have hb : ((b j : ℕ) : ℝ) = 0 ∨ ((b j : ℕ) : ℝ) = 1 := by
    rcases fin2_cases (b j) with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  simp only [corner]
  rw [abs_le]
  rcases hb with hb | hb <;> rw [hb] <;> constructor <;> nlinarith

/-- Along the coordinate `i`: `|𝓜_δ f(x + s'e_i) - 𝓜_δ f(x + se_i)| ≤ L(s' - s)` for `s ≤ s'`, when
`|f(c + δe_i) - f(c)| ≤ Lδ` at every lattice point `c` within `δ` (in each coordinate) of the segment. -/
theorem lip_coord {δ L : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) (x : EucSpace d) (i : Fin d) {s s' : ℝ}
    (hss : s ≤ s')
    (hf : ∀ c ∈ latticeDelta d δ, (∃ t ∈ Set.Icc s s', ∀ j, |c j - (x + t • eucBasis d i) j| ≤ δ) →
      |f (c + δ • eucBasis d i) - f c| ≤ L * δ) :
    |mInterp d δ f (x + s' • eucBasis d i) - mInterp d δ f (x + s • eucBasis d i)| ≤ L * (s' - s) := by
  have hline : ∀ t : ℝ, mInterp d δ f (x + t • eucBasis d i) = interp1 δ (slice δ f x i) (x i + t) := by
    intro t
    have hy : ∀ j, j ≠ i → (x + t • eucBasis d i) j = x j := fun j hj => by
      rw [add_smul_eucBasis_apply, if_neg hj, add_zero]
    rw [mInterp_line δ f x _ i hy, add_smul_eucBasis_apply, if_pos rfl]
    rfl
  rw [hline, hline]
  set a := x i + s
  set b := x i + s'
  have hab : a ≤ b := by linarith
  have hfl : ⌊a / δ⌋ ≤ ⌊b / δ⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab hδ.le)
  have hba : b - a = s' - s := by ring
  rw [← hba]
  refine lip_1d hδ _ (⌊b / δ⌋ - ⌊a / δ⌋).toNat a b hab (by omega) fun m hm hm' => ?_
  refine abs_slice_succ_sub_le hδ f x i m fun β hβ => hf _ (cornerAt_mem δ x i m β) ?_
  have ha := floor_bounds hδ a
  have hb := floor_bounds hδ b
  have hmR : (⌊a / δ⌋ : ℝ) ≤ m := by exact_mod_cast hm
  have hmR' : (m : ℝ) ≤ ⌊b / δ⌋ := by exact_mod_cast hm'
  refine ⟨max s (δ * m - x i), ⟨le_max_left _ _, max_le hss (by nlinarith)⟩, fun j => ?_⟩
  rw [add_smul_eucBasis_apply]
  by_cases hj : j = i
  · subst hj
    simp only [cornerAt, ↓reduceIte]
    have ha' : a = x j + s := rfl
    have hm1 : δ * ⌊a / δ⌋ ≤ δ * m := mul_le_mul_of_nonneg_left hmR hδ.le
    rw [abs_le]
    rcases le_total s (δ * m - x j) with h | h
    · rw [max_eq_right h]
      constructor <;> linarith
    · rw [max_eq_left h]
      constructor <;> linarith [ha.2]
  · simp only [if_neg hj, add_zero]
    have h := abs_corner_sub_le hδ x β j
    simpa [corner, cornerAt, hj] using h

/-- Two points whose coordinate differences from `x` are dominated by those of `y` are no farther from `x`. -/
theorem dist_le_of_abs_le {p x y : EucSpace d} (h : ∀ j, |p j - x j| ≤ |y j - x j|) : dist p x ≤ dist y x := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  exact sq_le_sq.2 (by rw [abs_abs, abs_abs]; exact h j)

/-- One coordinate at a time: `|𝓜_δ f(y) - 𝓜_δ f(x)| ≤ L ∑_j |y_j - x_j|`, when the lattice differences are at most
`Lδ` at the lattice points within `δ` (in each coordinate) of a set `V` that contains every point whose coordinate
differences from `x` are dominated by those of `y`. -/
theorem abs_mInterp_sub_le_sum {δ L : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) {x y : EucSpace d}
    {V : Set (EucSpace d)} (hV : ∀ p : EucSpace d, (∀ j, |p j - x j| ≤ |y j - x j|) → p ∈ V)
    (hf : ∀ c ∈ latticeDelta d δ, ∀ i, (∃ p ∈ V, ∀ j, |c j - p j| ≤ δ) →
      |f (c + δ • eucBasis d i) - f c| ≤ L * δ) :
    |mInterp d δ f y - mInterp d δ f x| ≤ L * ∑ j, |y j - x j| := by
  classical
  let z : Finset (Fin d) → EucSpace d := fun S => WithLp.toLp 2 fun j => if j ∈ S then y j else x j
  have hzx : z ∅ = x := by ext j; simp [z]
  have hzy : z univ = y := by ext j; simp [z]
  have key : ∀ S : Finset (Fin d), |mInterp d δ f (z S) - mInterp d δ f x| ≤ L * ∑ j ∈ S, |y j - x j| := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [hzx, sub_self, abs_zero, Finset.sum_empty, mul_zero]
    | insert i S hi ih =>
      have hz : z (insert i S) = z S + (y i - x i) • eucBasis d i := by
        ext j
        rw [add_smul_eucBasis_apply]
        by_cases hj : j = i
        · subst hj
          simp [z, hi]
        · simp [z, hj]
      have hpt : ∀ t : ℝ, |t| ≤ |y i - x i| → z S + t • eucBasis d i ∈ V := by
        intro t ht
        refine hV _ fun j => ?_
        rw [add_smul_eucBasis_apply]
        by_cases hj : j = i
        · subst hj
          simpa [z, hi] using ht
        · by_cases hjS : j ∈ S
          · simp [z, hj, hjS]
          · simp [z, hj, hjS]
      have hstep : |mInterp d δ f (z (insert i S)) - mInterp d δ f (z S)| ≤ L * |y i - x i| := by
        rw [hz]
        have hf' : ∀ s s' : ℝ, s ≤ s' → |s| ≤ |y i - x i| → |s'| ≤ |y i - x i| →
            ∀ c ∈ latticeDelta d δ, (∃ t ∈ Set.Icc s s', ∀ j, |c j - (z S + t • eucBasis d i) j| ≤ δ) →
              |f (c + δ • eucBasis d i) - f c| ≤ L * δ := by
          rintro s s' - hs hs' c hc ⟨t, ht, htc⟩
          refine hf c hc i ⟨_, hpt t ?_, htc⟩
          rcases abs_le.1 hs with ⟨h1, -⟩
          rcases abs_le.1 hs' with ⟨-, h2⟩
          exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rcases le_total 0 (y i - x i) with hpos | hneg
        · have h := lip_coord hδ f (z S) i hpos (hf' 0 _ hpos (by simp [abs_nonneg]) le_rfl)
          rw [abs_of_nonneg hpos]
          simpa only [zero_smul, add_zero, sub_zero] using h
        · have h := lip_coord hδ f (z S) i hneg (hf' _ 0 hneg le_rfl (by simp [abs_nonneg]))
          rw [abs_of_nonpos hneg, abs_sub_comm]
          simpa only [zero_smul, add_zero, zero_sub] using h
      rw [Finset.sum_insert hi, mul_add]
      calc |mInterp d δ f (z (insert i S)) - mInterp d δ f x|
          ≤ |mInterp d δ f (z (insert i S)) - mInterp d δ f (z S)| + |mInterp d δ f (z S) - mInterp d δ f x| :=
            abs_sub_le _ _ _
        _ ≤ L * |y i - x i| + L * ∑ j ∈ S, |y j - x j| := add_le_add hstep ih
  simpa [hzy] using key univ

/-- Line 2533, "the interpolations are Lipschitz on `K`, uniformly in `n`": on `U`,
`|𝓜_δ f(x) - 𝓜_δ f(y)| ≤ max(dL, 2M/r) |x - y|`, when the lattice differences of `f` are at most `Lδ` at the lattice
points within `δ` (in each coordinate) of `cthickening r U`, and `|f| ≤ M` at the lattice points within `δ` of `U`. -/
theorem abs_mInterp_sub_le {δ L M r : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : 0 < r) (f : EucSpace d → ℝ)
    {U : Set (EucSpace d)}
    (hf : ∀ c ∈ latticeDelta d δ, ∀ i, (∃ p ∈ cthickening r U, ∀ j, |c j - p j| ≤ δ) →
      |f (c + δ • eucBasis d i) - f c| ≤ L * δ)
    (hb : ∀ c ∈ latticeDelta d δ, (∃ p ∈ U, ∀ j, |c j - p j| ≤ δ) → |f c| ≤ M) {x y : EucSpace d}
    (hx : x ∈ U) (hy : y ∈ U) :
    |mInterp d δ f x - mInterp d δ f y| ≤ max (d * L) (2 * M / r) * dist x y := by
  have hbd : ∀ z ∈ U, |mInterp d δ f z| ≤ M := fun z hz =>
    abs_mInterp_le hδ fun β => hb _ (fun j => ⟨⌊z j / δ⌋ + (β j : ℕ), by simp [corner]; ring⟩)
      ⟨z, hz, abs_corner_sub_le hδ z β⟩
  rcases le_or_gt (dist x y) r with hxy | hxy
  · have hV : ∀ p : EucSpace d, (∀ j, |p j - x j| ≤ |y j - x j|) → p ∈ cthickening r U := fun p hp =>
      mem_cthickening_of_dist_le p x r U hx ((dist_le_of_abs_le hp).trans (by rwa [dist_comm]))
    have h := abs_mInterp_sub_le_sum hδ f hV hf
    have hsum : ∑ j, |y j - x j| ≤ d * dist x y := by
      calc ∑ j, |y j - x j| ≤ ∑ _j : Fin d, dist x y := Finset.sum_le_sum fun j _ => by
            rw [← Real.dist_eq, dist_comm]
            exact PiLp.dist_apply_le x y j
        _ = d * dist x y := by simp
    rw [abs_sub_comm]
    calc |mInterp d δ f y - mInterp d δ f x| ≤ L * ∑ j, |y j - x j| := h
      _ ≤ L * (d * dist x y) := mul_le_mul_of_nonneg_left hsum hL
      _ = (d * L) * dist x y := by ring
      _ ≤ max (d * L) (2 * M / r) * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · calc |mInterp d δ f x - mInterp d δ f y| ≤ |mInterp d δ f x| + |mInterp d δ f y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbd x hx) (hbd y hy)
      _ = 2 * M / r * r := by field_simp; ring
      _ ≤ 2 * M / r * dist x y := mul_le_mul_of_nonneg_left hxy.le (by positivity)
      _ ≤ max (d * L) (2 * M / r) * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end LaplacianGrowth.CompactnessInterp
