import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# Superharmonic functions in one dimension lie above their chords

For Exercise `x.uniform-local-averages` (b), `d = 1`, of `chapter-continuous-potential-theory.tex` (book pin `65beea4`,
chapter line 2553; solution in `chapter-solutions.tex`, lines 902-912): "`u` is continuous by the proof of Exercise
`x.superharmonicinonedimension`, which works on every interval contained in `Ω`". This file has the first step of that
proof (solution of `x.superharmonicinonedimension`, lines 1251-1257): for `a < b` and `ℓ` affine with `ℓ(a) ≤ u(a)`,
`ℓ(b) ≤ u(b)`, Lemma `l.minimumprinciple` (b) gives `u ≥ ℓ` on `[a, b]`; thus `u` lies above its chords. The interval
`[a, b]` is a closed ball of `ℝ¹ = EucSpace 1`, and points are written `line t`, `t ∈ ℝ`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

/-! ### Coordinates on `ℝ¹` -/

/-- The point of `ℝ¹` with coordinate `t`. -/
noncomputable def line (t : ℝ) : EucSpace 1 := EuclideanSpace.single 0 t

theorem line_apply (t : ℝ) : line t 0 = t := by
  simp [line]

theorem line_coord (x : EucSpace 1) : line (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0, line_apply]

theorem norm_eq_abs_coord (x : EucSpace 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

theorem dist_eq_abs_coord (x y : EucSpace 1) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, norm_eq_abs_coord, PiLp.sub_apply]

/-! ### Affine functions are harmonic -/

/-- An affine function of `ℝ¹` is harmonic (`l.linearquadratic` (a), `setAverage_ball_linear`, and the average of a
constant). -/
theorem isMVHarmonicOn_affine (α β : ℝ) :
    IsMVHarmonicOn (univ : Set (EucSpace 1)) (fun x => α + β * x 0) := by
  have hc : Continuous fun x : EucSpace 1 => α + β * x 0 := by fun_prop
  refine fun x _ => ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hc x 1,
    fun y r hr _ => ?_⟩
  have h1 := setAverage_ball_linear (d := 1) le_rfl (fun _ => (1 : ℝ)) y hr
  simp only [Fin.sum_univ_one, one_mul] at h1
  have hpos : 0 < volume.real (ball y r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul] at h1
  rw [setAverage_eq, smul_eq_mul,
    integral_add (integrableOn_ball_of_continuous (continuous_const (y := α)) y r)
      (integrableOn_ball_of_continuous (by fun_prop : Continuous fun z : EucSpace 1 => β * z 0) y r),
    setIntegral_const, integral_const_mul, smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
    mul_left_comm, h1]

/-! ### Chords -/

variable {Ω : Set (EucSpace 1)} {u : EucSpace 1 → EReal}

/-- Solution of `x.superharmonicinonedimension`, lines 1251-1255: "let `ℓ` be affine with `ℓ(a) ≤ u(a)` and
`ℓ(b) ≤ u(b)`. The restriction of `u` to `[a, b]` is lower semicontinuous on `[a, b]` and superharmonic in `(a, b)`,
so by Lemma `l.minimumprinciple` (b) we have `u ≥ ℓ` on `[a, b]`". Here `[a, b]` is the closed ball `𝔹̄(c, ρ) ⊂ Ω` and
its two end points are the sphere `∂𝔹(c, ρ)`. -/
theorem affine_le_of_le_sphere (hu : IsSuperharmonicOn Ω u) (hlsc : LowerSemicontinuousOn u Ω) {c : EucSpace 1}
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ Ω) (α β : ℝ)
    (hbd : ∀ x ∈ sphere c ρ, ((α + β * x 0 : ℝ) : EReal) ≤ u x) :
    ∀ x ∈ closedBall c ρ, ((α + β * x 0 : ℝ) : EReal) ≤ u x := by
  have hcl : closure (ball c ρ) = closedBall c ρ := closure_ball c hρ.ne'
  have hfr : frontier (ball c ρ) = sphere c ρ := frontier_ball c hρ.ne'
  have hc : Continuous fun x : EucSpace 1 => α + β * x 0 := by fun_prop
  have h := minimumPrinciple_majorize (d := 1) le_rfl isBounded_ball isOpen_ball (u := u)
    (h := fun x => α + β * x 0)
    (fun x hx => hu.1 x (hsub (by rwa [hcl] at hx)))
    (hlsc.mono (by rw [hcl]; exact hsub))
    (hu.mono (ball_subset_closedBall.trans hsub))
    (fun x _ => isMVHarmonicOn_affine α β x (mem_univ x)) hc.continuousOn
    (fun x hx => hbd x (by rwa [hfr] at hx))
  intro x hx
  exact h x (by rwa [hcl])

/-- Solution of `x.superharmonicinonedimension`, lines 1256-1257: "thus `u` lies above its chords". For two points
`a ≠ b` of an interval `[x₀ - R, x₀ + R]` whose closed ball lies in `Ω`, reals `A ≤ u(a)`, `B ≤ u(b)` and weights
`s, t ≥ 0`, `s + t = 1`: `s A + t B ≤ u(s a + t b)` (`affine_le_of_le_sphere` for the affine function with the values
`A` at `a` and `B` at `b`, on the interval between `a` and `b`). -/
theorem chord_le (hu : IsSuperharmonicOn Ω u) (hlsc : LowerSemicontinuousOn u Ω) {x₀ : EucSpace 1} {R : ℝ}
    (hR : closedBall x₀ R ⊆ Ω) {a b : ℝ} (hab : a ≠ b) (ha : |a - x₀ 0| ≤ R) (hb : |b - x₀ 0| ≤ R) {A B : ℝ}
    (hA : (A : EReal) ≤ u (line a)) (hB : (B : EReal) ≤ u (line b)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : ((s * A + t * B : ℝ) : EReal) ≤ u (line (s * a + t * b)) := by
  obtain rfl : t = 1 - s := by linarith
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  have hρ : 0 < |a - b| / 2 := half_pos (abs_pos.2 hne)
  have hβ : (A - B) / (a - b) * (a - b) = A - B := div_mul_cancel₀ _ hne
  -- the interval between `a` and `b` lies in `[x₀ - R, x₀ + R]`
  have hsub : closedBall (line ((a + b) / 2)) (|a - b| / 2) ⊆ closedBall x₀ R := by
    intro x hx
    rw [mem_closedBall, dist_eq_abs_coord, line_apply] at hx
    rw [mem_closedBall, dist_eq_abs_coord]
    rw [abs_le] at ha hb hx ⊢
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)] at hx
      constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at hx
      constructor <;> linarith
  -- the end points of the interval are `a` and `b`
  have hbd : ∀ x ∈ sphere (line ((a + b) / 2)) (|a - b| / 2),
      (((A - (A - B) / (a - b) * a) + (A - B) / (a - b) * x 0 : ℝ) : EReal) ≤ u x := by
    intro x hx
    rw [mem_sphere, dist_eq_abs_coord, line_apply] at hx
    have h2 : |a - b| / 2 = |(a - b) / 2| := by rw [abs_div, abs_two]
    rw [h2] at hx
    rcases abs_eq_abs.1 hx with h | h
    · have hxa : x 0 = a := by linarith
      have hval : (A - (A - B) / (a - b) * a) + (A - B) / (a - b) * x 0 = A := by rw [hxa]; ring
      rw [hval, ← line_coord x, hxa]
      exact hA
    · have hxb : x 0 = b := by linarith
      have hval : (A - (A - B) / (a - b) * a) + (A - B) / (a - b) * x 0 = B := by
        rw [hxb]
        linear_combination (-1 : ℝ) * hβ
      rw [hval, ← line_coord x, hxb]
      exact hB
  have hmem : line (s * a + (1 - s) * b) ∈ closedBall (line ((a + b) / 2)) (|a - b| / 2) := by
    rw [mem_closedBall, dist_eq_abs_coord, line_apply, line_apply]
    have h3 : s * a + (1 - s) * b - (a + b) / 2 = (s - 1 / 2) * (a - b) := by ring
    rw [h3, abs_mul]
    have h4 : |s - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [abs_nonneg (a - b)]
  have h := affine_le_of_le_sphere hu hlsc hρ (hsub.trans hR) _ _ hbd _ hmem
  have hval : (A - (A - B) / (a - b) * a) + (A - B) / (a - b) * (s * a + (1 - s) * b) = s * A + (1 - s) * B := by
    linear_combination (-(1 - s)) * hβ
  rw [line_apply, hval] at h
  exact h

end LaplacianGrowth.Continuum.ExercisesAverages
