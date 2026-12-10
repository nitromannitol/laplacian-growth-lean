import LaplacianGrowth.Continuum.ExercisesPolynomialParabola

/-!
# `x.growth-rate-in-cylinder`, part (a): the comparison functions `v_T` (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.growth-rate-in-cylinder` (chapter line 2275): `Ω = (-1,1) × (0,∞)`, `u` harmonic in `Ω` with boundary
value `1` on the open bottom edge, `0` on the open vertical edges, and limit superior at most `1` at the two bottom
corners. Part (a): if `u` is bounded above, then `u(x,y) ≤ C e^{-y}` in `Ω`. The proof is the book's
(`chapter-solutions.tex`, lines 368-389; the lines cited below are lines of that file).

* Lines 369-376 (`M = max{sup_Ω u, 0}` and `v_T(x,y) = (cos x/cos 1) e^{-y} + M y/T` on `(-1,1) × (0,T)`): `vT`,
  `rect`.
* Line 377 ("this function is harmonic"): `iteratedDeriv_two_line`, `purePartial_vT`, `euclLaplacian_vT`,
  `isMVHarmonicOn_vT`. FILL: the second derivatives of `v_T` along the coordinate lines, and the passage from
  `Δ v_T = 0` to `d.harmonic` by the remark of line 375 of the chapter (`isMVHarmonicOn_iff_isHarmonicR`).
* Lines 377-379 ("and at least `u` on the bottom, vertical and top edges; at the two bottom corners the assumed limit
  superior of `u` is at most `1`, which is the limiting value of `v_T`"): `one_le_vT_bottom`, `vT_nonneg`,
  `le_vT_top`, `exists_bound_at_frontier`. FILL: the points of the boundary of the rectangle are on the bottom edge
  (corners included), on the vertical edges, or on the open top edge (`mem_closure_rect`).
* Lines 379-380 ("so by Corollary `c.unboundedsupermajorize`, `u ≤ v_T` in the rectangle"): `le_vT_of_mem_rect`, by
  the library's `unboundedSupermajorize`. FILL: the hypothesis of the corollary along a sequence converging to a
  boundary point (`eventually_le_add`); no sequence in the rectangle tends to `∞`; `u` is continuous in `Ω`.
* Lines 380-389 ("since `v_T(x,y) → (cos x/cos 1) e^{-y}` as `T → ∞`, we conclude that
  `u(x,y) ≤ (cos x/cos 1) e^{-y} ≤ (1/cos 1) e^{-y}`"): `le_exp_of_bounded`.
-/

open Filter Topology

namespace LaplacianGrowth.Continuum.Cylinder

open LaplacianGrowth LaplacianGrowth.Continuum

/-- The half-strip `Ω = (-1,1) × (0,∞)` of the exercise. -/
def cyl : Set (EucSpace 2) := {p | |p 0| < 1 ∧ 0 < p 1}

/-- The rectangle `(-1,1) × (0,T)` (line 374). -/
def rect (T : ℝ) : Set (EucSpace 2) := {p | |p 0| < 1 ∧ 0 < p 1 ∧ p 1 < T}

theorem continuous_abs_coord : Continuous fun p : EucSpace 2 => |p 0| := (Continuum.MuHarmonic.continuous_coord 0).abs

theorem isOpen_cyl : IsOpen cyl := by
  show IsOpen ({p : EucSpace 2 | |p 0| < 1} ∩ {p : EucSpace 2 | 0 < p 1})
  exact (isOpen_lt continuous_abs_coord continuous_const).inter
    (isOpen_lt continuous_const (Continuum.MuHarmonic.continuous_coord 1))

theorem isOpen_rect (T : ℝ) : IsOpen (rect T) := by
  show IsOpen ({p : EucSpace 2 | |p 0| < 1} ∩ ({p : EucSpace 2 | 0 < p 1} ∩ {p : EucSpace 2 | p 1 < T}))
  exact (isOpen_lt continuous_abs_coord continuous_const).inter
    ((isOpen_lt continuous_const (Continuum.MuHarmonic.continuous_coord 1)).inter
      (isOpen_lt (Continuum.MuHarmonic.continuous_coord 1) continuous_const))

theorem rect_subset_cyl (T : ℝ) : rect T ⊆ cyl := fun _ hp => ⟨hp.1, hp.2.1⟩

/-- FILL (lines 377-379): on the closure of the rectangle, `|x| ≤ 1` and `0 ≤ y ≤ T`. -/
theorem mem_closure_rect {T : ℝ} {y : EucSpace 2} (hy : y ∈ closure (rect T)) :
    |y 0| ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ T := by
  have h1 : Continuous fun p : EucSpace 2 => p 1 := Continuum.MuHarmonic.continuous_coord 1
  have a : |y 0| ≤ 1 :=
    closure_lt_subset_le continuous_abs_coord (continuous_const : Continuous fun _ : EucSpace 2 => (1 : ℝ))
      (closure_mono (fun p (hp : p ∈ rect T) => hp.1) hy)
  have b : 0 ≤ y 1 :=
    closure_lt_subset_le (continuous_const : Continuous fun _ : EucSpace 2 => (0 : ℝ)) h1
      (closure_mono (fun p (hp : p ∈ rect T) => hp.2.1) hy)
  have c : y 1 ≤ T :=
    closure_lt_subset_le h1 (continuous_const : Continuous fun _ : EucSpace 2 => T)
      (closure_mono (fun p (hp : p ∈ rect T) => hp.2.2) hy)
  exact ⟨a, b, c⟩

/-! ### The function `v_T` -/

/-- Lines 371-374: `v_T(x,y) = (cos x/cos 1) e^{-y} + M y/T`. -/
noncomputable def vT (M T : ℝ) (p : EucSpace 2) : ℝ :=
  Real.cos (p 0) / Real.cos 1 * Real.exp (-(p 1)) + M * p 1 / T

theorem contDiff_vT (M T : ℝ) : ContDiff ℝ 2 (vT M T) := by
  have h0 : ContDiff ℝ 2 fun p : EucSpace 2 => p 0 := (EuclideanSpace.proj 0 : EucSpace 2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 fun p : EucSpace 2 => p 1 := (EuclideanSpace.proj 1 : EucSpace 2 →L[ℝ] ℝ).contDiff
  exact ((h0.cos.div_const _).mul h1.neg.exp).add ((contDiff_const.mul h1).div_const _)

/-- FILL (line 377): the second derivative at `s = 0` of `s ↦ (cos(a + sα)/c) e^{-(b + sβ)} + M (b + sβ)/T` (the
function `v_T` along a line). -/
theorem iteratedDeriv_two_line (c a b M T α β : ℝ) :
    iteratedDeriv 2
        (fun s : ℝ => Real.cos (a + s * α) / c * Real.exp (-(b + s * β)) + M * (b + s * β) / T) 0 =
      Real.exp (-b) / c * (Real.cos a * (β ^ 2 - α ^ 2) + 2 * Real.sin a * (α * β)) := by
  have hA : ∀ s : ℝ, HasDerivAt (fun s : ℝ => a + s * α) α s := fun s =>
    (((hasDerivAt_id' s).mul_const α).const_add a).congr_deriv (by ring)
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(b + s * β)) (-β) s := fun s =>
    ((((hasDerivAt_id' s).mul_const β).const_add b).neg).congr_deriv (by ring)
  have hC : ∀ s : ℝ, HasDerivAt (fun s : ℝ => M * (b + s * β) / T) (M * β / T) s := fun s =>
    (((((hasDerivAt_id' s).mul_const β).const_add b).const_mul M).div_const T).congr_deriv (by ring)
  have h1 : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Real.cos (a + s * α) / c * Real.exp (-(b + s * β)) + M * (b + s * β) / T)
      (-Real.sin (a + s * α) * α / c * Real.exp (-(b + s * β)) +
          Real.cos (a + s * α) / c * (Real.exp (-(b + s * β)) * -β) + M * β / T) s := fun s =>
    (((hA s).cos.div_const c).mul (hB s).exp).add (hC s)
  have h2 : HasDerivAt
      (fun s : ℝ => -Real.sin (a + s * α) * α / c * Real.exp (-(b + s * β)) +
          Real.cos (a + s * α) / c * (Real.exp (-(b + s * β)) * -β) + M * β / T)
      (-(Real.cos (a + 0 * α) * α) * α / c * Real.exp (-(b + 0 * β)) +
          -Real.sin (a + 0 * α) * α / c * (Real.exp (-(b + 0 * β)) * -β) +
        (-Real.sin (a + 0 * α) * α / c * (Real.exp (-(b + 0 * β)) * -β) +
          Real.cos (a + 0 * α) / c * (Real.exp (-(b + 0 * β)) * -β * -β))) 0 :=
    (((((hA 0).sin.neg.mul_const α).div_const c).mul (hB 0).exp).add
      (((hA 0).cos.div_const c).mul ((hB 0).exp.mul_const (-β)))).add_const (M * β / T)
  rw [Parabola.iteratedDeriv_two_of_hasDerivAt h1 h2]
  simp only [zero_mul, add_zero]
  ring

/-- Line 377: the pure second partial derivatives of `v_T`. In the direction `𝐞_i` the coordinate `x` moves at speed
`δ_{i,0}` and `y` at speed `δ_{i,1}`. -/
theorem purePartial_vT (M T : ℝ) (z : EucSpace 2) (i : Fin 2) :
    purePartial 2 2 (vT M T) i z =
      Real.exp (-(z 1)) / Real.cos 1 *
        (Real.cos (z 0) *
            ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1 ^ 2 - (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 ^ 2) +
          2 * Real.sin (z 0) * ((Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1)) := by
  have hco : ∀ (j : Fin 2) (s : ℝ),
      (z + s • eucBasis 2 i) j = z j + s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j := by
    intro j s
    simp [eucBasis, PiLp.single_apply, Pi.single_apply]
  have hl := Taylor.iteratedDeriv_line (f := vT M T) (Ω := Set.univ) isOpen_univ (k := 2)
    (by exact_mod_cast (contDiff_vT M T).contDiffOn) z (eucBasis 2 i) 2 le_rfl 0 (Set.mem_univ _)
  rw [zero_smul, add_zero] at hl
  unfold purePartial
  rw [← hl]
  have hfun : (fun s : ℝ => vT M T (z + s • eucBasis 2 i)) = fun s : ℝ =>
      Real.cos (z 0 + s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0) / Real.cos 1 *
          Real.exp (-(z 1 + s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1)) +
        M * (z 1 + s * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1) / T := by
    funext s
    simp only [vT, hco]
  rw [hfun, iteratedDeriv_two_line]

/-- Line 377: `Δ v_T = 0` (the second derivatives in `x` and in `y` of `(cos x/cos 1) e^{-y}` cancel, and `M y/T` is
linear). -/
theorem euclLaplacian_vT (M T : ℝ) (z : EucSpace 2) : euclLaplacian 2 (vT M T) z = 0 := by
  have h00 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 := Pi.single_eq_same _ _
  have h01 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
  have h10 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  have h11 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := Pi.single_eq_same _ _
  rw [Taylor.euclLaplacian_eq, Fin.sum_univ_two, purePartial_vT, purePartial_vT, h00, h01, h10, h11]
  ring

/-- Line 377: `v_T` is harmonic (`d.harmonic`) in every open set. FILL: from `Δ v_T = 0` by the remark of line 375 of
the chapter (`isMVHarmonicOn_iff_isHarmonicR`). -/
theorem isMVHarmonicOn_vT (M T : ℝ) {Ω : Set (EucSpace 2)} (hΩ : IsOpen Ω) : IsMVHarmonicOn Ω (vT M T) :=
  (isMVHarmonicOn_iff_isHarmonicR one_le_two hΩ).2
    ⟨(contDiff_vT M T).contDiffOn, fun x _ => euclLaplacian_vT M T x⟩

theorem cos_one_le {t : ℝ} (ht : |t| ≤ 1) : Real.cos 1 ≤ Real.cos t := by
  rw [← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) ht

/-- Lines 377-379: `v_T ≥ 1` on the bottom edge, corners included (`cos x ≥ cos 1` for `|x| ≤ 1`). -/
theorem one_le_vT_bottom (M T : ℝ) {y : EucSpace 2} (h0 : |y 0| ≤ 1) (h1 : y 1 = 0) : 1 ≤ vT M T y := by
  unfold vT
  rw [h1, neg_zero, Real.exp_zero, mul_one, mul_zero, zero_div, add_zero, le_div_iff₀ Real.cos_one_pos, one_mul]
  exact cos_one_le h0

/-- Line 377: `v_T ≥ 0` on the closed rectangle; in particular on the vertical edges. -/
theorem vT_nonneg {M T : ℝ} (hT : 0 < T) (hM : 0 ≤ M) {y : EucSpace 2} (h0 : |y 0| ≤ 1) (h1 : 0 ≤ y 1) :
    0 ≤ vT M T y :=
  add_nonneg
    (mul_nonneg (div_nonneg (Real.cos_one_pos.le.trans (cos_one_le h0)) Real.cos_one_pos.le) (Real.exp_pos _).le)
    (div_nonneg (mul_nonneg hM h1) hT.le)

/-- Line 377: `v_T ≥ M` on the top edge. -/
theorem le_vT_top {M T : ℝ} (hT : 0 < T) {y : EucSpace 2} (h0 : |y 0| ≤ 1) (h1 : y 1 = T) : M ≤ vT M T y := by
  unfold vT
  rw [h1, mul_div_assoc, div_self hT.ne', mul_one]
  exact le_add_of_nonneg_left
    (mul_nonneg (div_nonneg (Real.cos_one_pos.le.trans (cos_one_le h0)) Real.cos_one_pos.le) (Real.exp_pos _).le)

/-! ### The comparison in the rectangle -/

/-- Lines 377-379: at each point `y` of the boundary of the rectangle there is `c ≤ v_T(y)` with
`limsup u ≤ c` at `y`: `c = 1` on the bottom edge (the boundary value of `u`, and at the corners the assumed limit
superior), `c = 0` on the vertical edges, `c = M` on the open top edge, which is in `Ω`. -/
theorem exists_bound_at_frontier {u : EucSpace 2 → ℝ} {M T : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hbot : ∀ q : EucSpace 2, |q 0| < 1 → q 1 = 0 → Tendsto u (𝓝[cyl] q) (𝓝 1))
    (hside : ∀ q : EucSpace 2, |q 0| = 1 → 0 < q 1 → Tendsto u (𝓝[cyl] q) (𝓝 0))
    (hcor : ∀ q : EucSpace 2, |q 0| = 1 → q 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[cyl] q, u p < 1 + ε)
    (huM : ∀ p ∈ cyl, u p ≤ M) {y : EucSpace 2} (hy : y ∈ frontier (rect T)) :
    ∃ c : ℝ, c ≤ vT M T y ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[cyl] y, u p < c + ε := by
  rw [(isOpen_rect T).frontier_eq] at hy
  obtain ⟨h0, h1, h2⟩ := mem_closure_rect hy.1
  rcases h1.eq_or_lt with h1 | h1
  · rcases h0.eq_or_lt with h0' | h0'
    · exact ⟨1, one_le_vT_bottom M T h0 h1.symm, hcor y h0' h1.symm⟩
    · exact ⟨1, one_le_vT_bottom M T h0 h1.symm, fun ε hε =>
        (hbot y h0' h1.symm).eventually (gt_mem_nhds (by linarith))⟩
  · rcases h0.eq_or_lt with h0' | h0'
    · exact ⟨0, vT_nonneg hT hM h0 h1.le, fun ε hε =>
        (hside y h0' h1).eventually (gt_mem_nhds (by linarith))⟩
    · have hyT : y 1 = T :=
        le_antisymm h2 (not_lt.1 fun hlt => hy.2 (show |y 0| < 1 ∧ 0 < y 1 ∧ y 1 < T from ⟨h0', h1, hlt⟩))
      exact ⟨M, le_vT_top hT h0 hyT, fun ε hε =>
        eventually_nhdsWithin_of_forall fun p hp => by linarith [huM p hp]⟩

/-- FILL (lines 379-380, the hypothesis of `c.unboundedsupermajorize`): if `x_n → y` in `Ω`, `limsup u ≤ c` at `y`
and `c ≤ v(y)` with `v` continuous, then `u(x_n) ≤ v(x_n) + ε` eventually. -/
theorem eventually_le_add {u v : EucSpace 2 → ℝ} (hv : Continuous v) {x : ℕ → EucSpace 2} {y : EucSpace 2}
    (hx : ∀ n, x n ∈ cyl) (hxy : Tendsto x atTop (𝓝 y)) {c : ℝ} (hc : c ≤ v y)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[cyl] y, u p < c + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, u (x n) ≤ v (x n) + ε := by
  have hxw : Tendsto x atTop (𝓝[cyl] y) := tendsto_nhdsWithin_iff.2 ⟨hxy, Eventually.of_forall hx⟩
  have h1 : ∀ᶠ n in atTop, u (x n) < c + ε / 2 := hxw.eventually (hu (ε / 2) (half_pos hε))
  have h2 : ∀ᶠ n in atTop, v y - ε / 2 < v (x n) :=
    ((hv.tendsto y).comp hxy).eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2] with n a b
  linarith

/-- FILL (lines 379-380): no sequence in the rectangle tends to `∞`. -/
theorem not_tendsto_cobounded {T : ℝ} (hT : 0 < T) {x : ℕ → EucSpace 2} (hx : ∀ n, x n ∈ rect T) :
    ¬ Tendsto x atTop (Bornology.cobounded (EucSpace 2)) := by
  intro hinf
  rw [← tendsto_norm_atTop_iff_cobounded] at hinf
  obtain ⟨n, hn⟩ := (hinf.eventually (eventually_ge_atTop (T + 2))).exists
  have hp : |x n 0| < 1 ∧ 0 < x n 1 ∧ x n 1 < T := hx n
  have hsq := EuclideanSpace.real_norm_sq_eq (x n)
  rw [Fin.sum_univ_two] at hsq
  have h0 := abs_lt.1 hp.1
  have h3 : (T + 2) ^ 2 ≤ ‖x n‖ ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
  have h4 := mul_pos (show (0 : ℝ) < 1 - x n 0 by linarith [h0.2]) (show (0 : ℝ) < 1 + x n 0 by linarith [h0.1])
  have h5 := mul_pos (sub_pos.2 hp.2.2) (add_pos hT hp.2.1)
  nlinarith

/-- Lines 377-380: `u ≤ v_T` in the rectangle `(-1,1) × (0,T)`, by `c.unboundedsupermajorize` for the harmonic `v_T`
and `u`, where `u ≤ M` in `Ω` and `M ≥ 0`. FILL: `u` is continuous in `Ω` (the remark of line 375 of the chapter). -/
theorem le_vT_of_mem_rect {u : EucSpace 2 → ℝ} {M T : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hu : IsMVHarmonicOn cyl u)
    (hbot : ∀ q : EucSpace 2, |q 0| < 1 → q 1 = 0 → Tendsto u (𝓝[cyl] q) (𝓝 1))
    (hside : ∀ q : EucSpace 2, |q 0| = 1 → 0 < q 1 → Tendsto u (𝓝[cyl] q) (𝓝 0))
    (hcor : ∀ q : EucSpace 2, |q 0| = 1 → q 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[cyl] q, u p < 1 + ε)
    (huM : ∀ p ∈ cyl, u p ≤ M) : ∀ p ∈ rect T, u p ≤ vT M T p := by
  have hsub := rect_subset_cyl T
  have hopen := isOpen_rect T
  have huc : ContinuousOn u cyl :=
    ((isMVHarmonicOn_iff_isHarmonicR one_le_two isOpen_cyl).1 hu).1.continuousOn
  have hvc : Continuous (vT M T) := (contDiff_vT M T).continuous
  have hur : IsMVHarmonicOn (rect T) u := fun p hp => hu p (hsub hp)
  have e : (fun p : EucSpace 2 => -((u p : ℝ) : EReal)) = fun p => ((-u p : ℝ) : EReal) :=
    funext fun p => (EReal.coe_neg (u p)).symm
  have hsubh : IsSubharmonicOn (rect T) (fun p => ((u p : ℝ) : EReal)) := by
    show IsSuperharmonicOn (rect T) (fun p : EucSpace 2 => -((u p : ℝ) : EReal))
    rw [e]
    exact hur.neg.isSuperharmonicOn
  have hbd : ∀ x : ℕ → EucSpace 2, (∀ n, x n ∈ rect T) →
      ((∃ y ∈ frontier (rect T), Tendsto x atTop (𝓝 y)) ∨
        Tendsto x atTop (Bornology.cobounded (EucSpace 2))) →
      0 ≤ liminf (fun n => ((vT M T (x n) : ℝ) : EReal) - ((u (x n) : ℝ) : EReal)) atTop := by
    intro x hx hlim
    rcases hlim with ⟨y, hy, hxy⟩ | hinf
    · obtain ⟨c, hc, hcu⟩ := exists_bound_at_frontier hT hM hbot hside hcor huM hy
      by_contra hneg
      obtain ⟨a, hla, ha0⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hneg)
      have ha : a < 0 := by exact_mod_cast ha0
      have hev := eventually_le_add hvc (fun n => hsub (hx n)) hxy hc hcu (neg_pos.2 ha)
      have hle : (a : EReal) ≤
          liminf (fun n => ((vT M T (x n) : ℝ) : EReal) - ((u (x n) : ℝ) : EReal)) atTop := by
        refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn => ?_)
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      exact absurd hla (not_lt.2 hle)
    · exact absurd hinf (not_tendsto_cobounded hT hx)
  intro p hp
  exact EReal.coe_le_coe_iff.1
    (unboundedSupermajorize one_le_two hopen (u := fun p => ((vT M T p : ℝ) : EReal))
      (h := fun p => ((u p : ℝ) : EReal)) (isMVHarmonicOn_vT M T hopen).isSuperharmonicOn
      ((continuous_coe_real_ereal.comp hvc).continuousOn.lowerSemicontinuousOn) hsubh
      ((continuous_coe_real_ereal.comp_continuousOn (huc.mono hsub)).upperSemicontinuousOn) hbd p hp)

/-- `x.growth-rate-in-cylinder` (a) (lines 368-389): if `u` is harmonic in `Ω = (-1,1) × (0,∞)` and bounded above,
with boundary value `1` on the open bottom edge, `0` on the open vertical edges and limit superior at most `1` at the
two bottom corners, then `u(x,y) ≤ (1/cos 1) e^{-y}` in `Ω`. With `M = max{sup_Ω u, 0}`, `u ≤ v_T` in the rectangle
`(-1,1) × (0,T)` for every `T > y`; `T → ∞` gives `u(x,y) ≤ (cos x/cos 1) e^{-y} ≤ (1/cos 1) e^{-y}`. -/
theorem le_exp_of_bounded {u : EucSpace 2 → ℝ} (hu : IsMVHarmonicOn cyl u)
    (hbot : ∀ q : EucSpace 2, |q 0| < 1 → q 1 = 0 → Tendsto u (𝓝[cyl] q) (𝓝 1))
    (hside : ∀ q : EucSpace 2, |q 0| = 1 → 0 < q 1 → Tendsto u (𝓝[cyl] q) (𝓝 0))
    (hcor : ∀ q : EucSpace 2, |q 0| = 1 → q 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[cyl] q, u p < 1 + ε)
    (hB : ∃ B : ℝ, ∀ p ∈ cyl, u p ≤ B) : ∀ p ∈ cyl, u p ≤ 1 / Real.cos 1 * Real.exp (-(p 1)) := by
  obtain ⟨B, hB⟩ := hB
  have hbdd : BddAbove (u '' cyl) := ⟨B, by
    rintro _ ⟨p, hp, rfl⟩
    exact hB p hp⟩
  have hM : (0 : ℝ) ≤ max (sSup (u '' cyl)) 0 := le_max_right _ _
  have huM : ∀ p ∈ cyl, u p ≤ max (sSup (u '' cyl)) 0 := fun p hp =>
    (le_csSup hbdd (Set.mem_image_of_mem u hp)).trans (le_max_left _ _)
  intro p hp
  have hlim : Tendsto
      (fun T : ℝ => Real.cos (p 0) / Real.cos 1 * Real.exp (-(p 1)) + max (sSup (u '' cyl)) 0 * p 1 / T) atTop
      (𝓝 (Real.cos (p 0) / Real.cos 1 * Real.exp (-(p 1)) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hev : ∀ᶠ T : ℝ in atTop,
      u p ≤ Real.cos (p 0) / Real.cos 1 * Real.exp (-(p 1)) + max (sSup (u '' cyl)) 0 * p 1 / T := by
    filter_upwards [eventually_gt_atTop (p 1)] with T hT
    exact le_vT_of_mem_rect (hp.2.trans hT) hM hu hbot hside hcor huM p ⟨hp.1, hp.2, hT⟩
  have h1 := ge_of_tendsto hlim hev
  rw [add_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [div_eq_mul_one_div (Real.cos (p 0))]
  exact mul_le_of_le_one_left (one_div_pos.2 Real.cos_one_pos).le (Real.cos_le_one _)

end LaplacianGrowth.Continuum.Cylinder
