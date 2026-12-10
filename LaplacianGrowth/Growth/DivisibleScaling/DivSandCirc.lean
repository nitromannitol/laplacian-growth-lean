import LaplacianGrowth.Growth.DivisibleScaling.PointSourceObstacle
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Lattice.Properties
import LaplacianGrowth.Potential.DiscreteHarnackBalls

/-!
# `t.divsandcirc`: the divisible sandpile from a point source is a ball up to a constant

`chapter-divisible-zd-scaling.tex` (pin `65beea4`): statement lines 85-111, proof lines 269-352. Line numbers below are
lines of that file.

* The point source `m δ₀` (lines 63-64, 270-275): it stabilizes and its odometer has finite support
  (`pointSource_divStabilizes`, library form of `l.odom-support` (ii)); the odometer is finite, `σ_∞ ≤ 1`, and `σ_∞ = 1`
  on `{u_∞ > 0}` (`pointSource_odometer_lt_top`, `pointSource_divFinal_le_one`, `pointSource_divFinal_eq_one`, library
  forms of `t.LAP` (ii) and `l.odom-support` (i)); `Δ(u_∞ + γ) = σ_∞ - 1` (`laplacian_odometer_add_obstacle`, lines
  271-274, from `divFinal = σ + Δu_∞` and `Δγ = m δ₀ - 1`).
* Step 1 (lines 277-305): the upper bound `eq:pointsourceupperbound` by the minimum principle applied to `-u_∞ - γ` on
  `A = {u_∞ > 0}` (`add_le_of_harmonic_on_support`, lines 278-287); the lower bound on `𝔹^∙_r` by the minimum principle
  applied to `u_∞ + γ` (`le_of_superharmonic_of_bdry`, lines 288-296); the inner inclusion with `c² > 16dC` (lines
  297-305, in `divsandcirc`).
* Step 2 (lines 318-339): a neighbour maximizing the odometer gains at least `1/(2d)` (`exists_adj_add_le`, lines
  322-328), and the increasing path from `x ∈ D_m ∖ 𝔹^∙_r` to `0` with its first entrance into `𝔹^∙_r`
  (`norm_lt_of_increasing_path`, lines 328-338).
* Step 3 (lines 341-351) and the assembly with `c ≥ 1 + 2dC₁` (lines 338-339): `divsandcirc`, whose conclusion is the
  body of the frozen statement `t_divsandcirc` at `d`.

FILL (marked in the docstrings): `0 ≤ σ_∞` (the codomain `[0, 1]` printed at line 89, which the proof does not discuss):
`σ_∞ = 1` where `u_∞ > 0`, and `σ_∞(x) = σ(x) + ∑_{y∼x} u_∞(y) ≥ 0` where `u_∞(x) = 0`
(`pointSource_divFinal_nonneg`); the width `b = 1` at which `l.pointsourceobstacle` (ii) is applied to `∂𝔹^∙_r` and to the
band `𝔹^∙_{r+1} ∖ 𝔹^∙_r` (lines 288-289, 319-321); the explicit constants (`C = max(C₀, C_b)` for "after increasing
`C`", line 289, `c = max(16d|C| + 1, 1 + 2dC₁)`) and the arithmetic.

Objects: `ℤ^d` is the digraph `zd d`, `Δ` is `(zd d).laplacian`, `u_∞` is `(zd d).divOdometerLim (Pi.single 0 m) v` (read
through `.toReal`, finite here), `σ_∞` is `(zd d).divFinal (Pi.single 0 m) v`, `D_m = {σ_∞ = 1}`, `r` is
`pointSourceRadius d m`, `γ` is `pointSourceObstacle d m`, `γ_r` is `pointSourceReference d m`, `𝔹^∙_ρ` is `zdBall d ρ`, and
`∂` is `(zd d).outerBoundary`.
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling

open Digraph

variable {d : ℕ}

/-! ### The point source `m δ₀` (lines 63-64, 270-275) -/

/-- Lines 63-64 and 270: `m δ₀` has finite support, so by `l.odom-support` (ii) (library form
`divStabilizes_of_finite_support`) the divisible sandpile from it stabilizes and its odometer has finite support. -/
theorem pointSource_divStabilizes (hd : 1 ≤ d) (m : ℝ) :
    (zd d).DivStabilizes (Pi.single 0 m) ∧
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x}.Finite := by
  haveI := zd_infinite d hd
  exact (zd d).divStabilizes_of_finite_support (zd_isSimple d) (zd_isSymmetric d) (zd_isStronglyConnected d)
    (Pi.single 0 m) ((Set.finite_singleton 0).subset Pi.support_single_subset)

/-- The odometer `u_∞` of `m δ₀` is finite (the codomain `[0, ∞)` printed at line 89; `t.LAP` (ii), library form
`divOdometerLim_isLeast`). -/
theorem pointSource_odometer_lt_top (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (x : Fin d → ℤ) : (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ :=
  ((zd d).divOdometerLim_isLeast (zd_isSimple d) (fun _ => show 1 ≤ 2 * d by omega) _
    (pointSource_divStabilizes hd m).1 v hv).1 x

/-- `σ_∞ ≤ 1` (`divisible-foundations.tex` lines 119-120; `t.LAP` (ii): `u_∞ ∈ 𝓕_σ`, library form
`divOdometerLim_isLeast`). -/
theorem pointSource_divFinal_le_one (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (x : Fin d → ℤ) : (zd d).divFinal (Pi.single 0 m) v x ≤ 1 :=
  Pi.le_def.1 ((zd d).divOdometerLim_isLeast (zd_isSimple d) (fun _ => show 1 ≤ 2 * d by omega) _
    (pointSource_divStabilizes hd m).1 v hv).2.1.2 x

/-- `{u_∞ > 0} ⊂ D_m`: `σ_∞ = 1` where `u_∞ > 0` (lines 304-305, `l.odom-support` (i), library form
`divFinal_eq_one_of_pos`). -/
theorem pointSource_divFinal_eq_one (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    {x : Fin d → ℤ} (hx : 0 < (zd d).divOdometerLim (Pi.single 0 m) v x) :
    (zd d).divFinal (Pi.single 0 m) v x = 1 :=
  (zd d).divFinal_eq_one_of_pos (zd_isSimple d) (fun _ => show 1 ≤ 2 * d by omega) _
    (pointSource_divStabilizes hd m).1 v hv x hx

/-- FILL (the codomain `[0, 1]` of `σ_∞` printed at line 89): `σ_∞ ≥ 0` for `m ≥ 0`. Where `u_∞ > 0`, `σ_∞ = 1`; where
`u_∞(x) = 0`, `σ_∞(x) = m δ₀(x) + ∑_{y∼x} u_∞(y) ≥ 0`, since `σ_∞ = σ + Δu_∞` (`divisible-foundations.tex` line 228). -/
theorem pointSource_divFinal_nonneg (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (x : Fin d → ℤ) : 0 ≤ (zd d).divFinal (Pi.single 0 m) v x := by
  by_cases h : 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
  · rw [pointSource_divFinal_eq_one hd m hv h]
    exact zero_le_one
  · have h0 : (zd d).divOdometerLim (Pi.single 0 m) v x = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
    have hσ : 0 ≤ (Pi.single 0 m : (Fin d → ℤ) → ℝ) x := by
      rw [Pi.single_apply]
      split_ifs
      exacts [hm, le_rfl]
    simp only [Digraph.divFinal, Pi.add_apply]
    rw [(zd d).laplacian_apply_eq]
    simp only [h0, ENNReal.toReal_zero, mul_zero, sub_zero]
    exact add_nonneg hσ (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)

/-- Lines 271-274: `Δ(u_∞ + γ) = σ_∞ - 1`, from `σ_∞ = m δ₀ + Δu_∞` (`divFinal`) and `Δγ = m δ₀ - 1`
(`laplacian_pointSourceObstacle`, line 121). -/
theorem laplacian_odometer_add_obstacle (hd : 2 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal + pointSourceObstacle d m y) x =
      (zd d).divFinal (Pi.single 0 m) v x - 1 := by
  have hadd : (fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal + pointSourceObstacle d m y) =
      (fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal) + pointSourceObstacle d m := rfl
  rw [hadd, (zd d).laplacian_add, Pi.add_apply, laplacian_pointSourceObstacle hd]
  simp only [Digraph.divFinal, Pi.add_apply, Pi.single_apply]
  split_ifs <;> ring

/-! ### Step 1 (lines 277-305) -/

/-- Step 1, `eq:pointsourceupperbound` (lines 278-287), for a function `u ≥ 0` with finite support `A = {u > 0}` and
`Δ(u + γ) = 0` on `A`: if `γ ≤ K` on `ℤ^d`, then `u + γ ≤ K` on `ℤ^d`. Off `A` the odometer vanishes (lines 279-280);
on `A` (then nonempty, line 280) the minimum principle (`l.discreteMP`, library form `zd_discreteMP`) applied to
`-u - γ` gives `y ∈ ∂A` with `u(x) + γ(x) ≤ u(y) + γ(y)` (lines 281-282). -/
theorem add_le_of_harmonic_on_support (hd : 1 ≤ d) {u γ : (Fin d → ℤ) → ℝ} {K : ℝ} (hu : ∀ x, 0 ≤ u x)
    (hA : {x | 0 < u x}.Finite) (hharm : ∀ x, 0 < u x → (zd d).laplacian (fun y => u y + γ y) x = 0)
    (hγ : ∀ x, γ x ≤ K) (x : Fin d → ℤ) : u x + γ x ≤ K := by
  by_cases hx : 0 < u x
  · obtain ⟨-, hmp⟩ := zd_discreteMP d hd _ hA ⟨x, hx⟩ (fun y => -(u y + γ y)) fun y hy => by
      rw [Digraph.fmax_lap_neg, hharm y hy, neg_zero]
    obtain ⟨y, hy, hle⟩ := hmp x (Or.inl hx)
    have hy0 : u y = 0 := le_antisymm (not_lt.1 hy.1) (hu y)
    have := hγ y
    linarith
  · have : u x = 0 := le_antisymm (not_lt.1 hx) (hu x)
    linarith [hγ x]

/-- Step 1, the lower bound (lines 288-296): if `f` is superharmonic on `ℤ^d` and `f ≥ K` on `∂𝔹^∙_ρ` (`ρ > 0`), then
`f ≥ K` on `𝔹^∙_ρ`, by the minimum principle (`l.discreteMP`, library form `zd_discreteMP`, line 291), applied to
`f = u_∞ + γ`. -/
theorem le_of_superharmonic_of_bdry (hd : 1 ≤ d) {f : (Fin d → ℤ) → ℝ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hsuper : ∀ x, (zd d).laplacian f x ≤ 0) (hbdry : ∀ y ∈ (zd d).outerBoundary (zdBall d ρ), K ≤ f y) :
    ∀ x ∈ zdBall d ρ, K ≤ f x := by
  intro x hx
  obtain ⟨-, hmp⟩ := zd_discreteMP d hd _ (PolynomialGrowth.finite_zdBall ρ)
    ⟨0, BallGreens.zero_mem_zdBall hρ⟩ f fun y _ => hsuper y
  obtain ⟨y, hy, hle⟩ := hmp x (Or.inl hx)
  exact (hbdry y hy).trans hle

/-! ### Step 2 (lines 318-339) -/

/-- Step 2 (lines 322-328): if `Δu(w) = ∑_{y∼w} (u(y) - u(w)) = 1`, then a neighbour `y` of `w` maximizing `u(y)` satisfies
`u(y) ≥ u(w) + 1/(2d)` (the sum has `2d` terms, each at most `u(y) - u(w)`). -/
theorem exists_adj_add_le (hd : 1 ≤ d) {u : (Fin d → ℤ) → ℝ} {w : Fin d → ℤ} (hw : (zd d).laplacian u w = 1) :
    ∃ y, (zd d).Adj w y ∧ u w + 1 / (2 * d) ≤ u y := by
  have hne : (Finset.univ : Finset (Fin ((zd d).deg w))).Nonempty := ⟨⟨0, show 0 < 2 * d by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => u ((zd d).head w i)) hne
  refine ⟨(zd d).head w i, ⟨i, rfl⟩, ?_⟩
  have h2d : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsum : (zd d).laplacian u w ≤ 2 * d * (u ((zd d).head w i) - u w) := by
    unfold Digraph.laplacian
    calc ∑ j : Fin ((zd d).deg w), (u ((zd d).head w j) - u w)
        ≤ ∑ _j : Fin ((zd d).deg w), (u ((zd d).head w i) - u w) :=
          Finset.sum_le_sum fun j _ => by linarith [hi j (Finset.mem_univ j)]
      _ = 2 * d * (u ((zd d).head w i) - u w) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          show ((2 * d : ℕ) : ℝ) * _ = _
          push_cast
          ring
  rw [hw] at hsum
  have : 1 / (2 * d) ≤ u ((zd d).head w i) - u w := by
    rw [div_le_iff₀ h2d]
    linarith
  linarith

/-- Step 2, the increasing path (lines 328-338). Let `u ≥ 0` be bounded, and suppose every `w ∈ D ∖ {0}` has a neighbour
`y ∈ D` with `u(y) ≥ u(w) + 1/(2d)` (lines 322-328), and `u ≤ C₁` on the band `𝔹^∙_{ρ+1} ∖ 𝔹^∙_ρ` (lines 319-321). Then
every `x ∈ D ∖ 𝔹^∙_ρ` has `|x| < ρ + 1 + 2dC₁`. Iterating the step from `x` gives a path in `D` along which `u` increases
by at least `1/(2d)` at each step (lines 328-330); it reaches `0`, since otherwise `u` would be unbounded along it (lines
330-331), so it enters `𝔹^∙_ρ ∋ 0` (lines 331-332). With `z` the vertex before its first entrance and `k` the number of
steps from `x` to `z`: `ρ ≤ |z| < ρ + 1`, `k/(2d) ≤ u(z) - u(x) ≤ C₁`, and `|x| ≤ |z| + k < ρ + 1 + 2dC₁` (lines
332-338). -/
theorem norm_lt_of_increasing_path (hd : 1 ≤ d) {u : (Fin d → ℤ) → ℝ} {D : Set (Fin d → ℤ)} {ρ C₁ M : ℝ}
    (hρ : 0 < ρ) (hu : ∀ x, 0 ≤ u x) (hM : ∀ x, u x ≤ M)
    (hstep : ∀ w ∈ D, w ≠ 0 → ∃ y, (zd d).Adj w y ∧ y ∈ D ∧ u w + 1 / (2 * d) ≤ u y)
    (hband : ∀ z ∈ zdBall d (ρ + 1) \ zdBall d ρ, u z ≤ C₁) {x : Fin d → ℤ} (hxD : x ∈ D)
    (hx : x ∉ zdBall d ρ) : zdNorm x < ρ + 1 + 2 * d * C₁ := by
  classical
  have h2d : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hstep' : ∀ w, ∃ y, w ∈ D → w ≠ 0 → (zd d).Adj w y ∧ y ∈ D ∧ u w + 1 / (2 * d) ≤ u y := by
    intro w
    by_cases h : w ∈ D ∧ w ≠ 0
    · obtain ⟨y, hy⟩ := hstep w h.1 h.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨w, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nxt hnxt using hstep'
  -- the path `p k = nxt^[k] x` from `x` (lines 328-329)
  let p : ℕ → Fin d → ℤ := fun k => nxt^[k] x
  have hp0 : p 0 = x := rfl
  have hpsucc : ∀ k, p (k + 1) = nxt (p k) := fun k => Function.iterate_succ_apply' nxt k x
  -- while it avoids `0`, the path stays in `D`, `u` increases by `1/(2d)` per step, and `|·|` drops by at most one
  have ha : ∀ k, (∀ j < k, p j ≠ 0) →
      p k ∈ D ∧ u x + k / (2 * d) ≤ u (p k) ∧ zdNorm x ≤ zdNorm (p k) + k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hp0, Nat.cast_zero, zero_div, add_zero]
      exact ⟨hxD, le_rfl, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hkD, hku, hkn⟩ := ih fun j hj => hk j (by omega)
      obtain ⟨hadj, hD, hinc⟩ := hnxt (p k) hkD (hk k (by omega))
      have hn := DiscreteHarnack.zdNorm_le_of_adj ((zd_isSymmetric d _ _).1 hadj)
      rw [hpsucc]
      refine ⟨hD, ?_, ?_⟩
      · have e : ((k + 1 : ℕ) : ℝ) / (2 * d) = k / (2 * d) + 1 / (2 * d) := by
          push_cast
          ring
        rw [e]
        linarith
      · push_cast
        linarith
  -- the path reaches `0` (lines 330-331)
  have hzero : ∃ k, p k = 0 := by
    by_contra hcon
    simp only [not_exists] at hcon
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * d * (M - u x))
    have h1 := (ha k fun j _ => hcon j).2.1
    have h2 := hM (p k)
    have : M - u x < k / (2 * d) := by
      rw [lt_div_iff₀ h2d]
      linarith
    linarith
  -- so it enters `𝔹^∙_ρ`; `z = p k` is the vertex before its first entrance (lines 331-333)
  have hent : ∃ k, p k ∈ zdBall d ρ := by
    obtain ⟨k, hk⟩ := hzero
    exact ⟨k, hk ▸ BallGreens.zero_mem_zdBall hρ⟩
  have hj : p (Nat.find hent) ∈ zdBall d ρ := Nat.find_spec hent
  have hjmin : ∀ i < Nat.find hent, p i ∉ zdBall d ρ := fun i hi => Nat.find_min hent hi
  have hj0 : Nat.find hent ≠ 0 := by
    intro h
    rw [h, hp0] at hj
    exact hx hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hj0
  have hnot0 : ∀ i ≤ k, p i ≠ 0 := fun i hi h =>
    hjmin i (by omega) (h ▸ BallGreens.zero_mem_zdBall hρ)
  obtain ⟨hzD, hzu, hzn⟩ := ha k fun i hi => hnot0 i hi.le
  have hz_out : p k ∉ zdBall d ρ := hjmin k (by omega)
  have hz_adj := (hnxt (p k) hzD (hnot0 k le_rfl)).1
  have hz_in : zdNorm (nxt (p k)) < ρ := by
    have : p (Nat.find hent) ∈ zdBall d ρ := hj
    rw [hk, hpsucc] at this
    exact this
  -- `ρ ≤ |z| < ρ + 1` (line 333)
  have hz1 : ρ ≤ zdNorm (p k) := not_lt.1 hz_out
  have hz2 : zdNorm (p k) < ρ + 1 := by
    have := DiscreteHarnack.zdNorm_le_of_adj ((zd_isSymmetric d _ _).1 hz_adj)
    linarith
  -- `k/(2d) ≤ u(z) - u(x) ≤ C₁` (lines 334-337)
  have hzC := hband (p k) ⟨hz2, hz_out⟩
  have hk' : (k : ℝ) ≤ 2 * d * C₁ := by
    have : (k : ℝ) / (2 * d) ≤ C₁ := by linarith [hu x]
    rwa [div_le_iff₀ h2d, mul_comm] at this
  -- `|x| ≤ |z| + k < ρ + 1 + 2dC₁` (line 338)
  linarith

/-- `t.divsandcirc`, Step 2 (lines 318-338): with `eq:pointsourceupperbound` (`hupper`) and `l.pointsourceobstacle` (ii) at
`b = 1` (`hCb`), `u_∞ ≤ C₁ = C + C_b` on `𝔹^∙_{r+1} ∖ 𝔹^∙_r` (lines 319-321); the odometer is bounded (lines 330-331); on
`D_m ∖ {0}` a neighbour maximizing the odometer gains `1/(2d)` (`exists_adj_add_le`, lines 322-328); and the increasing path
gives `|x| < r + 1 + 2dC₁` on `D_m ∖ 𝔹^∙_r` (`norm_lt_of_increasing_path`, lines 328-338). -/
theorem divsandcirc_step2 (hd1 : 1 ≤ d) {m : ℝ} (hm : 0 < m) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v) {C Cb : ℝ}
    (hCb : ∀ m : ℝ, 0 < m → ∀ x ∈ zdBall d (pointSourceRadius d m + 1) \ zdBall d (pointSourceRadius d m - 1),
      |pointSourceReference d m - pointSourceObstacle d m x| ≤ Cb)
    (hupper : ∀ x, ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ≤
      pointSourceReference d m + C - pointSourceObstacle d m x)
    {x : Fin d → ℤ} (hx : x ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}) (hxr : x ∉ zdBall d (pointSourceRadius d m)) :
    zdNorm x < pointSourceRadius d m + 1 + 2 * d * (C + Cb) := by
  have hr0 := pointSourceRadius_pos d hm
  have hfin := pointSource_odometer_lt_top hd1 m hv
  have hu0 : ∀ x, 0 ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := fun _ => ENNReal.toReal_nonneg
  have hpos : ∀ x, 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ↔
      0 < (zd d).divOdometerLim (Pi.single 0 m) v x :=
    fun x => ⟨fun h => (ENNReal.toReal_pos_iff.1 h).1, fun h => ENNReal.toReal_pos h.ne' (hfin x).ne⟩
  have hA : {x | 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal}.Finite :=
    ((pointSource_divStabilizes hd1 m).2 v hv).subset fun x hx => (hpos x).1 hx
  have heq1 : ∀ x, 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal → (zd d).divFinal (Pi.single 0 m) v x = 1 :=
    fun x hx => pointSource_divFinal_eq_one hd1 m hv ((hpos x).1 hx)
  -- `u_∞ ≤ C₁` on the band (lines 319-321)
  have hband : ∀ z ∈ zdBall d (pointSourceRadius d m + 1) \ zdBall d (pointSourceRadius d m),
      ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal ≤ C + Cb := by
    intro z hz
    have hzb : z ∈ zdBall d (pointSourceRadius d m + 1) \ zdBall d (pointSourceRadius d m - 1) :=
      ⟨hz.1, fun h => hz.2 (by
        have : zdNorm z < pointSourceRadius d m - 1 := h
        show zdNorm z < pointSourceRadius d m
        linarith)⟩
    have h1 := (abs_le.1 (hCb m hm z hzb)).2
    linarith [hupper z]
  -- the odometer is bounded, since it has finite support (lines 330-331)
  obtain ⟨M, hM⟩ := (hA.image fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal).bddAbove
  have hM' : ∀ y, ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal ≤ max M 0 := by
    intro y
    by_cases hy : 0 < ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal
    · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · exact (not_lt.1 hy).trans (le_max_right _ _)
  -- the step of the path (lines 322-328)
  have hstep : ∀ w ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}, w ≠ 0 →
      ∃ y, (zd d).Adj w y ∧ y ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
        ((zd d).divOdometerLim (Pi.single 0 m) v w).toReal + 1 / (2 * d) ≤
          ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal := by
    intro w hw hw0
    have hw1 : (zd d).divFinal (Pi.single 0 m) v w = 1 := hw
    have hΔw : (zd d).laplacian (fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal) w = 1 := by
      simp only [Digraph.divFinal, Pi.add_apply, Pi.single_apply, if_neg hw0, zero_add] at hw1
      exact hw1
    obtain ⟨y, hadj, hy⟩ := exists_adj_add_le hd1 hΔw
    refine ⟨y, hadj, heq1 y ?_, hy⟩
    have : 0 < 1 / (2 * (d : ℝ)) := by positivity
    linarith [hu0 w]
  exact norm_lt_of_increasing_path hd1 hr0 hu0 hM' hstep hband hx hxr

/-- `t.divsandcirc`, Step 3 (lines 341-351): on `𝔹^∙_r` the two bounds of Step 1 (`hlower`, `hupper`), and on
`𝔹^∙_{r+c} ∖ 𝔹^∙_r` part (ii) of `l.pointsourceobstacle` at `b = c` (`hCc`), `u_∞ ≥ 0` and `eq:pointsourceupperbound`, give
`|u_∞(x) - (γ_r - γ(x))| ≤ max(C, C_c)` on `𝔹^∙_{r+c}`. -/
theorem divsandcirc_step3 {m : ℝ} (hm : 0 < m) {v : ℕ → (Fin d → ℤ)} {C c Cc : ℝ} (hc : 0 < c)
    (hCc : ∀ m : ℝ, 0 < m → ∀ x ∈ zdBall d (pointSourceRadius d m + c) \ zdBall d (pointSourceRadius d m - c),
      |pointSourceReference d m - pointSourceObstacle d m x| ≤ Cc)
    (hupper : ∀ x, ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ≤
      pointSourceReference d m + C - pointSourceObstacle d m x)
    (hlower : ∀ x ∈ zdBall d (pointSourceRadius d m),
      pointSourceReference d m - C - pointSourceObstacle d m x ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal)
    {x : Fin d → ℤ} (hx : x ∈ zdBall d (pointSourceRadius d m + c)) :
    |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal - (pointSourceReference d m - pointSourceObstacle d m x)| ≤
      max C Cc := by
  have hu0 : ∀ x, 0 ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := fun _ => ENNReal.toReal_nonneg
  rw [abs_le]
  by_cases hxr : x ∈ zdBall d (pointSourceRadius d m)
  · -- on `𝔹^∙_r`, the two bounds of Step 1 (line 348)
    have h1 := hlower x hxr
    have h2 := hupper x
    constructor <;> linarith [le_max_left C Cc]
  · -- on `𝔹^∙_{r+c} ∖ 𝔹^∙_r`, (ii) at `b = c`, `u_∞ ≥ 0` and `eq:pointsourceupperbound` (lines 348-351)
    have hxb : x ∈ zdBall d (pointSourceRadius d m + c) \ zdBall d (pointSourceRadius d m - c) :=
      ⟨hx, fun h => hxr (by
        have : zdNorm x < pointSourceRadius d m - c := h
        show zdNorm x < pointSourceRadius d m
        linarith)⟩
    have h1 := abs_le.1 (hCc m hm x hxb)
    have h2 := hupper x
    have h3 := hu0 x
    constructor <;> linarith [le_max_left C Cc, le_max_right C Cc]

/-! ### `t.divsandcirc` (statement lines 85-111, proof lines 269-352) -/

/-- `t.divsandcirc` (lines 85-111): for `d ≥ 2` there are `c = c(d) > 0` and `C = C(d)` such that for every `m > 0` and every
thorough toppling sequence, the odometer `u_∞` of `m δ₀` is finite and `0 ≤ σ_∞ ≤ 1` (line 89), (i)
`𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ D_m ⊂ 𝔹^∙_{r+c}` (lines 96-100), and (ii) `eq:pointsourceodomest` (lines 101-109) holds on
`𝔹^∙_{r+c}` with an error at most `C`. This is the body of the frozen statement `t_divsandcirc` at `d`.

The proof is the book's (lines 269-352), with `C₀` the constant of `l.pointsourceobstacle` (library
`pointsourceobstacle`) and `C_b` its constant (ii) at `b = 1`:
* lines 270-275: `A = {u_∞ > 0}` is finite and `Δ(u_∞ + γ) = σ_∞ - 1 ≤ 0`, with equality on `A`;
* Step 1 (lines 277-305): `γ ≤ γ_r + C` by (iii), so `u_∞ ≤ γ_r + C - γ` (`eq:pointsourceupperbound`,
  `add_le_of_harmonic_on_support`); on `∂𝔹^∙_r`, `r ≤ |x| < r + 1` (`BallGreens.bdry_norm`), so (ii) at `b = 1` and
  `u_∞ ≥ 0` give `u_∞ + γ ≥ γ_r - C` there, "after increasing `C`" to `C = max(C₀, C_b)` (lines 288-290; the larger `C`
  keeps `eq:pointsourceupperbound`, so it is used from the start), and the minimum principle
  gives `u_∞ ≥ γ_r - C - γ` on `𝔹^∙_r` (`le_of_superharmonic_of_bdry`); with `c² > 16dC`, (iii) gives
  `u_∞(x) ≥ (r - |x|)²/(8d) - 2C > 0` on `𝔹^∙_{r-c}` (lines 297-303), and `{u_∞ > 0} ⊂ D_m` by `l.odom-support` (i);
* Step 2 (lines 318-339): `u_∞ ≤ C₁ = C + C_b` on `𝔹^∙_{r+1} ∖ 𝔹^∙_r`; on `D_m ∖ {0}`, `Δu_∞ = σ_∞ = 1`, so
  `exists_adj_add_le` and `l.odom-support` (i) give the step of the path, and `norm_lt_of_increasing_path` gives
  `|x| < r + 1 + 2dC₁` on `D_m ∖ 𝔹^∙_r` (`divsandcirc_step2`); `c = max(16d|C| + 1, 1 + 2dC₁)` (FILL: an explicit `c` with `c² > 16dC`);
* Step 3 (lines 341-351): `eq:pointsourceodomest` is `|u_∞(x) - (γ_r - γ(x))| ≤ max(C, C_c)` (the identity
  `pointSourceReference_sub_obstacle`, lines 342-343), from the two bounds of Step 1 on `𝔹^∙_r`, and from (ii) at
  `b = c`, `u_∞ ≥ 0` and `eq:pointsourceupperbound` on `𝔹^∙_{r+c} ∖ 𝔹^∙_r` (`divsandcirc_step3`).

FILL: `0 ≤ σ_∞` (`pointSource_divFinal_nonneg`) and the explicit constants. -/
theorem divsandcirc (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
      0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
    (zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
      {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c)) ∧
    ∀ x ∈ zdBall d (pointSourceRadius d m + c),
      |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
          (m * zdGreen d x -
              m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) +
            (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0))| ≤ C := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d := by linarith
  obtain ⟨C₀, -, hii, hiii⟩ := pointsourceobstacle hd
  obtain ⟨Cb, hCb⟩ := hii 1 one_pos
  -- the constants: `C` "after increasing `C`" (line 289), `C₁` (line 320), `c` (lines 297 and 338)
  obtain ⟨C, hC⟩ : ∃ C, C = max C₀ Cb := ⟨_, rfl⟩
  have hC₀C : C₀ ≤ C := hC ▸ le_max_left _ _
  have hCbC : Cb ≤ C := hC ▸ le_max_right _ _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = C + Cb := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (16 * d * |C| + 1) (1 + 2 * d * C₁) := ⟨_, rfl⟩
  have hc₀ : 16 * d * |C| + 1 ≤ c := hc ▸ le_max_left _ _
  have hc₁ : 1 + 2 * d * C₁ ≤ c := hc ▸ le_max_right _ _
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc₀
  have hc2 : 16 * d * C < c ^ 2 := by
    have h1 : 16 * d * C ≤ 16 * d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity)
    nlinarith
  obtain ⟨Cc, hCc⟩ := hii c hcpos
  refine ⟨c, hcpos, max C Cc, fun m hm v hv => ?_⟩
  have hr0 := pointSourceRadius_pos d hm
  -- lines 270-275: the odometer `u_∞` of `m δ₀`, its support `A`, and `Δ(u_∞ + γ) = σ_∞ - 1`
  have hfin := pointSource_odometer_lt_top hd1 m hv
  have hu0 : ∀ x, 0 ≤ ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := fun _ => ENNReal.toReal_nonneg
  have hpos : ∀ x, 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ↔
      0 < (zd d).divOdometerLim (Pi.single 0 m) v x :=
    fun x => ⟨fun h => (ENNReal.toReal_pos_iff.1 h).1, fun h => ENNReal.toReal_pos h.ne' (hfin x).ne⟩
  have hA : {x | 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal}.Finite :=
    ((pointSource_divStabilizes hd1 m).2 v hv).subset fun x hx => (hpos x).1 hx
  have hΔ := laplacian_odometer_add_obstacle hd m v
  have hle1 := pointSource_divFinal_le_one hd1 m hv
  have heq1 : ∀ x, 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal → (zd d).divFinal (Pi.single 0 m) v x = 1 :=
    fun x hx => pointSource_divFinal_eq_one hd1 m hv ((hpos x).1 hx)
  -- Step 1, `eq:pointsourceupperbound` (lines 278-287)
  have hγle : ∀ x, pointSourceObstacle d m x ≤ pointSourceReference d m + C := by
    intro x
    have h1 := hiii m hm x
    have h2 : 0 ≤ (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) := by positivity
    linarith
  have hupper : ∀ x, ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ≤
      pointSourceReference d m + C - pointSourceObstacle d m x := by
    intro x
    have := add_le_of_harmonic_on_support hd1 hu0 hA (fun y hy => by rw [hΔ, heq1 y hy, sub_self]) hγle x
    linarith
  -- Step 1, the lower bound on `𝔹^∙_r` (lines 288-296)
  have hlower : ∀ x ∈ zdBall d (pointSourceRadius d m),
      pointSourceReference d m - C - pointSourceObstacle d m x ≤
        ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by
    intro x hx
    have := le_of_superharmonic_of_bdry hd1 hr0 (K := pointSourceReference d m - C)
      (fun y => by rw [hΔ]; linarith [hle1 y]) (fun y hy => ?_) x hx
    · linarith
    obtain ⟨hy1, hy2⟩ := BallGreens.bdry_norm _ hr0 y hy
    have hyb : y ∈ zdBall d (pointSourceRadius d m + 1) \ zdBall d (pointSourceRadius d m - 1) :=
      ⟨hy2, fun h => by
        have : zdNorm y < pointSourceRadius d m - 1 := h
        linarith⟩
    have h1 := (abs_le.1 (hCb m hm y hyb)).2
    linarith [hu0 y]
  refine ⟨fun x => ⟨hfin x, pointSource_divFinal_nonneg hd1 hm.le hv x, hle1 x⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Step 1, the inner inclusion (lines 297-304)
    intro x hx
    have hx' : zdNorm x < pointSourceRadius d m - c := hx
    have hxr : x ∈ zdBall d (pointSourceRadius d m) := by
      show zdNorm x < pointSourceRadius d m
      linarith
    have h1 := hlower x hxr
    have h2 := hiii m hm x
    have h3 : c ^ 2 < (pointSourceRadius d m - zdNorm x) ^ 2 := by nlinarith
    have h4 : 2 * C < (pointSourceRadius d m - zdNorm x) ^ 2 / (8 * d) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    exact (hpos x).1 (by linarith)
  · -- `{u_∞ > 0} ⊂ D_m` (lines 304-305)
    intro x hx
    exact pointSource_divFinal_eq_one hd1 m hv hx
  · -- Step 2, the outer inclusion (lines 318-339), with `c ≥ 1 + 2dC₁`
    intro x hx
    show zdNorm x < pointSourceRadius d m + c
    by_cases hxr : x ∈ zdBall d (pointSourceRadius d m)
    · have : zdNorm x < pointSourceRadius d m := hxr
      linarith
    have h := divsandcirc_step2 hd1 hm hv hCb hupper hx hxr
    rw [← hC₁] at h
    linarith
  · -- Step 3, `eq:pointsourceodomest` (lines 341-351)
    intro x hx
    rw [← pointSourceReference_sub_obstacle hd m x]
    exact divsandcirc_step3 hm hcpos hCc hupper hlower hx

end LaplacianGrowth.DivisibleScaling
