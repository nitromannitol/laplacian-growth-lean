import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.FirstDifferences

/-!
# The inner bound for internal DLA (`t.IDLAinner`)

`chapter-idla-single-source.tex` at book pin `65beea4`: the statement of `t.IDLAinner` is lines 303-321 and its proof
lines 336-410. Line numbers below are lines of that file.

The two lemmas the proof applies are taken as hypotheses, with the bodies of the statements
`Book.Statement.l_idla_fn_quadratic` (`hfn`, lines 179-197) and `Book.Statement.l_idla_product` (`hprod`, lines
220-234) copied verbatim, so that `Book.Statement.t_IDLAinner` follows from `idla_inner_bound` applied to the two
Book theorems.

The proof follows the book.

* Step 1 (lines 341-349), the coupling of `I_n` with `A_n`, is not used in the bound: the theorem is a statement about
  `I_n` alone (`pausedRun`), and the coupling serves `t.idlaweak` later (lines 757-817). Nothing of it is formalized
  here.
* Step 2 (lines 351-397), for a fixed `z ∈ B` with `s = r - |z|`:
  - the first fact (lines 353-358): `𝒢_B(z, z) ≤ 𝒢_{𝔹_{2r}}(0, 0) ≤ C ℓ(r)`, from `B ⊂ 𝔹(z, 2r)`, monotonicity in the
    domain (`KilledGreenFacts.killedGreen_toReal_mono`), translation invariance
    (`KilledGreenFacts.killedGreen_translate`) and `l.ballgreens`(b) (`BallGreens.ballgreens_two`,
    `BallGreens.ballgreens_ge_three`) through the remark of lines 291-299: `killedGreen_self_le_ball`,
    `killedGreen_ball_two_mul_le`;
  - the second fact (lines 360-368): `f = n 𝒢_B(0, ·) - ∑_{y ∈ B} 𝒢_B(y, ·)` solves `Δf = 1 - n δ₀` in `B`, `f = 0` on
    `∂B` (`laplacian_idla_fn`, `idla_fn_eq_zero_of_notMem`), so `hfn` with `η = 2` gives `f(z) ≥ s²/(8d) - C`;
  - the third fact (lines 368-377): `∑_{y ∈ B} 𝒢_B(y, z) = (2d)⁻¹ E_z τ_{∂B} ≤ ((r - 1)² - |z|²)/(2d) ≤ rs/d`
    (`sum_killedGreen_le_ball`, from `KilledGreen.killedGreen_symm`, `KilledGreenFacts.sum_killedGreen_toReal_bdry` and
    `l.ballexittime`, `BallExit.ballexittime`);
  - `λ = s/(16 r L)` and `hprod` with every start at `0` (lines 379-397): `prob_notMem_pausedRun_le`.
* Step 3 (lines 399-409): the union bound over `𝔹_{r-ρ}`, which has at most `(2r + 1)^d ≤ (3r)^d` sites
  (`card_zdBall_le`, through the cube `zdCube d 0 ⌊r⌋₊` and `card_zdCube`): `idla_inner_bound`.

FILLs (steps the book leaves to the reader): the remark of lines 291-299, that `l.ballgreens`(b) bounds the Green
function of a ball of radius `2r` at its center by a constant times `ℓ(r)` (with `log 2 ≤ 1` and `log r ≤ log(e + r)`
for `d = 2`; for `d ≥ 3` the negative term is dropped and `(2r)^{1-d} ≤ 1`); the inclusion `B ⊂ 𝔹(z, 2r)` (triangle
inequality); the count of the sites of `𝔹_{r-ρ}` (each coordinate lies in `[-⌊r⌋, ⌊r⌋]`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA

variable {d : ℕ}

/-! ### The first fact: `𝒢_B(z, z) ≤ L` (lines 353-358) -/

/-- The Green function of the ball `𝔹_{2r}` at its center is at most a constant times `ℓ(r)` (lines 291-299 with radius
`2r`, as used at line 358; FILL). From `l.ballgreens`(b): for `d = 2`, `𝒢_{𝔹_R}(0, 0) ≤ (1/2π) log R + κ + C/R`, and
`log(2r) ≤ 1 + log(e + r)`; for `d ≥ 3`, `𝒢_{𝔹_R}(0, 0) ≤ 𝒢(0) + C R^{1-d}` with `R^{1-d} ≤ 1`. The constant is at least
`1`, as at line 354. -/
theorem killedGreen_ball_two_mul_le (hd : 2 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
    (zdKilledGreen d (zdBall d (2 * r)) 0 0).toReal ≤ K * idlaLogFactor d r := by
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · obtain rfl : d = 2 := by omega
    obtain ⟨C, hC⟩ := BallGreens.ballgreens_two
    have hπ : 0 < Real.pi := Real.pi_pos
    have hπ' : 0 ≤ 1 / Real.pi := by positivity
    refine ⟨1 / Real.pi + |potentialKappa| + |C| + 1, ?_, fun r hr => ?_⟩
    · linarith [abs_nonneg potentialKappa, abs_nonneg C]
    have hr0 : 0 < r := by linarith
    have hℓ1 : 1 ≤ idlaLogFactor 2 r := one_le_idlaLogFactor 2 hr0.le
    have hℓ : idlaLogFactor 2 r = Real.log (Real.exp 1 + r) := if_pos rfl
    rw [hℓ] at hℓ1 ⊢
    have h := (abs_le.1 ((hC (2 * r) (by linarith)).2)).2
    have hlog : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul two_ne_zero hr0.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlogr : Real.log r ≤ Real.log (Real.exp 1 + r) :=
      Real.log_le_log hr0 (by linarith [Real.exp_pos 1])
    have hinv : (2 * r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hCinv : C * (2 * r)⁻¹ ≤ |C| * Real.log (Real.exp 1 + r) := by
      calc C * (2 * r)⁻¹ ≤ |C| * (2 * r)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.2 (by linarith))
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg C)
        _ ≤ |C| * Real.log (Real.exp 1 + r) := mul_le_mul_of_nonneg_left hℓ1 (abs_nonneg C)
    have h1 : 1 / (2 * Real.pi) * Real.log (2 * r) ≤ 1 / Real.pi * Real.log (Real.exp 1 + r) := by
      rw [hlog]
      have h2 : Real.log 2 + Real.log r ≤ 2 * Real.log (Real.exp 1 + r) := by linarith
      calc 1 / (2 * Real.pi) * (Real.log 2 + Real.log r)
          ≤ 1 / (2 * Real.pi) * (2 * Real.log (Real.exp 1 + r)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / Real.pi * Real.log (Real.exp 1 + r) := by field_simp
    have hκ : potentialKappa ≤ |potentialKappa| * Real.log (Real.exp 1 + r) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hℓ1)
    have hsplit : (1 / Real.pi + |potentialKappa| + |C| + 1) * Real.log (Real.exp 1 + r) =
        1 / Real.pi * Real.log (Real.exp 1 + r) + |potentialKappa| * Real.log (Real.exp 1 + r) +
          |C| * Real.log (Real.exp 1 + r) + Real.log (Real.exp 1 + r) := by ring
    rw [hsplit]
    linarith
  · obtain ⟨C, hC⟩ := BallGreens.ballgreens_ge_three h3
    refine ⟨|zdGreen d 0| + |C| + 1, by linarith [abs_nonneg (zdGreen d 0), abs_nonneg C], fun r hr => ?_⟩
    have hℓ : idlaLogFactor d r = 1 := if_neg (by omega)
    rw [hℓ, mul_one]
    have h := (abs_le.1 ((hC (2 * r) (by linarith)).2)).2
    have hR : 1 ≤ 2 * r := by linarith
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h3
    have ha : 0 ≤ greenConstAd d := by
      unfold greenConstAd
      have hω := GreenContinuum.unitBallVolume_pos d
      have hd2 : (0 : ℝ) ≤ d - 2 := by linarith
      exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith) hd2) hω.le)
    have hp2 : 0 ≤ (2 * r) ^ (2 - (d : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hp1 : (2 * r) ^ (1 - (d : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    have hp1' : 0 ≤ (2 * r) ^ (1 - (d : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hCp : C * (2 * r) ^ (1 - (d : ℝ)) ≤ |C| := by
      calc C * (2 * r) ^ (1 - (d : ℝ)) ≤ |C| * (2 * r) ^ (1 - (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hp1'
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg C)
        _ = |C| := mul_one _
    have hat : 0 ≤ greenConstAd d * (2 * r) ^ (2 - (d : ℝ)) := mul_nonneg ha hp2
    linarith [le_abs_self (zdGreen d 0)]

/-- The first fact of Step 2 (lines 355-358): for `z ∈ B = 𝔹_{r-2}`, `𝒢_B(z, z) ≤ 𝒢_{𝔹_{2r}}(0, 0)`. The set `B` lies in
`𝔹(z, 2r)` (FILL: the triangle inequality, `|y - z| ≤ |y| + |z| < 2r`), the killed Green function increases with the
domain (`KilledGreenFacts.killedGreen_toReal_mono`), and translation invariance
(`KilledGreenFacts.killedGreen_translate`) moves `𝔹(z, 2r)` to `𝔹_{2r}`. -/
theorem killedGreen_self_le_ball (hd : 1 ≤ d) {r : ℝ} {z : Fin d → ℤ} (hz : z ∈ zdBall d (r - 2)) :
    (zdKilledGreen d (zdBall d (r - 2)) z z).toReal ≤ (zdKilledGreen d (zdBall d (2 * r)) 0 0).toReal := by
  have hsub : zdBall d (r - 2) ⊆ {w | w - z ∈ zdBall d (2 * r)} := by
    intro y hy
    have h1 : zdNorm y < r - 2 := hy
    have h2 : zdNorm z < r - 2 := hz
    have h3 := PolynomialGrowth.zdNorm_sub_le' y z
    show zdNorm (y - z) < 2 * r
    linarith
  have hfin : ({w | w - z ∈ zdBall d (2 * r)} : Set (Fin d → ℤ)).Finite :=
    PolynomialGrowth.finite_zdBallAt z (2 * r)
  calc (zdKilledGreen d (zdBall d (r - 2)) z z).toReal
      ≤ (zdKilledGreen d {w | w - z ∈ zdBall d (2 * r)} z z).toReal :=
        KilledGreenFacts.killedGreen_toReal_mono hd hsub hfin z z
    _ = (zdKilledGreen d (zdBall d (2 * r)) 0 0).toReal := by
        rw [← KilledGreenFacts.killedGreen_translate (zdBall d (2 * r)) z 0 0, zero_add]

/-! ### The second fact: the function `f` (lines 360-368) -/

/-! ### The third fact: the total mass of `𝒢_B(·, z)` (lines 368-377) -/

/-- The third fact of Step 2 (lines 368-377): for `z ∈ B = 𝔹_{r-2}` and `s = r - |z|`,
`∑_{y ∈ B} 𝒢_B(y, z) = (2d)⁻¹ E_z τ_{∂B} ≤ ((r - 1)² - |z|²)/(2d) ≤ rs/d`, by the symmetry of `𝒢_B`
(`KilledGreen.killedGreen_symm`), the normalization (`KilledGreenFacts.sum_killedGreen_toReal_bdry`) and the exit-time
estimate `l.ballexittime` (`BallExit.ballexittime`) in the ball of radius `r - 2`. -/
theorem sum_killedGreen_le_ball (hd : 1 ≤ d) {r : ℝ} (hA : (zdBall d (r - 2)).Finite) (hr : 2 < r)
    {z : Fin d → ℤ} (hz : z ∈ zdBall d (r - 2)) :
    ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) y z).toReal ≤ r * (r - zdNorm z) / d := by
  have hsymm : ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) y z).toReal =
      ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) z y).toReal :=
    Finset.sum_congr rfl fun y _ => by rw [KilledGreen.killedGreen_symm hd]
  rw [hsymm, KilledGreenFacts.sum_killedGreen_toReal_bdry hd _ hA hz]
  have hE := (BallExit.ballexittime d hd (r - 2) (by linarith) z hz).2
  have hz' : zdNorm z < r - 2 := hz
  have hz0 := BallExit.zdNorm_nonneg z
  have hE' : ((zd d).expHitTime ((zd d).outerBoundary (zdBall d (r - 2))) z).toReal ≤
      (r - 2 + 1) ^ 2 - zdNorm z ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by nlinarith) hE.le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  calc (2 * (d : ℝ))⁻¹ * ((zd d).expHitTime ((zd d).outerBoundary (zdBall d (r - 2))) z).toReal
      ≤ (2 * (d : ℝ))⁻¹ * ((r - 2 + 1) ^ 2 - zdNorm z ^ 2) :=
        mul_le_mul_of_nonneg_left hE' (by positivity)
    _ ≤ (2 * (d : ℝ))⁻¹ * (2 * r * (r - zdNorm z)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = r * (r - zdNorm z) / d := by field_simp

/-! ### Step 2: a fixed site stays unoccupied with small probability (lines 351-397) -/

/-- Step 2 of the proof of `t.IDLAinner` (lines 351-397). Fix `z ∈ B = 𝔹_{r-2}` and let `s = r - |z|`, so `2 < s ≤ r`
(line 352). With `L = K ℓ(r)` (the first fact, lines 353-358, `K` from `killedGreen_ball_two_mul_le`),
`λ = s/(16 r L) ≤ 1/(2L)` (line 379), and `l.idla-product` (`hprod`) with `N = n`, every start at `0` and
`φ = 𝒢_B(·, z)` (lines 380-382): since `∑_i φ(s_i) - ∑_{y ∈ B} φ(y) = f(z)` (line 383) and `λ² L rs/d = λ s²/(16d)`
(line 384), the second and third facts give the exponent `-λ(s²/(8d) - C) + λ s²/(16d) = λC - s³/(256 d r L)` (lines
385-390), and `λ ≤ 1/16` gives `P{z ∉ I_n} ≤ exp(C/16 - s³/(256 d K r ℓ(r)))` (lines 391-397; `|C|` in place of `C`,
the sign of the constant `C` of `l.idla-fn-quadratic` being unknown). The hypothesis `hCf` is `l.idla-fn-quadratic` with
`η = 2` and its constant `Cf` (line 367); `hprod` is `l.idla-product` in dimension `d`. -/
theorem prob_notMem_pausedRun_le (hd : 2 ≤ d) {Cf : ℝ}
    (hCf : ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 2 < r →
      ∀ f : (Fin d → ℤ) → ℝ,
        (∀ x ∈ zdBall d (r - 2), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
        (∀ x ∈ (zd d).outerBoundary (zdBall d (r - 2)), f x = 0) →
          ∀ z ∈ zdBall d (r - 2), (r - zdNorm z) ^ 2 / (8 * d) - Cf ≤ f z)
    (hprod : ∀ N : ℕ, 1 ≤ N → ∀ B : Finset (Fin d → ℤ), ∀ z ∈ B, ∀ s : ℕ → Fin d → ℤ, (∀ i < N, s i ∈ B) →
      ∀ L : ℝ, 0 < L → (zdKilledGreen d ↑B z z).toReal ≤ L → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / (2 * L) →
        (walksLaw {ω | z ∉ pausedRun d ↑B s ω N}).toReal ≤
          Real.exp (-lam * (∑ i ∈ Finset.range N, (zdKilledGreen d ↑B (s i) z).toReal
              - ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal)
            + lam ^ 2 * L * ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal))
    {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ r : ℝ, 1 ≤ r → (zdKilledGreen d (zdBall d (2 * r)) 0 0).toReal ≤ K * idlaLogFactor d r)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r = pointSourceRadius d n) (hr4 : 4 ≤ r)
    {z : Fin d → ℤ} (hz : z ∈ zdBall d (r - 2)) :
    (walksLaw {ω | z ∉ pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n}).toReal ≤
      Real.exp (|Cf| / 16 - (r - zdNorm z) ^ 3 / (256 * d * K * (r * idlaLogFactor d r))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : (zdBall d (r - 2)).Finite := PolynomialGrowth.finite_zdBall _
  have hr0 : 0 < r := by linarith
  have hℓ1 : 1 ≤ idlaLogFactor d r := one_le_idlaLogFactor d hr0.le
  have hK0 : 0 < K := by linarith
  -- `L = K ℓ(r)` (line 354)
  have hL1 : 1 ≤ K * idlaLogFactor d r := one_le_mul_of_one_le_of_one_le hK1 hℓ1
  have hL0 : 0 < K * idlaLogFactor d r := by linarith
  -- `s = r - |z|`, `2 < s ≤ r` (line 352)
  have hz' : zdNorm z < r - 2 := hz
  have hz0 : 0 ≤ zdNorm z := BallExit.zdNorm_nonneg z
  have hs2 : 2 < r - zdNorm z := by linarith
  have hsr : r - zdNorm z ≤ r := by linarith
  -- the first fact (lines 353-358)
  have hGL : (zdKilledGreen d (zdBall d (r - 2)) z z).toReal ≤ K * idlaLogFactor d r :=
    (killedGreen_self_le_ball hd1 hz).trans (hK r (by linarith))
  -- `λ = s/(16 r L) ≤ 1/(2L)` (line 379), and `λ ≤ 1/16` (line 391)
  have hden : 0 < 16 * r * (K * idlaLogFactor d r) := mul_pos (mul_pos (by norm_num) hr0) hL0
  have hlam0 : 0 < (r - zdNorm z) / (16 * r * (K * idlaLogFactor d r)) := div_pos (by linarith) hden
  have hlamL : (r - zdNorm z) / (16 * r * (K * idlaLogFactor d r)) ≤ 1 / (2 * (K * idlaLogFactor d r)) := by
    rw [div_le_div_iff₀ hden (by linarith)]
    nlinarith
  have hlam16 : (r - zdNorm z) / (16 * r * (K * idlaLogFactor d r)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  -- `l.idla-product` with `N = n`, every start at `0` (lines 380-382)
  have h0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
  have h0B : (0 : Fin d → ℤ) ∈ zdBall d (r - 2) := show zdNorm (0 : Fin d → ℤ) < r - 2 by linarith
  have hP := hprod n hn hA.toFinset z (hA.mem_toFinset.2 hz) (fun _ => 0) (fun _ _ => hA.mem_toFinset.2 h0B)
    (K * idlaLogFactor d r) hL0 (by rw [hA.coe_toFinset]; exact hGL)
    ((r - zdNorm z) / (16 * r * (K * idlaLogFactor d r))) hlam0 hlamL
  rw [hA.coe_toFinset] at hP
  have hrange : ∑ i ∈ Finset.range n, (zdKilledGreen d (zdBall d (r - 2)) ((fun _ => (0 : Fin d → ℤ)) i) z).toReal =
      n * (zdKilledGreen d (zdBall d (r - 2)) 0 z).toReal := by
    simp
  rw [hrange] at hP
  -- the second fact (lines 360-368): `f(z) ≥ s²/(8d) - C`
  have hfz := hCf n (by exact_mod_cast hn) r hr (by linarith)
    (fun w => (n : ℝ) * (zdKilledGreen d (zdBall d (r - 2)) 0 w).toReal -
      ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) y w).toReal)
    (fun x hx => laplacian_idla_fn hd1 hA n hx) (fun x hx => idla_fn_eq_zero_of_notMem hA n hx.1) z hz
  -- the third fact (lines 368-377): `∑_{y ∈ B} φ(y) ≤ rs/d`
  have hsum := sum_killedGreen_le_ball hd1 hA (by linarith) hz
  refine hP.trans (Real.exp_le_exp.2 ?_)
  -- the exponent (lines 383-397)
  set lam := (r - zdNorm z) / (16 * r * (K * idlaLogFactor d r)) with hlam
  set F := (n : ℝ) * (zdKilledGreen d (zdBall d (r - 2)) 0 z).toReal -
    ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) y z).toReal with hF
  set S := ∑ y ∈ hA.toFinset, (zdKilledGreen d (zdBall d (r - 2)) y z).toReal with hS
  have key1 : lam * ((r - zdNorm z) ^ 2 / (8 * d) - Cf) ≤ lam * F := mul_le_mul_of_nonneg_left hfz hlam0.le
  have key2 : lam ^ 2 * (K * idlaLogFactor d r) * S ≤ lam ^ 2 * (K * idlaLogFactor d r) * (r * (r - zdNorm z) / d) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg _) hL0.le)
  have key3 : lam ^ 2 * (K * idlaLogFactor d r) * (r * (r - zdNorm z) / d) =
      lam * ((r - zdNorm z) ^ 2 / (16 * d)) := by
    rw [hlam]
    field_simp
  have key4 : lam * ((r - zdNorm z) ^ 2 / (16 * d)) =
      (r - zdNorm z) ^ 3 / (256 * d * K * (r * idlaLogFactor d r)) := by
    rw [hlam]
    field_simp
    ring
  have key5 : lam * Cf ≤ |Cf| / 16 := by
    calc lam * Cf ≤ lam * |Cf| := mul_le_mul_of_nonneg_left (le_abs_self Cf) hlam0.le
      _ ≤ 1 / 16 * |Cf| := mul_le_mul_of_nonneg_right hlam16 (abs_nonneg Cf)
      _ = |Cf| / 16 := by ring
  have key6 : lam * ((r - zdNorm z) ^ 2 / (8 * d) - Cf) =
      2 * (lam * ((r - zdNorm z) ^ 2 / (16 * d))) - lam * Cf := by ring
  have key7 : -lam * F = -(lam * F) := by ring
  rw [key7]
  linarith

/-! ### Step 3: the union bound (lines 399-409) -/

/-- The count of Step 3 (line 401; FILL): a ball `𝔹_R` with `R ≤ r` and `r ≥ 1` has at most `(2r + 1)^d ≤ (3r)^d`
sites. Each coordinate of a site of `𝔹_R` has absolute value less than `r`, hence at most `⌊r⌋`, so `𝔹_R` lies in the
cube `𝒬(0, ⌊r⌋)` of `(2⌊r⌋ + 1)^d` sites (`card_zdCube`). -/
theorem card_zdBall_le {R r : ℝ} (hRr : R ≤ r) (hr : 1 ≤ r) (hA : (zdBall d R).Finite) :
    (hA.toFinset.card : ℝ) ≤ (3 * r) ^ d := by
  have hr0 : 0 ≤ r := by linarith
  have hsub : hA.toFinset ⊆ zdCube d 0 ⌊r⌋₊ := by
    intro z hz
    have hz' : zdNorm z < R := hA.mem_toFinset.1 hz
    refine mem_zdCube.2 fun i => ?_
    have h1 : |((z i : ℤ) : ℝ)| < r := lt_of_le_of_lt (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm z i) (by linarith)
    simp only [Pi.zero_apply, sub_zero]
    by_contra hcon
    have h2 : ((⌊r⌋₊ : ℤ) + 1 : ℤ) ≤ |z i| := not_le.1 hcon
    have h3 : ((⌊r⌋₊ : ℝ) + 1) ≤ |((z i : ℤ) : ℝ)| := by exact_mod_cast h2
    have h4 := Nat.lt_floor_add_one r
    linarith
  have hc : (hA.toFinset.card : ℝ) ≤ (((2 * ⌊r⌋₊ + 1) ^ d : ℕ) : ℝ) := by
    rw [← card_zdCube d 0 ⌊r⌋₊]
    exact_mod_cast Finset.card_le_card hsub
  push_cast at hc
  have hf : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
  calc (hA.toFinset.card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ d := hc
    _ ≤ (2 * r + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ ≤ (3 * r) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d

/-- `t.IDLAinner` (IDLA Inner Bound, lines 303-321; proof lines 336-410). Let `d ≥ 2`. There are positive constants `c`
and `C` depending only on `d` such that for every positive integer `n` with `r = (n/ω_d)^{1/d} ≥ 4`, `B = 𝔹_{r-2}`, the
set `I_n` of the paused process (`pausedRun`, every start at `0`) and every integer `ρ` with `2 ≤ ρ ≤ r/2`,
`P{𝔹_{r-ρ} ⊄ I_n} ≤ C r^d exp(-c ρ³/(r ℓ(r)))`.

The hypotheses `hfn` and `hprod` are the bodies of `Book.Statement.l_idla_fn_quadratic` (lines 179-197) and
`Book.Statement.l_idla_product` (lines 220-234), verbatim. Step 1 of the book (lines 341-349, the coupling with `A_n`)
is not used in this bound. Step 2 is `prob_notMem_pausedRun_le`; Step 3 (lines 399-409): every `z ∈ 𝔹_{r-ρ}` lies in
`B` and has `r - |z| > ρ` (lines 399-401), `𝔹_{r-ρ}` has at most `(3r)^d` sites (line 401, `card_zdBall_le`), and the
union bound gives `(3r)^d e^C exp(-c ρ³/(r ℓ(r)))` (lines 402-408), with `c = 1/(256 d K)` and `C = 3^d e^{|Cf|/16}`. -/
theorem idla_inner_bound
    (hfn : ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → ∃ C : ℝ,
      ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
        ∀ f : (Fin d → ℤ) → ℝ,
          (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
          (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
            ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z)
    (hprod : ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ, 1 ≤ N → ∀ B : Finset (Fin d → ℤ), ∀ z ∈ B, ∀ s : ℕ → Fin d → ℤ,
      (∀ i < N, s i ∈ B) →
      ∀ L : ℝ, 0 < L → (zdKilledGreen d ↑B z z).toReal ≤ L → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / (2 * L) →
        (walksLaw {ω | z ∉ pausedRun d ↑B s ω N}).toReal ≤
          Real.exp (-lam * (∑ i ∈ Finset.range N, (zdKilledGreen d ↑B (s i) z).toReal
              - ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal)
            + lam ^ 2 * L * ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal))
    (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 4 ≤ r →
        ∀ ρ : ℕ, 2 ≤ ρ → (ρ : ℝ) ≤ r / 2 →
          (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
            C * r ^ d * Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) := by
  obtain ⟨Cf, hCf⟩ := hfn d hd 2 two_pos
  obtain ⟨K, hK1, hK⟩ := killedGreen_ball_two_mul_le hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hK0 : 0 < K := by linarith
  have hc0 : 0 < 1 / (256 * (d : ℝ) * K) := one_div_pos.2 (mul_pos (mul_pos (by norm_num) hd0) hK0)
  refine ⟨1 / (256 * d * K), 3 ^ d * Real.exp (|Cf| / 16), hc0, by positivity, ?_⟩
  intro n hn r hr hr4 ρ hρ _
  have hr0 : 0 < r := by linarith
  have hℓ1 : 1 ≤ idlaLogFactor d r := one_le_idlaLogFactor d hr0.le
  have hrℓ : 0 < r * idlaLogFactor d r := mul_pos hr0 (by linarith)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hA : (zdBall d (r - ρ)).Finite := PolynomialGrowth.finite_zdBall _
  -- Step 2 at every site of `𝔹_{r-ρ}` (lines 399-402)
  have hbound : ∀ z ∈ hA.toFinset,
      (walksLaw {ω | z ∉ pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n}).toReal ≤
        Real.exp (|Cf| / 16) * Real.exp (-(1 / (256 * d * K)) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) := by
    intro z hz
    have hz' : zdNorm z < r - ρ := hA.mem_toFinset.1 hz
    have hzB : z ∈ zdBall d (r - 2) := show zdNorm z < r - 2 by linarith
    refine (prob_notMem_pausedRun_le hd hCf (hprod d hd) hK1 hK hn hr hr4 hzB).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsρ : (ρ : ℝ) ≤ r - zdNorm z := by linarith
    have hpow : (ρ : ℝ) ^ 3 ≤ (r - zdNorm z) ^ 3 := pow_le_pow_left₀ (by linarith) hsρ 3
    have e1 : (r - zdNorm z) ^ 3 / (256 * d * K * (r * idlaLogFactor d r)) =
        1 / (256 * d * K) * ((r - zdNorm z) ^ 3 / (r * idlaLogFactor d r)) := by
      field_simp
    have h2 : 1 / (256 * d * K) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r)) ≤
        1 / (256 * d * K) * ((r - zdNorm z) ^ 3 / (r * idlaLogFactor d r)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hrℓ.le) hc0.le
    rw [e1]
    linarith
  -- the union bound (lines 399-408)
  have hsub : {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)} ⊆
      ⋃ z ∈ hA.toFinset, {ω | z ∉ pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.not_subset] at hω
    obtain ⟨z, hz, hzI⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨z, hA.mem_toFinset.2 hz, hzI⟩
  have hcard := card_zdBall_le (d := d) (by linarith : r - ρ ≤ r) (by linarith) hA
  calc (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal
      ≤ (∑ z ∈ hA.toFinset, walksLaw {ω | z ∉ pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun z _ => measure_lt_top _ _).ne
          ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
    _ = ∑ z ∈ hA.toFinset, (walksLaw {ω | z ∉ pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n}).toReal :=
        ENNReal.toReal_sum fun z _ => measure_ne_top _ _
    _ ≤ ∑ z ∈ hA.toFinset, Real.exp (|Cf| / 16) *
          Real.exp (-(1 / (256 * d * K)) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) :=
        Finset.sum_le_sum hbound
    _ = hA.toFinset.card * (Real.exp (|Cf| / 16) *
          Real.exp (-(1 / (256 * d * K)) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * r) ^ d * (Real.exp (|Cf| / 16) *
          Real.exp (-(1 / (256 * d * K)) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r)))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 ^ d * Real.exp (|Cf| / 16) * r ^ d *
          Real.exp (-(1 / (256 * d * K)) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) := by
        rw [mul_pow]
        ring

end LaplacianGrowth.IDLA
