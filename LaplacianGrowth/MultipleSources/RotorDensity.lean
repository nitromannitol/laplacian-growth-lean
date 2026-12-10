import LaplacianGrowth.MultipleSources.RotorDensityCount
import LaplacianGrowth.Potential.DiscreteHarnack
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Stack.Existence

/-!
# No Thin Tentacles: `l.ms-rotor-density`

`chapter-multiple-sources.tex` (pin `65beea4`, "MS"), Lemma `l.ms-rotor-density` (label line 680, statement
lines 681-689, proof lines 692-754). The start of the proof and its Step 1 are in `MultipleSources.RotorDensityCount`;
this file holds Step 2 (lines 731-753) and the lemma (`ms_rotor_density`, whose conclusion is the body of the frozen
`Statement.l_ms_rotor_density`).

The proof of Step 2 follows the book's, step by step, with `θ = 1/(8√153)` (line 732), a vacant site `w` with
`|w - y| < θs` and `B = 𝔹^∙(w, 2θs)` (lines 732-733):

* `B ⊂ 𝔹^∙(x, 2s)`, since `θ < 1/8`, so `|Δf| ≤ 4` on `B` (lines 733-735; `abs_laplacian_odometer_le`).
* `g = f + ∑_{v ∈ B} 𝒢_B(·, v) Δf(v)` equals `f` off `B` (line 736; `KilledGreen.killedGreen_of_not_mem`) and is
  harmonic in `B` by symmetry and `eq:discrete-killed-green-laplacian` (lines 736-738;
  `laplacian_add_sum_green_mul`, with `KilledGreen.killedGreen_symm` and `KilledGreen.killedGreen_poisson`), so
  `g ≥ 0` by the minimum principle `l.discreteMP` (line 738; `zd_discreteMP`).
* `four_mul_sum_green_le`: by the normalization `eq:thegreenkernel` and the exit-time bound `l.ballexittime`,
  `4 ∑_{v ∈ B} 𝒢_B(z, v) = E_z[τ_{∂B}] ≤ (2θs + 1)²` for `z ∈ B` (lines 738-744;
  `KilledGreenFacts.sum_killedGreen_toReal_bdry` and `BallExit.ballexittime`), so `|g - f| ≤ 9θ²s²` on `B` once
  `θs ≥ 1` (line 744).
* `f(w) = 0` gives `g(w) ≤ 9θ²s²`; the discrete Harnack inequality `l.discrete-harnack`
  (`DiscreteHarnack.discrete_harnack`) gives `g ≤ 16 g(w) ≤ 144θ²s²` on `𝔹^∙(w, θs) ∋ y` for large `s`; so
  `f(y) ≤ 153θ²s² = s²/64`, contradicting `eq:ms-rotor-large` (lines 747-750). This is `ball_subset_aggregate`.
* `ncard_zdBallAt_ge`: `𝔹^∙(y, θs)` contains the lattice points `v` with `|v - y|_∞ ≤ θs/2`, at least `(θs)²/4`
  of them once `θs ≥ 2` (lines 751-753); `𝔹^∙(y, θs) ⊂ 𝔹^∙(x, s)` (line 751).
* `ms_rotor_density`: the lemma, with `c = min {θ²/4, 1/S₀²}`, `S₀` the threshold of "large `s`" of both steps:
  for `s < S₀`, "since `x` is occupied, decreasing `c` handles bounded `s`" (line 694).

The rotor aggregate exists (the first conjunct of the frozen statement): `IsRotorStack.exists_isStackAggregate`.

FILL (steps the book leaves to the reader): `expHitTime_bdry_zdBallAt` (translation: the book applies
`l.ballexittime`, stated for disks about `0`, to the disk `B` about `w`; via `KilledGreenFacts.walkPath_add_fun` and
`KilledGreenFacts.hitTime_translate`), `laplacian_add_sum_mul` (the Laplacian of a finite sum), the arithmetic of `θ`
(`theta_facts`: `θ² = 1/(64 · 153)`, `θ < 1/8`), and the thresholds of "large `s`" (line 747): `θs ≥ 2` and
`2θs ≥ R₀`, `R₀` the radius of `l.discrete-harnack`.
-/

open Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.MultipleSources.RotorDensity

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### The exit time of a disk (lines 738-744) -/

/-- FILL (translation): for `z ∈ 𝔹^∙(w, R)`, `E_z[τ_{∂𝔹^∙(w, R)}] = E_{z - w}[τ_{∂𝔹^∙(0, R)}]`. Both exit times are the
first times outside the disk (`ExitDistribution.hitTime_bdry_eq_compl`), and the walk from `z` is the walk from `z - w`
shifted by `w`. -/
theorem expHitTime_bdry_zdBallAt (w z : Fin 2 → ℤ) (R : ℝ) (hz : z ∈ zdBallAt 2 w R) :
    (zd 2).expHitTime ((zd 2).outerBoundary (zdBallAt 2 w R)) z =
      (zd 2).expHitTime ((zd 2).outerBoundary (zdBall 2 R)) (z - w) := by
  have hz' : z - w ∈ zdBall 2 R := hz
  unfold Digraph.expHitTime
  refine MeasureTheory.lintegral_congr fun ω => ?_
  rw [ExitDistribution.hitTime_bdry_eq_compl (by norm_num) _ hz,
    ExitDistribution.hitTime_bdry_eq_compl (by norm_num) _ hz']
  have hw : (zd 2).walkPath z ω = fun n => (zd 2).walkPath (z - w) ω n + w := by
    have := KilledGreenFacts.walkPath_add_fun (z - w) w ω
    rwa [sub_add_cancel] at this
  have hc : (zdBallAt 2 w R)ᶜ = {u | u - w ∈ (zdBall 2 R)ᶜ} := rfl
  rw [hw, hc, KilledGreenFacts.hitTime_translate]

/-- Lines 738-744: by the normalization `eq:thegreenkernel` and the exit-time bound `l.ballexittime`, for `z ∈ B =
𝔹^∙(w, R)`, `4 ∑_{v ∈ B} 𝒢_B(z, v) = E_z[τ_{∂B}] ≤ (R + 1)²` (the book's `R = 2θs`). -/
theorem four_mul_sum_green_le (w z : Fin 2 → ℤ) {R : ℝ} (hR : 0 < R) (hz : z ∈ zdBallAt 2 w R) :
    4 * ∑ v ∈ (PolynomialGrowth.finite_zdBallAt w R).toFinset, (zdKilledGreen 2 (zdBallAt 2 w R) z v).toReal ≤
      (R + 1) ^ 2 := by
  rw [KilledGreenFacts.sum_killedGreen_toReal_bdry (by norm_num) _ _ hz, expHitTime_bdry_zdBallAt w z R hz]
  have hz' : z - w ∈ zdBall 2 R := hz
  obtain ⟨-, hlt⟩ := BallExit.ballexittime 2 (by norm_num) R hR (z - w) hz'
  have hzw : zdNorm (z - w) < R := hz
  have h0 := PotentialKernel.zdNorm_nonneg' (z - w)
  have hsq : zdNorm (z - w) ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have hle := ENNReal.toReal_le_of_le_ofReal (by linarith) hlt.le
  norm_num
  linarith [sq_nonneg (zdNorm (z - w))]

/-! ### The harmonic function `g` (lines 735-738) -/

/-- FILL (the Laplacian of a finite sum): `Δ(f + ∑_{v ∈ S} G_v c_v) = Δf + ∑_{v ∈ S} (ΔG_v) c_v`. -/
theorem laplacian_add_sum_mul (S : Finset (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → ℝ)
    (G : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ) (c : (Fin 2 → ℤ) → ℝ) (z : Fin 2 → ℤ) :
    (zd 2).laplacian (fun u => f u + ∑ v ∈ S, G v u * c v) z =
      (zd 2).laplacian f z + ∑ v ∈ S, (zd 2).laplacian (G v) z * c v := by
  unfold Digraph.laplacian
  simp_rw [Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- Lines 735-738: `g = f + ∑_{v ∈ B} 𝒢_B(·, v) Δf(v)` is harmonic in `B`, by symmetry
(`KilledGreen.killedGreen_symm`) and `eq:discrete-killed-green-laplacian` (`Δ_u 𝒢_B(v, u) = -δ_v(u)` for `u ∈ B`,
`KilledGreen.killedGreen_poisson`). -/
theorem laplacian_add_sum_green_mul {B : Set (Fin 2 → ℤ)} (hB : B.Finite) (f : (Fin 2 → ℤ) → ℝ) {z : Fin 2 → ℤ}
    (hz : z ∈ B) :
    (zd 2).laplacian
      (fun u => f u + ∑ v ∈ hB.toFinset, (zdKilledGreen 2 B u v).toReal * (zd 2).laplacian f v) z = 0 := by
  rw [laplacian_add_sum_mul hB.toFinset f (fun v u => (zdKilledGreen 2 B u v).toReal)]
  have hG : ∀ v, (zd 2).laplacian (fun u => (zdKilledGreen 2 B u v).toReal) z = -(if z = v then 1 else 0) := by
    intro v
    have e : (fun u => (zdKilledGreen 2 B u v).toReal) = fun u => (zdKilledGreen 2 B v u).toReal := by
      funext u
      rw [KilledGreen.killedGreen_symm (by norm_num)]
    rw [e, KilledGreen.killedGreen_poisson (by norm_num) B hB v z hz]
  simp_rw [hG]
  simp [Finset.sum_ite_eq, hB.mem_toFinset.2 hz]

/-! ### Step 2: a disk about `y` is occupied (lines 731-750) -/

/-- `θ = 1/(8√153)` (line 732): `θ > 0`, `θ < 1/8` and `153 θ² = 1/64`. -/
theorem theta_facts : 0 < 1 / (8 * Real.sqrt 153) ∧ 1 / (8 * Real.sqrt 153) < 1 / 8 ∧
    153 * (1 / (8 * Real.sqrt 153)) ^ 2 = 1 / 64 := by
  have hsq : Real.sqrt 153 ^ 2 = 153 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < Real.sqrt 153 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [div_pow, mul_pow, hsq]
    norm_num

/-- Step 2 (lines 731-750): there is an absolute threshold `S₂` such that, for `s ≥ S₂`, `σ = 0` on `𝔹^∙(x, 2s)` and a
site `y` as in `eq:ms-rotor-large` (`|y - x| < 3s/4`, `f(y) > s²/64`), the disk `𝔹^∙(y, θs)` is occupied,
`θ = 1/(8√153)`. A vacant `w` with `|w - y| < θs` would give, on `B = 𝔹^∙(w, 2θs) ⊂ 𝔹^∙(x, 2s)`, the function
`g ≥ 0` with `|g - f| ≤ 9θ²s²`, `g(w) ≤ 9θ²s²`, `g(y) ≤ 16 g(w)` (Harnack, `2θs ≥ R₀`), and `f(y) ≤ 153θ²s² = s²/64`.
The threshold also gives `θs ≥ 2`, used for the count of lines 752-753. -/
theorem ball_subset_aggregate :
    ∃ S₂ : ℝ, (∀ s : ℝ, S₂ ≤ s → 2 ≤ 1 / (8 * Real.sqrt 153) * s) ∧
      ∀ (ρ : Stacks (zd 2)) (σ₀ : (Fin 2 → ℤ) → ℤ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsRotorStack ρ → IsStackAggregate ρ σ₀ A v → (∀ x, 0 ≤ σ₀ x) →
        ∀ (x y : Fin 2 → ℤ) (s : ℝ), S₂ ≤ s → (∀ u ∈ zdBallAt 2 x (2 * s), σ₀ u = 0) →
          zdNorm (y - x) < 3 * s / 4 → s ^ 2 / 64 < (v y : ℝ) / 4 →
            zdBallAt 2 y (1 / (8 * Real.sqrt 153) * s) ⊆ A := by
  obtain ⟨R₀, hR₀⟩ := DiscreteHarnack.discrete_harnack 2 le_rfl
  obtain ⟨hθ0, hθ8, hθ2⟩ := theta_facts
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (8 * Real.sqrt 153) := ⟨_, rfl⟩
  rw [← hθ] at hθ0 hθ8 hθ2 ⊢
  have hθS : ∀ s : ℝ, max (2 / θ) (R₀ / (2 * θ)) ≤ s → 2 ≤ θ * s := by
    intro s hs
    have := le_trans (le_max_left _ _) hs
    rw [div_le_iff₀ hθ0] at this
    linarith
  refine ⟨max (2 / θ) (R₀ / (2 * θ)), hθS, fun ρ σ₀ A v hρ hagg h₀ x y s hs hσ hyx hfy w hw => ?_⟩
  -- the thresholds of "large `s`": `θs ≥ 2` and `2θs ≥ R₀`
  have hθs : 2 ≤ θ * s := hθS s hs
  have hR₀s : R₀ ≤ 2 * θ * s := by
    have := le_trans (le_max_right _ _) hs
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hs0 : 0 < s := by
    by_contra h
    have : θ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0.le (not_lt.1 h)
    linarith
  have hθs8 : θ * s < s / 8 := by nlinarith
  have hwy : zdNorm (w - y) < θ * s := hw
  -- suppose that `w` is vacant (line 732); then `f(w) = 0` (line 747)
  by_contra hwA
  have hfw : (v w : ℝ) / 4 = 0 := by rw [odometer_eq_zero_of_not_mem hagg hwA]; simp
  -- `B = 𝔹^∙(w, 2θs) ⊂ 𝔹^∙(x, 2s)`, so `|Δf| ≤ 4` on `B` (lines 733-735)
  set B := zdBallAt 2 w (2 * θ * s) with hBdef
  have hB : B.Finite := PolynomialGrowth.finite_zdBallAt w (2 * θ * s)
  have hwB : w ∈ B := GrowthLemma.mem_zdBallAt_self w (by positivity)
  have hyB : y ∈ B := by
    show zdNorm (y - w) < 2 * θ * s
    rw [zdNorm_sub_comm]
    linarith
  have hBσ : ∀ u ∈ B, σ₀ u = 0 := by
    intro u hu
    have hu' : zdNorm (u - w) < 2 * θ * s := hu
    refine hσ u ?_
    show zdNorm (u - x) < 2 * s
    have h1 := zdNorm_sub_le_add u w y
    have h2 := zdNorm_sub_le_add u y x
    linarith
  set f : (Fin 2 → ℤ) → ℝ := fun u => (v u : ℝ) / 4 with hf
  have hΔ : ∀ u ∈ B, |(zd 2).laplacian f u| ≤ 4 := fun u hu => abs_laplacian_odometer_le hρ hagg h₀ (hBσ u hu)
  -- `g = f + ∑_{v ∈ B} 𝒢_B(·, v) Δf(v)` (line 736)
  set g : (Fin 2 → ℤ) → ℝ :=
    fun u => f u + ∑ v' ∈ hB.toFinset, (zdKilledGreen 2 B u v').toReal * (zd 2).laplacian f v' with hg
  have hgoff : ∀ u ∉ B, g u = f u := by
    intro u hu
    simp only [hg, add_eq_left]
    exact Finset.sum_eq_zero fun v' _ => by rw [KilledGreen.killedGreen_of_not_mem B u v' hu]; simp
  have hgharm : ∀ u ∈ B, (zd 2).laplacian g u = 0 := fun u hu => laplacian_add_sum_green_mul hB f hu
  -- `|g - f| ≤ 4 ∑_{v ∈ B} 𝒢_B(z, v) ≤ (2θs + 1)² ≤ 9θ²s²` on `B` (lines 738-744)
  have hgf : ∀ u ∈ B, |g u - f u| ≤ 9 * θ ^ 2 * s ^ 2 := by
    intro u hu
    have hsum : |g u - f u| ≤ 4 * ∑ v' ∈ hB.toFinset, (zdKilledGreen 2 B u v').toReal := by
      simp only [hg, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v' hv' => ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΔ v' (hB.mem_toFinset.1 hv')) ENNReal.toReal_nonneg
    have hexit := four_mul_sum_green_le w u (by positivity : (0 : ℝ) < 2 * θ * s) hu
    have h9 : (2 * θ * s + 1) ^ 2 ≤ 9 * θ ^ 2 * s ^ 2 := by nlinarith
    linarith
  -- `g ≥ 0` by the minimum principle (line 738)
  have hf0 : ∀ u, 0 ≤ f u := fun u => by positivity
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ B
    · obtain ⟨-, hmin⟩ := zd_discreteMP 2 (by norm_num) B hB ⟨w, hwB⟩ g fun u hu => (hgharm u hu).le
      obtain ⟨y', hy', hy'u⟩ := hmin u (Or.inl hu)
      have := hgoff y' hy'.1
      linarith [hf0 y']
    · rw [hgoff u hu]; exact hf0 u
  -- `g(w) ≤ 9θ²s²` (line 747) and Harnack: `g(y) ≤ 16 g(w) ≤ 144θ²s²` (lines 747-749)
  have hgw : g w ≤ 9 * θ ^ 2 * s ^ 2 := by
    have := (abs_le.1 (hgf w hwB)).2
    have hfw' : f w = 0 := hfw
    rw [hfw'] at this
    linarith
  have hharn := hR₀ w (2 * θ * s) hR₀s g (fun u _ => hg0 u) (fun u hu _ => hgharm u hu) y
    (show zdNorm (y - w) < 2 * θ * s / 2 by rw [zdNorm_sub_comm]; linarith) w
    (show zdNorm (w - w) < 2 * θ * s / 2 by rw [GrowthLemma.zdNorm_sub_self]; positivity)
  -- `f(y) ≤ 153θ²s² = s²/64` (line 750), contradicting `eq:ms-rotor-large`
  have hgy := (abs_le.1 (hgf y hyB)).1
  have hfy' : f y ≤ 153 * θ ^ 2 * s ^ 2 := by
    norm_num at hharn
    linarith
  have h153 : 153 * θ ^ 2 * s ^ 2 = s ^ 2 / 64 := by
    rw [show 153 * θ ^ 2 * s ^ 2 = (153 * θ ^ 2) * s ^ 2 by ring, hθ2]
    ring
  have hfy'' : f y = (v y : ℝ) / 4 := rfl
  linarith

/-! ### The count (lines 751-753) and the lemma -/

/-- Lines 751-753: for `t ≥ 2`, the disk `𝔹^∙(y, t)` contains the lattice points `v` with `|v - y|_∞ ≤ t/2`, at least
`t²/4` of them. -/
theorem ncard_zdBallAt_ge (y : Fin 2 → ℤ) {t : ℝ} (ht : 2 ≤ t) : t ^ 2 / 4 ≤ ((zdBallAt 2 y t).ncard : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊t / 2⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ t / 2 := by rw [hk]; exact Nat.floor_le (by linarith)
  have hk2 : t / 2 < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  set box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun i => Finset.Icc (y i - k) (y i + k) with hbox
  have hsub : (box : Set (Fin 2 → ℤ)) ⊆ zdBallAt 2 y t := by
    intro u hu
    rw [Finset.mem_coe, hbox, Fintype.mem_piFinset] at hu
    have hcoord : ∀ i, (((u - y) i : ℤ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      intro i
      have h := Finset.mem_Icc.1 (hu i)
      have h1 : |(((u - y) i : ℤ) : ℝ)| ≤ k := by
        rw [abs_le]
        simp only [Pi.sub_apply, Int.cast_sub]
        constructor
        · have : ((y i : ℤ) : ℝ) - k ≤ u i := by exact_mod_cast h.1
          linarith
        · have : ((u i : ℤ) : ℝ) ≤ y i + k := by exact_mod_cast h.2
          linarith
      exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have hn := PotentialKernel.zdNorm_sq (u - y)
    have h0 := PotentialKernel.zdNorm_nonneg' (u - y)
    show zdNorm (u - y) < t
    have hlt : zdNorm (u - y) ^ 2 < t ^ 2 := by
      have := hcoord 0
      have := hcoord 1
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hlt
  have hcard : box.card = (2 * k + 1) ^ 2 := by
    rw [hbox, Fintype.card_piFinset]
    simp only [Int.card_Icc, Fin.prod_univ_two]
    have : ∀ a : ℤ, (a + k + 1 - (a - k)).toNat = 2 * k + 1 := fun a => by omega
    rw [this, this]
    ring
  have hle := Set.ncard_le_ncard hsub (PolynomialGrowth.finite_zdBallAt y t)
  rw [Set.ncard_coe_finset, hcard] at hle
  have hle' : ((2 * k + 1) ^ 2 : ℝ) ≤ (zdBallAt 2 y t).ncard := by exact_mod_cast hle
  have h2k : t / 2 ≤ 2 * k + 1 := by linarith
  nlinarith

/-- `l.ms-rotor-density` ("No Thin Tentacles", MS label 680, statement lines 681-689, proof lines 692-754): the body of
the frozen `Statement.l_ms_rotor_density`. The rotor aggregate exists (`IsRotorStack.exists_isStackAggregate`); for
`s` at least the threshold `S₀` of Steps 1 and 2, Step 1 (`exists_large_odometer`) gives `y`, Step 2
(`ball_subset_aggregate`) gives `𝔹^∙(y, θs) ⊂ A ∩ 𝔹^∙(x, s)`, and `ncard_zdBallAt_ge` counts `(θs)²/4` sites; for
`1 ≤ s < S₀`, `x` is occupied, and `c ≤ 1/S₀²` (line 694). -/
theorem ms_rotor_density :
    ∃ c : ℝ, 0 < c ∧
      ∀ σ : (Fin 2 → ℤ) → ℕ, (Function.support σ).Finite →
        ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
          (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v) ∧
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate ρ (fun y => (σ y : ℤ)) A v →
            ∀ x ∈ A, ∀ s : ℝ, 1 ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), σ y = 0) →
              c * s ^ 2 ≤ ((A ∩ zdBallAt 2 x s).ncard : ℝ) := by
  obtain ⟨S₁, hS₁, hstep1⟩ := exists_large_odometer
  obtain ⟨S₂, hS₂θ, hstep2⟩ := ball_subset_aggregate
  obtain ⟨hθ0, hθ8, -⟩ := theta_facts
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (8 * Real.sqrt 153) := ⟨_, rfl⟩
  rw [← hθ] at hθ0 hθ8
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = max S₁ S₂ := ⟨_, rfl⟩
  have hS₀1 : 1 ≤ S₀ := hS₀ ▸ le_trans hS₁ (le_max_left _ _)
  refine ⟨min (θ ^ 2 / 4) (1 / S₀ ^ 2), lt_min (by positivity) (by positivity), fun σ hfin ρ hρ => ⟨?_, ?_⟩⟩
  · -- the rotor aggregate exists
    refine hρ.exists_isStackAggregate (fun x => Int.natCast_nonneg _) (hfin.subset fun y hy => ?_)
    intro h
    exact hy (by simp [h])
  intro A v hagg x hxA s hs hσ
  have h₀ : ∀ y, 0 ≤ (fun y => (σ y : ℤ)) y := fun y => Int.natCast_nonneg _
  have hσ' : ∀ y ∈ zdBallAt 2 x (2 * s), (fun y => (σ y : ℤ)) y = 0 := fun y hy => by simp [hσ y hy]
  have hfinAx : (A ∩ zdBallAt 2 x s).Finite := (PolynomialGrowth.finite_zdBallAt x s).inter_of_right A
  rcases lt_or_ge s S₀ with hsS | hsS
  · -- bounded `s`: `x` is occupied (line 694)
    have hx : x ∈ A ∩ zdBallAt 2 x s := ⟨hxA, GrowthLemma.mem_zdBallAt_self x (by linarith)⟩
    have h1 : (1 : ℝ) ≤ (A ∩ zdBallAt 2 x s).ncard := by
      exact_mod_cast (Set.ncard_pos hfinAx).2 ⟨x, hx⟩
    have h2 : 1 / S₀ ^ 2 * s ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact pow_le_pow_left₀ (by linarith) hsS.le 2
    calc min (θ ^ 2 / 4) (1 / S₀ ^ 2) * s ^ 2 ≤ 1 / S₀ ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s)
      _ ≤ 1 := h2
      _ ≤ _ := h1
  · -- large `s`: Steps 1 and 2 (lines 709-753)
    rw [hS₀] at hsS
    have hS₁s : S₁ ≤ s := le_trans (le_max_left _ _) hsS
    have hS₂s : S₂ ≤ s := le_trans (le_max_right _ _) hsS
    obtain ⟨y, hyx, hfy⟩ := hstep1 ρ _ A v hρ hagg h₀ x hxA s hS₁s hσ'
    have hball := hstep2 ρ _ A v hρ hagg h₀ x y s hS₂s hσ' hyx hfy
    have hθs : 2 ≤ θ * s := by rw [hθ]; exact hS₂θ s hS₂s
    rw [← hθ] at hball
    -- `𝔹^∙(y, θs) ⊂ A ∩ 𝔹^∙(x, s)` (line 751) and the count (lines 751-753)
    have hθs8 : θ * s < s / 8 := by nlinarith
    have hsub : zdBallAt 2 y (θ * s) ⊆ A ∩ zdBallAt 2 x s := by
      intro u hu
      refine ⟨hball hu, ?_⟩
      have hu' : zdNorm (u - y) < θ * s := hu
      have := zdNorm_sub_le_add u y x
      show zdNorm (u - x) < s
      linarith
    have hcount := ncard_zdBallAt_ge y hθs
    have hle : ((zdBallAt 2 y (θ * s)).ncard : ℝ) ≤ (A ∩ zdBallAt 2 x s).ncard := by
      exact_mod_cast Set.ncard_le_ncard hsub hfinAx
    calc min (θ ^ 2 / 4) (1 / S₀ ^ 2) * s ^ 2 ≤ θ ^ 2 / 4 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg s)
      _ = (θ * s) ^ 2 / 4 := by ring
      _ ≤ _ := hcount.trans hle

end LaplacianGrowth.MultipleSources.RotorDensity
