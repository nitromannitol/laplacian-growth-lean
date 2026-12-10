import LaplacianGrowth.Potential.KilledGreenScaling
import LaplacianGrowth.Continuum.DirichletUniqueness

/-!
# The killed Green function of a lattice ball converges to the Green function of the ball

`chapter-discrete-potential-theory.tex` (pin `65beea4`), `l.killed-green-convergence` (statement lines 1325-1341, proof lines 1343-1474):
for `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)` and `K ⊂ B × B` compact and disjoint from the diagonal, there are `C`, `R₀` depending only on `d`, `r`,
`K` with `|R^{d-2} 𝒢_{𝔹^∙_{rR}}(x, y) - 𝒢_B(x/R, y/R)| ≤ C/R` for `R ≥ R₀` and `x, y ∈ 𝔹^∙_{rR}` with `(x/R, y/R) ∈ K`, where
`𝒢_B(ξ, η) = 𝒢(ξ - η) - h_η(ξ)` and `h_η` is the harmonic function in `B` with boundary values `𝒢(· - η)`.

* `exists_eps` (Step 2, lines 1372-1379): the choice of `ε ∈ (0, r/4)` with `|η| ≤ r - 2ε` and `|ξ - η| ≥ 2ε` on `K`.
* `eq_imageGreen` (Step 2, line 1392, "so it is the function `h_η` of the statement"): a function continuous on `𝔹̄(0, r)`, harmonic in `B`,
  equal to `𝒢(· - η)` on `∂B`, is the image function `ImageGreen.imageGreen d r η` (uniqueness for the Dirichlet problem on a ball,
  `Continuum.eq_of_isHarmonicR_of_eq_on_sphere`).
* `exit_image_error` (Step 4, lines 1453-1465): `|E_x h_η(X_τ/R) - h_η(ξ)| ≤ (r + ε)² M R⁻² / 24`, from `t.dirichletconvergenceC2`(b) at the
  single mesh size `δ = 1/R` (`ExitExpectation.zdExitExp_phi_error`) and the uniform bound `M` of the fourth derivatives of `h_η`
  (`ImageGreen.imageGreen_deriv_bound`, lines 1409-1411).
* `killed_green_convergence` (lines 1466-1474): the combination of `eq:killed-green-exit` (`KilledGreenScaling.exit_estimate`),
  `eq:killed-green-boundary` (`KilledGreenScaling.exit_boundary_replace`) and Step 4; it states the body of the frozen
  `Statement.l_killed_green_convergence` (the library does not import `Book`).

The threshold is the book's `R₀ = 2/ε` (line 1424), chosen, like `C`, before `h`: `eq:killed-green-scaling` holds for every
`R > 0` (`KilledGreenScaling.scaledGreen_asymp`, with the FILL `KilledGreenScaling.bound_of_ne_zero`), and `R ≥ 2/ε` gives
`1/R < ε` for Step 4 (line 1456) and `R⁻² ≤ (ε/2) R⁻¹` for the final `O(R⁻²) ⊆ O(R⁻¹)` (line 1470, FILL
`div_sq_le_of_two_div_le`).
-/

open Set Metric

namespace LaplacianGrowth.KilledGreenConvergence

variable {d : ℕ}

/-- The choice of `ε` (book lines 1372-1379): there is `ε ∈ (0, r/4)` with `|η| ≤ r - 2ε` and `|ξ - η| ≥ 2ε` for all `(ξ, η) ∈ K`.
FILL (the book says "choose"): the continuous function `(ξ, η) ↦ min (r - |η|) |ξ - η|` is positive on the compact set `K`
(`K ⊆ B × B`, `K` off the diagonal), so it has a positive lower bound `a` on `K` (`IsCompact.exists_forall_le'`, also for `K = ∅`);
take `ε = min (r/8) (a/2)`. -/
theorem exists_eps {r : ℝ} (hr : 0 < r) {K : Set (EucSpace d × EucSpace d)} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 r ×ˢ ball 0 r) (hdiag : ∀ p ∈ K, p.1 ≠ p.2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r / 4 ∧ ∀ p ∈ K, ‖p.2‖ ≤ r - 2 * ε ∧ 2 * ε ≤ ‖p.1 - p.2‖ := by
  have hcont : ContinuousOn (fun p : EucSpace d × EucSpace d => min (r - ‖p.2‖) ‖p.1 - p.2‖) K :=
    (Continuous.min (continuous_const.sub continuous_snd.norm) (continuous_fst.sub continuous_snd).norm).continuousOn
  have hpos : ∀ p ∈ K, (0 : ℝ) < min (r - ‖p.2‖) ‖p.1 - p.2‖ := by
    intro p hp
    have h2 : p.2 ∈ ball (0 : EucSpace d) r := (hKB hp).2
    rw [mem_ball_zero_iff] at h2
    exact lt_min (by linarith) (norm_pos_iff.2 (sub_ne_zero.2 (hdiag p hp)))
  obtain ⟨a, ha, hab⟩ := hK.exists_forall_le' hcont hpos
  refine ⟨min (r / 8) (a / 2), lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith),
    fun p hp => ?_⟩
  have h1 := hab p hp
  have h2 : min (r / 8) (a / 2) ≤ a / 2 := min_le_right _ _
  exact ⟨by linarith [min_le_left (r - ‖p.2‖) ‖p.1 - p.2‖], by linarith [min_le_right (r - ‖p.2‖) ‖p.1 - p.2‖]⟩

/-- The identification of `h_η` (book line 1392, "so it is the function `h_η` of the statement"): for `η ∈ B`, a function `u` that is
continuous on `𝔹̄(0, r)`, harmonic in `B` and equal to `𝒢(· - η)` on `∂B` agrees on `𝔹̄(0, r)` with the image function
`h_η = ImageGreen.imageGreen d r η` of lines 1381-1388.  The image function has these three properties
(`ImageGreen.imageGreen_isHarmonicR_ball`, `imageGreen_continuousOn_closedBall`, `imageGreen_sphere`, lines 1388-1392), and the Dirichlet
problem on a ball has at most one solution (`Continuum.eq_of_isHarmonicR_of_eq_on_sphere`, the uniqueness the book uses here without
comment). -/
theorem eq_imageGreen (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {η : EucSpace d} (hη : η ∈ ball (0 : EucSpace d) r) {u : EucSpace d → ℝ}
    (huc : ContinuousOn u (closedBall 0 r)) (hu : IsHarmonicR d (ball 0 r) u)
    (hb : ∀ x ∈ sphere (0 : EucSpace d) r, u x = contGreen d (x - η)) :
    ∀ x ∈ closedBall (0 : EucSpace d) r, u x = ImageGreen.imageGreen d r η x := by
  have hη' : ‖η‖ < r := mem_ball_zero_iff.1 hη
  refine Continuum.eq_of_isHarmonicR_of_eq_on_sphere hd hu (ImageGreen.imageGreen_isHarmonicR_ball hr hη') huc
    (ImageGreen.imageGreen_continuousOn_closedBall hr hη') fun x hx => ?_
  rw [hb x hx, ImageGreen.imageGreen_sphere hr η (mem_sphere_zero_iff_norm.1 hx)]

/-- Step 4 (book lines 1453-1465): there is `M`, depending only on `d`, `r`, `ε`, such that for `1/R < ε`, `|η| ≤ r - 2ε` and
`x ∈ 𝔹^∙_{rR}`, `|E_x h_η(X_τ/R) - h_η(x/R)| ≤ (r + ε)² M R⁻² / 24`.  The function `z ↦ E_{Rz} h_η(X_τ/R)` is discrete harmonic in
`R⁻¹ 𝔹^∙_{rR}` with boundary values `h_η` (`l.exitharmonic` after scaling), and `t.dirichletconvergenceC2`(b) with `δ = 1/R` and
`Ω = 𝔹(0, r + ε)` gives the bound (`ExitExpectation.zdExitExp_phi_error`); `h_η` is harmonic and `C⁴` in `𝔹(0, r + ε)`
(`ImageGreen.imageGreen_isHarmonicR`, `imageGreen_contDiffOn_top`, line 1409), and `M` bounds its fourth derivatives there uniformly in `η`
(`ImageGreen.imageGreen_deriv_bound`, lines 1409-1411). -/
theorem exit_image_error (hd : 1 ≤ d) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ R : ℝ, 0 < R → R⁻¹ < ε → ∀ η : EucSpace d, ‖η‖ ≤ r - 2 * ε → ∀ x ∈ zdBall d (r * R),
      |zdExitExp d (zdBall d (r * R)) (fun v => ImageGreen.imageGreen d r η (R⁻¹ • zdToEuc d v)) x -
          ImageGreen.imageGreen d r η (R⁻¹ • zdToEuc d x)| ≤ (r + ε) ^ 2 * M / 24 / R ^ 2 := by
  obtain ⟨M, hM⟩ := ImageGreen.imageGreen_deriv_bound (d := d) hr hε 4
  refine ⟨M, fun R hR hRε η hη x hx => ?_⟩
  have hAr : zdBall d (r * R) ⊆ zdBall d (r / R⁻¹) := fun z hz => by rwa [div_inv_eq_mul]
  have h4 : ContDiffOn ℝ 4 (ImageGreen.imageGreen d r η) (ball 0 (r + ε)) :=
    (ImageGreen.imageGreen_contDiffOn_top hr hε hη).of_le (WithTop.coe_le_coe.2 le_top)
  have he : (r + ε) ^ 2 * R⁻¹ ^ 2 * M / 24 = (r + ε) ^ 2 * M / 24 / R ^ 2 := by field_simp
  rw [← he]
  exact ExitExpectation.zdExitExp_phi_error hd (inv_pos.2 hR) hRε (PolynomialGrowth.finite_zdBall _) hAr
    (ImageGreen.imageGreen_isHarmonicR hr hε hη) h4 (hM η hη) x hx

/-- The threshold `R ≥ R₀ = 2/ε` of line 1424 gives `1/R ≤ ε/2`. -/
theorem inv_le_half_of_two_div_le {ε R : ℝ} (hε : 0 < ε) (hR : 2 / ε ≤ R) : R⁻¹ ≤ ε / 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [inv_le_comm₀ hR0 (by positivity), inv_div]
  exact hR

/-- FILL (the final `O(R⁻²) ⊆ O(R⁻¹)`, book line 1470): for `R ≥ 2/ε`, a bound `c/R²` is at most `|c| (ε/2) / R`. -/
theorem div_sq_le_of_two_div_le {ε R : ℝ} (hε : 0 < ε) (hR : 2 / ε ≤ R) (c : ℝ) : c / R ^ 2 ≤ |c| * (ε / 2) / R := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  calc c / R ^ 2 ≤ |c| / R ^ 2 := by gcongr; exact le_abs_self c
    _ = |c| * R⁻¹ / R := by ring
    _ ≤ |c| * (ε / 2) / R := by gcongr; exact inv_le_half_of_two_div_le hε hR

/-- `l.killed-green-convergence` (book lines 1325-1341, proof 1343-1474), the body of the frozen `Statement.l_killed_green_convergence`.
Proof, following the book: choose `ε` (`exists_eps`, lines 1372-1379); the constants come from `eq:killed-green-exit`
(`KilledGreenScaling.exit_estimate`, `C₁`, lines 1423-1438), `eq:killed-green-boundary` (`KilledGreenScaling.exit_boundary_replace`,
`C₂`, lines 1440-1451) and Step 4 (`exit_image_error`, `M`, lines 1453-1465), all depending only on `d`, `r`, `ε`, so they are chosen before
`h`; `C = |C₁| ε/2 + |C₂| + |(r + ε)² M / 24| ε/2` and `R₀ = 2/ε` (line 1424, as printed).  For
`(ξ, η) = (x/R, y/R) ∈ K` the function `h_η` of the statement is the image function (`eq_imageGreen`, line 1392), and
`R^{d-2} 𝒢_A(x, y) = 𝒢(ξ - η) - E_x 𝒢(X_τ/R - η) + O(R⁻²) = 𝒢(ξ - η) - E_x h_η(X_τ/R) + O(R⁻¹) = 𝒢(ξ - η) - h_η(ξ) + O(R⁻¹)`
(lines 1466-1474), with `R⁻² ≤ (ε/2) R⁻¹` for `R ≥ 2/ε` (FILL). -/
theorem killed_green_convergence : ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ, 0 < r → ∀ K : Set (EucSpace d × EucSpace d),
    IsCompact K → K ⊆ Metric.ball 0 r ×ˢ Metric.ball 0 r → (∀ p ∈ K, p.1 ≠ p.2) →
    ∃ C R₀ : ℝ, ∀ h : EucSpace d → EucSpace d → ℝ,
      (∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧ IsHarmonicR d (Metric.ball 0 r) (h y) ∧
        ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y)) →
      ∀ R : ℝ, 0 < R → R₀ ≤ R → ∀ x y : Fin d → ℤ, x ∈ zdBall d (r * R) → y ∈ zdBall d (r * R) →
        (R⁻¹ • zdToEuc d x, R⁻¹ • zdToEuc d y) ∈ K →
          |R ^ (d - 2) * (zdKilledGreen d (zdBall d (r * R)) x y).toReal -
              (contGreen d (R⁻¹ • zdToEuc d x - R⁻¹ • zdToEuc d y) - h (R⁻¹ • zdToEuc d y) (R⁻¹ • zdToEuc d x))| ≤ C / R := by
  intro d hd r hr K hK hKB hdiag
  have hd1 : 1 ≤ d := by omega
  -- Step 2: the choice of `ε` (lines 1372-1379)
  obtain ⟨ε, hε, -, hKε⟩ := exists_eps hr hK hKB hdiag
  -- the constants, depending only on `d`, `r`, `ε`
  obtain ⟨C₁, hC₁⟩ := KilledGreenScaling.exit_estimate hd hε
  obtain ⟨C₂, hC₂⟩ := KilledGreenScaling.exit_boundary_replace hd hr hε
  obtain ⟨M, hM⟩ := exit_image_error hd1 hr hε
  refine ⟨|C₁| * (ε / 2) + |C₂| + |(r + ε) ^ 2 * M / 24| * (ε / 2), 2 / ε,
    fun h hh R hR hR₀ x y hx _ hK' => ?_⟩
  obtain ⟨hηr, hξη⟩ := hKε _ hK'
  have hξB : R⁻¹ • zdToEuc d x ∈ ball (0 : EucSpace d) r := (hKB hK').1
  have hηB : R⁻¹ • zdToEuc d y ∈ ball (0 : EucSpace d) r := (hKB hK').2
  -- the threshold `R ≥ 2/ε` (line 1424) gives `1/R < ε` (line 1456)
  have hRε : R⁻¹ < ε := by
    have := inv_le_half_of_two_div_le hε hR₀
    linarith
  -- `eq:killed-green-exit` (Step 3), `eq:killed-green-boundary` under `E_x` (Step 3) and Step 4
  have e1 := hC₁ r R hR x y hx hηr hξη
  have e2 := hC₂ R hR hRε.le x hx _ hηr
  have e3 := hM R hR hRε _ hηr x hx
  -- the function `h_η` of the statement is the image function (line 1392)
  rw [eq_imageGreen hd1 hr hηB (hh _ hηB).1 (hh _ hηB).2.1 (hh _ hηB).2.2 _ (ball_subset_closedBall hξB)]
  -- `O(R⁻²) ⊆ O(R⁻¹)` for `R ≥ 2/ε` (line 1470, FILL)
  have k1 := div_sq_le_of_two_div_le hε hR₀ C₁
  have k3 := div_sq_le_of_two_div_le hε hR₀ ((r + ε) ^ 2 * M / 24)
  have k2 : C₂ / R ≤ |C₂| / R := by gcongr; exact le_abs_self C₂
  have hsplit : (|C₁| * (ε / 2) + |C₂| + |(r + ε) ^ 2 * M / 24| * (ε / 2)) / R =
      |C₁| * (ε / 2) / R + |C₂| / R + |(r + ε) ^ 2 * M / 24| * (ε / 2) / R := by ring
  rw [hsplit]
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

end LaplacianGrowth.KilledGreenConvergence
