import LaplacianGrowth.Growth.IDLA.BoxShellsReflection

/-!
# `l.boxshells`: the hitting distribution of a hyperplane

`chapter-idla-single-source.tex` (pin `65beea4`), statement lines 440-450, proof lines 464-530: for `d ≥ 2` there is
`c = c(d) > 0` such that, if `y_1 = h ≥ 1` and `Π = {x : x_1 = 0}`, then `P_y{X_{τ_Π} = z} ≥ c h^{1-d}` for every
`z ∈ Π ∩ 𝒬(y, h)`. The main result is `boxshells`, in the form of `Book.Statement.l_boxshells`.

The proof follows the book. The hyperplane is `Π = {x : x_i = 0}` for a coordinate `i : Fin d` (the book's `x_1` is
`i = 0`), so that the walk lemmas carry no proof of `0 < d`.

* Translation by `-z` (lines 468-470): `zdHitProb_translate_hyperplane`.
* Step 1 (lines 472-505), the identity `P_y{X_{τ_Π} = 0} = 𝒢(y - 𝐞_1) - 𝒢(y + 𝐞_1)` (line 474). A path of length `k`
  from `y` is given by its `k` steps, out-edge indices of `zd d` (`pathOfSteps`); each has probability `(2d)^{-k}`
  (lines 482-483, `driverLaw_walkSteps_eq`), so an event of the first `k` steps has probability the number of its paths
  times `(2d)^{-k}` (`driverLaw_walk_event`). Reflecting across `Π` the part of a path after its first visit to `Π`
  (`reflectAfterHit`) is the bijection of lines 477-480 (`card_visit_eq`); the paths that first hit `Π` at `0` at time
  `k+1` are the paths from `y` to `𝐞_1` that do not visit `Π`, followed by the step to `0` (lines 480-482,
  `card_firstHit_eq`). This gives the display of lines 484-488 (`hitAt_succ`); the symmetry `x ↦ -x` (lines 489-490,
  `walkProb_reflect`), the sum over `0 ≤ k ≤ t` (lines 490-497, `hitBy_eq_greenN`) and the limit `t → ∞`
  (lines 498-503) give `hitProb_eq_green`.
* Step 2 (lines 507-523): `boxPhi` (lines 510-511), its derivative (lines 511-512, `hasDerivAt_boxPhi`),
  `t.greenasymp` in the form `𝒢(x) = φ(|x|²) + O(|x|^{-d})` (lines 508-509, `green_sub_boxPhi`), the bounds on the
  squared norms and the mean value theorem (lines 512-521, `green_diff_large`), and `h_0` (lines 522-523,
  `hitProb_ge_large`).
* Step 3 (lines 525-529): the path of lines 525-527 (`exists_steps_to_zero`) and the bound of line 528
  (`hitProb_ge_path`); the constant `c` of line 529 in `boxshells`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.IDLA
open LaplacianGrowth BallExit

variable {d : ℕ}

/-! ### Step 2: large `h` -/

/-- `φ(u)` of Step 2 (65beea4 lines 510-511): `a_d u^{(2-d)/2}` for `d ≥ 3` and `-(1/4π) log u - κ` for `d = 2`. -/
noncomputable def boxPhi (d : ℕ) (u : ℝ) : ℝ :=
  if d = 2 then -(1 / (4 * Real.pi)) * Real.log u - potentialKappa else greenConstAd d * u ^ ((2 - (d : ℝ)) / 2)

/-- `φ'(u) = -u^{-d/2}/(2d ω_d)` in both cases, since `ω_2 = π` (65beea4 lines 511-512). -/
theorem hasDerivAt_boxPhi (hd : 2 ≤ d) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (boxPhi d) (-(u ^ (-(d : ℝ) / 2)) / (2 * d * unitBallVolume d)) u := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
  · have hf : boxPhi 2 = fun u => -(1 / (4 * Real.pi)) * Real.log u - potentialKappa := by
      funext u
      simp [boxPhi]
    rw [hf]
    have h := ((Real.hasDerivAt_log hu.ne').const_mul (-(1 / (4 * Real.pi)))).sub_const potentialKappa
    refine h.congr_deriv ?_
    rw [Continuum.BallPotential.unitBallVolume_two]
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have := Real.pi_pos
    field_simp
    ring
  · have hf : boxPhi d = fun u => greenConstAd d * u ^ ((2 - (d : ℝ)) / 2) := by
      funext u
      simp [boxPhi, show d ≠ 2 by omega]
    rw [hf]
    have h := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl hu.ne')).const_mul (greenConstAd d)
    refine h.congr_deriv ?_
    rw [show (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 by ring, greenConstAd]
    have hω := GreenContinuum.unitBallVolume_pos d
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-- `t.greenasymp` (library form of `Book.t_greenasymp`) as used in Step 2 (65beea4 lines 508-509):
`𝒢(x) = φ(|x|²) + O(|x|^{-d})`. -/
theorem green_sub_boxPhi (hd : 2 ≤ d) : ∃ C R : ℝ, ∀ x : Fin d → ℤ, R ≤ zdNorm x →
    |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C * zdNorm x ^ (-(d : ℝ)) := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
  · obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_two
    refine ⟨C, R, fun x hx => ?_⟩
    have e1 : zdGreen 2 x = -potentialKernel 2 x := by simp [zdGreen]
    have e2 : boxPhi 2 (zdNorm x ^ 2) = -(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa := by
      simp only [boxPhi, if_true, Real.log_pow]
      push_cast
      ring
    rw [e1, e2]
    exact_mod_cast h x hx
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_ge_three e (by omega)
    refine ⟨C, R, fun x hx => ?_⟩
    have e2 : boxPhi (e + 1) (zdNorm x ^ 2) = greenConstAd (e + 1) * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ)) := by
      simp only [boxPhi, if_neg (show e + 1 ≠ 2 by omega)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zdNorm_nonneg x)]
      congr 2
      push_cast
      ring
    rw [e2]
    exact h x hx

/-- Step 2, the mean value theorem (65beea4 lines 512-519): if `h²/4 ≤ u_- < u_+ ≤ (d+2)h²` with `u_+ - u_- = 4h`
(the squared norms of `y ∓ 𝐞_1`), then, since `|φ'|` is decreasing,
`φ(u_-) - φ(u_+) ≥ 2 h^{1-d}/(d ω_d (d+2)^{d/2})`. -/
theorem boxPhi_sub_ge (hd : 2 ≤ d) {h um up : ℝ} (hh0 : 0 < h) (hum_lo : h ^ 2 / 4 ≤ um)
    (hup_hi : up ≤ (d + 2) * h ^ 2) (hlt : um < up) (hdiff : up - um = 4 * h) :
    2 * ((d + 2 : ℝ) ^ (-(d : ℝ) / 2) / (d * unitBallVolume d)) * h ^ (1 - (d : ℝ)) ≤
      boxPhi d um - boxPhi d up := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hum_pos : 0 < um := lt_of_lt_of_le (by positivity) hum_lo
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (boxPhi d)
    (fun u => -(u ^ (-(d : ℝ) / 2)) / (2 * d * unitBallVolume d)) hlt
    (fun u hu => (hasDerivAt_boxPhi hd (lt_of_lt_of_le hum_pos hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hasDerivAt_boxPhi hd (lt_trans hum_pos hu.1))
  have hξ0 : 0 < ξ := lt_trans hum_pos hξ1
  have hmvt : boxPhi d um - boxPhi d up = ξ ^ (-(d : ℝ) / 2) / (2 * d * unitBallVolume d) * (4 * h) := by
    rw [← hdiff]
    have hne : up - um ≠ 0 := (sub_pos.2 hlt).ne'
    rw [eq_div_iff hne, neg_div, neg_mul] at hξ
    linarith
  have hpow : ((d + 2 : ℝ) * h ^ 2) ^ (-(d : ℝ) / 2) ≤ ξ ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hξ0 (le_trans hξ2.le hup_hi) (by linarith)
  have hsplit : ((d + 2 : ℝ) * h ^ 2) ^ (-(d : ℝ) / 2) = (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * h ^ (-(d : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast h 2,
      ← Real.rpow_mul hh0.le]
    congr 2
    push_cast
    ring
  have hh1d : h ^ (1 - (d : ℝ)) = h * h ^ (-(d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hh0, Real.rpow_one]
  rw [hmvt, hh1d]
  have h2dω : 0 < 2 * d * unitBallVolume d := by positivity
  rw [hsplit] at hpow
  have hhd : 0 < h ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hh0 _
  rw [div_mul_eq_mul_div, le_div_iff₀ h2dω]
  have hdω : 0 < (d : ℝ) * unitBallVolume d := by positivity
  calc 2 * ((d + 2 : ℝ) ^ (-(d : ℝ) / 2) / (d * unitBallVolume d)) * (h * h ^ (-(d : ℝ))) *
        (2 * d * unitBallVolume d)
      = (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * h ^ (-(d : ℝ)) * (4 * h) := by
        field_simp
        ring
    _ ≤ ξ ^ (-(d : ℝ) / 2) * (4 * h) := by
        apply mul_le_mul_of_nonneg_right hpow
        positivity

/-- Step 2, the error term of `t.greenasymp` (65beea4 lines 508-509 and 518): at a site `x` with `|x|² ≥ h²/4`, so
`|x| ≥ h/2`, `|𝒢(x) - φ(|x|²)| ≤ C' 2^d h^{-d}` once `h ≥ 2R`. -/
theorem abs_green_sub_boxPhi_le {C R C' h : ℝ} (hCR : ∀ x : Fin d → ℤ, R ≤ zdNorm x →
      |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C * zdNorm x ^ (-(d : ℝ)))
    (hC' : C' = max C 0) (hh0 : 0 < h) (hhR' : 2 * R ≤ h) (x : Fin d → ℤ) (hx : h ^ 2 / 4 ≤ zdNorm x ^ 2) :
    |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C' * 2 ^ d * h ^ (-(d : ℝ)) := by
  have hC'0 : 0 ≤ C' := hC' ▸ le_max_right _ _
  have hnorm_lo : ∀ x : Fin d → ℤ, h ^ 2 / 4 ≤ zdNorm x ^ 2 → h / 2 ≤ zdNorm x := by
    intro x hx
    have := zdNorm_nonneg x
    nlinarith
  have hxn := hnorm_lo x hx
  have h1 := hCR x (by linarith)
  have h2 : zdNorm x ^ (-(d : ℝ)) ≤ (h / 2) ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hxn (by linarith)
  have h3 : (h / 2) ^ (-(d : ℝ)) = 2 ^ d * h ^ (-(d : ℝ)) := by
    rw [Real.div_rpow hh0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    field_simp
  have h4 : 0 ≤ zdNorm x ^ (-(d : ℝ)) := Real.rpow_nonneg (zdNorm_nonneg x) _
  calc |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C * zdNorm x ^ (-(d : ℝ)) := h1
    _ ≤ C' * zdNorm x ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right (hC' ▸ le_max_left _ _) h4
    _ ≤ C' * (h / 2) ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left h2 hC'0
    _ = C' * 2 ^ d * h ^ (-(d : ℝ)) := by rw [h3]; ring

/-- Step 2 (65beea4 lines 507-523): there is `h_0 ≥ 2` such that
`𝒢(y - 𝐞_1) - 𝒢(y + 𝐞_1) ≥ (d+2)^{-d/2} h^{1-d}/(d ω_d)` for `h ≥ h_0`, `y_1 = h` and `|y_j| ≤ h`: the squared norms of
`y ± 𝐞_1` lie between `(h-1)² ≥ h²/4` and `(d+2)h²` (lines 512-514) and differ by `4h`, `|φ'|` is decreasing, and
the mean value theorem gives the bound of lines 516-521 (`boxPhi_sub_ge`), with the `O(h^{-d})` term from
`|y ± 𝐞_1| ≥ h/2` (`abs_green_sub_boxPhi_le`). -/
theorem green_diff_large (hd : 2 ≤ d) : ∃ h₀ : ℕ, 2 ≤ h₀ ∧ ∀ i : Fin d, ∀ h : ℕ, h₀ ≤ h → ∀ y : Fin d → ℤ,
    y i = h → (∀ j, |y j| ≤ h) →
      (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * (h : ℝ) ^ (1 - (d : ℝ)) / (d * unitBallVolume d) ≤
        zdGreen d (y - Pi.single i 1) - zdGreen d (y + Pi.single i 1) := by
  obtain ⟨C, R, hCR⟩ := green_sub_boxPhi hd
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set K : ℝ := (d + 2 : ℝ) ^ (-(d : ℝ) / 2) / (d * unitBallVolume d) with hKdef
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (by linarith) _) (mul_pos (by linarith) hω)
  set C' : ℝ := max C 0 with hC'
  refine ⟨⌈max (2 * R) (2 ^ (d + 1) * C' / K)⌉₊ + 2, by omega, fun i h hh y hyi hyj => ?_⟩
  have hceil := Nat.le_ceil (max (2 * R) (2 ^ (d + 1) * C' / K))
  have hhR : (h : ℝ) ≥ ⌈max (2 * R) (2 ^ (d + 1) * C' / K)⌉₊ + 2 := by exact_mod_cast hh
  have hh2 : (2 : ℝ) ≤ h := by linarith [Nat.cast_nonneg (α := ℝ) ⌈max (2 * R) (2 ^ (d + 1) * C' / K)⌉₊]
  have hh0 : (0 : ℝ) < h := by linarith
  have hhR' : 2 * R ≤ h := by linarith [le_max_left (2 * R) (2 ^ (d + 1) * C' / K)]
  have hhK : 2 ^ (d + 1) * C' ≤ K * h := by
    have := le_max_right (2 * R) (2 ^ (d + 1) * C' / K)
    rw [div_le_iff₀ hK] at this
    nlinarith
  -- the squared norms of `y ± 𝐞_1`
  have hyi' : ((y i : ℤ) : ℝ) = h := by exact_mod_cast hyi
  have hnsq_lo : (h : ℝ) ^ 2 ≤ nsq y := by
    have := Finset.single_le_sum (f := fun j => ((y j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hyi'] at this
    exact this
  have hnsq_hi : nsq y ≤ d * (h : ℝ) ^ 2 := by
    have : ∀ j, ((y j : ℤ) : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 := fun j => by
      have h1 : |((y j : ℤ) : ℝ)| ≤ h := by exact_mod_cast hyj j
      exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    calc nsq y = ∑ j, ((y j : ℤ) : ℝ) ^ 2 := rfl
      _ ≤ ∑ _j : Fin d, (h : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => this j
      _ = d * (h : ℝ) ^ 2 := by simp
  have hum : zdNorm (y - Pi.single i 1) ^ 2 = nsq y - 2 * h + 1 := by
    rw [zdNorm_sq, nsq_sub_single, hyi']
  have hup : zdNorm (y + Pi.single i 1) ^ 2 = nsq y + 2 * h + 1 := by
    rw [zdNorm_sq, nsq_add_single, hyi']
  set um := zdNorm (y - Pi.single i 1) ^ 2 with humdef
  set up := zdNorm (y + Pi.single i 1) ^ 2 with hupdef
  have hum_lo : (h : ℝ) ^ 2 / 4 ≤ um := by rw [hum]; nlinarith
  have hup_hi : up ≤ (d + 2) * (h : ℝ) ^ 2 := by rw [hup]; nlinarith
  have hlt : um < up := by rw [hum, hup]; linarith
  have hdiff : up - um = 4 * h := by rw [hum, hup]; ring
  -- the mean value theorem (lines 512-519)
  have hmain : 2 * K * (h : ℝ) ^ (1 - (d : ℝ)) ≤ boxPhi d um - boxPhi d up :=
    boxPhi_sub_ge hd hh0 hum_lo hup_hi hlt hdiff
  have hh1d : (h : ℝ) ^ (1 - (d : ℝ)) = h * (h : ℝ) ^ (-(d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hh0, Real.rpow_one]
  -- the error terms (lines 508-509, 518)
  have herr : ∀ x : Fin d → ℤ, (h : ℝ) ^ 2 / 4 ≤ zdNorm x ^ 2 →
      |zdGreen d x - boxPhi d (zdNorm x ^ 2)| ≤ C' * 2 ^ d * (h : ℝ) ^ (-(d : ℝ)) :=
    abs_green_sub_boxPhi_le hCR hC' hh0 hhR'
  have he1 := herr (y - Pi.single i 1) hum_lo
  have he2 := herr (y + Pi.single i 1) (by rw [← hupdef]; linarith)
  have hfin : 2 ^ (d + 1) * C' * (h : ℝ) ^ (-(d : ℝ)) ≤ K * (h : ℝ) ^ (1 - (d : ℝ)) := by
    rw [hh1d, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhK (Real.rpow_nonneg hh0.le _)
  have hKform : (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * (h : ℝ) ^ (1 - (d : ℝ)) / (d * unitBallVolume d) =
      K * (h : ℝ) ^ (1 - (d : ℝ)) := by
    rw [hKdef]
    ring
  rw [hKform]
  rw [← humdef] at he1
  rw [← hupdef] at he2
  have := abs_le.1 he1
  have := abs_le.1 he2
  rw [pow_succ] at hfin
  linarith

/-- Step 2 with Step 1 (65beea4 lines 516-523): `P_y{X_{τ_Π} = 0} ≥ (d+2)^{-d/2} h^{1-d}/(d ω_d)` for `h ≥ h_0`. -/
theorem hitProb_ge_large (hd : 2 ≤ d) : ∃ h₀ : ℕ, 2 ≤ h₀ ∧ ∀ i : Fin d, ∀ h : ℕ, h₀ ≤ h → ∀ y : Fin d → ℤ,
    y i = h → (∀ j, |y j| ≤ h) →
      (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * (h : ℝ) ^ (1 - (d : ℝ)) / (d * unitBallVolume d) ≤
        zdHitProb d (hyperplane i) y 0 := by
  obtain ⟨h₀, hh₀, hlarge⟩ := green_diff_large hd
  refine ⟨h₀, hh₀, fun i h hh y hyi hyj => ?_⟩
  rw [hitProb_eq_green hd i (by rw [hyi]; exact_mod_cast (show 1 ≤ h by omega))]
  exact hlarge i h hh y hyi hyj

/-! ### Step 3: small `h` -/

/-- The index `i` of the step `+𝐞_i` of `zd d`. -/
def posStep (i : Fin d) : Fin (2 * d) := ⟨i.val, by have := i.isLt; omega⟩

theorem head_posStep (i : Fin d) (x : Fin d → ℤ) : (zd d).head x (posStep i) = x + Pi.single i 1 := by
  funext j
  have := j.isLt
  rw [head_apply]
  simp only [posStep, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem pathOfSteps_cons (x : Fin d → ℤ) {m : ℕ} (k : Fin (2 * d)) (t : Fin m → Fin (2 * d)) :
    ∀ j, pathOfSteps x (Fin.cons k t : Fin (m + 1) → Fin (2 * d)) (j + 1) = pathOfSteps ((zd d).head x k) t j := by
  intro j
  induction j with
  | zero =>
    rw [pathOfSteps_succ _ _ (Nat.succ_pos m)]
    rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j m with hjm | hjm
    · rw [pathOfSteps_succ _ _ (by omega : j + 1 < m + 1), ih, pathOfSteps_succ _ _ hjm]
      rfl
    · rw [pathOfSteps_succ_of_le _ _ (by omega : m + 1 ≤ j + 1), ih, pathOfSteps_succ_of_le _ _ hjm]

/-- A step toward `0` in the coordinate `j`, where `x_j ≠ 0`. -/
theorem exists_step_toward (x : Fin d → ℤ) (j : Fin d) (hxj : x j ≠ 0) :
    ∃ k : Fin (2 * d), (∀ l, l ≠ j → (zd d).head x k l = x l) ∧ (0 < x j → (zd d).head x k j = x j - 1) ∧
      ((zd d).head x k j).natAbs + 1 = (x j).natAbs := by
  rcases lt_or_gt_of_ne hxj with hneg | hpos
  · refine ⟨posStep j, fun l hl => ?_, fun h => absurd h (not_lt.2 hneg.le), ?_⟩
    · rw [head_posStep]
      simp [hl]
    · rw [head_posStep]
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
  · refine ⟨negStep j, fun l hl => ?_, fun _ => ?_, ?_⟩
    · rw [head_negStep]
      simp [hl]
    · rw [head_negStep]
      simp
    · rw [head_negStep]
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega

theorem sum_natAbs_step {x x' : Fin d → ℤ} (j : Fin d) (hoth : ∀ l, l ≠ j → x' l = x l)
    (hj : (x' j).natAbs + 1 = (x j).natAbs) : ∑ l, (x' l).natAbs + 1 = ∑ l, (x l).natAbs := by
  have : ∑ l ∈ Finset.univ.erase j, (x' l).natAbs = ∑ l ∈ Finset.univ.erase j, (x l).natAbs :=
    Finset.sum_congr rfl fun l hl => by rw [hoth l (Finset.ne_of_mem_erase hl)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), this]
  omega

/-- The path of Step 3 (65beea4 lines 525-527): from `x` with `x_i ≥ 1`, steps parallel to `Π` bring the other
coordinates to `0`, then `x_i` steps toward `Π` reach `0`, where the path first hits `Π`. Its length is `∑_j |x_j|`. -/
theorem exists_steps_to_zero (i : Fin d) : ∀ m : ℕ, ∀ x : Fin d → ℤ, (x = 0 ∨ 1 ≤ x i) → ∑ j, (x j).natAbs = m →
    ∃ t : Fin m → Fin (2 * d), pathOfSteps x t m = 0 ∧ ∀ j < m, pathOfSteps x t j ∉ hyperplane i := by
  intro m
  induction m with
  | zero =>
    intro x _ hx
    refine ⟨Fin.elim0, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    show x = 0
    funext j
    have := (Finset.sum_eq_zero_iff.1 hx) j (Finset.mem_univ j)
    simpa using this
  | succ m ih =>
    intro x hx hsum
    have hxi : 1 ≤ x i := by
      rcases hx with rfl | hx
      · simp at hsum
      · exact hx
    have hcons : ∀ k : Fin (2 * d), (∃ t' : Fin m → Fin (2 * d), pathOfSteps ((zd d).head x k) t' m = 0 ∧
        ∀ j < m, pathOfSteps ((zd d).head x k) t' j ∉ hyperplane i) →
        ∃ t : Fin (m + 1) → Fin (2 * d), pathOfSteps x t (m + 1) = 0 ∧
          ∀ j < m + 1, pathOfSteps x t j ∉ hyperplane i := by
      rintro k ⟨t', ht0, htoff⟩
      refine ⟨Fin.cons k t', by rw [pathOfSteps_cons, ht0], fun j hj => ?_⟩
      rcases j with _ | j
      · show x i ≠ 0
        omega
      · rw [pathOfSteps_cons]
        exact htoff j (by omega)
    by_cases hoth : ∃ j, j ≠ i ∧ x j ≠ 0
    · obtain ⟨j, hji, hxj⟩ := hoth
      obtain ⟨k, hk1, -, hk3⟩ := exists_step_toward x j hxj
      apply hcons k
      refine ih _ (Or.inr (by rw [hk1 i (Ne.symm hji)]; exact hxi)) ?_
      have := sum_natAbs_step j hk1 hk3
      omega
    · simp only [not_exists, not_and, not_not] at hoth
      obtain ⟨k, hk1, hk2, hk3⟩ := exists_step_toward x i (by omega)
      apply hcons k
      refine ih _ ?_ ?_
      · by_cases h1 : x i = 1
        · left
          funext l
          by_cases hl : l = i
          · subst hl
            rw [hk2 (by omega), h1]
            rfl
          · rw [hk1 l hl, hoth l hl]
            rfl
        · right
          rw [hk2 (by omega)]
          omega
      · have := sum_natAbs_step i hk1 hk3
        omega

/-- Step 3 (65beea4 lines 525-528): if `y_1 = h ≥ 1` and `|y_j| ≤ h`, the walk follows the path of Step 3, of at most
`(d-1)h + h = dh` steps, with probability at least `(2d)^{-dh}`, so `P_y{X_{τ_Π} = 0} ≥ (2d)^{-dh}`. -/
theorem hitProb_ge_path (hd : 1 ≤ d) (i : Fin d) {y : Fin d → ℤ} {h : ℕ} (hyi : y i = h) (hh : 1 ≤ h)
    (hyj : ∀ j, |y j| ≤ h) : ((2 * d : ℝ)⁻¹) ^ (d * h) ≤ zdHitProb d (hyperplane i) y 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨m, hmdef⟩ : ∃ m, ∑ j, (y j).natAbs = m := ⟨_, rfl⟩
  have hm : m ≤ d * h := by
    rw [← hmdef]
    calc ∑ j, (y j).natAbs ≤ ∑ _j : Fin d, h := Finset.sum_le_sum fun j _ => by
          have := hyj j
          rw [abs_le] at this
          omega
      _ = d * h := by simp
  obtain ⟨t, ht0, htoff⟩ := exists_steps_to_zero i m y (Or.inr (by rw [hyi]; exact_mod_cast hh)) hmdef
  have hsub : {ω | walkSteps hd m ω = t} ⊆ {ω | Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) ≠ ⊤ ∧
      (zd d).walkPath y ω (Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω)).toNat = 0} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hpath : ∀ j ≤ m, (zd d).walkPath y ω j = pathOfSteps y t j := fun j hj => by
      rw [walkPath_eq_pathOfSteps hd y ω m j hj, hω]
    have hT : Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) = m :=
      (Digraph.hitT_eq_nat_iff _ _ _).2 ⟨by rw [hpath m le_rfl, ht0]; rfl,
        fun j hj => by rw [hpath j hj.le]; exact htoff j hj⟩
    rw [hT, ENat.toNat_coe, hpath m le_rfl, ht0]
    exact ⟨ENat.coe_ne_top _, rfl⟩
  have hle := measure_mono (μ := driverLaw) hsub
  rw [driverLaw_walkSteps_eq hd] at hle
  have hd' : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold zdHitProb
  calc ((2 * d : ℝ)⁻¹) ^ (d * h) ≤ ((2 * d : ℝ)⁻¹) ^ m :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd') hm
    _ = (((2 * d : ℝ≥0∞)⁻¹) ^ m).toReal := by
        simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) hle

/-! ### The lemma -/

/-- Translation by `-z` maps `Π` to itself (65beea4 lines 468-470): `P_y{X_{τ_Π} = z} = P_{y-z}{X_{τ_Π} = 0}`
(translation invariance of the walk, `walkPath_start_add`). -/
theorem zdHitProb_translate_hyperplane (hd : 1 ≤ d) (i : Fin d) (y z : Fin d → ℤ) (hz : z i = 0) :
    zdHitProb d (hyperplane i) y z = zdHitProb d (hyperplane i) (y - z) 0 := by
  unfold zdHitProb
  have hw : ∀ ω, (zd d).walkPath (y - z) ω = fun n => -z + (zd d).walkPath y ω n := fun ω => by
    funext n
    rw [PolynomialGrowth.walkPath_start_add hd (y - z), PolynomialGrowth.walkPath_start_add hd y]
    abel
  have hT : ∀ ω, Digraph.hitTime (hyperplane i) ((zd d).walkPath (y - z) ω) =
      Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) := fun ω => by
    rw [hw]
    exact PolynomialGrowth.hitTime_add_left (-z) _ _ (fun w => by simp [hz]) _
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq, hT]
  rw [hw]
  simp only [neg_add_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.symm⟩

/-- `l.boxshells` (65beea4 lines 440-450, proof lines 464-530): for `d ≥ 2` there is `c = c(d) > 0` such that, if
`y_1 = h ≥ 1` and `Π = {x : x_1 = 0}`, then `P_y{X_{τ_Π} = z} ≥ c h^{1-d}` for every `z ∈ Π ∩ 𝒬(y, h)`. With
`c = min{(d+2)^{-d/2}/(d ω_d), (2d)^{-d h_0}}` (line 529): translation by `-z` (lines 468-470), then Steps 1 and 2 for
`h ≥ h_0` (`hitProb_ge_large`) and Step 3 for `h < h_0` (`hitProb_ge_path`). -/
theorem boxshells (d : ℕ) (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z := by
  set i : Fin d := ⟨0, by omega⟩ with hi
  obtain ⟨h₀, hh₀, hlarge⟩ := hitProb_ge_large hd
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set K : ℝ := (d + 2 : ℝ) ^ (-(d : ℝ) / 2) / (d * unitBallVolume d) with hKdef
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos (by linarith) _) (mul_pos (by linarith) hω)
  have hP : (0 : ℝ) < ((2 * d : ℝ)⁻¹) ^ (d * h₀) := by positivity
  refine ⟨min K (((2 * d : ℝ)⁻¹) ^ (d * h₀)), lt_min hK hP, fun h hh y hy z hz hzc => ?_⟩
  have hyz : (y - z) i = h := by
    simp only [Pi.sub_apply]
    rw [hy, hz, sub_zero]
  have hyz' : ∀ j, |(y - z) j| ≤ h := fun j => by
    have := mem_zdCube.1 hzc j
    rw [abs_sub_comm] at this
    simpa using this
  change _ ≤ zdHitProb d (hyperplane i) y z
  rw [zdHitProb_translate_hyperplane (by omega) i y z hz]
  have hh1 : (h : ℝ) ^ (1 - (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hh) (by linarith)
  have hh0 : (0 : ℝ) ≤ (h : ℝ) ^ (1 - (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_or_gt h₀ h with hbig | hsmall
  · calc min K (((2 * d : ℝ)⁻¹) ^ (d * h₀)) * (h : ℝ) ^ (1 - (d : ℝ)) ≤ K * (h : ℝ) ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hh0
      _ = (d + 2 : ℝ) ^ (-(d : ℝ) / 2) * (h : ℝ) ^ (1 - (d : ℝ)) / (d * unitBallVolume d) := by
          rw [hKdef]
          ring
      _ ≤ _ := hlarge i h hbig (y - z) hyz hyz'
  · have hd' : (1 : ℝ) ≤ 2 * d := by linarith
    calc min K (((2 * d : ℝ)⁻¹) ^ (d * h₀)) * (h : ℝ) ^ (1 - (d : ℝ)) ≤
          ((2 * d : ℝ)⁻¹) ^ (d * h₀) * (h : ℝ) ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hh0
      _ ≤ ((2 * d : ℝ)⁻¹) ^ (d * h₀) := mul_le_of_le_one_right hP.le hh1
      _ ≤ ((2 * d : ℝ)⁻¹) ^ (d * h) :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd') (Nat.mul_le_mul_left d hsmall.le)
      _ ≤ _ := hitProb_ge_path (by omega) i hyz hh hyz'

end LaplacianGrowth.IDLA
