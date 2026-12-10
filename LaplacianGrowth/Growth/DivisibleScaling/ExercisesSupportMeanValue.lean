import LaplacianGrowth.Growth.DivisibleScaling.ExercisesSupport

/-!
# A Harnack inequality and an exact mean value property from point source divisible sandpiles

`chapter-divisible-zd-scaling.tex` and `chapter-solutions.tex` (pin `65beea4`).

* `x.discreteharnack` (solution lines 3049-3088), `discreteharnack`: with `q₀ = R - c`, `q₁ = R - r - 3c` and
  `η_{q,w}` the final configuration of the divisible sandpile from `ω_d q^d δ_w`: `η_{q₀,0}` fills `𝔹^∙_{R-2c}` and lives
  in `𝔹^∙_R`, `η_{q₁,x}` lives in `𝔹^∙(x, q₁ + c) ⊂ 𝔹^∙_{R-2c}`, so `η_{q₁,x} ≤ η_{q₀,0}`; both odometers are positive
  only inside `𝔹^∙_R`; `eq:divsandmeanvalue` for both and `h ≥ 0` give `h(x) ≤ (q₀/q₁)^d h(0)`.
* `x.exact-lattice-mean-value` (solution lines 3090-3116), `exact_lattice_mean_value`: `c = 2c₀` with `c₀` the constant
  of `x.supportofdivisiblesandpile`; `σ ≡ 0` if `r ≤ c₀`; otherwise `σ` is the final configuration of the divisible
  sandpile from `ω_d q^d δ₀`, `q = r - c₀`, and `eq:divsandmeanvalue` with conservation of mass gives (iii).

FILL: conservation of mass `∑_y σ_∞(y) = m` (solution line 3109, "by conservation of mass") is `eq:divsandmeanvalue`
for `h ≡ 1` (`finsum_divFinal_single`); the translation of `x.supportofdivisiblesandpile` (solution line 3059, "applied
after translation") is `divFinal_single`; a thorough toppling sequence of `ℤ^d` (`Digraph.exists_isThorough`).
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling

open Digraph

variable {d : ℕ}

/-- The conclusion of `x.supportofdivisiblesandpile` for the constant `c` (the form of `supportofdivisiblesandpile`). -/
def SupportInclusions (d : ℕ) (c : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
    zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ∧
      {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ⊆ zdBall d (pointSourceRadius d m + c)

/-- FILL (solution line 3059, "applied after translation"): the conclusion of `x.supportofdivisiblesandpile` for
`M δ_w`: `σ_∞` lives in `𝔹^∙(w, r + c)` (translation, `divFinal_single`). -/
theorem divFinal_single_pos_norm (hd : 1 ≤ d) {c : ℝ} (H : SupportInclusions d c) {M : ℝ} (hM : 0 < M)
    (w : Fin d → ℤ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v) {y : Fin d → ℤ}
    (hy : 0 < (zd d).divFinal (Pi.single w M) v y) : zdNorm (y - w) < pointSourceRadius d M + c := by
  rw [divFinal_single hd w M hv hv y] at hy
  exact (H M hM v hv).2.2 hy

/-- `0 ≤ σ_∞` for `σ = M δ_w`, `M ≥ 0` (translate of `pointSource_divFinal_nonneg`). -/
theorem divFinal_single_nonneg (hd : 1 ≤ d) (w : Fin d → ℤ) {M : ℝ} (hM : 0 ≤ M) {v : ℕ → (Fin d → ℤ)}
    (hv : IsThorough v) (y : Fin d → ℤ) : 0 ≤ (zd d).divFinal (Pi.single w M) v y := by
  rw [divFinal_single hd w M hv hv y]
  exact pointSource_divFinal_nonneg hd hM hv _

/-- `x.discreteharnack` (solution lines 3049-3088). Let `q₀ = R - c`, `q₁ = R - r - 3c` (positive), and `η_{q,w}` the
final configuration from `ω_d q^d δ_w` (radius `q`, `pointSourceRadius_volume_mul_pow`). By
`x.supportofdivisiblesandpile` (the hypothesis `H`), `η_{q₀,0}` lives in `𝔹^∙_{q₀+c} = 𝔹^∙_R` and its odometer is positive
on `𝔹^∙_{q₀-c} = 𝔹^∙_{R-2c}`, where `η_{q₀,0} = 1` by `l.odom-support` (i); after translation `η_{q₁,x}` lives in
`𝔹^∙(x, q₁ + c) ⊂ 𝔹^∙_{r+q₁+c} = 𝔹^∙_{R-2c}`; hence `η_{q₁,x} ≤ η_{q₀,0}`, stable configurations being at most `1`
(lines 3051-3067). By `l.odom-support` (i) both odometers are positive only where the final configuration is `1`, hence
inside `𝔹^∙_R` where `h` is harmonic; by `eq:divsandmeanvalue`, `ω_d q₁^d h(x) = ∑ η_{q₁,x} h` and
`ω_d q₀^d h(0) = ∑ η_{q₀,0} h` (lines 3069-3079); `h ≥ 0` gives `h(x) ≤ (q₀/q₁)^d h(0)` (lines 3080-3087). -/
theorem discreteharnack (hd : 2 ≤ d) {c : ℝ} (H : SupportInclusions d c) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hrR : r < R - 3 * c) {h : (Fin d → ℤ) → ℝ} (hh0 : ∀ x, 0 ≤ h x)
    (hharm : ∀ x ∈ zdBall d R, (zd d).laplacian h x = 0) {x : Fin d → ℤ} (hx : x ∈ zdBall d r) :
    h x ≤ ((R - c) / (R - r - 3 * c)) ^ d * h 0 := by
  have hd1 : 1 ≤ d := by omega
  have hω := GreenContinuum.unitBallVolume_pos d
  have hdeg : ∀ y, 1 ≤ (zd d).deg y := fun _ => show 1 ≤ 2 * d by omega
  -- `q₀ = R - c` and `q₁ = R - r - 3c` are positive (line 3057)
  obtain ⟨q0, hq0⟩ : ∃ q, q = R - c := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q, q = R - r - 3 * c := ⟨_, rfl⟩
  rw [← hq0, ← hq1]
  have hq1p : 0 < q1 := by linarith
  have hq0p : 0 < q0 := by
    rcases le_or_gt 0 c with hc | hc <;> linarith
  obtain ⟨M0, hM0⟩ : ∃ M, M = unitBallVolume d * q0 ^ d := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M, M = unitBallVolume d * q1 ^ d := ⟨_, rfl⟩
  have hM0p : 0 < M0 := by rw [hM0]; exact mul_pos hω (pow_pos hq0p d)
  have hM1p : 0 < M1 := by rw [hM1]; exact mul_pos hω (pow_pos hq1p d)
  have hr0 : pointSourceRadius d M0 = q0 := by rw [hM0]; exact pointSourceRadius_volume_mul_pow hd1 hq0p.le
  have hr1 : pointSourceRadius d M1 = q1 := by rw [hM1]; exact pointSourceRadius_volume_mul_pow hd1 hq1p.le
  haveI : Nonempty (Fin d → ℤ) := ⟨0⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → (Fin d → ℤ), IsThorough v := Digraph.exists_isThorough
  -- `η_{q₀,0}`: odometer positive on `𝔹^∙_{q₀-c}`, support in `𝔹^∙_{q₀+c} = 𝔹^∙_R`
  obtain ⟨hin0, -, hsupp0⟩ := H M0 hM0p v hv
  rw [hr0] at hin0 hsupp0
  have hη0nn : ∀ y, 0 ≤ (zd d).divFinal (Pi.single 0 M0) v y := pointSource_divFinal_nonneg hd1 hM0p.le hv
  have hη1nn : ∀ y, 0 ≤ (zd d).divFinal (Pi.single x M1) v y := divFinal_single_nonneg hd1 x hM1p.le hv
  have hη1le : ∀ y, (zd d).divFinal (Pi.single x M1) v y ≤ 1 := fun y =>
    Pi.le_def.1 ((zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg _ (single_divStabilizes hd1 x M1).1 v hv).2.1.2 y
  have hsuppR : ∀ y, 0 < (zd d).divFinal (Pi.single 0 M0) v y → y ∈ zdBall d R := fun y hy => by
    have := hsupp0 hy
    simp only [zdBall, Set.mem_setOf_eq] at this ⊢
    linarith
  -- `η_{q₁,x} ≤ η_{q₀,0}` (lines 3059-3067)
  have hle : ∀ y, (zd d).divFinal (Pi.single x M1) v y ≤ (zd d).divFinal (Pi.single 0 M0) v y := by
    intro y
    rcases le_or_gt ((zd d).divFinal (Pi.single x M1) v y) 0 with hy | hy
    · exact hy.trans (hη0nn y)
    · have h1 : zdNorm (y - x) < q1 + c := by
        have := divFinal_single_pos_norm hd1 H hM1p x hv hy
        rwa [hr1] at this
      have h2 : zdNorm y ≤ zdNorm (y - x) + zdNorm x := by
        have := PolynomialGrowth.zdNorm_add_le' (y - x) x
        rwa [sub_add_cancel] at this
      have hxr : zdNorm x < r := hx
      have hy0 : y ∈ zdBall d (q0 - c) := by
        show zdNorm y < q0 - c
        linarith
      rw [pointSource_divFinal_eq_one hd1 M0 hv (hin0 hy0)]
      exact hη1le y
  -- both odometers are positive only inside `𝔹^∙_R` (lines 3069-3071)
  have hharm0 : ∀ y, 0 < (zd d).divOdometerLim (Pi.single 0 M0) v y → (zd d).laplacian h y = 0 := by
    intro y hy
    have h1 : (zd d).divFinal (Pi.single 0 M0) v y = 1 := pointSource_divFinal_eq_one hd1 M0 hv hy
    exact hharm y (hsuppR y (by rw [h1]; exact one_pos))
  have hharm1 : ∀ y, 0 < (zd d).divOdometerLim (Pi.single x M1) v y → (zd d).laplacian h y = 0 := by
    intro y hy
    have h1 : (zd d).divFinal (Pi.single x M1) v y = 1 :=
      (zd d).divFinal_eq_one_of_pos (zd_isSimple d) hdeg _ (single_divStabilizes hd1 x M1).1 v hv y hy
    exact hharm y (hsuppR y (by linarith [hle y]))
  -- `eq:divsandmeanvalue` for both sandpiles (lines 3072-3079)
  have hfin0 : (Function.support ((zd d).divFinal (Pi.single 0 M0) v)).Finite :=
    (PolynomialGrowth.finite_zdBall R).subset fun y hy => hsuppR y (lt_of_le_of_ne (hη0nn y) (Ne.symm hy))
  have hfin1 : (Function.support ((zd d).divFinal (Pi.single x M1) v)).Finite :=
    (PolynomialGrowth.finite_zdBall R).subset fun y hy =>
      hsuppR y (lt_of_lt_of_le (lt_of_le_of_ne (hη1nn y) (Ne.symm hy)) (hle y))
  have mv0 := finsum_divFinal_single_mul hd1 0 M0 hv hfin0 h hharm0
  have mv1 := finsum_divFinal_single_mul hd1 x M1 hv hfin1 h hharm1
  -- `h ≥ 0` and `η_{q₁,x} ≤ η_{q₀,0}` (lines 3080-3087)
  have hsum : ∑ᶠ y, (zd d).divFinal (Pi.single x M1) v y * h y ≤
      ∑ᶠ y, (zd d).divFinal (Pi.single 0 M0) v y * h y :=
    finsum_le_finsum'
      (hfin1.subset fun y hy => left_ne_zero_of_mul hy) (hfin0.subset fun y hy => left_ne_zero_of_mul hy)
      (fun y => mul_le_mul_of_nonneg_right (hle y) (hh0 y))
  rw [mv0, mv1, hM0, hM1] at hsum
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq1p d)]
  refine le_of_mul_le_mul_left ?_ hω
  calc unitBallVolume d * (h x * q1 ^ d) = unitBallVolume d * q1 ^ d * h x := by ring
    _ ≤ unitBallVolume d * q0 ^ d * h 0 := hsum
    _ = unitBallVolume d * (q0 ^ d * h 0) := by ring

/-- Conservation of mass for `σ = M δ_w` (FILL, solution line 3109): `∑_y σ_∞(y) = M`, `eq:divsandmeanvalue` for
`h ≡ 1`. -/
theorem finsum_divFinal_single (hd : 1 ≤ d) (w : Fin d → ℤ) (M : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (hfin : (Function.support ((zd d).divFinal (Pi.single w M) v)).Finite) :
    ∑ᶠ y, (zd d).divFinal (Pi.single w M) v y = M := by
  have h := finsum_divFinal_single_mul hd w M hv hfin (fun _ => 1) (fun y _ => by simp [Digraph.laplacian])
  simpa only [mul_one] using h

/-- `x.exact-lattice-mean-value` (solution lines 3090-3116). Let `c₀ > 0` be the constant of
`x.supportofdivisiblesandpile` (`supportofdivisiblesandpile`) and `c = 2c₀`. If `r ≤ c₀`, `σ ≡ 0`: `𝔹^∙_{r-c}` is empty
(lines 3092-3094). If `r > c₀`, `q = r - c₀` and `σ` the final configuration from `ω_d q^d δ₀` (radius `q`): the odometer
is positive on `𝔹^∙_{q-c₀}` and `supp σ ⊂ 𝔹^∙_{q+c₀}`, so by `l.odom-support` (i) `σ = 1` on `𝔹^∙_{q-c₀} = 𝔹^∙_{r-c}`
and `supp σ ⊂ 𝔹^∙_r` (lines 3096-3106); for `h` harmonic on `𝔹^∙_r`, `eq:divsandmeanvalue` applies since the odometer
lives in `𝔹^∙_r`, and with conservation of mass gives `∑ σ h = h(0) ∑ σ`, which is (iii) (lines 3107-3115). -/
theorem exact_lattice_mean_value (hd : 2 ≤ d) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → ∃ σ : (Fin d → ℤ) → ℝ,
      (∀ x, 0 ≤ σ x ∧ σ x ≤ 1) ∧
      (∀ x ∈ zdBall d (r - c), σ x = 1) ∧
      (∀ x, x ∉ zdBall d r → σ x = 0) ∧
      ∀ h : (Fin d → ℤ) → ℝ, (∀ x ∈ zdBall d r, (zd d).laplacian h x = 0) →
        ∑ᶠ x, σ x * (h x - h 0) = 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c0, hc0, H⟩ := supportofdivisiblesandpile hd
  refine ⟨2 * c0, fun r hr => ?_⟩
  rcases le_or_gt r c0 with hrc | hrc
  · -- `r ≤ c₀`: `σ ≡ 0`
    refine ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun x hx => ?_, fun _ _ => rfl, fun h _ => by simp⟩
    exfalso
    have hx' : zdNorm x < r - 2 * c0 := hx
    linarith [BallExit.zdNorm_nonneg x]
  · -- `r > c₀`: `q = r - c₀`, `σ = η_{q,0}`
    obtain ⟨q, hq⟩ : ∃ q, q = r - c0 := ⟨_, rfl⟩
    have hqp : 0 < q := by linarith
    obtain ⟨M, hM⟩ : ∃ M, M = unitBallVolume d * q ^ d := ⟨_, rfl⟩
    have hMp : 0 < M := by rw [hM]; exact mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hqp d)
    have hrad : pointSourceRadius d M = q := by rw [hM]; exact pointSourceRadius_volume_mul_pow hd1 hqp.le
    haveI : Nonempty (Fin d → ℤ) := ⟨0⟩
    obtain ⟨v, hv⟩ : ∃ v : ℕ → (Fin d → ℤ), IsThorough v := Digraph.exists_isThorough
    obtain ⟨hin, hpos, hsupp⟩ := H M hMp v hv
    rw [hrad] at hin hsupp
    have hnn : ∀ x, 0 ≤ (zd d).divFinal (Pi.single 0 M) v x := pointSource_divFinal_nonneg hd1 hMp.le hv
    have hsuppr : ∀ x, 0 < (zd d).divFinal (Pi.single 0 M) v x → x ∈ zdBall d r := fun x hx => by
      have := hsupp hx
      simp only [zdBall, Set.mem_setOf_eq] at this ⊢
      linarith
    refine ⟨(zd d).divFinal (Pi.single 0 M) v, fun x => ⟨hnn x, pointSource_divFinal_le_one hd1 M hv x⟩,
      fun x hx => ?_, fun x hx => ?_, fun h hh => ?_⟩
    · -- (i): `σ = 1` on `𝔹^∙_{q-c₀} = 𝔹^∙_{r-c}`
      refine pointSource_divFinal_eq_one hd1 M hv (hin ?_)
      simp only [zdBall, Set.mem_setOf_eq] at hx ⊢
      linarith
    · -- (ii): `supp σ ⊂ 𝔹^∙_{q+c₀} = 𝔹^∙_r`
      by_contra hne
      exact hx (hsuppr x (lt_of_le_of_ne (hnn x) (Ne.symm hne)))
    · -- (iii): `eq:divsandmeanvalue` and conservation of mass
      have hfin : (Function.support ((zd d).divFinal (Pi.single 0 M) v)).Finite :=
        (PolynomialGrowth.finite_zdBall r).subset fun x hx => hsuppr x (lt_of_le_of_ne (hnn x) (Ne.symm hx))
      have mv := finsum_divFinal_single_mul hd1 0 M hv hfin h fun y hy => hh y (hsuppr y (hpos hy))
      have mass := finsum_divFinal_single hd1 0 M hv hfin
      have hA : (Function.support fun x => (zd d).divFinal (Pi.single 0 M) v x * h x).Finite :=
        hfin.subset fun y hy => left_ne_zero_of_mul hy
      have hB : (Function.support fun x => (zd d).divFinal (Pi.single 0 M) v x * h 0).Finite :=
        hfin.subset fun y hy => left_ne_zero_of_mul hy
      simp only [mul_sub]
      rw [finsum_sub_distrib hA hB, ← finsum_mul, mv, mass, sub_self]

end LaplacianGrowth.DivisibleScaling
