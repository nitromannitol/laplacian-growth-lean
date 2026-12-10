import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Potential.FirstDifferences

/-!
# The support of the point source divisible sandpile; translation; the mean value property

`chapter-divisible-zd-scaling.tex` and `chapter-solutions.tex` (pin `65beea4`).

* `x.supportofdivisiblesandpile` (solution lines 3019-3036): Step 1 of `t.divsandcirc` and `l.odom-support` (i) give
  `𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ {σ_∞ > 0}`; by the remark after the theorem (chapter lines 112-117) `σ_∞` vanishes off
  `{0} ∪ D_m ∪ ∂D_m` (`pointSource_divFinal_pos_mem`), and `D_m ⊂ 𝔹^∙_{r+c}`, so `{σ_∞ > 0} ⊂ 𝔹^∙_{r+c+1}`; `c + 1`
  replaces `c` (`supportofdivisiblesandpile`).
* "Applied after translation" (solution line 3059): the divisible sandpile from `M δ_w` is the translate by `w` of the one
  from `M δ₀` (`divFinal_single`), from the least action principle (`t.LAP`, library form `divOdometerLim_isLeast`) and
  the invariance of the Laplacian of `ℤ^d` under translations. FILL (the solution says "after translation").
* `eq:divsandmeanvalue` (`divisible-foundations.tex` lines 315-321): `∑_y σ_∞(y) h(y) = M h(w)` for `σ = M δ_w` and `h`
  harmonic where `u_∞ > 0` (`finsum_divFinal_single_mul`), from `l.divsand-harmonic-mass` (library form
  `finsum_divFinal_sub_mul_eq_zero`) and `∑_y M δ_w(y) h(y) = M h(w)`, as printed.
* `r = q` for `m = ω_d q^d` (`pointSourceRadius_volume_mul_pow`).

Objects: `u_∞` is `(zd d).divOdometerLim σ v`, `σ_∞` is `(zd d).divFinal σ v`, `D_m = {σ_∞ = 1}`, `r` is
`pointSourceRadius d m`, `𝔹^∙_ρ` is `zdBall d ρ`, `∂` is `(zd d).outerBoundary`.
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling

open Digraph

variable {d : ℕ}

/-! ### `x.supportofdivisiblesandpile` -/

/-- Chapter lines 112-117: if `x ≠ 0` receives mass, some neighbour `y` of `x` emitted mass, `u_∞(y) > 0`, so
`σ_∞(y) = 1` by `l.odom-support` (i): `σ_∞` vanishes off `{0} ∪ D_m ∪ ∂D_m`. -/
theorem pointSource_divFinal_pos_mem (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    {x : Fin d → ℤ} (hx : 0 < (zd d).divFinal (Pi.single 0 m) v x) :
    x = 0 ∨ x ∈ {y | (zd d).divFinal (Pi.single 0 m) v y = 1} ∨
      x ∈ (zd d).outerBoundary {y | (zd d).divFinal (Pi.single 0 m) v y = 1} := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  -- some neighbour `y` of `x` has `u_∞(y) > 0`: otherwise `σ_∞(x) = σ(x) + ∑_{y∼x} (u_∞(y) - u_∞(x)) ≤ 0`
  obtain ⟨y, hxy, hy⟩ : ∃ y, (zd d).Adj x y ∧ 0 < (zd d).divOdometerLim (Pi.single 0 m) v y := by
    by_contra hno
    push Not at hno
    have hσ : (Pi.single 0 m : (Fin d → ℤ) → ℝ) x = 0 := by simp [hx0]
    have hle : (zd d).divFinal (Pi.single 0 m) v x ≤ 0 := by
      simp only [Digraph.divFinal, Pi.add_apply, hσ, zero_add]
      unfold Digraph.laplacian
      refine Finset.sum_nonpos fun i _ => ?_
      have h0 : (zd d).divOdometerLim (Pi.single 0 m) v ((zd d).head x i) = 0 :=
        nonpos_iff_eq_zero.1 (hno _ ⟨i, rfl⟩)
      simp only [h0, ENNReal.toReal_zero, zero_sub, neg_nonpos]
      exact ENNReal.toReal_nonneg
    linarith
  -- `σ_∞(y) = 1` by `l.odom-support` (i)
  have hy1 : (zd d).divFinal (Pi.single 0 m) v y = 1 := pointSource_divFinal_eq_one hd m hv hy
  by_cases hxD : (zd d).divFinal (Pi.single 0 m) v x = 1
  · exact Or.inl hxD
  · exact Or.inr ⟨hxD, y, hy1, (zd_isSymmetric d x y).1 hxy⟩

/-- `x.supportofdivisiblesandpile` (solution lines 3019-3036): with `c` the constant of `t.divsandcirc` (library form
`divsandcirc`), Step 1 and `l.odom-support` (i) give `𝔹^∙_{r-c} ⊂ {u_∞ > 0} ⊂ {σ_∞ > 0}`; `σ_∞` vanishes off
`{0} ∪ D_m ∪ ∂D_m` (`pointSource_divFinal_pos_mem`) and `D_m ⊂ 𝔹^∙_{r+c}`, so, a lattice step having length one,
`{σ_∞ > 0} ⊂ 𝔹^∙_{r+c+1}`; replacing `c` by `c + 1` proves the claim. -/
theorem supportofdivisiblesandpile (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
      zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
        {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ∧
        {x | 0 < (zd d).divFinal (Pi.single 0 m) v x} ⊆ zdBall d (pointSourceRadius d m + c) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, hc, _C, hC⟩ := divsandcirc hd
  refine ⟨c + 1, by linarith, fun m hm v hv => ?_⟩
  obtain ⟨-, ⟨hin, -, hout⟩, -⟩ := hC m hm v hv
  refine ⟨fun x hx => hin ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- `𝔹^∙_{r-c-1} ⊂ 𝔹^∙_{r-c} ⊂ {u_∞ > 0}` (Step 1)
    simp only [zdBall, Set.mem_setOf_eq] at hx ⊢
    linarith
  · -- `{u_∞ > 0} ⊂ {σ_∞ > 0}` by `l.odom-support` (i)
    show 0 < (zd d).divFinal (Pi.single 0 m) v x
    rw [pointSource_divFinal_eq_one hd1 m hv hx]
    exact one_pos
  · -- `{σ_∞ > 0} ⊂ {0} ∪ D_m ∪ ∂D_m ⊂ 𝔹^∙_{r+c+1}`
    have hr := pointSourceRadius_pos d hm
    show zdNorm x < pointSourceRadius d m + (c + 1)
    rcases pointSource_divFinal_pos_mem hd1 m hv hx with h0 | hD | ⟨-, y, hyD, hyx⟩
    · rw [h0, DivisibleScaling.AbelianBall.zdNorm_zero']
      linarith
    · have : zdNorm x < pointSourceRadius d m + c := hout hD
      linarith
    · have hy : zdNorm y < pointSourceRadius d m + c := hout hyD
      have := DiscreteHarnack.zdNorm_le_of_adj hyx
      linarith

/-! ### Translation (FILL: "applied after translation", solution line 3059) -/

/-- The translate by `w` of a function of `𝓕_σ` lies in `𝓕_τ` for `τ = σ(· - w)`. -/
theorem translate_mem_divF {σ τ : (Fin d → ℤ) → ℝ} (w : Fin d → ℤ) (hστ : ∀ y, τ y = σ (y - w))
    {f : (Fin d → ℤ) → ℝ} (hf : f ∈ (zd d).divF σ) : (fun y => f (y - w)) ∈ (zd d).divF τ := by
  refine ⟨fun y => hf.1 (y - w), fun y => ?_⟩
  have h := hf.2 (y - w)
  simp only [Pi.add_apply, Pi.one_apply] at h ⊢
  rw [hστ, KilledGreen.laplacian_shift_zd]
  exact h

/-- `M δ_w = M δ₀(· - w)`. -/
theorem single_eq_translate (w : Fin d → ℤ) (M : ℝ) (y : Fin d → ℤ) :
    (Pi.single w M : (Fin d → ℤ) → ℝ) y = (Pi.single 0 M : (Fin d → ℤ) → ℝ) (y - w) := by
  by_cases hy : y = w
  · subst hy
    simp
  · have hy' : y - w ≠ 0 := sub_ne_zero.2 hy
    simp [hy, hy']

/-- `l.odom-support` (ii) for `M δ_w` (library form `divStabilizes_of_finite_support`). -/
theorem single_divStabilizes (hd : 1 ≤ d) (w : Fin d → ℤ) (M : ℝ) :
    (zd d).DivStabilizes (Pi.single w M) ∧
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → {x | 0 < (zd d).divOdometerLim (Pi.single w M) v x}.Finite := by
  haveI := zd_infinite d hd
  exact (zd d).divStabilizes_of_finite_support (zd_isSimple d) (zd_isSymmetric d) (zd_isStronglyConnected d)
    (Pi.single w M) ((Set.finite_singleton w).subset Pi.support_single_subset)

/-- The odometer of `M δ_w` is the translate by `w` of the odometer of `M δ₀` (both least elements of their `𝓕`,
`t.LAP`, library form `divOdometerLim_isLeast`). -/
theorem toReal_divOdometerLim_single (hd : 1 ≤ d) (w : Fin d → ℤ) (M : ℝ) {v v' : ℕ → (Fin d → ℤ)}
    (hv : IsThorough v) (hv' : IsThorough v') (y : Fin d → ℤ) :
    ((zd d).divOdometerLim (Pi.single w M) v' y).toReal =
      ((zd d).divOdometerLim (Pi.single 0 M) v (y - w)).toReal := by
  have hdeg : ∀ x, 1 ≤ (zd d).deg x := fun _ => show 1 ≤ 2 * d by omega
  have Lw := (zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg _ (single_divStabilizes hd w M).1 v' hv'
  have L0 := (zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg _ (single_divStabilizes hd 0 M).1 v hv
  refine le_antisymm (Lw.2.2 _ (translate_mem_divF w (single_eq_translate w M) L0.2.1) y) ?_
  have hz : ∀ z, (Pi.single 0 M : (Fin d → ℤ) → ℝ) z = (Pi.single w M : (Fin d → ℤ) → ℝ) (z - -w) := by
    intro z
    rw [single_eq_translate w M, sub_neg_eq_add, add_sub_cancel_right]
  have h2 := L0.2.2 _ (translate_mem_divF (-w) hz Lw.2.1) (y - w)
  simpa only [sub_neg_eq_add, sub_add_cancel] using h2

/-- The final configuration of `M δ_w` is the translate by `w` of that of `M δ₀`. -/
theorem divFinal_single (hd : 1 ≤ d) (w : Fin d → ℤ) (M : ℝ) {v v' : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (hv' : IsThorough v') (y : Fin d → ℤ) :
    (zd d).divFinal (Pi.single w M) v' y = (zd d).divFinal (Pi.single 0 M) v (y - w) := by
  have hfun : (fun z => ((zd d).divOdometerLim (Pi.single w M) v' z).toReal) =
      fun z => ((zd d).divOdometerLim (Pi.single 0 M) v (z - w)).toReal :=
    funext fun z => toReal_divOdometerLim_single hd w M hv hv' z
  have hL := KilledGreen.laplacian_shift_zd (fun z => ((zd d).divOdometerLim (Pi.single 0 M) v z).toReal) w y
  simp only [Digraph.divFinal, Pi.add_apply]
  rw [hfun, single_eq_translate w M]
  exact congrArg ((Pi.single 0 M : (Fin d → ℤ) → ℝ) (y - w) + ·) hL

/-! ### `eq:divsandmeanvalue` -/

/-- `eq:divsandmeanvalue` (`divisible-foundations.tex` lines 315-321): for `σ = M δ_w` and `h` harmonic on
`{u_∞ > 0}`, `∑_y σ_∞(y) h(y) = M h(w)`: `l.divsand-harmonic-mass` (library form `finsum_divFinal_sub_mul_eq_zero`)
and `∑_y σ(y) h(y) = M h(w)` (line 316). -/
theorem finsum_divFinal_single_mul (hd : 1 ≤ d) (w : Fin d → ℤ) (M : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v)
    (hfin : (Function.support ((zd d).divFinal (Pi.single w M) v)).Finite) (h : (Fin d → ℤ) → ℝ)
    (hh : ∀ y, 0 < (zd d).divOdometerLim (Pi.single w M) v y → (zd d).laplacian h y = 0) :
    ∑ᶠ y, (zd d).divFinal (Pi.single w M) v y * h y = M * h w := by
  have key := (zd d).finsum_divFinal_sub_mul_eq_zero (zd_isSimple d) (zd_isSymmetric d) (Pi.single w M) v
    ((single_divStabilizes hd w M).2 v hv) h hh
  have h1 : (Function.support fun y => (zd d).divFinal (Pi.single w M) v y * h y).Finite :=
    hfin.subset fun y hy => left_ne_zero_of_mul hy
  have h2 : (Function.support fun y => (Pi.single w M : (Fin d → ℤ) → ℝ) y * h y).Finite := by
    refine (Set.finite_singleton w).subset fun y hy => ?_
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hy (by simp [hne])
  have h3 : ∑ᶠ y, (Pi.single w M : (Fin d → ℤ) → ℝ) y * h y = M * h w := by
    rw [finsum_eq_single _ w (fun y hy => by simp [hy])]
    simp
  simp only [sub_mul] at key
  rw [finsum_sub_distrib h1 h2, h3, sub_eq_zero] at key
  exact key

/-- `r = q` for `m = ω_d q^d`, `q ≥ 0`. -/
theorem pointSourceRadius_volume_mul_pow (hd : 1 ≤ d) {q : ℝ} (hq : 0 ≤ q) :
    pointSourceRadius d (unitBallVolume d * q ^ d) = q := by
  unfold pointSourceRadius
  rw [mul_div_cancel_left₀ _ (GreenContinuum.unitBallVolume_pos d).ne', one_div, Real.pow_rpow_inv_natCast hq (by omega)]

end LaplacianGrowth.DivisibleScaling
