import LaplacianGrowth.Growth.DivisibleScaling.ExercisesMeanValueStop
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.Quadrature
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Lattice.Properties

/-!
# Stopping simple random walk on the divisible sandpile of a point source (`x.discretemeanvalue`)

`chapter-solutions.tex` at `65beea4`, solution of `x.discretemeanvalue` (lines 2958-3017), for the divisible sandpile
from `m δ₀` in `ℤ^d` with odometer `u_∞` and final configuration `σ_∞`. The stopping probabilities are
`p(x) = 1/(1 + 2d u_∞(x))` (line 2968) and the rule is the one of `ExercisesMeanValueStop.lean`.

* lines 2960-2963: by `l.odom-support`, `u_∞` is finite with finite support and `σ_∞ = 1` where `u_∞ > 0`
  (`odom_facts`, from `divStabilizes_of_finite_support`, `divOdometerLim_isLeast`, `divFinal_eq_one_of_pos`);
* lines 2977-2985: the first-step equation becomes `h - 1_{z} = u_∞ Δh` (`stopProb_sub_eq`);
* lines 2986-2997: summation by parts gives `m h(0) = σ_∞(z)` (`mul_eq_of_laplacian`, `stopProb_zero_eq`);
* line 2964: `σ_∞ = m δ₀ + Δu_∞` has finite support and total mass `m` (`divFinal_support_finite`, `finsum_divFinal`);
* lines 2998-3010: `E(τ + 1) = ∑_z P{τ < ∞, X_τ = z}/p(z) = (1/m) ∑_z σ_∞(z)(1 + 2d u_∞(z)) = 1 + (2d/m) ∑_z u_∞(z)`
  (`lintegral_stopTime_add_one_eq`, with `σ_∞ u_∞ = u_∞`, `divFinal_mul_odom`);
* line 3011: `E τ = (2d/m) ∑_z u_∞(z) < ∞` (`lintegral_stopTime_eq`, `lintegral_stopTime_lt_top`);
* lines 3014-3016: the path properties (`ae_path_props`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.MeanValueStop

open LaplacianGrowth.Digraph

section MeanValue

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Lines 2986-2997: if `h - 1_{z} = u Δh`, `u` has finite support, `σ_∞ u = u` and `σ_∞ = m δ_o + Δu`, then
`m h(o) = σ_∞(z)`, by summation by parts `∑ h Δu = ∑ u Δh` (`finsum_laplacian_mul_eq`). -/
theorem mul_eq_of_laplacian (hs : G.IsSimple) (hsym : G.IsSymmetric) (o z : V) (m : ℝ) (u H σ : V → ℝ)
    (hu : (Function.support u).Finite) (hσ : ∀ x, σ x = (Pi.single o m : V → ℝ) x + G.laplacian u x)
    (hσu : ∀ x, σ x * u x = u x) (hH : ∀ x, H x - (if x = z then 1 else 0) = u x * G.laplacian H x) :
    m * H o = σ z := by
  have hΔu : (Function.support (G.laplacian u)).Finite := quad_support_laplacian G hsym u hu
  -- `σ_∞ = m δ_o + Δu` has finite support (line 2965)
  have hσfin : (Function.support σ).Finite := by
    refine ((Set.finite_singleton o).union hΔu).subset fun x hx => ?_
    by_contra hno
    simp only [Set.mem_union, Set.mem_singleton_iff, Function.mem_support, not_or, not_not] at hno
    exact hx (by rw [hσ x, Pi.single_eq_of_ne hno.1, hno.2, add_zero])
  -- `σ_∞ (h - u Δh) = σ_∞ 1_{z}`, using `σ_∞ u = u` (lines 2988-2993)
  have hpt : ∀ x, σ x * H x - u x * G.laplacian H x = if x = z then σ x else 0 := by
    intro x
    have e2 : u x * G.laplacian H x = σ x * (u x * G.laplacian H x) := by rw [← mul_assoc, hσu x]
    rw [e2, ← hH x]
    split_ifs <;> ring
  have h1 : σ z = ∑ᶠ x, (σ x * H x - u x * G.laplacian H x) := by
    rw [finsum_congr hpt, finsum_eq_single _ z (fun x hx => if_neg hx), if_pos rfl]
  have h2 : ∑ᶠ x, (σ x * H x - u x * G.laplacian H x) = ∑ᶠ x, σ x * H x - ∑ᶠ x, u x * G.laplacian H x :=
    finsum_sub_distrib (hσfin.subset (Function.support_mul_subset_left _ _))
      (hu.subset (Function.support_mul_subset_left _ _))
  have h3 : ∑ᶠ x, u x * G.laplacian H x = ∑ᶠ x, G.laplacian u x * H x :=
    (finsum_laplacian_mul_eq G hs hsym u H hu).symm
  have h4 : ∑ᶠ x, σ x * H x - ∑ᶠ x, G.laplacian u x * H x = ∑ᶠ x, (σ x * H x - G.laplacian u x * H x) :=
    (finsum_sub_distrib (hσfin.subset (Function.support_mul_subset_left _ _))
      (hΔu.subset (Function.support_mul_subset_left _ _))).symm
  have h5 : ∑ᶠ x, (σ x * H x - G.laplacian u x * H x) = m * H o := by
    rw [finsum_congr fun x => show σ x * H x - G.laplacian u x * H x = (Pi.single o m : V → ℝ) x * H x by rw [hσ x]; ring,
      finsum_eq_single _ o (fun x hx => by rw [Pi.single_eq_of_ne hx, zero_mul]), Pi.single_eq_same]
  rw [h1, h2, h3, h4, h5]

end MeanValue

section Lattice

variable {d : ℕ}

/-- The stopping probability `p(x) = 1/(1 + 2d u_∞(x))` of the solution (line 2968), `u_∞` the odometer from `m δ₀`. -/
noncomputable def odomStopProb (d : ℕ) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  1 / (1 + 2 * d * ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal)

theorem odomStopProb_pos (m : ℝ) (v : ℕ → (Fin d → ℤ)) (x : Fin d → ℤ) : 0 < odomStopProb d m v x := by
  unfold odomStopProb
  positivity

theorem odomStopProb_le_one (m : ℝ) (v : ℕ → (Fin d → ℤ)) (x : Fin d → ℤ) : odomStopProb d m v x ≤ 1 := by
  unfold odomStopProb
  rw [div_le_one (by positivity)]
  have : 0 ≤ 2 * (d : ℝ) * ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by positivity
  linarith

/-- `l.odom-support` for `m δ₀` (lines 2961-2964): `u_∞` is finite, `{u_∞ > 0}` is finite, and `σ_∞ = 1` on it. -/
theorem odom_facts (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤) ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x}.Finite ∧
      ∀ x, 0 < (zd d).divOdometerLim (Pi.single 0 m) v x → (zd d).divFinal (Pi.single 0 m) v x = 1 := by
  haveI := zd_infinite d hd
  have hsupp : (Function.support (Pi.single (0 : Fin d → ℤ) m : (Fin d → ℤ) → ℝ)).Finite :=
    (Set.finite_singleton 0).subset Pi.support_single_subset
  obtain ⟨hstab, hfinS⟩ := (zd d).divStabilizes_of_finite_support (zd_isSimple d) (zd_isSymmetric d)
    (zd_isStronglyConnected d) _ hsupp
  have hdeg : ∀ x, 1 ≤ (zd d).deg x := fun x => show 1 ≤ 2 * d by omega
  exact ⟨((zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg _ hstab v hv).1, hfinS v hv,
    fun x hx => (zd d).divFinal_eq_one_of_pos (zd_isSimple d) hdeg _ hstab v hv x hx⟩

/-- The stopping probability `h(x) = P_x{τ < ∞, X_τ = z}` is finite. -/
theorem stopProb_ne_top (q : (Fin d → ℤ) → ℝ) (z x : Fin d → ℤ) : stopProb (zd d) q z x ≠ ⊤ := by
  unfold stopProb
  exact measure_ne_top _ _

/-- Lines 2977-2985: the first-step equation `h(x) = (1_{x = z} + u_∞(x) ∑_{y ∼ x} h(y))/(1 + 2d u_∞(x))`, that is,
`h - 1_{z} = u_∞ Δh`. -/
theorem stopProb_sub_eq (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (z x : Fin d → ℤ) :
    (stopProb (zd d) (odomStopProb d m v) z x).toReal - (if x = z then 1 else 0) =
      ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal *
        (zd d).laplacian (fun y => (stopProb (zd d) (odomStopProb d m v) z y).toReal) x := by
  set U := ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal
  set H : (Fin d → ℤ) → ℝ := fun y => (stopProb (zd d) (odomStopProb d m v) z y).toReal
  set s := ∑ i : Fin ((zd d).deg x), H ((zd d).head x i)
  set δ : ℝ := if x = z then 1 else 0 with hδ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hdeg : 0 < (zd d).deg x := show 0 < 2 * d by omega
  have hp0 : ∀ y, 0 ≤ odomStopProb d m v y := fun y => (odomStopProb_pos m v y).le
  have hfs := stopProb_firstStep (zd d) (odomStopProb d m v) hp0 (odomStopProb_le_one m v) z x hdeg
  have e := congrArg ENNReal.toReal hfs
  have hite : (if x = z then ENNReal.ofReal (odomStopProb d m v x) else 0).toReal = δ * odomStopProb d m v x := by
    rw [hδ]
    split_ifs <;> simp [ENNReal.toReal_ofReal (hp0 x)]
  have hdegR : (((zd d).deg x : ℝ≥0∞)).toReal = 2 * d := by
    rw [ENNReal.toReal_natCast]
    show ((2 * d : ℕ) : ℝ) = 2 * d
    push_cast
    ring
  have hA : (if x = z then ENNReal.ofReal (odomStopProb d m v x) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  have hB : ENNReal.ofReal (1 - odomStopProb d m v x) * (((zd d).deg x : ℝ≥0∞)⁻¹ *
      ∑ i : Fin ((zd d).deg x), stopProb (zd d) (odomStopProb d m v) z ((zd d).head x i)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne'))
      (ENNReal.sum_ne_top.2 fun i _ => stopProb_ne_top _ _ _))
  rw [ENNReal.toReal_add hA hB, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 (odomStopProb_le_one m v x)),
    ENNReal.toReal_sum (s := Finset.univ)
      (f := fun i => stopProb (zd d) (odomStopProb d m v) z ((zd d).head x i)) (fun i _ => stopProb_ne_top _ _ _),
    ENNReal.toReal_inv, hite, hdegR] at e
  -- `e : h(x) = δ p(x) + (1 - p(x)) (2d)⁻¹ ∑_{y ∼ x} h(y)`
  have hlap : (zd d).laplacian H x = s - 2 * d * H x := by
    show ∑ i : Fin ((zd d).deg x), (H ((zd d).head x i) - H x) = s - 2 * d * H x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    show s - (((2 * d : ℕ) : ℝ)) * H x = s - 2 * d * H x
    push_cast
    ring
  have hpdef : odomStopProb d m v x = 1 / (1 + 2 * d * U) := rfl
  have hpos : 1 + 2 * d * U ≠ 0 := by positivity
  have key : H x * (1 + 2 * d * U) = δ + U * s := by
    have e' : H x = δ * odomStopProb d m v x + (1 - odomStopProb d m v x) * ((2 * (d : ℝ))⁻¹ * s) := e
    rw [e', hpdef]
    field_simp
    ring
  show H x - δ = U * (zd d).laplacian H x
  rw [hlap]
  linear_combination key

/-- Lines 2986-2997: `P{τ < ∞, X_τ = z} = h(0) = σ_∞(z)/m` for the walk from `0`. -/
theorem stopProb_zero_eq (hd : 1 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v)
    (z : Fin d → ℤ) :
    stopProb (zd d) (odomStopProb d m v) z 0 = ENNReal.ofReal ((zd d).divFinal (Pi.single 0 m) v z / m) := by
  obtain ⟨hfin, hS, hone⟩ := odom_facts hd m v hv
  have hu : (Function.support fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal).Finite := by
    refine hS.subset fun x hx => ?_
    have hne : ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ≠ 0 := Function.mem_support.1 hx
    show 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
    rcases eq_or_ne ((zd d).divOdometerLim (Pi.single 0 m) v x) 0 with h0 | h0
    · exact absurd (by rw [h0, ENNReal.toReal_zero] :
        ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal = 0) hne
    · exact pos_iff_ne_zero.2 h0
  have hσu : ∀ x, (zd d).divFinal (Pi.single 0 m) v x * ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal =
      ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by
    intro x
    by_cases hpos : 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
    · rw [hone x hpos, one_mul]
    · have h0 : (zd d).divOdometerLim (Pi.single 0 m) v x = 0 := le_antisymm (not_lt.1 hpos) zero_le
      simp [h0]
  have hmv := mul_eq_of_laplacian (zd d) (zd_isSimple d) (zd_isSymmetric d) 0 z m _
    (fun y => (stopProb (zd d) (odomStopProb d m v) z y).toReal) ((zd d).divFinal (Pi.single 0 m) v) hu
    (fun x => rfl) hσu
    (fun x => stopProb_sub_eq hd m v z x)
  have hm0 : m ≠ 0 := hm.ne'
  rw [← ENNReal.ofReal_toReal (stopProb_ne_top (odomStopProb d m v) z 0)]
  congr 1
  rw [← hmv, mul_div_cancel_left₀ _ hm0]

/-- Lines 2960-2961: `u_∞` has finite support (as a real function). -/
theorem odom_support_finite (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    (Function.support fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal).Finite := by
  obtain ⟨-, hS, -⟩ := odom_facts hd m v hv
  refine hS.subset fun x hx => ?_
  have hne : ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal ≠ 0 := Function.mem_support.1 hx
  show 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
  rcases eq_or_ne ((zd d).divOdometerLim (Pi.single 0 m) v x) 0 with h0 | h0
  · exact absurd (by rw [h0, ENNReal.toReal_zero] :
      ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal = 0) hne
  · exact pos_iff_ne_zero.2 h0

/-- Line 2964: `σ_∞ = m δ₀ + Δu_∞` has finite support. -/
theorem divFinal_support_finite (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    (Function.support ((zd d).divFinal (Pi.single 0 m) v)).Finite := by
  have hΔ := quad_support_laplacian (zd d) (zd_isSymmetric d) _ (odom_support_finite hd m v hv)
  refine ((Set.finite_singleton (0 : Fin d → ℤ)).union hΔ).subset fun x hx => ?_
  by_contra hno
  simp only [Set.mem_union, Set.mem_singleton_iff, Function.mem_support, not_or, not_not] at hno
  exact hx (by
    show (Pi.single (0 : Fin d → ℤ) m : (Fin d → ℤ) → ℝ) x + (zd d).laplacian _ x = 0
    rw [Pi.single_eq_of_ne hno.1, hno.2, add_zero])

/-- Lines 2962-2963: `σ_∞ u_∞ = u_∞`, since `σ_∞ = 1` wherever `u_∞ > 0`. -/
theorem divFinal_mul_odom (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) (x : Fin d → ℤ) :
    (zd d).divFinal (Pi.single 0 m) v x * ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal =
      ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal := by
  obtain ⟨-, -, hone⟩ := odom_facts hd m v hv
  by_cases hpos : 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
  · rw [hone x hpos, one_mul]
  · have h0 : (zd d).divOdometerLim (Pi.single 0 m) v x = 0 := le_antisymm (not_lt.1 hpos) zero_le
    simp [h0]

/-- FILL (`σ_∞/m` is the law of `X_τ`, line 3012): `σ_∞ ≥ 0` for `m ≥ 0`. Where `u_∞ > 0`, `σ_∞ = 1`; where
`u_∞(x) = 0`, `σ_∞(x) = m δ₀(x) + ∑_{y ∼ x} u_∞(y) ≥ 0`. -/
theorem divFinal_nonneg (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v)
    (x : Fin d → ℤ) : 0 ≤ (zd d).divFinal (Pi.single 0 m) v x := by
  obtain ⟨-, -, hone⟩ := odom_facts hd m v hv
  by_cases h : 0 < (zd d).divOdometerLim (Pi.single 0 m) v x
  · rw [hone x h]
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

/-- Line 2964: `σ_∞ = m δ₀ + Δu_∞` has total mass `m`. Pairing the two orientations of each edge,
`∑_x Δu_∞(x) = ∑_x Δu_∞(x) · 1 = ∑_x u_∞(x) Δ1(x) = 0` (`finsum_laplacian_mul_eq`, `u_∞` of finite support). -/
theorem finsum_divFinal (hd : 1 ≤ d) (m : ℝ) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    ∑ᶠ z, (zd d).divFinal (Pi.single 0 m) v z = m := by
  set u : (Fin d → ℤ) → ℝ := fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal with hu_def
  have hu := odom_support_finite hd m v hv
  have hΔ := quad_support_laplacian (zd d) (zd_isSymmetric d) u hu
  have h1 : ∀ x, (zd d).laplacian (fun _ => (1 : ℝ)) x = 0 := fun x => by simp [laplacian]
  have hsum0 : ∑ᶠ x, (zd d).laplacian u x = 0 := by
    have h := finsum_laplacian_mul_eq (zd d) (zd_isSimple d) (zd_isSymmetric d) u (fun _ => 1) hu
    simpa [h1] using h
  have hsingle : (Function.support (Pi.single (0 : Fin d → ℤ) m : (Fin d → ℤ) → ℝ)).Finite :=
    (Set.finite_singleton 0).subset Pi.support_single_subset
  show ∑ᶠ z, ((Pi.single (0 : Fin d → ℤ) m : (Fin d → ℤ) → ℝ) z + (zd d).laplacian u z) = m
  rw [finsum_add_distrib hsingle hΔ, hsum0, add_zero,
    finsum_eq_single _ 0 (fun x hx => by simp [hx]), Pi.single_eq_same]

/-- Lines 3004-3010, the printed chain: `E(τ + 1) = ∑_z P{τ < ∞, X_τ = z}/p(z)` (`lintegral_stopTime_add_one`)
`= (1/m) ∑_z σ_∞(z)(1 + 2d u_∞(z))` (by `P{τ < ∞, X_τ = z} = σ_∞(z)/m`, `stopProb_zero_eq`, and `1/p = 1 + 2d u_∞`, a
sum over the finite support of `σ_∞`) `= 1 + (2d/m) ∑_z u_∞(z)` (the total mass `m` of `σ_∞`, `finsum_divFinal`, and
`σ_∞ u_∞ = u_∞`, `divFinal_mul_odom`). -/
theorem lintegral_stopTime_add_one_eq (hd : 1 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ))
    (hv : IsThorough v) :
    ∫⁻ ω, ((stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) : ℕ∞) : ℝ≥0∞) + 1
        ∂(driverLaw.prod driverLaw) =
      ENNReal.ofReal (1 / m * ∑ᶠ z, (zd d).divFinal (Pi.single 0 m) v z *
        (1 + 2 * d * ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal)) ∧
    1 / m * ∑ᶠ z, (zd d).divFinal (Pi.single 0 m) v z *
        (1 + 2 * d * ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal) =
      1 + 2 * d / m * ∑ᶠ z, ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal := by
  set σ := (zd d).divFinal (Pi.single 0 m) v with hσ_def
  set u : (Fin d → ℤ) → ℝ := fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal with hu_def
  have hσfin := divFinal_support_finite hd m v hv
  have hufin := odom_support_finite hd m v hv
  have hσ0 : ∀ z, 0 ≤ σ z := divFinal_nonneg hd hm.le v hv
  have hu0 : ∀ z, 0 ≤ u z := fun z => ENNReal.toReal_nonneg
  have hpos := odomStopProb_pos (d := d) m v
  set f : (Fin d → ℤ) → ℝ := fun z => σ z * (1 + 2 * d * u z) with hf_def
  have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (hσ0 z) (by positivity)
  have hfsupp : Function.support f ⊆ (hσfin.toFinset : Set (Fin d → ℤ)) := fun z hz => by
    rw [Set.Finite.coe_toFinset]
    exact Function.support_mul_subset_left _ _ hz
  -- each term: `P{τ < ∞, X_τ = z}/p(z) = σ_∞(z)(1 + 2d u_∞(z))/m`
  have hterm : ∀ z, (ENNReal.ofReal (odomStopProb d m v z))⁻¹ * stopProb (zd d) (odomStopProb d m v) z 0 =
      ENNReal.ofReal (1 / m * f z) := by
    intro z
    rw [stopProb_zero_eq hd m hm v hv z, ← ENNReal.ofReal_inv_of_pos (hpos z),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (hpos z).le)]
    congr 1
    have hp : (odomStopProb d m v z)⁻¹ = 1 + 2 * d * u z := by
      simp only [odomStopProb, one_div, inv_inv]
      rfl
    rw [hp]
    simp only [hf_def, hσ_def]
    ring
  have hval : ∫⁻ ω, ((stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) : ℕ∞) : ℝ≥0∞) + 1
        ∂(driverLaw.prod driverLaw) = ENNReal.ofReal (1 / m * ∑ᶠ z, f z) := by
    rw [lintegral_stopTime_add_one (zd d) _ (fun y => (hpos y).le) (odomStopProb_le_one m v) hpos 0]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := hσfin.toFinset) fun z hz => by
        have hz' : σ z = 0 := by simpa using hz
        simp [hf_def, hz'],
      ← ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (by positivity) (hf0 z), ← Finset.mul_sum,
      finsum_eq_sum_of_support_subset f hfsupp]
  refine ⟨hval, ?_⟩
  -- `∑ σ_∞(1 + 2d u_∞) = ∑ σ_∞ + 2d ∑ σ_∞ u_∞ = m + 2d ∑ u_∞`
  have hsplit : ∑ᶠ z, f z = ∑ᶠ z, σ z + 2 * d * ∑ᶠ z, u z := by
    have e : ∀ z, f z = σ z + 2 * d * u z := fun z => by
      simp only [hf_def]
      rw [mul_add, mul_one, mul_left_comm, divFinal_mul_odom hd m v hv z]
    rw [finsum_congr e, finsum_add_distrib hσfin
      (hufin.subset fun z hz => right_ne_zero_of_mul hz), mul_finsum _ _]
  rw [hsplit, finsum_divFinal hd m v hv]
  field_simp

/-- Line 3011: `E τ = (2d/m) ∑_z u_∞(z)`, from `E(τ + 1) = 1 + (2d/m) ∑_z u_∞(z)` (`lintegral_stopTime_add_one_eq`). -/
theorem lintegral_stopTime_eq (hd : 1 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    ∫⁻ ω, ((stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) : ℕ∞) : ℝ≥0∞)
        ∂(driverLaw.prod driverLaw) =
      ENNReal.ofReal (2 * d / m * ∑ᶠ z, ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal) := by
  haveI : IsProbabilityMeasure (driverLaw : Measure (ℕ → ℝ)) := by unfold driverLaw; infer_instance
  obtain ⟨h1, h2⟩ := lintegral_stopTime_add_one_eq hd m hm v hv
  have hc : 0 ≤ 2 * d / m * ∑ᶠ z, ((zd d).divOdometerLim (Pi.single 0 m) v z).toReal :=
    mul_nonneg (by positivity) (finsum_nonneg fun z => ENNReal.toReal_nonneg)
  rw [h2, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    add_comm (1 : ℝ), ENNReal.ofReal_add hc zero_le_one, ENNReal.ofReal_one] at h1
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h1

/-- Line 3011: `E τ = (2d/m) ∑_z u_∞(z) < ∞` (`lintegral_stopTime_eq`). -/
theorem lintegral_stopTime_lt_top (hd : 1 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    ∫⁻ ω, ((stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) : ℕ∞) : ℝ≥0∞)
      ∂(driverLaw.prod driverLaw) < ⊤ := by
  rw [lintegral_stopTime_eq hd m hm v hv]
  exact ENNReal.ofReal_lt_top

/-- No uniform reaches `1`: the uniforms lie in `[0, 1)` almost surely. -/
theorem driverLaw_coord_ge_one (n : ℕ) : driverLaw {U : ℕ → ℝ | 1 ≤ U n} = 0 := by
  have he : {U : ℕ → ℝ | 1 ≤ U n} = (fun U : ℕ → ℝ => U n) ⁻¹' Set.Ici 1 := rfl
  rw [he, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Ici, driverLaw, Measure.infinitePi_map_eval,
    stepLaw, Measure.restrict_apply measurableSet_Ici]
  have he' : Set.Ici (1 : ℝ) ∩ Set.Ico 0 1 = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => absurd hx.2.2 (not_lt.2 hx.1)
  rw [he', measure_empty]

/-- Lines 3014-3016: almost surely, `X_n ∈ supp(σ_∞)` for `n ≤ τ` and `u_∞(X_n) > 0` for `n < τ`. If `n < τ`, then
`U_n > p(X_n)`, so `p(X_n) < 1` (the uniforms are below `1`), `u_∞(X_n) > 0` and `σ_∞(X_n) = 1`; and `X_τ` has law
`σ_∞/m`, so `σ_∞(X_τ) ≠ 0` almost surely. -/
theorem ae_path_props (hd : 1 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    ∀ᵐ ω ∂(driverLaw.prod driverLaw),
      (∀ n : ℕ, (n : ℕ∞) ≤ stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) →
        (zd d).divFinal (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) ≠ 0) ∧
      ∀ n : ℕ, (n : ℕ∞) < stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) →
        0 < (zd d).divOdometerLim (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) := by
  obtain ⟨-, -, hone⟩ := odom_facts hd m v hv
  -- `n < τ` gives `u_∞(X_n) > 0` once `U_n < 1`
  have hlt : ∀ ω : (ℕ → ℝ) × (ℕ → ℝ), (∀ n, ω.2 n < 1) → ∀ n : ℕ,
      (n : ℕ∞) < stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) →
        0 < (zd d).divOdometerLim (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) := by
    intro ω hω n hn
    have hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ stopTime (odomStopProb d m v) ((zd d).walkPath 0 ω.1, ω.2) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hn
    have hq := (le_stopTime_iff _ _ _).1 hn1 n (Nat.lt_succ_self n)
    have hq1 : odomStopProb d m v ((zd d).walkPath 0 ω.1 n) < 1 := hq.trans (hω n)
    have hne : ((zd d).divOdometerLim (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n)).toReal ≠ 0 := by
      intro h0
      simp [odomStopProb, h0] at hq1
    exact pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
  -- the null events: a uniform at least `1`, or stopping at a site outside `supp(σ_∞)`
  have hnull1 : (driverLaw.prod driverLaw) {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∃ n, 1 ≤ ω.2 n} = 0 := by
    have he : {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∃ n, 1 ≤ ω.2 n} = Set.univ ×ˢ ⋃ n, {U : ℕ → ℝ | 1 ≤ U n} := by
      ext ω
      simp
    rw [he, Measure.prod_prod, measure_iUnion_null driverLaw_coord_ge_one, mul_zero]
  have hnull2 : ∀ z, (driverLaw.prod driverLaw) {ω : (ℕ → ℝ) × (ℕ → ℝ) |
      (zd d).divFinal (Pi.single 0 m) v z = 0 ∧ ((zd d).walkPath 0 ω.1, ω.2) ∈ stopAt (odomStopProb d m v) z} = 0 := by
    intro z
    by_cases hz : (zd d).divFinal (Pi.single 0 m) v z = 0
    · refine measure_mono_null (fun ω h => h.2) ?_
      have := stopProb_zero_eq hd m hm v hv z
      rw [hz, zero_div, ENNReal.ofReal_zero] at this
      exact this
    · have he : {ω : (ℕ → ℝ) × (ℕ → ℝ) | (zd d).divFinal (Pi.single 0 m) v z = 0 ∧
          ((zd d).walkPath 0 ω.1, ω.2) ∈ stopAt (odomStopProb d m v) z} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hz h.1
      rw [he, measure_empty]
  have hnull : (driverLaw.prod driverLaw) ({ω : (ℕ → ℝ) × (ℕ → ℝ) | ∃ n, 1 ≤ ω.2 n} ∪
      ⋃ z, {ω : (ℕ → ℝ) × (ℕ → ℝ) | (zd d).divFinal (Pi.single 0 m) v z = 0 ∧
        ((zd d).walkPath 0 ω.1, ω.2) ∈ stopAt (odomStopProb d m v) z}) = 0 :=
    measure_union_null hnull1 (measure_iUnion_null hnull2)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) hnull
  simp only [Set.mem_setOf_eq] at hω
  by_contra hbad
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists, not_and, not_le] at hbad
  obtain ⟨hU, hz⟩ := hbad
  refine hω ⟨fun n hn => ?_, hlt ω hU⟩
  rcases lt_or_eq_of_le hn with hn' | hn'
  · rw [hone _ (hlt ω hU n hn')]
    exact one_ne_zero
  · intro h0
    exact hz _ h0 ⟨n, hn'.symm, rfl⟩

/-- `x.discretemeanvalue`: the stopping time `τ = inf {n : U_n ≤ p(X_n)}` with `p = 1/(1 + 2d u_∞)` has all the
properties asked for (solution lines 2958-3017). -/
theorem discreteMeanValue_exists (d : ℕ) (hd : 2 ≤ d) (m : ℝ) (hm : 0 < m) (v : ℕ → (Fin d → ℤ))
    (hv : IsThorough v) :
    ∃ T : (ℕ → (Fin d → ℤ)) × (ℕ → ℝ) → ℕ∞, Measurable T ∧
      (∀ a b : (ℕ → (Fin d → ℤ)) × (ℕ → ℝ), ∀ n : ℕ, T a = n →
        (∀ j ≤ n, a.1 j = b.1 j ∧ a.2 j = b.2 j) → T b = n) ∧
      ∫⁻ ω, (T ((zd d).walkPath 0 ω.1, ω.2) : ℝ≥0∞) ∂(driverLaw.prod driverLaw) < ⊤ ∧
      (∀ z : Fin d → ℤ, (driverLaw.prod driverLaw)
          {ω | ∃ n : ℕ, T ((zd d).walkPath 0 ω.1, ω.2) = n ∧ (zd d).walkPath 0 ω.1 n = z} =
        ENNReal.ofReal ((zd d).divFinal (Pi.single 0 m) v z / m)) ∧
      ∀ᵐ ω ∂(driverLaw.prod driverLaw),
        (∀ n : ℕ, (n : ℕ∞) ≤ T ((zd d).walkPath 0 ω.1, ω.2) →
          (zd d).divFinal (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) ≠ 0) ∧
        ∀ n : ℕ, (n : ℕ∞) < T ((zd d).walkPath 0 ω.1, ω.2) →
          0 < (zd d).divOdometerLim (Pi.single 0 m) v ((zd d).walkPath 0 ω.1 n) := by
  have hd1 : 1 ≤ d := by omega
  exact ⟨stopTime (odomStopProb d m v), measurable_stopTime _, stopTime_isStopping _,
    lintegral_stopTime_lt_top hd1 m hm v hv, fun z => stopProb_zero_eq hd1 m hm v hv z,
    ae_path_props hd1 m hm v hv⟩

end Lattice

end LaplacianGrowth.MeanValueStop
