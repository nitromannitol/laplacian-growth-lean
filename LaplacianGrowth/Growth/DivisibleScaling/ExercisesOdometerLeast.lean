import LaplacianGrowth.Growth.DivisibleScaling.ExercisesOdometerQuadratic
import LaplacianGrowth.Lattice.Properties
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Divisible.HarmonicMass

/-!
# Explicit odometers on `ℤ` and the characterization of the odometer on `ℤ^d`

`chapter-divisible-zd-scaling.tex`, exercises `x.interval-odometer` (line 648), `x.discreteminimumprinciple`
(line 669) and `x.sampled-continuum-odometer` (line 690); solutions in `chapter-solutions.tex`, lines 2803-2829,
2861-2883 and 2885-2922. The explicit odometers are identified by the argument of the solutions: the candidate `u`
is nonnegative with `σ + Δu ≤ 1`; if `f ≥ 0` satisfies `σ + Δf ≤ 1`, then `f - u` is discrete superharmonic where
`σ + Δu = 1` and nonnegative elsewhere, so `f ≥ u` by the discrete minimum principle; by the least action principle
`u` is the odometer. The direct calculations are in `ExercisesOdometerQuadratic.lean`.
-/

namespace LaplacianGrowth.ExercisesOdometer

open LaplacianGrowth Digraph OdometerQuadratic

/-! ### The argument common to the explicit odometers -/

/-- Solution lines 2822-2827 (and 2894-2898): if `σ + Δu = 1` on a finite set `A` and `u = 0` outside `A`, then every
`f ≥ 0` with `σ + Δf ≤ 1` has `f ≥ u`: `f - u` is discrete superharmonic on `A` and nonnegative on the boundary
sites, so `f ≥ u` on `A` by the discrete minimum principle, and `u = 0 ≤ f` elsewhere. -/
theorem zd_le_of_eq_one_on (d : ℕ) (hd : 1 ≤ d) (σ u f : (Fin d → ℤ) → ℝ) (A : Set (Fin d → ℤ)) (hA : A.Finite)
    (hAeq : ∀ x ∈ A, σ x + (zd d).laplacian u x = 1) (hout : ∀ x ∉ A, u x = 0) (hf : f ∈ (zd d).divF σ) :
    u ≤ f := by
  intro x
  by_cases hx : x ∈ A
  · have hsup : ∀ y ∈ A, (zd d).laplacian (f - u) y ≤ 0 := fun y hy => by
      rw [Digraph.divHM_laplacian_sub]
      have h1 : σ y + (zd d).laplacian f y ≤ 1 := hf.2 y
      linarith [hAeq y hy]
    obtain ⟨-, hmp⟩ := zd_discreteMP d hd A hA ⟨x, hx⟩ (f - u) hsup
    obtain ⟨y, hy, hle⟩ := hmp x (Or.inl hx)
    have hy0 : u y = 0 := hout y hy.1
    have hfy : 0 ≤ f y := hf.1 y
    have hle' : f y - u y ≤ f x - u x := hle
    linarith
  · rw [hout x hx]
    exact hf.1 x

/-- Solution lines 2827-2828: by the least action principle (`t.LAP`), a function of `𝓕_σ` below every function of
`𝓕_σ` is the odometer. -/
theorem divOdometerLim_eq_of_least {V : Type*} [DecidableEq V] (G : Digraph V) [Nontrivial V] (hsimple : G.IsSimple)
    (hc : G.IsStronglyConnected) (σ u : V → ℝ) (hu : u ∈ G.divF σ) (hleast : ∀ f ∈ G.divF σ, u ≤ f) (v : ℕ → V)
    (hv : IsThorough v) (x : V) : G.divOdometerLim σ v x < ⊤ ∧ (G.divOdometerLim σ v x).toReal = u x := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  have hσ : G.DivStabilizes σ := (G.divStabilizes_iff_nonempty hsimple hc σ).2 ⟨u, hu⟩
  obtain ⟨hfin, hmem, hmin⟩ := G.divOdometerLim_isLeast hsimple hdeg σ hσ v hv
  exact ⟨hfin x, le_antisymm (hmin u hu x) (hleast _ hmem x)⟩

/-- On `ℤ` the discrete Laplacian is the second difference. -/
theorem zd_one_laplacian_apply (F : ℤ → ℝ) (x : Fin 1 → ℤ) :
    (zd 1).laplacian (fun y => F (y 0)) x = secondDiff F (x 0) := by
  rw [zd_laplacian_apply, Fin.sum_univ_one]
  simp [secondDiff]

theorem finite_abs_le (q : ℤ) : {x : Fin 1 → ℤ | |x 0| ≤ q}.Finite := by
  have hinj : Function.Injective (fun x : Fin 1 → ℤ => x 0) := fun x y h => funext fun i => by
    rw [Fin.eq_zero i]
    exact h
  exact (Set.Finite.preimage hinj.injOn (Set.finite_Icc (-q) q)).subset fun x hx => abs_le.1 hx

/-- The profile `u` is the odometer of the source `σ` when `σ + Δu = 1` for `|x| ≤ q - 1` (solutions, lines 2812-2828
and 2886-2900). -/
theorem divOdometerLim_profile (p q : ℤ) (A b s : ℝ) (hp : 1 ≤ p) (hpq : p + 1 ≤ q)
    (hC : A - (p : ℝ) ^ 2 / 2 = ((q : ℝ) - p) ^ 2 / 2 + b * ((q : ℝ) - p)) (hb : 0 ≤ b) (hb2 : b ≤ 1 / 2)
    (hs : s + 2 * (p : ℝ) - q - b = 1) (v : ℕ → (Fin 1 → ℤ)) (hv : IsThorough v) (x : Fin 1 → ℤ) :
    (zd 1).divOdometerLim (fun y => source p s (y 0)) v x < ⊤ ∧
      ((zd 1).divOdometerLim (fun y => source p s (y 0)) v x).toReal = profile p q A b (x 0) := by
  have hu : (fun y : Fin 1 → ℤ => profile p q A b (y 0)) ∈ (zd 1).divF (fun y => source p s (y 0)) := by
    refine ⟨fun y => profile_nonneg p q A b hp hpq hC hb (y 0), fun y => ?_⟩
    show source p s (y 0) + (zd 1).laplacian (fun z => profile p q A b (z 0)) y ≤ 1
    rw [zd_one_laplacian_apply (profile p q A b)]
    exact total_le_one p q A b s hp hpq hC hb2 hs.le (y 0)
  have hleast : ∀ f ∈ (zd 1).divF (fun y => source p s (y 0)),
      (fun y : Fin 1 → ℤ => profile p q A b (y 0)) ≤ f := by
    intro f hf
    refine zd_le_of_eq_one_on 1 le_rfl _ _ f {y | |y 0| ≤ q - 1} (finite_abs_le (q - 1)) (fun y hy => ?_)
      (fun y hy => ?_) hf
    · show source p s (y 0) + (zd 1).laplacian (fun z => profile p q A b (z 0)) y = 1
      rw [zd_one_laplacian_apply (profile p q A b)]
      exact total_eq_one p q A b s hp hpq hC hs (y 0) hy
    · have hy1 : ¬ |y 0| ≤ q - 1 := hy
      exact profile_eq_zero p q A b hp hpq hC (y 0) (by omega)
  exact divOdometerLim_eq_of_least (zd 1) (zd_isSimple 1) (zd_isStronglyConnected 1) _ _ hu hleast v hv x

/-! ### `x.interval-odometer` -/

/-- Exercise `x.interval-odometer` (solution lines 2803-2829): the odometer of `σ = 2·1_{[-n,n]}` on `ℤ` is
`(n² + (n+1)² - x²)/2` for `|x| ≤ n`, `(2n + 1 - |x|)²/2` for `n < |x| ≤ 2n + 1`, and `0` beyond. -/
theorem interval_odometer (n : ℕ) (hn : 1 ≤ n) (v : ℕ → (Fin 1 → ℤ)) (hv : IsThorough v) (x : Fin 1 → ℤ) :
    (zd 1).divOdometerLim (fun y => if |y 0| ≤ (n : ℤ) then 2 else 0) v x < ⊤ ∧
    ((zd 1).divOdometerLim (fun y => if |y 0| ≤ (n : ℤ) then 2 else 0) v x).toReal =
      if |x 0| ≤ (n : ℤ) then ((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 - ((x 0 : ℤ) : ℝ) ^ 2) / 2
      else if |x 0| ≤ 2 * (n : ℤ) + 1 then (2 * (n : ℝ) + 1 - ((|x 0| : ℤ) : ℝ)) ^ 2 / 2 else 0 := by
  have hp : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have key := divOdometerLim_profile (n : ℤ) (2 * (n : ℤ) + 1) (((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) / 2) 0 2 hp
    (by omega) (by push_cast; ring) le_rfl (by norm_num) (by push_cast; ring) v hv x
  have hσ : (fun y : Fin 1 → ℤ => if |y 0| ≤ (n : ℤ) then (2 : ℝ) else 0) = fun y => source (n : ℤ) 2 (y 0) :=
    funext fun y => (source_two (n : ℤ) (y 0)).symm
  have hform : (if |x 0| ≤ (n : ℤ) then ((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 - ((x 0 : ℤ) : ℝ) ^ 2) / 2
      else if |x 0| ≤ 2 * (n : ℤ) + 1 then (2 * (n : ℝ) + 1 - ((|x 0| : ℤ) : ℝ)) ^ 2 / 2 else 0)
      = profile (n : ℤ) (2 * (n : ℤ) + 1) (((n : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) / 2) 0 (x 0) := by
    unfold profile
    split_ifs <;> push_cast <;> ring
  rw [hσ, hform]
  exact key

/-! ### `x.discreteminimumprinciple` -/

/-- Solution lines 2862-2866: by `l.odom-support` the odometer of a finitely supported `σ` is finite, has finite
support, is nonnegative, has `σ + Δu ≤ 1`, and `σ + Δu = 1` wherever `u > 0`. -/
theorem zd_odometer_conditions (d : ℕ) (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℝ) (hσ : (Function.support σ).Finite)
    (v : ℕ → (Fin d → ℤ)) (hv : IsThorough v) :
    (∀ x, (zd d).divOdometerLim σ v x < ⊤) ∧
      (Function.support fun x => ((zd d).divOdometerLim σ v x).toReal).Finite ∧
      (0 ≤ fun x => ((zd d).divOdometerLim σ v x).toReal) ∧
      σ + (zd d).laplacian (fun x => ((zd d).divOdometerLim σ v x).toReal) ≤ 1 ∧
      ∀ x, 0 < ((zd d).divOdometerLim σ v x).toReal →
        σ x + (zd d).laplacian (fun y => ((zd d).divOdometerLim σ v y).toReal) x = 1 := by
  haveI := zd_infinite d hd
  have hdeg := (zd d).one_le_deg_of_isStronglyConnected (zd_isStronglyConnected d)
  obtain ⟨hstab, hsupp⟩ := (zd d).divStabilizes_of_finite_support (zd_isSimple d) (zd_isSymmetric d)
    (zd_isStronglyConnected d) σ hσ
  obtain ⟨hfin, hmem, -⟩ := (zd d).divOdometerLim_isLeast (zd_isSimple d) hdeg σ hstab v hv
  refine ⟨hfin, (hsupp v hv).subset fun x hx => ?_, hmem.1, hmem.2, fun x hx => ?_⟩
  · have hx' : ((zd d).divOdometerLim σ v x).toReal ≠ 0 := hx
    exact (ENNReal.toReal_pos_iff.1 (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx'))).1
  · exact (zd d).divFinal_eq_one_of_pos (zd_isSimple d) hdeg σ hstab v hv x (ENNReal.toReal_pos_iff.1 hx).1

/-- Solution lines 2868-2881: let `f` satisfy the third condition with finite support, and `g ≥ 0` the second. On
`B = {f > g}`, which is finite, `Δ(g - f) ≤ 0`, and `g - f ≥ 0` on `∂B`; if `B` were nonempty, the discrete minimum
principle would give `g - f ≥ 0` on `B`. Hence `f ≤ g`. -/
theorem zd_le_of_conditions (d : ℕ) (hd : 1 ≤ d) (σ f g : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite)
    (hf3 : ∀ x, 0 < f x → σ x + (zd d).laplacian f x = 1) (hg0 : 0 ≤ g) (hg2 : σ + (zd d).laplacian g ≤ 1) :
    f ≤ g := by
  intro x
  by_contra hx
  have hxB : g x < f x := not_le.1 hx
  have hpos : ∀ y, g y < f y → 0 < f y := fun y hy => lt_of_le_of_lt (hg0 y) hy
  have hB : {y | g y < f y}.Finite := hf.subset fun y hy => (hpos y hy).ne'
  have hsup : ∀ y ∈ {y | g y < f y}, (zd d).laplacian (g - f) y ≤ 0 := fun y hy => by
    rw [Digraph.divHM_laplacian_sub]
    have h1 := hf3 y (hpos y hy)
    have h2 : σ y + (zd d).laplacian g y ≤ 1 := hg2 y
    linarith
  obtain ⟨-, hmp⟩ := zd_discreteMP d hd {y | g y < f y} hB ⟨x, hxB⟩ (g - f) hsup
  obtain ⟨y, hy, hle⟩ := hmp x (Or.inl hxB)
  have hle' : g y - f y ≤ g x - f x := hle
  have hyB : ¬ g y < f y := hy.1
  linarith

/-- Solution lines 2868-2882: two finitely supported functions that satisfy the three conditions of eq.
`odometerinequalities` are equal. -/
theorem zd_eq_of_conditions (d : ℕ) (hd : 1 ≤ d) (σ f g : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite)
    (hf0 : 0 ≤ f) (hf2 : σ + (zd d).laplacian f ≤ 1) (hf3 : ∀ x, 0 < f x → σ x + (zd d).laplacian f x = 1)
    (hg : (Function.support g).Finite) (hg0 : 0 ≤ g) (hg2 : σ + (zd d).laplacian g ≤ 1)
    (hg3 : ∀ x, 0 < g x → σ x + (zd d).laplacian g x = 1) : f = g :=
  le_antisymm (zd_le_of_conditions d hd σ f g hf hf3 hg0 hg2) (zd_le_of_conditions d hd σ g f hg hg3 hf0 hf2)

/-! ### `x.sampled-continuum-odometer` -/

/-- Exercise `x.sampled-continuum-odometer` (a) (solution lines 2886-2900): `ν_{n,0}` is the odometer for
`σ = 2·1_{[-n+1,n-1]} + 1_{{-n,n}}`. -/
theorem sampled_odometer (n : ℕ) (hn : 1 ≤ n) (v : ℕ → (Fin 1 → ℤ)) (hv : IsThorough v) (x : Fin 1 → ℤ) :
    (zd 1).divOdometerLim
      (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0)) v x < ⊤ ∧
    ((zd 1).divOdometerLim
      (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0)) v x).toReal
        = sampledNuScaled n 0 (x 0) := by
  have hp : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have key := divOdometerLim_profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + 0)) (0 * (n : ℝ)) 1 hp (by omega)
    (by push_cast; ring) (by simp) (by norm_num) (by push_cast; ring) v hv x
  have hσ : (fun y : Fin 1 → ℤ =>
      (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0))
      = fun y => source (n : ℤ) 1 (y 0) := funext fun y => (source_one (n : ℤ) (y 0)).symm
  rw [hσ, sampledNuScaled_eq_profile n hn 0 (x 0)]
  exact key

theorem sampled_support_finite (n : ℕ) : (Function.support fun y : Fin 1 → ℤ =>
    (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0)).Finite := by
  refine (finite_abs_le (n : ℤ)).subset fun y hy => ?_
  by_contra h
  have h' : ¬ |y 0| ≤ (n : ℤ) := h
  have h1 : ¬ |y 0| ≤ (n : ℤ) - 1 := by omega
  have h2 : ¬ |y 0| = (n : ℤ) := by omega
  apply hy
  show (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0) = 0
  rw [if_neg h1, if_neg h2, add_zero]

/-- Solution lines 2914-2918: `σ(n) + Δν_{n,a}(n) = 1 - an`. -/
theorem sampled_total_at (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    (if |(n : ℤ)| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |(n : ℤ)| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) (fun _ => (n : ℤ)) = 1 - a * n := by
  have hp : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hfun : (fun y : Fin 1 → ℤ => sampledNuScaled n a (y 0))
      = fun y => profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n) (y 0) :=
    funext fun y => sampledNuScaled_eq_profile n hn a (y 0)
  have h4 := total_at (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n) 1 hp (by omega) (by push_cast; ring)
  have h4' : (1 : ℝ) + 2 * ((n : ℤ) : ℝ) - ((2 * (n : ℤ) : ℤ) : ℝ) - a * n = 1 - a * n := by
    push_cast
    ring
  rw [hfun, zd_one_laplacian_apply (profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n)),
    ← source_one (n : ℤ) (n : ℤ)]
  exact h4.trans h4'

/-- Exercise `x.sampled-continuum-odometer` (b) (solution lines 2902-2921): for `0 < a ≤ 1/(2n)`, `ν_{n,a} ≥ 0` and
`σ + Δν_{n,a} ≤ 1`, but `ν_{n,a}(n) > 0` and `σ(n) + Δν_{n,a}(n) = 1 - an < 1`, whereas the third condition of eq.
`odometerinequalities` requires final mass one wherever the odometer is positive; hence `ν_{n,a}` is not the
odometer. -/
theorem sampled_not_odometer (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a) (ha2 : a ≤ 1 / (2 * n)) :
    (∀ x : Fin 1 → ℤ, 0 ≤ sampledNuScaled n a (x 0)) ∧
    (∀ x : Fin 1 → ℤ,
      (if |x 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |x 0| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) x ≤ 1) ∧
    0 < sampledNuScaled n a n ∧
    (if |(n : ℤ)| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |(n : ℤ)| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) (fun _ => (n : ℤ)) = 1 - a * n ∧
    1 - a * n < 1 ∧
    ∀ v : ℕ → (Fin 1 → ℤ), IsThorough v →
      (fun x => ((zd 1).divOdometerLim
        (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0))
          v x).toReal) ≠ fun x => sampledNuScaled n a (x 0) := by
  have hp : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hanpos : 0 < a * n := mul_pos ha hn0
  have han : a * n ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right ha2 hn0.le
    have h2 : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp
    linarith
  have hC : (n : ℝ) ^ 2 * (1 + a) - (((n : ℤ) : ℝ)) ^ 2 / 2
      = (((2 * (n : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ)) ^ 2 / 2 + a * n * (((2 * (n : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ)) := by
    push_cast
    ring
  have hs : (1 : ℝ) + 2 * ((n : ℤ) : ℝ) - ((2 * (n : ℤ) : ℤ) : ℝ) - a * n ≤ 1 := by
    push_cast
    linarith
  have hprof : ∀ m : ℤ, sampledNuScaled n a m
      = profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n) m := sampledNuScaled_eq_profile n hn a
  have hfun : (fun y : Fin 1 → ℤ => sampledNuScaled n a (y 0))
      = fun y => profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n) (y 0) :=
    funext fun y => hprof (y 0)
  have hnn : 0 < sampledNuScaled n a n := by
    have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hsqa : 0 < (n : ℝ) ^ 2 * a := mul_pos hsq ha
    rw [hprof, profile_inner _ _ _ _ (n : ℤ) (by omega) le_rfl]
    push_cast
    linarith
  have h4 := sampled_total_at n hn a
  refine ⟨fun x => ?_, fun x => ?_, hnn, h4, by linarith, fun v hv heq => ?_⟩
  · exact sampledNuScaled_nonneg n a ha.le (x 0)
  · rw [hfun, zd_one_laplacian_apply (profile (n : ℤ) (2 * (n : ℤ)) ((n : ℝ) ^ 2 * (1 + a)) (a * n)),
      ← source_one (n : ℤ) (x 0)]
    exact total_le_one _ _ _ _ 1 hp (by omega) hC han hs (x 0)
  · obtain ⟨-, -, -, -, h3⟩ := zd_odometer_conditions 1 le_rfl _ (sampled_support_finite n) v hv
    have hodo := congrFun heq (fun _ => (n : ℤ))
    have hpos : 0 < ((zd 1).divOdometerLim
        (fun y => (if |y 0| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |y 0| = (n : ℤ) then (1 : ℝ) else 0))
          v (fun _ => (n : ℤ))).toReal := lt_of_lt_of_eq hnn hodo.symm
    have h3' := h3 (fun _ => (n : ℤ)) hpos
    rw [heq] at h3'
    have h3'' : (if |(n : ℤ)| ≤ (n : ℤ) - 1 then (2 : ℝ) else 0) + (if |(n : ℤ)| = (n : ℤ) then (1 : ℝ) else 0) +
        (zd 1).laplacian (fun y => sampledNuScaled n a (y 0)) (fun _ => (n : ℤ)) = 1 := h3'
    linarith

end LaplacianGrowth.ExercisesOdometer
