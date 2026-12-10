import LaplacianGrowth.Potential.ExercisesGreenKilled
import LaplacianGrowth.Potential.ExercisesKilledSite
import LaplacianGrowth.Potential.ExitExpectation

/-!
# The discrete Poisson problem in a finite set (exercise `x.discretepoissonproblem`)

`chapter-solutions.tex` (pin `65beea4`), solution of `x.discretepoissonproblem`, lines 2011-2048. Let `A ⊂ ℤ^d` be
finite, `Δu = F` in `A` and `u = b` on `∂A`.

* Lines 2012-2014: "The difference of two solutions is harmonic in `A` and vanishes on `∂A`, so it vanishes by the
  minimum principle, applied to the difference and its negative": `dirichlet_unique`, `poisson_unique`.
* Lines 2016-2022 (a): `v(x) = -∑_{z ∈ A} 𝒢(x - z) F(z)` satisfies `Δv = F` (`laplacian_greenSum`), and with `g` the
  harmonic extension of `b - v`, `u = g + v`: `poisson_green`.
* Lines 2024-2031 (b): `h(x) - ∑_{z ∈ A} 𝒢_A(x, z) F(z)` equals `b` on `∂A` (`killedSum_bdry`) and has Laplacian `F`
  in `A` by `x.laplacianofgreenkernel` and symmetry (`laplacian_killedSum`): `poisson_killed`.
* Lines 2033-2047 (c): "by the random walk representations of `h` and the killed Green function":
  `poisson_walk`, from `E_x ∑_{t < τ} F(X_t) = ∑_z 2d 𝒢_A(x, z) F(z)` (`sum_path_eq`, `integrable_visits`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesKilledPoisson

open KilledGreen ExitDistribution KilledGreenFacts ExercisesKilledSplit

variable {d : ℕ}

/-! ### Uniqueness (solution lines 2012-2014) -/

/-- A function harmonic in the finite set `A` that vanishes on `∂A` vanishes on `A ∪ ∂A`: the minimum principle
(`zd_discreteMP`) applied to the function and its negative. -/
theorem dirichlet_unique (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x ∈ A, (zd d).laplacian f x = 0) (h0 : ∀ y ∈ (zd d).outerBoundary A, f y = 0) :
    ∀ x ∈ A ∪ (zd d).outerBoundary A, f x = 0 := by
  rintro x (hx | hx)
  · have hne : A.Nonempty := ⟨x, hx⟩
    obtain ⟨-, h1⟩ := zd_discreteMP d hd A hA hne f (fun z hz => (hf z hz).le)
    obtain ⟨-, h2⟩ := zd_discreteMP d hd A hA hne (fun z => (-1 : ℝ) * f z)
      (fun z hz => by rw [laplacian_const_mul, hf z hz]; simp)
    obtain ⟨p, hp, hpx⟩ := h1 x (Or.inl hx)
    obtain ⟨q, hq, hqx⟩ := h2 x (Or.inl hx)
    have hqx' : (-1 : ℝ) * f q ≤ (-1 : ℝ) * f x := hqx
    rw [h0 p hp] at hpx
    rw [h0 q hq] at hqx'
    linarith
  · exact h0 x hx

/-- Solution lines 2012-2014: two solutions of `eq:discretePDproblem` agree on `A ∪ ∂A`. -/
theorem poisson_unique (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F b u u' : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∈ A, (zd d).laplacian u x = F x) (hub : ∀ y ∈ (zd d).outerBoundary A, u y = b y)
    (hu' : ∀ x ∈ A, (zd d).laplacian u' x = F x) (hub' : ∀ y ∈ (zd d).outerBoundary A, u' y = b y) :
    ∀ x ∈ A ∪ (zd d).outerBoundary A, u x = u' x := by
  intro x hx
  have h := dirichlet_unique hd A hA (fun z => u z - u' z)
    (fun z hz => by rw [laplacian_sub_apply, hu z hz, hu' z hz, sub_self])
    (fun y hy => by
      show u y - u' y = 0
      rw [hub y hy, hub' y hy, sub_self]) x hx
  have h' : u x - u' x = 0 := h
  linarith

/-! ### The Laplacian of a finite combination -/

theorem laplacian_sum_mul (S : Finset (Fin d → ℤ)) (g : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (c : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => ∑ z ∈ S, g z y * c z) x = ∑ z ∈ S, (zd d).laplacian (g z) x * c z := by
  unfold Digraph.laplacian
  calc ∑ i, (∑ z ∈ S, g z ((zd d).head x i) * c z - ∑ z ∈ S, g z x * c z)
      = ∑ i, ∑ z ∈ S, (g z ((zd d).head x i) - g z x) * c z := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z ∈ S, ∑ i, (g z ((zd d).head x i) - g z x) * c z := Finset.sum_comm
    _ = ∑ z ∈ S, (∑ i, (g z ((zd d).head x i) - g z x)) * c z :=
        Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]

/-! ### Part (a) (solution lines 2016-2022) -/

/-- `∑_{z ∈ S} 𝒢(y - z) F(z)`: the function `-v` of the solution (line 2018). -/
noncomputable def greenSum (d : ℕ) (S : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  ∑ z ∈ S, zdGreen d (y - z) * F z

/-- Solution line 2020, "satisfies `Δv = F`": `Δ(-v)(x) = -F(x)` for `x ∈ A`, from `Δ𝒢 = -δ_0`
(`KilledGreen.laplacian_zdGreen_all`). -/
theorem laplacian_greenSum (hd : 2 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ)
    {x : Fin d → ℤ} (hx : x ∈ A) :
    (zd d).laplacian (greenSum d hA.toFinset F) x = -F x := by
  have k2 : (zd d).laplacian (greenSum d hA.toFinset F) x =
      ∑ z ∈ hA.toFinset, (zd d).laplacian (fun y => zdGreen d (y - z)) x * F z :=
    laplacian_sum_mul hA.toFinset (fun z y => zdGreen d (y - z)) F x
  have e : ∀ z : Fin d → ℤ, (zd d).laplacian (fun y => zdGreen d (y - z)) x = -(if x - z = 0 then 1 else 0) :=
    fun z => by rw [laplacian_shift_zd, laplacian_zdGreen_all hd]
  rw [k2, Finset.sum_eq_single x]
  · rw [e x]
    simp
  · intro z _ hzx
    have hne : x - z ≠ 0 := fun h => hzx (sub_eq_zero.1 h).symm
    rw [e z, if_neg hne]
    simp
  · intro hx'
    exact absurd (hA.mem_toFinset.2 hx) hx'

/-- Part (a) of `x.discretepoissonproblem` (solution lines 2016-2022): with `g` the harmonic extension of `b - v`
(`zdExitExp`, harmonic by `l.exitharmonic`), `u = g + v` on `A ∪ ∂A` by uniqueness. -/
theorem poisson_green (hd : 2 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F b u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∈ A, (zd d).laplacian u x = F x) (hub : ∀ y ∈ (zd d).outerBoundary A, u y = b y) :
    ∃ w : (Fin d → ℤ) → ℝ, (∀ x ∈ A, (zd d).laplacian w x = 0) ∧
      ∀ x ∈ A ∪ (zd d).outerBoundary A, u x = w x - ∑ z ∈ hA.toFinset, zdGreen d (x - z) * F z := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hbd, hhar⟩ := BallExit.exitharmonic d hd1 A hA (fun y => b y + greenSum d hA.toFinset F y)
    (zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y)) (fun _ => rfl)
  refine ⟨zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y), hhar, fun x hx => ?_⟩
  have h := poisson_unique hd1 A hA F b u
    (fun y => zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y) y - greenSum d hA.toFinset F y) hu hub
    (fun z hz => by
      have k : (zd d).laplacian (fun y => zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y) y -
            greenSum d hA.toFinset F y) z =
          (zd d).laplacian (zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y)) z -
            (zd d).laplacian (greenSum d hA.toFinset F) z :=
        laplacian_sub_apply (zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y))
          (greenSum d hA.toFinset F) z
      rw [k, hhar z hz, laplacian_greenSum hd A hA F hz]
      ring)
    (fun y hy => by
      have e : zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y) y = b y + greenSum d hA.toFinset F y :=
        hbd y hy
      show zdExitExp d A (fun y => b y + greenSum d hA.toFinset F y) y - greenSum d hA.toFinset F y = b y
      rw [e]
      ring) x hx
  exact h

/-! ### Part (b) (solution lines 2024-2031) -/

/-- `∑_{z ∈ S} 𝒢_A(y, z) F(z)` (line 2027). -/
noncomputable def killedSum (d : ℕ) (A : Set (Fin d → ℤ)) (S : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ)
    (y : Fin d → ℤ) : ℝ :=
  ∑ z ∈ S, (zdKilledGreen d A y z).toReal * F z

/-- Solution lines 2029-2031, "by Exercise `x.laplacianofgreenkernel` and symmetry of the killed Green function it
has Laplacian `F` in `A`": `Δ_x ∑_z 𝒢_A(x, z) F(z) = -F(x)` for `x ∈ A`. -/
theorem laplacian_killedSum (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ)
    {x : Fin d → ℤ} (hx : x ∈ A) :
    (zd d).laplacian (killedSum d A hA.toFinset F) x = -F x := by
  have k2 : (zd d).laplacian (killedSum d A hA.toFinset F) x =
      ∑ z ∈ hA.toFinset, (zd d).laplacian (fun y => (zdKilledGreen d A y z).toReal) x * F z :=
    laplacian_sum_mul hA.toFinset (fun z y => (zdKilledGreen d A y z).toReal) F x
  have e : ∀ z ∈ A, (zd d).laplacian (fun y => (zdKilledGreen d A y z).toReal) x = -(if x = z then 1 else 0) := by
    intro z hz
    have hsym : (fun y => (zdKilledGreen d A y z).toReal) = fun y => (zdKilledGreen d A z y).toReal :=
      funext fun y => by rw [killedGreen_symm hd A y z]
    rw [hsym, ExercisesGreenKilled.laplacian_killedGreen hd A hA hz x,
      Set.indicator_of_notMem (fun h : x ∈ (zd d).outerBoundary A => h.1 hx), zero_sub]
  rw [k2, Finset.sum_eq_single x]
  · rw [e x hx]
    simp
  · intro z hz hzx
    rw [e z (hA.mem_toFinset.1 hz), if_neg (Ne.symm hzx)]
    simp
  · intro hx'
    exact absurd (hA.mem_toFinset.2 hx) hx'

/-- Solution line 2029, "equals `h = b` on `∂A`": `𝒢_A(y, z) = 0` for `y ∉ A`. -/
theorem killedSum_bdry (A : Set (Fin d → ℤ)) (S : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ) {y : Fin d → ℤ}
    (hy : y ∉ A) : killedSum d A S F y = 0 := by
  show ∑ z ∈ S, (zdKilledGreen d A y z).toReal * F z = 0
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [killedGreen_of_not_mem A y z hy, ENNReal.toReal_zero, zero_mul]

/-- Part (b) of `x.discretepoissonproblem` (solution lines 2024-2031): for `h` harmonic in `A` with `h = b` on `∂A`,
`u = h - ∑_{z ∈ A} 𝒢_A(·, z) F(z)` on `A ∪ ∂A`, by uniqueness. -/
theorem poisson_killed (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F b u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∈ A, (zd d).laplacian u x = F x) (hub : ∀ y ∈ (zd d).outerBoundary A, u y = b y)
    (h : (Fin d → ℤ) → ℝ) (hh : ∀ x ∈ A, (zd d).laplacian h x = 0)
    (hhb : ∀ y ∈ (zd d).outerBoundary A, h y = b y) :
    ∀ x ∈ A ∪ (zd d).outerBoundary A,
      u x = h x - ∑ z ∈ hA.toFinset, (zdKilledGreen d A x z).toReal * F z := by
  intro x hx
  have key := poisson_unique hd A hA F b u (fun y => h y - killedSum d A hA.toFinset F y) hu hub
    (fun z hz => by
      have k : (zd d).laplacian (fun y => h y - killedSum d A hA.toFinset F y) z =
          (zd d).laplacian h z - (zd d).laplacian (killedSum d A hA.toFinset F) z :=
        laplacian_sub_apply h (killedSum d A hA.toFinset F) z
      rw [k, hh z hz, laplacian_killedSum hd A hA F hz]
      ring)
    (fun y hy => by
      show h y - killedSum d A hA.toFinset F y = b y
      rw [killedSum_bdry A hA.toFinset F hy.1, hhb y hy, sub_zero]) x hx
  exact key

/-! ### Part (c) (solution lines 2033-2047) -/

/-- Along a path that leaves `A` at time `m`, the number of visits to `z` before `τ_{A^c}` is the number of times
`n < m` with `p_n = z`. -/
theorem visits_toReal (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (m : ℕ)
    (hm : Digraph.hitTime Aᶜ p = (m : ℕ∞)) :
    (visits A z p).toReal = ∑ n ∈ Finset.range m, (if p n = z then (1 : ℝ) else 0) := by
  have h0 : ∀ n ∉ Finset.range m,
      (if p n = z ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨-, h2⟩
    rw [hm] at h2
    exact hn (Finset.mem_range.2 (by exact_mod_cast h2))
  have e1 : visits A z p = ∑ n ∈ Finset.range m,
      (if p n = z ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) := tsum_eq_sum h0
  have e2 : ∑ n ∈ Finset.range m, (if p n = z ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) =
      ∑ n ∈ Finset.range m, (if p n = z then (1 : ℝ≥0∞) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : (n : ℕ∞) < Digraph.hitTime Aᶜ p := by
      rw [hm]
      exact_mod_cast Finset.mem_range.1 hn
    by_cases hz : p n = z
    · rw [if_pos ⟨hz, hlt⟩, if_pos hz]
    · rw [if_neg (fun h => hz h.1), if_neg hz]
  have e3 : (∑ n ∈ Finset.range m, (if p n = z then (1 : ℝ≥0∞) else 0)).toReal =
      ∑ n ∈ Finset.range m, (if p n = z then (1 : ℝ≥0∞) else 0).toReal :=
    ENNReal.toReal_sum fun n _ => by split_ifs <;> simp
  rw [e1, e2, e3]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- Solution lines 2033-2035, the rewards along a path that leaves the finite set `A` at time `m`: the sum of
`F(p_t)` over `t < m` is the sum over `z ∈ A` of `F(z)` times the number of visits to `z`. -/
theorem sum_path_eq (A : Set (Fin d → ℤ)) (hA : A.Finite) (F : (Fin d → ℤ) → ℝ) (p : ℕ → Fin d → ℤ) (m : ℕ)
    (hm : Digraph.hitTime Aᶜ p = (m : ℕ∞)) :
    ∑ t ∈ Finset.range m, F (p t) = ∑ z ∈ hA.toFinset, (visits A z p).toReal * F z := by
  have e : ∀ z : Fin d → ℤ, (visits A z p).toReal * F z =
      ∑ n ∈ Finset.range m, (if p n = z then F z else 0) := by
    intro z
    rw [visits_toReal A z p m hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have e2 : ∑ z ∈ hA.toFinset, (visits A z p).toReal * F z =
      ∑ z ∈ hA.toFinset, ∑ n ∈ Finset.range m, (if p n = z then F z else 0) :=
    Finset.sum_congr rfl fun z _ => e z
  rw [e2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hpn : p n ∈ A := by
    by_contra hc
    have h1 : Digraph.hitTime Aᶜ p ≤ (n : ℕ∞) := Digraph.hitT_le_of_mem Aᶜ p n hc
    rw [hm] at h1
    have h2 : m ≤ n := by exact_mod_cast h1
    have h3 := Finset.mem_range.1 hn
    omega
  rw [Finset.sum_ite_eq, if_pos (hA.mem_toFinset.2 hpn)]

/-- The number of visits to `z` before `τ_{A^c}` is integrable, with mean `2d 𝒢_A(x, z)` (`eq:thegreenkernel`). -/
theorem integrable_visits (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x z : Fin d → ℤ) :
    Integrable (fun ω => (visits A z ((zd d).walkPath x ω)).toReal) driverLaw ∧
      ∫ ω, (visits A z ((zd d).walkPath x ω)).toReal ∂driverLaw = 2 * d * (zdKilledGreen d A x z).toReal := by
  have hm : Measurable fun ω : ℕ → ℝ => visits A z ((zd d).walkPath x ω) :=
    (measurable_visits A z).comp (Digraph.measurable_walkPath (zd d) x)
  have hl : ∫⁻ ω, visits A z ((zd d).walkPath x ω) ∂driverLaw = ∑' n : ℕ, kP d A n x z := lintegral_visits A x z
  have hinv : (2 * d : ℝ≥0∞)⁻¹ ≠ 0 := by
    refine ENNReal.inv_ne_zero.2 ?_
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hne : ∫⁻ ω, visits A z ((zd d).walkPath x ω) ∂driverLaw ≠ ⊤ := by
    rw [hl]
    intro htop
    have h := killedGreen_lt_top hd A hA x z
    rw [zdKilledGreen_eq_tsum, htop, ENNReal.mul_top hinv] at h
    exact lt_irrefl _ h
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hne, ?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hne), hl, ExercisesKilledSite.tsum_kP_toReal hd A x z]

/-- `τ_{∂A} = τ_{A^c}` for the walk started in `A ∪ ∂A` (in `A`: `ExitDistribution.hitTime_bdry_eq_compl`; on `∂A`
both times are `0`). -/
theorem hitTime_bdry_eq_compl' (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {x : Fin d → ℤ}
    (hx : x ∈ A ∪ (zd d).outerBoundary A) (ω : ℕ → ℝ) :
    Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) =
      Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := by
  rcases hx with hx | hx
  · rw [hitTime_bdry_eq_compl hd A hx]
  · have h1 : (zd d).walkPath x ω 0 ∈ (zd d).outerBoundary A := hx
    have h2 : (zd d).walkPath x ω 0 ∈ Aᶜ := hx.1
    rw [Digraph.hitTime_of_mem _ _ h1, Digraph.hitTime_of_mem _ _ h2]

/-- Part (c) of `x.discretepoissonproblem` (solution lines 2033-2047): "by the random walk representations of `h`
and the killed Green function", `u(x) = E_x[b(X_τ) - (2d)⁻¹ ∑_{t < τ} F(X_t)]`, `τ = τ_{∂A}`. The harmonic extension
`h` of `b` is `E_x b(X_τ)` (`l.exitharmonic`), part (b) gives `u = h - ∑_z 𝒢_A(·, z) F(z)`, and
`2d 𝒢_A(x, z)` is the expected number of visits to `z` (`integrable_visits`, `sum_path_eq`). -/
theorem poisson_walk (hd : 2 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (F b u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∈ A, (zd d).laplacian u x = F x) (hub : ∀ y ∈ (zd d).outerBoundary A, u y = b y)
    (x : Fin d → ℤ) (hx : x ∈ A ∪ (zd d).outerBoundary A) :
    Integrable (fun ω =>
        b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
          (2 * (d : ℝ))⁻¹ * ∑ t ∈ Finset.range
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat, F ((zd d).walkPath x ω t))
        driverLaw ∧
      u x = ∫ ω,
        (b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
          (2 * (d : ℝ))⁻¹ * ∑ t ∈ Finset.range
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat, F ((zd d).walkPath x ω t))
        ∂driverLaw := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    positivity
  obtain ⟨hbd, hhar⟩ := BallExit.exitharmonic d hd1 A hA b (zdExitExp d A b) (fun _ => rfl)
  have hub' := poisson_killed hd1 A hA F b u hu hub (zdExitExp d A b) hhar hbd x hx
  have hI1 := ExitExpectation.integrable_exit hd1 A hA b x hx
  have hN := fun z : Fin d → ℤ => integrable_visits hd1 A hA x z
  have hI2 : Integrable (fun ω => ∑ z ∈ hA.toFinset, (visits A z ((zd d).walkPath x ω)).toReal * F z)
      driverLaw :=
    integrable_finsetSum _ fun z _ => (hN z).1.mul_const (F z)
  have hsum : ∀ᵐ ω ∂driverLaw,
      ∑ t ∈ Finset.range (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat,
          F ((zd d).walkPath x ω t) =
        ∑ z ∈ hA.toFinset, (visits A z ((zd d).walkPath x ω)).toReal * F z := by
    filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd1 A hA x hx] with ω hω
    rw [hitTime_bdry_eq_compl' hd1 A hx ω] at hω ⊢
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hω
    rw [← hm, ENat.toNat_coe]
    exact sum_path_eq A hA F _ m hm.symm
  have hae : (fun ω =>
        b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
          (2 * (d : ℝ))⁻¹ * ∑ z ∈ hA.toFinset, (visits A z ((zd d).walkPath x ω)).toReal * F z)
      =ᵐ[driverLaw] fun ω =>
        b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
          (2 * (d : ℝ))⁻¹ * ∑ t ∈ Finset.range
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat, F ((zd d).walkPath x ω t) := by
    filter_upwards [hsum] with ω hω
    simp only [hω]
  have hG : Integrable (fun ω =>
        b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
          (2 * (d : ℝ))⁻¹ * ∑ z ∈ hA.toFinset, (visits A z ((zd d).walkPath x ω)).toReal * F z) driverLaw :=
    hI1.sub (hI2.const_mul _)
  have e : ∀ z : Fin d → ℤ, ∫ ω, (visits A z ((zd d).walkPath x ω)).toReal * F z ∂driverLaw =
      2 * d * (zdKilledGreen d A x z).toReal * F z := fun z => by
    rw [integral_mul_const, (hN z).2]
  have e3 : (2 * (d : ℝ))⁻¹ * ∑ z ∈ hA.toFinset, 2 * d * (zdKilledGreen d A x z).toReal * F z =
      ∑ z ∈ hA.toFinset, (zdKilledGreen d A x z).toReal * F z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  have hfin : u x = ∫ ω,
      (b ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) -
        (2 * (d : ℝ))⁻¹ * ∑ z ∈ hA.toFinset, (visits A z ((zd d).walkPath x ω)).toReal * F z) ∂driverLaw := by
    rw [integral_sub hI1 (hI2.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun z _ => (hN z).1.mul_const (F z))]
    simp only [e]
    rw [e3, hub']
    rfl
  exact ⟨hG.congr hae, hfin.trans (integral_congr_ae hae)⟩

end LaplacianGrowth.ExercisesKilledPoisson
