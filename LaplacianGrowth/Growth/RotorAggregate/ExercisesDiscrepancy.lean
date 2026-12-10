import LaplacianGrowth.Stack.Discrepancy
import LaplacianGrowth.Stack.SummationByParts
import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound

/-!
# Exercises on the discrepancy of stacks: `x.sharing-discrepancy` (a), (b) and `x.stack-local-time`

`chapter-rotor-router-single-source.tex` ("RR") at `65beea4`, exercises RR 679-698 and 710-730; solutions in
`chapter-solutions.tex` ("S"), lines 3430-3472 and 3491-3513.

* `x.sharing-discrepancy` (a) (S 3431-3433): `stackDisc_one_eq`, `isGreatest_stackDisc_one`.
* `x.sharing-discrepancy` (b) (S 3435-3440): `supDisc` is `sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)|` in `[0, ∞]`;
  `supDisc_le_of_rotor` (the bound `eq:rotor-discrepancy-bound`, `IsRotorStack.abs_stackDisc_le`), `le_supDisc` (part (a)),
  `supDisc_rotor_le`.
* `x.stack-local-time` (S 3491-3513): `p.HPgeneral` (`summationByParts_zd_finsum`) with `f = -2d 𝒢_A(·, z)`:
  `greenTest_of_not_mem`, `laplacian_greenTest`, `lintegral_killedVisits_toReal` (the normalization `eq:thegreenkernel`),
  `stack_local_time`.
-/

namespace LaplacianGrowth.RotorAggregate.ExDisc

open Finset MeasureTheory LaplacianGrowth LaplacianGrowth.Stack
open scoped ENNReal

variable {d : ℕ}

/-! ### `x.sharing-discrepancy` (a) -/

/-- S 3431-3433: `Disc_ρ(x, y, 1)` is `1 - 1/(2d)` if the first arrow `ρ_1(x)` points to `y`, and `-1/(2d)` otherwise. -/
theorem stackDisc_one_eq (ρ : Stacks (zd d)) (x y : Fin d → ℤ) (hxy : (zd d).Adj x y) :
    stackDisc ρ x y 1 = (if (zd d).head x (ρ x 0) = y then 1 else 0) - 1 / (2 * d) := by
  rw [stackDisc_zd ρ hxy]
  have e : #{j ∈ range 1 | (zd d).head x (ρ x j) = y} = arrowCount ρ x y 1 := rfl
  rw [e, arrowCount_succ, arrowCount_zero]
  split_ifs <;> push_cast <;> ring

/-- `x.sharing-discrepancy` (a) (S 3431-3433): if `ρ_1(x)` points to `y₀`, then `Disc_ρ(x, y₀, 1) = 1 - 1/(2d)` and
`Disc_ρ(x, y, 1) = -1/(2d)` for the other neighbours, so the maximum over `y ∼ x` is `1 - 1/(2d)`. -/
theorem isGreatest_stackDisc_one (ρ : Stacks (zd d)) (x : Fin d → ℤ) :
    IsGreatest ((fun y => stackDisc ρ x y 1) '' (zdNbrs d x : Set (Fin d → ℤ))) (1 - 1 / (2 * d)) := by
  refine ⟨⟨(zd d).head x (ρ x 0), Finset.mem_coe.2 (mem_zdNbrs.2 ⟨ρ x 0, rfl⟩), ?_⟩, ?_⟩
  · beta_reduce
    rw [stackDisc_one_eq ρ x _ ⟨ρ x 0, rfl⟩, if_pos rfl]
  · rintro _ ⟨y, hy, rfl⟩
    beta_reduce
    rw [stackDisc_one_eq ρ x y (mem_zdNbrs.1 (Finset.mem_coe.1 hy))]
    split_ifs <;> linarith

/-! ### `x.sharing-discrepancy` (b) -/

/-- The quantity `sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)|` of RR 690-691, in `[0, ∞]`. -/
noncomputable def supDisc (ρ : Stacks (zd d)) (x : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ (_ : 1 ≤ m), ⨆ y ∈ zdNbrs d x, ENNReal.ofReal |stackDisc ρ x y m|

/-- The discrepancy at `x` depends only on the stack at `x`. -/
theorem stackDisc_congr {ρ ρ' : Stacks (zd d)} {x : Fin d → ℤ} (h : ρ x = ρ' x) (y : Fin d → ℤ) (m : ℕ) :
    stackDisc ρ x y m = stackDisc ρ' x y m := by
  simp only [stackDisc, arrowCount, h]

/-- The stack at every site other than `x` that runs through the out-edges in the order of their numbering. -/
def rotorExtend (ρ : Stacks (zd d)) (x : Fin d → ℤ) (hd : 1 ≤ d) : Stacks (zd d) :=
  Function.update (fun x' j => (⟨j % (2 * d), by rw [zd_deg]; exact Nat.mod_lt _ (by omega)⟩ : Fin ((zd d).deg x')))
    x (ρ x)

/-- FILL: a stack at `x` that runs through the `2d` neighbours in a fixed cyclic order is the stack at `x` of a rotor
stack on all of `ℤ^d` (`IsRotorStack`), so that the bound `eq:rotor-discrepancy-bound` of the library applies to it. -/
theorem isRotorStack_rotorExtend (hd : 1 ≤ d) (ρ : Stacks (zd d)) (x : Fin d → ℤ)
    (hper : ∀ j, ρ x (j + (zd d).deg x) = ρ x j) (hinj : Function.Injective fun i : Fin ((zd d).deg x) => ρ x i) :
    IsRotorStack (rotorExtend ρ x hd) := by
  intro x'
  by_cases h : x' = x
  · subst h
    simp only [rotorExtend, Function.update_self]
    exact ⟨hper, hinj⟩
  · simp only [rotorExtend, Function.update_of_ne h]
    refine ⟨fun j => Fin.ext ?_, fun i i' hii' => Fin.ext ?_⟩
    · simp [zd_deg]
    · have hi : (i : ℕ) < 2 * d := i.isLt
      have hi' : (i' : ℕ) < 2 * d := i'.isLt
      have := congrArg Fin.val hii'
      simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
      exact this

theorem rotorExtend_self (hd : 1 ≤ d) (ρ : Stacks (zd d)) (x : Fin d → ℤ) : rotorExtend ρ x hd x = ρ x := by
  simp [rotorExtend]

/-- S 3435-3437: by `eq:rotor-discrepancy-bound` (`IsRotorStack.abs_stackDisc_le`), a stack at `x` that runs through the
`2d` neighbours of `x` in a fixed cyclic order satisfies `sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)| ≤ 1 - 1/(2d)`. -/
theorem supDisc_le_of_rotor (hd : 1 ≤ d) (ρ : Stacks (zd d)) (x : Fin d → ℤ)
    (hper : ∀ j, ρ x (j + (zd d).deg x) = ρ x j) (hinj : Function.Injective fun i : Fin ((zd d).deg x) => ρ x i) :
    supDisc ρ x ≤ ENNReal.ofReal (1 - 1 / (2 * d)) := by
  have hrot := isRotorStack_rotorExtend hd ρ x hper hinj
  refine iSup_le fun m => iSup_le fun _ => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
  rw [← stackDisc_congr (rotorExtend_self hd ρ x) y m]
  exact hrot.abs_stackDisc_le (mem_zdNbrs.1 hy) m

/-- S 3437-3439: by part (a) (`isGreatest_stackDisc_one`), every stack satisfies
`sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)| ≥ 1 - 1/(2d)` (the term `m = 1`). -/
theorem le_supDisc (ρ : Stacks (zd d)) (x : Fin d → ℤ) : ENNReal.ofReal (1 - 1 / (2 * d)) ≤ supDisc ρ x := by
  obtain ⟨y, hy, hval⟩ := (isGreatest_stackDisc_one ρ x).1
  refine le_iSup_of_le 1 (le_iSup_of_le le_rfl (le_iSup₂_of_le y (Finset.mem_coe.1 hy) ?_))
  exact ENNReal.ofReal_le_ofReal (by simp only at hval; rw [hval]; exact le_abs_self _)

/-- `x.sharing-discrepancy` (b) (S 3435-3440): the stack that runs through the `2d` neighbours of `x` in a fixed cyclic
order attains the smallest possible value of `sup_{m≥1} max_{y∼x} |Disc_ρ(x, y, m)|`: `supDisc ρ x ≤ supDisc ρ' x` for
every stack `ρ'`, since its value is at most `1 - 1/(2d)` (`supDisc_le_of_rotor`) and every stack has value at least
`1 - 1/(2d)` (`le_supDisc`). -/
theorem supDisc_rotor_le (hd : 1 ≤ d) (ρ : Stacks (zd d)) (x : Fin d → ℤ)
    (hper : ∀ j, ρ x (j + (zd d).deg x) = ρ x j) (hinj : Function.Injective fun i : Fin ((zd d).deg x) => ρ x i)
    (ρ' : Stacks (zd d)) : supDisc ρ x ≤ supDisc ρ' x :=
  (supDisc_le_of_rotor hd ρ x hper hinj).trans (le_supDisc ρ' x)

/-! ### `x.stack-local-time` -/

/-- S 3495-3496: the function `f(x) = -2d 𝒢_A(x, z)` vanishes off `A`. -/
theorem greenTest_of_not_mem (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) {x : Fin d → ℤ} (hx : x ∉ A) :
    -(2 * d : ℝ) * (zdKilledGreen d A x z).toReal = 0 := by
  simp [KilledGreen.killedGreen_of_not_mem A x z hx]

/-- S 3496-3497: `f(x) = -2d 𝒢_A(x, z)` satisfies `Δf = 2d δ_z` on `A` (the Poisson equation of the killed Green
function, `KilledGreen.killedGreen_poisson_fst`). -/
theorem laplacian_greenTest (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (z : Fin d → ℤ) {x : Fin d → ℤ}
    (hx : x ∈ A) :
    (zd d).laplacian (fun w => -(2 * d : ℝ) * (zdKilledGreen d A w z).toReal) x =
      2 * d * (if x = z then 1 else 0) := by
  rw [KilledGreen.laplacian_const_mul, KilledGreen.killedGreen_poisson_fst hd A hA x z hx]
  ring

/-- S 3497-3500: by the normalization `eq:thegreenkernel` (`killedGreen_eq_lintegral_killedVisits`), `2d 𝒢_A(x, z)` is
the expected number of visits to `z` by a walk started at `x` and stopped on leaving `A`. -/
theorem lintegral_killedVisits_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) :
    (∫⁻ ω, killedVisits A z ((zd d).walkPath x ω) ∂driverLaw).toReal = 2 * d * (zdKilledGreen d A x z).toReal := by
  have h2d : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
  have hinv : (2 * d : ℝ) * ((2 * d : ℝ≥0∞)⁻¹).toReal = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    exact mul_inv_cancel₀ h2d
  rw [killedGreen_eq_lintegral_killedVisits A x z, ENNReal.toReal_mul, ← mul_assoc, hinv, one_mul]

/-- `x.stack-local-time` (S 3491-3513). Apply `p.HPgeneral` (its library form `summationByParts_zd_finsum`) with
`f(x) = -2d 𝒢_A(x, z)`, the initial configuration `σ₀` and the final configuration of the particles, all outside `A`
(S 3492-3494). Since `f` vanishes off `A` (`greenTest_of_not_mem`) and the final configuration vanishes on `A`, the left
side of the identity of `p.HPgeneral` is `∑_{x∈A} σ₀(x) 2d 𝒢_A(x, z) = v_A(z)` (S 3495-3501,
`lintegral_killedVisits_toReal`). Since every move is made at a site of `A` and `Δf = 2d δ_z` on `A`
(`laplacian_greenTest`), the term containing `Δf` is `v_A^ρ(z)` (S 3501-3502); the term of the discrepancies is
`-2d ∑_{x∈A} ∑_{y∼x} Disc_ρ(x, y, v_A^ρ(x)) (𝒢_A(y, z) - 𝒢_A(x, z))` (its terms off `A` have `v_A^ρ(x) = 0`, and
`Disc_ρ(x, y, 0) = 0`). Rearranging gives the identity (S 3503-3512). Here `l` is the list of moves, made at sites of `A`,
`v_A^ρ = odometer l`. -/
theorem stack_local_time (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (σ₀ : (Fin d → ℤ) → ℕ)
    (_hσ₀ : ∀ x ∉ A, σ₀ x = 0) (ρ : Stacks (zd d)) (l : List (Fin d → ℤ)) (hl : ∀ x ∈ l, x ∈ A)
    (hfin : ∀ x ∈ A, (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l).σ x = 0) {z : Fin d → ℤ} (hz : z ∈ A) :
    (odometer l z : ℝ) -
        ∑ᶠ x ∈ A, (σ₀ x : ℝ) * (∫⁻ ω, killedVisits A z ((zd d).walkPath x ω) ∂driverLaw).toReal =
      2 * d * ∑ᶠ x ∈ A, ∑ y ∈ zdNbrs d x,
        stackDisc ρ x y (odometer l x) * ((zdKilledGreen d A y z).toReal - (zdKilledGreen d A x z).toReal) := by
  have h2d : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
  have hv0 : ∀ x, x ∉ A → odometer l x = 0 := fun x hx => List.count_eq_zero.2 fun h => hx (hl x h)
  -- `p.HPgeneral` with `f = -2d 𝒢_A(·, z)` (S 3492-3494)
  have hP := summationByParts_zd_finsum ρ (fun x => (σ₀ x : ℤ)) _ l rfl
    (fun w => -(2 * d : ℝ) * (zdKilledGreen d A w z).toReal)
  beta_reduce at hP
  -- the left side is `v_A(z)` (S 3495-3501)
  have hL : ∑ᶠ x, -(2 * d : ℝ) * (zdKilledGreen d A x z).toReal *
        (((moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l).σ x - (σ₀ x : ℤ) : ℤ) : ℝ) =
      ∑ᶠ x ∈ A, (σ₀ x : ℝ) * (∫⁻ ω, killedVisits A z ((zd d).walkPath x ω) ∂driverLaw).toReal := by
    rw [finsum_mem_def]
    refine finsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, hfin x hx, lintegral_killedVisits_toReal hd A x z]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx, greenTest_of_not_mem A z hx, zero_mul]
  -- the term containing `Δf` is `v_A^ρ(z)` (S 3501-3502)
  have h1 : ∑ᶠ x, (odometer l x : ℝ) *
        (zd d).laplacian (fun w => -(2 * d : ℝ) * (zdKilledGreen d A w z).toReal) x = 2 * d * odometer l z := by
    have hs : ∀ x, x ≠ z → (odometer l x : ℝ) *
        (zd d).laplacian (fun w => -(2 * d : ℝ) * (zdKilledGreen d A w z).toReal) x = 0 := by
      intro x hxz
      by_cases hx : x ∈ A
      · rw [laplacian_greenTest hd hA z hx, if_neg hxz]
        ring
      · rw [hv0 x hx]
        simp
    rw [finsum_eq_single _ z hs, laplacian_greenTest hd hA z hz, if_pos rfl]
    ring
  -- the term of the discrepancies (S 3503-3512)
  have h2 : ∑ᶠ x, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) *
        (-(2 * d : ℝ) * (zdKilledGreen d A y z).toReal - -(2 * d : ℝ) * (zdKilledGreen d A x z).toReal) =
      -(2 * d : ℝ) * ∑ᶠ x ∈ A, ∑ y ∈ zdNbrs d x,
        stackDisc ρ x y (odometer l x) * ((zdKilledGreen d A y z).toReal - (zdKilledGreen d A x z).toReal) := by
    rw [mul_finsum_mem, finsum_mem_def]
    refine finsum_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · rw [Set.indicator_of_notMem hx, hv0 x hx]
      simp
  rw [hL, h1, h2, ← mul_assoc, inv_mul_cancel₀ h2d, one_mul] at hP
  rw [hP]
  ring

end LaplacianGrowth.RotorAggregate.ExDisc
