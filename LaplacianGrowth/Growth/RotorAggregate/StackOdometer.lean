import LaplacianGrowth.Stack.SummationByParts
import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-!
# The odometer bound for stack moves from a point source: `l.stackodometer`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the lemma `l.stackodometer` (label line 369,
statement lines 370-389) and its proof (lines 392-449), on `ℤ^d = Fin d → ℤ` with the lattice digraph `zd d`. Let
`n ≥ 2`, let `ρ` be stacks with `|Disc_ρ(x, y, m)| ≤ b_ρ` (`b_ρ ≥ 1`) on every edge, let `r = (n/ω_d)^{1/d} > 2`, and
let finitely many stack moves (legal or not) convert `nδ_0` into a configuration with at most one particle at each site
of `B = 𝔹^∙(0, r - 2)`, with odometer `v`. Then `v(z) ≥ (r - |z|)²/4 - K b_ρ (r - |z|) log n` on `B`.

The proof is the book's (RR 392-449), with `f(x) = 𝒢_B(x, z)` (`zdKilledGreen d B x z`, finite since `B` is finite):

* RR 393-421, `eq:stackodomlowerbound` (label 418; `stackodom_lowerbound`): `p.HPgeneral` in the arrow-count form of its
  proof (`Stack.summationByParts`; RR 398-400, "in the proof of Proposition `p.HPgeneral` we computed the change in
  weight caused by the moves at each site `x`"); the moves at `x ∉ B` only add weight since `f(x) = 0` and `f ≥ 0`
  (`sum_arrowCount_mul_sub_nonneg`, RR 400-401); at `x ∈ B` the change is `(2d)⁻¹ v(x) Δf(x)` plus the discrepancy term
  (`sum_arrowCount_mul_sub_zd`), and `Δf = -δ_z` on `B` (`killedGreen_poisson_fst`, RR 397-398, 406-407). This gives
  `v(z) ≥ 2d F(z) - 2d b_ρ E_z` with `F(z) = n𝒢_B(0, z) - ∑_{x ∈ B} 𝒢_B(x, z)` and
  `E_z = ∑_{x ∈ B} ∑_{y∼x} |f(y) - f(x)|`.
* RR 423-430: `ΔF = 1 - nδ_0` in `B` and `F = 0` off `B` (`IDLA.laplacian_idla_fn`,
  `IDLA.idla_fn_eq_zero_of_notMem`, from `eq:discrete-killed-green-laplacian`), so `l.idla-fn-quadratic` with
  `η = 2` gives `F(z) ≥ (r - |z|)²/(8d) - C_1`. `l.idla-fn-quadratic` is proved by another part of the library; here it
  is the hypothesis `hfn`, its statement (for the dimension `d` at hand) with the radius `pointSourceRadius d n`.
* RR 431-440: by symmetry of `𝒢_B` (`sum_abs_killedGreen_sub_eq`), `l.greengradbound` (library `greengradbound`)
  with `A = B`, `R = r - 2`, `x = z`, `s = ℓ - 1` bounds `E_z` by `C_2 (ℓ - 1)(1 + log((r - 1)/(ℓ - 1)))`, at most
  `C_2 ℓ (1 + log r)`, at most `C_3 ℓ log n` (`one_add_log_radius_le`).
* RR 440-448: substituting, and absorbing the constant `2d C_1` into `b_ρ ℓ log n ≥ 2 log 2` (`stackodometer`).
-/

namespace LaplacianGrowth.RotorAggregate

open Finset LaplacianGrowth.Stack

variable {d : ℕ}

/-! ### The change in weight caused by the moves at a site (RR 142-153, used at RR 398-407) -/

/-- The change in weight caused by `m` moves at `x` on `ℤ^d` (the computation in the proof of `p.HPgeneral`,
RR 142-153): the moves send `arrowCount ρ x y m` particles to each neighbour `y`, and on `ℤ^d` the arrow count is
`m/(2d) + Disc_ρ(x, y, m)` (`arrowCount_zd`, RR 144-146), so the change is the first term `(2d)⁻¹ m Δf(x)` plus the
second term `∑_{y∼x} Disc_ρ(x, y, m) (f(y) - f(x))` (RR 146-153). -/
theorem sum_arrowCount_mul_sub_zd (ρ : Stacks (zd d)) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (m : ℕ) :
    ∑ y ∈ zdNbrs d x, (arrowCount ρ x y m : ℝ) * (f y - f x)
      = (2 * d : ℝ)⁻¹ * ((m : ℝ) * (zd d).laplacian f x)
        + ∑ y ∈ zdNbrs d x, stackDisc ρ x y m * (f y - f x) := by
  have hlap : (zd d).laplacian f x = ∑ y ∈ zdNbrs d x, (f y - f x) :=
    zd_sum_head_nbrs (fun y => f y - f x) x
  rw [hlap]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [arrowCount_zd ρ (mem_zdNbrs.1 hy)]
  ring

/-- RR 400-401, "if `x ∉ B`, then `f(x) = 0`, so these moves can only add weight": if `f ≥ 0` and `f(x) = 0`, the change
in weight `∑_{y∼x} arrowCount ρ x y m (f(y) - f(x))` caused by the moves at `x` is nonnegative. -/
theorem sum_arrowCount_mul_sub_nonneg (ρ : Stacks (zd d)) {f : (Fin d → ℤ) → ℝ} (hf : ∀ y, 0 ≤ f y)
    {x : Fin d → ℤ} (hx : f x = 0) (m : ℕ) :
    0 ≤ ∑ y ∈ zdNbrs d x, (arrowCount ρ x y m : ℝ) * (f y - f x) :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (by rw [hx, sub_zero]; exact hf y)

/-! ### The lower bound `eq:stackodomlowerbound` (RR 393-421) -/

/-- `eq:stackodomlowerbound` (RR 418, display 417-421, argument 393-416), stated for a finite set `A` in place of the
ball `B = 𝔹^∙(0, r - 2)` of the book (the argument uses only that `B` is finite). Let finitely many stack moves `l`
(legal or not) convert `nδ_0` into a configuration `ξ` with `ξ ≤ 1` on `A`, let `v` be their odometer, `z ∈ A`, and
`f(x) = 𝒢_A(x, z)`. Then `v(z) ≥ 2d F(z) - 2d b E_z`, with `F(z) = n𝒢_A(0, z) - ∑_{x ∈ A} 𝒢_A(x, z)` and
`E_z = ∑_{x ∈ A} ∑_{y∼x} |f(y) - f(x)|`.

Proof (RR 393-421): `p.HPgeneral` with `σ_0 = nδ_0` and `f`, in the form of its proof (`summationByParts`: the left side
is the change of the total weight `∑_x f(x)(ξ(x) - nδ_0(x))`, the right side the sum over the sites `x` of the change
caused by the moves at `x`, RR 398-400). The moves at `x ∉ A` add weight (`sum_arrowCount_mul_sub_nonneg`, RR 400-401).
The moves at `x ∈ A` contribute `-v(z)/(2d)` through the first term, since `Δf = -δ_z` on `A`
(`killedGreen_poisson_fst`, RR 397-398), and at most `b E_z` in absolute value through the second (RR 406-407). Since
`f ≥ 0` vanishes off `A` and `ξ ≤ 1` on `A`, the change of the weight is at most `∑_{x ∈ A} f(x) - nf(0)`
(RR 408-414); this gives `v(z) ≥ 2d F(z) - 2d b E_z` (RR 415-421). FILL (bookkeeping of finite sums): the sums over `x`
run over a finite set containing `0`, the sites of `l`, `A` and their neighbours. -/
theorem stackodom_lowerbound (hd : 1 ≤ d) (ρ : Stacks (zd d)) {b : ℝ}
    (hb : ∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) (n : ℕ) (l : List (Fin d → ℤ))
    {A : Set (Fin d → ℤ)} (hA : A.Finite)
    (hξ : ∀ x ∈ A, (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1) {z : Fin d → ℤ} (hz : z ∈ A) :
    2 * d * ((n : ℝ) * (zdKilledGreen d A 0 z).toReal - ∑ x ∈ hA.toFinset, (zdKilledGreen d A x z).toReal)
      - 2 * d * b * ∑ x ∈ hA.toFinset, ∑ y ∈ zdNbrs d x,
          |(zdKilledGreen d A y z).toReal - (zdKilledGreen d A x z).toReal|
      ≤ (odometer l z : ℝ) := by
  set f : (Fin d → ℤ) → ℝ := fun x => (zdKilledGreen d A x z).toReal with hfdef
  set σ₀ : (Fin d → ℤ) → ℤ := Pi.single 0 (n : ℤ) with hσ₀
  set ξ := (moveList ρ (StackState.init σ₀) l).σ with hξdef
  set Af := hA.toFinset with hAf
  set E := ∑ x ∈ Af, ∑ y ∈ zdNbrs d x, |f y - f x| with hE
  show 2 * d * ((n : ℝ) * f 0 - ∑ x ∈ Af, f x) - 2 * d * b * E ≤ (odometer l z : ℝ)
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfA : ∀ x, x ∉ A → f x = 0 := fun x hx => by
    simp [hfdef, KilledGreen.killedGreen_of_not_mem A x z hx]
  have hlap : ∀ x ∈ A, (zd d).laplacian f x = -(if x = z then 1 else 0) := fun x hx =>
    KilledGreen.killedGreen_poisson_fst hd A hA x z hx
  -- the sites: those of `l` and those of `A`; `T` adds `0` and the neighbours
  set S := l.toFinset ∪ Af with hS
  set T := insert 0 (S ∪ S.biUnion (zdNbrs d)) with hT
  have hlS : ∀ x ∈ l, x ∈ S := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.2 hx)
  have hST : ∀ x ∈ S, x ∈ T ∧ ∀ i, (zd d).head x i ∈ T := fun x hx =>
    ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hx), fun i => Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, mem_zdNbrs.2 ⟨i, rfl⟩⟩))⟩
  have hAfS : Af ⊆ S := Finset.subset_union_right
  have hAfT : Af ⊆ T := fun x hx => (hST x (hAfS hx)).1
  have h0T : (0 : Fin d → ℤ) ∈ T := Finset.mem_insert_self _ _
  -- the weight identity of `p.HPgeneral` (RR 394-400)
  have key := summationByParts ρ σ₀ ξ l rfl f S T hlS hST
  -- the change of the total weight is at most `∑_{x ∈ A} f(x) - nf(0)` (RR 408-414)
  have hLHS : ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ) ≤ ∑ x ∈ Af, f x - n * f 0 := by
    have e1 : ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ)
        = ∑ x ∈ T, f x * (ξ x : ℝ) - ∑ x ∈ T, f x * (σ₀ x : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    have e2 : ∑ x ∈ T, f x * (σ₀ x : ℝ) = n * f 0 := by
      rw [Finset.sum_eq_single (0 : Fin d → ℤ) (fun x _ hx => by simp [hσ₀, hx])
        (fun h => absurd h0T h)]
      rw [hσ₀, Pi.single_eq_same]
      push_cast
      ring
    have e3 : ∑ x ∈ T, f x * (ξ x : ℝ) = ∑ x ∈ Af, f x * (ξ x : ℝ) :=
      (Finset.sum_subset hAfT fun x _ hx => by
        rw [hfA x fun h => hx (hA.mem_toFinset.2 h), zero_mul]).symm
    have e4 : ∑ x ∈ Af, f x * (ξ x : ℝ) ≤ ∑ x ∈ Af, f x := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h1 : (ξ x : ℝ) ≤ 1 := by exact_mod_cast hξ x (hA.mem_toFinset.1 hx)
      calc f x * (ξ x : ℝ) ≤ f x * 1 := mul_le_mul_of_nonneg_left h1 (hf0 x)
        _ = f x := mul_one _
    rw [e1, e2, e3]
    linarith
  -- the change caused by the moves is at least `-v(z)/(2d) - b E_z` (RR 398-410)
  have hRHS : -((2 * d : ℝ)⁻¹ * odometer l z) - b * E
      ≤ ∑ x ∈ S, ∑ y ∈ univ.image ((zd d).head x), (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x) := by
    rw [← Finset.sum_sdiff hAfS]
    -- the moves at sites `x ∉ A` only add weight (RR 400-401)
    have hout : 0 ≤ ∑ x ∈ S \ Af, ∑ y ∈ univ.image ((zd d).head x),
        (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x) := by
      refine Finset.sum_nonneg fun x hx => ?_
      have hxA : x ∉ A := fun h => (Finset.mem_sdiff.1 hx).2 (hA.mem_toFinset.2 h)
      exact sum_arrowCount_mul_sub_nonneg ρ hf0 (hfA x hxA) _
    -- the moves at sites `x ∈ A`: the first and the second term (RR 406-407)
    have hin : ∑ x ∈ Af, ∑ y ∈ univ.image ((zd d).head x), (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x)
        = -((2 * d : ℝ)⁻¹ * odometer l z)
          + ∑ x ∈ Af, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
      have h1 : ∀ x ∈ Af, ∑ y ∈ univ.image ((zd d).head x), (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x)
          = -((2 * d : ℝ)⁻¹ * (if x = z then (odometer l x : ℝ) else 0))
            + ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
        intro x hx
        rw [show univ.image ((zd d).head x) = zdNbrs d x from rfl, sum_arrowCount_mul_sub_zd,
          hlap x (hA.mem_toFinset.1 hx)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Af z, if_pos (hA.mem_toFinset.2 hz)]
    have hdisc : |∑ x ∈ Af, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x)| ≤ b * E := by
      rw [hE, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb x y (mem_zdNbrs.1 hy) _) (abs_nonneg _)
    rw [hin]
    have := neg_abs_le (∑ x ∈ Af, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x))
    linarith
  rw [key] at hLHS
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hRHS.trans hLHS) hd0.le
  have e5 : (2 * d : ℝ) * (-((2 * d : ℝ)⁻¹ * odometer l z) - b * E)
      = -(odometer l z : ℝ) - 2 * d * b * E := by
    have h2d : (2 * d : ℝ) * (2 * d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
    linear_combination (-(odometer l z : ℝ)) * h2d
  rw [e5] at hmul
  have e6 : (2 * d : ℝ) * (∑ x ∈ Af, f x - n * f 0) = -(2 * d * (n * f 0 - ∑ x ∈ Af, f x)) := by ring
  rw [e6] at hmul
  linarith

/-! ### The function `F` (RR 415, 423-430) -/

/-! ### The gradient term `E_z` (RR 431-440) -/

/-- RR 431-433, "by symmetry of `𝒢_B`": `E_z = ∑_{x ∈ A} ∑_{y∼x} |𝒢_A(y, z) - 𝒢_A(x, z)|` is the sum of
`l.greengradbound` with `z` in place of `x`, `∑_{x ∈ A} ∑_{y∼x} |𝒢_A(z, x) - 𝒢_A(z, y)|` (`killedGreen_symm`). -/
theorem sum_abs_killedGreen_sub_eq (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (z : Fin d → ℤ) :
    ∑ x ∈ hA.toFinset, ∑ y ∈ zdNbrs d x, |(zdKilledGreen d A y z).toReal - (zdKilledGreen d A x z).toReal|
      = ∑ᶠ x ∈ A, ∑ y ∈ zdNbrs d x, |(zdKilledGreen d A z x).toReal - (zdKilledGreen d A z y).toReal| := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hA]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [KilledGreen.killedGreen_symm hd A y z, KilledGreen.killedGreen_symm hd A x z, abs_sub_comm]

/-- RR 437 and 440, "the last uses `n ≥ 2` and `r = (n/ω_d)^{1/d}`" (FILL: the book does not write the constant): for
`n ≥ 2`, `1 + log r ≤ C' log n` with `C' = 1 + (1 + |log ω_d|)/log 2`. Since `log r = (log n - log ω_d)/d`, and
`1 ≤ log n / log 2`. -/
theorem one_add_log_radius_le (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : r = pointSourceRadius d n) :
    1 + Real.log r ≤ (1 + (1 + |Real.log (unitBallVolume d)|) / Real.log 2) * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hω := GreenContinuum.unitBallVolume_pos d
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdinv : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
  have hdinv0 : 0 < 1 / (d : ℝ) := by positivity
  rw [hr, pointSourceRadius, Real.log_rpow (div_pos (by linarith) hω), Real.log_div (by positivity) hω.ne']
  have a1 : 1 / (d : ℝ) * Real.log n ≤ Real.log n := mul_le_of_le_one_left (by linarith) hdinv
  have a2 : -(1 / (d : ℝ) * Real.log (unitBallVolume d)) ≤ |Real.log (unitBallVolume d)| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_pos hdinv0]
    exact mul_le_of_le_one_left (abs_nonneg _) hdinv
  have a3 : 1 + |Real.log (unitBallVolume d)|
      ≤ (1 + |Real.log (unitBallVolume d)|) / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlogn (by positivity)
  have e : (1 + (1 + |Real.log (unitBallVolume d)|) / Real.log 2) * Real.log n
      = Real.log n + (1 + |Real.log (unitBallVolume d)|) / Real.log 2 * Real.log n := by ring
  rw [e, mul_sub]
  linarith

/-! ### `l.stackodometer` (RR 369-449) -/

/-- `l.stackodometer` (RR 369, statement 370-389, proof 392-449), in the form of the frozen statement for the dimension
`d`: there is `K = K(d)` such that for `n ≥ 2`, stacks `ρ` with `|Disc_ρ(x, y, m)| ≤ b` (`b ≥ 1`) on every edge,
`r = (n/ω_d)^{1/d} > 2`, and finitely many stack moves `l` (legal or not) from `nδ_0` leaving at most one particle at
each site of `B = 𝔹^∙(0, r - 2)`, the odometer satisfies `v(z) ≥ (r - |z|)²/4 - K b (r - |z|) log n` on `B`.

The hypothesis `hfn` is `l.idla-fn-quadratic` (IDLA chapter) for this `d`, with the radius `pointSourceRadius d n`
(proved by another part of the library; a Book wrapper discharges it).

Proof (RR 393-448): `eq:stackodomlowerbound` (`stackodom_lowerbound`, RR 393-421) gives `v(z) ≥ 2d F(z) - 2d b E_z`;
`l.idla-fn-quadratic` with `η = 2` (RR 423-430) gives `F(z) ≥ ℓ²/(8d) - C_1` with `ℓ = r - |z| > 2` (RR 431);
`l.greengradbound` (RR 431-440) gives `E_z ≤ C_2 (ℓ - 1)(1 + log((r - 1)/(ℓ - 1))) ≤ C_2 ℓ (1 + log r) ≤ C_3 ℓ log n`;
substituting (RR 440-445) gives `v(z) ≥ ℓ²/4 - 2dC_1 - 2dC_3 b ℓ log n`, and since `b ≥ 1`, `ℓ > 2` and
`log n ≥ log 2`, `2dC_1 ≤ (d max(C_1, 0)/log 2) b ℓ log n` (RR 446-448). Here `K = 2dC_3 + d max(C_1, 0)/log 2` and
`C_3 = max(C_2, 0) (1 + (1 + |log ω_d|)/log 2)` (FILL: the book does not write the constants). -/
theorem stackodometer (hd : 2 ≤ d)
    (hfn : ∀ η : ℝ, 0 < η → ∃ C : ℝ,
      ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
        ∀ f : (Fin d → ℤ) → ℝ,
          (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
          (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
            ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Stacks (zd d)) (b : ℝ), 1 ≤ b →
      (∀ x y : Fin d → ℤ, (zd d).Adj x y → ∀ m : ℕ, |stackDisc ρ x y m| ≤ b) →
      ∀ r : ℝ, r = pointSourceRadius d n → 2 < r →
      ∀ l : List (Fin d → ℤ),
        (∀ x ∈ zdBall d (r - 2), (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ x ≤ 1) →
        ∀ z ∈ zdBall d (r - 2),
          (r - zdNorm z) ^ 2 / 4 - K * b * (r - zdNorm z) * Real.log n ≤ (odometer l z : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₁, hC₁⟩ := hfn 2 two_pos
  obtain ⟨C₂, hC₂⟩ := greengradbound hd
  set C' := 1 + (1 + |Real.log (unitBallVolume d)|) / Real.log 2 with hC'
  set C₃ := max C₂ 0 * C' with hC₃
  refine ⟨2 * d * C₃ + d * max C₁ 0 / Real.log 2, ?_⟩
  intro n hn ρ b hb hdisc r hr hr2 l hξ z hz
  have hB : (zdBall d (r - 2)).Finite := PolynomialGrowth.finite_zdBall _
  have hzr : zdNorm z < r - 2 := hz
  have hz0 := BallExit.zdNorm_nonneg z
  set ℓ := r - zdNorm z with hℓ
  have hℓ2 : 2 < ℓ := by rw [hℓ]; linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos hn2
  -- `eq:stackodomlowerbound` (RR 393-421)
  have h1 := stackodom_lowerbound hd1 ρ hdisc n l hB hξ hz
  -- the bound of `F` by `l.idla-fn-quadratic` with `η = 2` (RR 423-430)
  have hF : (r - zdNorm z) ^ 2 / (8 * d) - C₁ ≤ (n : ℝ) * (zdKilledGreen d (zdBall d (r - 2)) 0 z).toReal
      - ∑ x ∈ hB.toFinset, (zdKilledGreen d (zdBall d (r - 2)) x z).toReal :=
    hC₁ n (by exact_mod_cast (by omega : 1 ≤ n)) r hr hr2
      (fun w => (n : ℝ) * (zdKilledGreen d (zdBall d (r - 2)) 0 w).toReal
        - ∑ x ∈ hB.toFinset, (zdKilledGreen d (zdBall d (r - 2)) x w).toReal)
      (fun x hx => IDLA.laplacian_idla_fn hd1 hB n hx)
      (fun x hx => IDLA.idla_fn_eq_zero_of_notMem hB n hx.1) z hz
  -- the bound of `E_z` by `l.greengradbound` (RR 431-440)
  set E := ∑ x ∈ hB.toFinset, ∑ y ∈ zdNbrs d x,
    |(zdKilledGreen d (zdBall d (r - 2)) y z).toReal - (zdKilledGreen d (zdBall d (r - 2)) x z).toReal| with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  have hEb : E ≤ C₃ * ℓ * Real.log n := by
    have hgg := hC₂ (r - 2) (by linarith) (zdBall d (r - 2)) subset_rfl z hz (ℓ - 1) (by rw [hℓ]; ring)
    rw [← sum_abs_killedGreen_sub_eq hd1 hB z, ← hE] at hgg
    have hs1 : 1 < ℓ - 1 := by linarith
    have hq : (r - 2 + 1) / (ℓ - 1) = (r - 1) / (ℓ - 1) := by ring
    rw [hq] at hgg
    have hq1 : 1 ≤ (r - 1) / (ℓ - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hqr : (r - 1) / (ℓ - 1) ≤ r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < ℓ - 2) (by linarith : (0 : ℝ) < r)]
    have hL0 : 0 ≤ 1 + Real.log ((r - 1) / (ℓ - 1)) := by linarith [Real.log_nonneg hq1]
    have hLr : 1 + Real.log ((r - 1) / (ℓ - 1)) ≤ 1 + Real.log r := by
      linarith [Real.log_le_log (by linarith) hqr]
    have hlog := one_add_log_radius_le hd1 hn hr
    have hC'0 : 0 ≤ C' := by rw [hC']; positivity
    calc E ≤ C₂ * (ℓ - 1) * (1 + Real.log ((r - 1) / (ℓ - 1))) := hgg
      _ ≤ max C₂ 0 * ((ℓ - 1) * (1 + Real.log ((r - 1) / (ℓ - 1)))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (by linarith) hL0)
      _ ≤ max C₂ 0 * (ℓ * (1 + Real.log r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hLr hL0 (by linarith)) (le_max_right _ _)
      _ ≤ max C₂ 0 * (ℓ * (C' * Real.log n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by linarith)) (le_max_right _ _)
      _ = C₃ * ℓ * Real.log n := by rw [hC₃]; ring
  -- substituting both bounds (RR 440-448)
  have e1 : 2 * d * ((r - zdNorm z) ^ 2 / (8 * d) - C₁) = ℓ ^ 2 / 4 - 2 * d * C₁ := by
    rw [← hℓ]
    field_simp
    ring
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ 2 * d)
  rw [e1] at hF'
  have e2 : 2 * d * b * E ≤ 2 * d * b * (C₃ * ℓ * Real.log n) :=
    mul_le_mul_of_nonneg_left hEb (by positivity)
  have hbl : 2 * Real.log 2 ≤ b * ℓ * Real.log n := by
    have : 2 ≤ b * ℓ := by nlinarith
    calc 2 * Real.log 2 ≤ (b * ℓ) * Real.log 2 := mul_le_mul_of_nonneg_right this hl2.le
      _ ≤ (b * ℓ) * Real.log n := mul_le_mul_of_nonneg_left hlogn (by positivity)
  have e3 : 2 * d * C₁ ≤ d * max C₁ 0 / Real.log 2 * (b * ℓ * Real.log n) := by
    calc 2 * d * C₁ ≤ 2 * d * max C₁ 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = d * max C₁ 0 / Real.log 2 * (2 * Real.log 2) := by field_simp
      _ ≤ d * max C₁ 0 / Real.log 2 * (b * ℓ * Real.log n) :=
          mul_le_mul_of_nonneg_left hbl (by have := le_max_right C₁ 0; positivity)
  have e4 : ℓ ^ 2 / 4 - (2 * d * C₃ + d * max C₁ 0 / Real.log 2) * b * ℓ * Real.log n
      = ℓ ^ 2 / 4 - 2 * d * b * (C₃ * ℓ * Real.log n) - d * max C₁ 0 / Real.log 2 * (b * ℓ * Real.log n) := by
    ring
  rw [e4]
  linarith

end LaplacianGrowth.RotorAggregate
