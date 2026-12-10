import LaplacianGrowth.MultipleSources.DivisibleLimit
import LaplacianGrowth.MultipleSources.OvalTheorem
import LaplacianGrowth.Growth.RotorAggregate.InnerBound
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Divisible.OdometerSupport

/-!
# Rotor aggregation from two sources: the inner bound (`l.ms-rotor-inner`)

Book `chapter-multiple-sources.tex` (pin `65beea4`, "MS"), Section `s.ms-rotor`: the representation `eq:ms-green-gap`
of the sandpile odometer (lines 619-631, display 624-628) and Lemma `l.ms-rotor-inner` (label line 633, statement
lines 634-636, proof lines 639-673), in the setting of `t.multiple-sources` (lines 65-75): `σ_n = n δ₀ + n δ_{b_n}`,
`u_n` the odometer of the divisible sandpile from `σ_n` (for a thorough toppling sequence `v`, as in
`DivisibleLimit.lean`), `S_n = {u_n > 0}` its toppled set (line 69), and `A^R_n` the rotor aggregate of `σ_n`.

## Book-line map

* Lines 619-631, `eq:ms-green-gap`: `laplacian_greenGap` (the right side has Laplacian `1 - σ_n` on `S_n`, by
  `eq:discrete-killed-green-laplacian`, `KilledGreen.killedGreen_poisson`) and `odometer_eq_greenGap` (both sides
  vanish off `S_n`, the left side has Laplacian `ξ_n - σ_n = 1 - σ_n` on `S_n` by `l.odom-support`, and they are equal
  by the minimum principle `zd_discreteMP`).
* Lines 644-663, Step 1, the lower bound of the left side of `p.HPgeneral`: `neg_odometer_sub_le`
  (`Stack.summationByParts`, the arrow-count form of `p.HPgeneral`; the last sum is nonnegative,
  `RotorAggregate.sum_arrowCount_mul_sub_nonneg`; the first term is `-m(z)/4`, `RotorAggregate.sum_arrowCount_mul_sub_zd`
  with `Δφ = -δ_z` on `S_n`); lines 663-665, its upper bound `∑_{x ∈ S_n} φ(x) - nφ(0) - nφ(b_n)`:
  `sum_killedGreen_mul_sub_le`.
* Lines 659-662, the middle sum: `sum_abs_killedGreen_sub_le` (symmetry of `𝒢_{S_n}`,
  `RotorAggregate.sum_abs_killedGreen_sub_eq`, and `l.greengradient-local` in the disk `𝔹^∙(0, C√n) ⊃ S_n`), with
  `eq:rotor-discrepancy-bound` (`IsRotorStack.abs_stackDisc_le`).
* Lines 644-666, Step 1: `odometer_sub_le_rotorOdometer` (`m(z)/4 ≥ u_n(z) - C√n` on `S_n`, with
  `eq:ms-green-gap`).
* Lines 668-672, Step 2, and the lemma: `ms_rotor_inner` (`eq:ms-odometer-inner`, `DivisibleLimit.exists_odometer_inner`;
  `eq:ms-toppled-outer`, `DivisibleLimit.exists_toppled_outer`; "a site at which a legal move is made stays occupied",
  `RotorAggregate.one_le_moveList_σ_of_mem`).

The inputs `t.ms-oval` (for `eq:ms-odometer-inner` and `eq:ms-toppled-outer`) are discharged in the library by
`OvalTheorem.t_ms_oval`; `l.greengradient-local` by `RotorAggregate.greengradient_local`. Existence of a thorough
toppling sequence (`Digraph.exists_isThorough`) and finiteness of `S_n` (`l.odom-support`, lines 69-70,
`Digraph.divStabilizes_of_finite_support`) are from the library.

FILL: the choice of a thorough toppling sequence for `u_n` (the book's `u_n` does not depend on it, `t.LAP`); the
bookkeeping of the finite sums in `neg_odometer_sub_le` (as in `RotorAggregate.stackodom_lowerbound`); the threshold `N`
of Step 2. The identity `eq:ms-green-gap` holds for every `n` (the argument of lines 629-630 does not use that the
sources lie in `S_n`, lines 622-623); Step 1 and Step 2 use it at `n ≥ 1`.
-/

open Filter Topology MeasureTheory

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth LaplacianGrowth.Stack Digraph

namespace RotorInner

open DivisibleLimit

/-! ### `eq:ms-green-gap` (lines 619-631) -/

/-- Lines 629-630, "have Laplacian `1 - σ_n` on `S_n`" for the right side of `eq:ms-green-gap`: for a finite `S` and
`w ∈ S`, the function `z ↦ n𝒢_S(0, z) + n𝒢_S(b, z) - ∑_{y ∈ S} 𝒢_S(y, z)` has Laplacian
`-nδ_0(w) - nδ_b(w) + 1 = 1 - σ_n(w)` at `w`, by `Δ_z 𝒢_S(x, z) = -δ_x(z)` on `S` (lines 619-622,
`eq:discrete-killed-green-laplacian`, `KilledGreen.killedGreen_poisson`). -/
theorem laplacian_greenGap {S : Set (Fin 2 → ℤ)} (hS : S.Finite) (n : ℕ) (b : Fin 2 → ℤ) {w : Fin 2 → ℤ}
    (hw : w ∈ S) :
    (zd 2).laplacian (fun z => (n : ℝ) * (zdKilledGreen 2 S 0 z).toReal + n * (zdKilledGreen 2 S b z).toReal
        - ∑ y ∈ hS.toFinset, (zdKilledGreen 2 S y z).toReal) w
      = 1 - (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) w := by
  have hlin : (zd 2).laplacian (fun z => (n : ℝ) * (zdKilledGreen 2 S 0 z).toReal
        + n * (zdKilledGreen 2 S b z).toReal - ∑ y ∈ hS.toFinset, (zdKilledGreen 2 S y z).toReal) w
      = n * (zd 2).laplacian (fun z => (zdKilledGreen 2 S 0 z).toReal) w
        + n * (zd 2).laplacian (fun z => (zdKilledGreen 2 S b z).toReal) w
        - ∑ y ∈ hS.toFinset, (zd 2).laplacian (fun z => (zdKilledGreen 2 S y z).toReal) w := by
    unfold Digraph.laplacian
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm (s := hS.toFinset), ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib]
    ring
  rw [hlin, KilledGreen.killedGreen_poisson (by norm_num) S hS 0 w hw,
    KilledGreen.killedGreen_poisson (by norm_num) S hS b w hw,
    Finset.sum_congr rfl fun y _ => KilledGreen.killedGreen_poisson (by norm_num) S hS y w hw,
    Finset.sum_neg_distrib, Finset.sum_ite_eq hS.toFinset w, if_pos (hS.mem_toFinset.2 hw), twoSources_apply]
  ring

/-- `eq:ms-green-gap` (lines 622-631, display 624-628): the sandpile odometer is
`u_n(z) = n𝒢_{S_n}(0, z) + n𝒢_{S_n}(b_n, z) - ∑_{y ∈ S_n} 𝒢_{S_n}(y, z)`, with `S_n = {u_n > 0}` (line 69; here `S`
with `hSu`, finite by `l.odom-support`). Proof (lines 629-630): "both sides vanish off `S_n` and have Laplacian
`1 - σ_n` on `S_n`, so they are equal by the minimum principle". Off `S_n`, `u_n = 0` and `𝒢_{S_n}(·, z) = 0`
(line 620, `KilledGreenFacts.killedGreen_of_not_mem_right`); on `S_n`, `Δu_n = ξ_n - σ_n = 1 - σ_n`
(`l.odom-support`, `divFinal_eq_one`) and the right side has Laplacian `1 - σ_n` (`laplacian_greenGap`); the difference
is harmonic on `S_n` and vanishes on its outer boundary, so the minimum principle (`zd_discreteMP`), applied to it and
to its negative, gives zero. The hypothesis `n > 1` of line 622 is not used. -/
theorem odometer_eq_greenGap {n : ℕ} {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v)
    {S : Set (Fin 2 → ℤ)} (hS : S.Finite)
    (hSu : ∀ x, x ∈ S ↔ 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x)
    (z : Fin 2 → ℤ) :
    ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v z).toReal =
      n * (zdKilledGreen 2 S 0 z).toReal + n * (zdKilledGreen 2 S b z).toReal
        - ∑ y ∈ hS.toFinset, (zdKilledGreen 2 S y z).toReal := by
  have hfin := twoSources_support_finite n b
  set u : (Fin 2 → ℤ) → ℝ := fun y =>
    ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v y).toReal with hu
  set F : (Fin 2 → ℤ) → ℝ := fun z => (n : ℝ) * (zdKilledGreen 2 S 0 z).toReal
    + n * (zdKilledGreen 2 S b z).toReal - ∑ y ∈ hS.toFinset, (zdKilledGreen 2 S y z).toReal with hF
  show u z = F z
  -- both sides vanish off `S_n` (line 629)
  have hoff : ∀ w, w ∉ S → u w = 0 ∧ F w = 0 := by
    intro w hw
    refine ⟨?_, ?_⟩
    · have h0 : (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v w = 0 :=
        nonpos_iff_eq_zero.1 (not_lt.1 fun h => hw ((hSu w).2 h))
      simp only [hu, h0, ENNReal.toReal_zero]
    · simp [hF, KilledGreenFacts.killedGreen_of_not_mem_right S _ w hw]
  -- both sides have Laplacian `1 - σ_n` on `S_n` (lines 629-630)
  have hlap : ∀ w ∈ S, (zd 2).laplacian u w = (zd 2).laplacian F w := by
    intro w hw
    rw [hF, laplacian_greenGap hS n b hw, hu, laplacian_odometer, divFinal_eq_one hfin hv ((hSu w).1 hw)]
  -- the minimum principle (line 630)
  by_cases hzS : z ∈ S
  · have hne : S.Nonempty := ⟨z, hzS⟩
    have h1 : ∀ w ∈ S, (zd 2).laplacian (fun y => u y - F y) w ≤ 0 := fun w hw => by
      rw [KilledGreen.laplacian_sub_apply, hlap w hw, sub_self]
    have h2 : ∀ w ∈ S, (zd 2).laplacian (fun y => F y - u y) w ≤ 0 := fun w hw => by
      rw [KilledGreen.laplacian_sub_apply, hlap w hw, sub_self]
    obtain ⟨-, hmin1⟩ := zd_discreteMP 2 (by norm_num) S hS hne _ h1
    obtain ⟨-, hmin2⟩ := zd_discreteMP 2 (by norm_num) S hS hne _ h2
    obtain ⟨y1, hy1, hle1⟩ := hmin1 z (Or.inl hzS)
    obtain ⟨y2, hy2, hle2⟩ := hmin2 z (Or.inl hzS)
    have e1 := hoff y1 hy1.1
    have e2 := hoff y2 hy2.1
    linarith [e1.1, e1.2, e2.1, e2.2]
  · rw [(hoff z hzS).1, (hoff z hzS).2]

/-! ### Step 1 (lines 644-666) -/

/-- Lines 663-665, the upper bound of Step 1: "Since `1_{A^R_n} ≤ 1` and `φ ≥ 0`, it is also at most
`∑_{x ∈ S_n} φ(x) - nφ(0) - nφ(b_n)`", for `φ = 𝒢_S(·, z)`, a finite set `S` in place of `S_n`, any configuration `ξ`
with `ξ ≤ 1` on `S` in place of `1_{A^R_n}`, and the left side of the display of lines 647-657 summed over a finite set
`T ⊇ S ∪ {0, b}` (FILL: the bookkeeping of finite sums, `φ = 0` off `S`). -/
theorem sum_killedGreen_mul_sub_le {S : Set (Fin 2 → ℤ)} (hS : S.Finite) {z : Fin 2 → ℤ} (n : ℕ)
    (b : Fin 2 → ℤ) (ξ : (Fin 2 → ℤ) → ℤ) (hξ : ∀ x ∈ S, ξ x ≤ 1) (T : Finset (Fin 2 → ℤ))
    (hSfT : hS.toFinset ⊆ T) (h0T : (0 : Fin 2 → ℤ) ∈ T) (hbT : b ∈ T) :
    ∑ x ∈ T, (zdKilledGreen 2 S x z).toReal
        * ((ξ x - (Pi.single (0 : Fin 2 → ℤ) (n : ℤ) + Pi.single b (n : ℤ) : (Fin 2 → ℤ) → ℤ) x : ℤ) : ℝ)
      ≤ ∑ x ∈ hS.toFinset, (zdKilledGreen 2 S x z).toReal - n * (zdKilledGreen 2 S 0 z).toReal
        - n * (zdKilledGreen 2 S b z).toReal := by
  set f : (Fin 2 → ℤ) → ℝ := fun x => (zdKilledGreen 2 S x z).toReal with hfdef
  set σ₀ : (Fin 2 → ℤ) → ℤ := Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ) with hσ₀
  set Sf := hS.toFinset with hSf
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfS : ∀ x, x ∉ S → f x = 0 := fun x hx => by
    simp [hfdef, KilledGreen.killedGreen_of_not_mem S x z hx]
  have e1 : ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ)
      = ∑ x ∈ T, f x * (ξ x : ℝ) - ∑ x ∈ T, f x * (σ₀ x : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by push_cast; ring
  have hσ : ∀ x, ((σ₀ x : ℤ) : ℝ) = (n : ℝ) * (if x = 0 then 1 else 0) + n * (if x = b then 1 else 0) := by
    intro x
    rw [hσ₀, Pi.add_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have e2 : ∑ x ∈ T, f x * (σ₀ x : ℝ) = n * f 0 + n * f b := by
    simp only [hσ, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos h0T, if_pos hbT]
    ring
  have e3 : ∑ x ∈ T, f x * (ξ x : ℝ) = ∑ x ∈ Sf, f x * (ξ x : ℝ) :=
    (Finset.sum_subset hSfT fun x _ hx => by
      rw [hfS x fun h => hx (hS.mem_toFinset.2 h), zero_mul]).symm
  have e4 : ∑ x ∈ Sf, f x * (ξ x : ℝ) ≤ ∑ x ∈ Sf, f x := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : (ξ x : ℝ) ≤ 1 := by exact_mod_cast hξ x (hS.mem_toFinset.1 hx)
    calc f x * (ξ x : ℝ) ≤ f x * 1 := mul_le_mul_of_nonneg_left h1 (hf0 x)
      _ = f x := mul_one _
  rw [e1, e2, e3]
  linarith

/-- Lines 645-665, `p.HPgeneral` tested against `φ = 𝒢_S(·, z)`, for a finite set `S` in place of `S_n` (the argument
uses only that `S` is finite and contains `z`). Let finitely many stack moves `l` (legal or not) convert
`σ_n = nδ_0 + nδ_b` into a configuration `ξ` with `ξ ≤ 1` on `S`, with odometer `m`, and let
`|Disc_ρ(x, y, k)| ≤ β` on every edge. Then the left side `∑_x φ(x)(ξ(x) - σ_n(x))` of the display of lines 647-657 is
at least `-m(z)/4 - β E_z` with `E_z = ∑_{x ∈ S} ∑_{y∼x} |φ(y) - φ(x)|`, and at most
`∑_{x ∈ S} φ(x) - nφ(0) - nφ(b)` (lines 663-665).

Proof: `p.HPgeneral` in its arrow-count form (`Stack.summationByParts`): the left side is the sum over the sites `x` of
the change of weight caused by the moves at `x`. For `x ∉ S`, `φ(x) = 0` and the change is
`∑_{y∼x} (m(x)/4 + Disc_ρ(x, y, m(x))) φ(y) ≥ 0`, "since each bracket counts the particles sent from `x` to `y`"
(lines 653-659; `RotorAggregate.sum_arrowCount_mul_sub_nonneg`). For `x ∈ S`, the change is
`m(x)Δφ(x)/4 + ∑_{y∼x} Disc_ρ(x, y, m(x))(φ(y) - φ(x))` (`RotorAggregate.sum_arrowCount_mul_sub_zd`), and
`Δφ = -δ_z` on `S` (`KilledGreen.killedGreen_poisson_fst`), which gives `-m(z)/4` and the middle sum (lines 650-652),
of absolute value at most `β E_z`. The upper bound: `φ ≥ 0`, `φ = 0` off `S` and `ξ ≤ 1` on `S` (lines 663-665,
"Since `1_{A^R_n} ≤ 1` and `φ ≥ 0`"), the step `sum_killedGreen_mul_sub_le`. FILL (bookkeeping of finite sums, as
in `RotorAggregate.stackodom_lowerbound`): the sums over `x` run over a finite set containing `0`, `b`, the sites of
`l`, `S` and their neighbours. -/
theorem neg_odometer_sub_le (ρ : Stacks (zd 2)) {β : ℝ}
    (hβ : ∀ x y : Fin 2 → ℤ, (zd 2).Adj x y → ∀ k : ℕ, |stackDisc ρ x y k| ≤ β) (n : ℕ) (b : Fin 2 → ℤ)
    (l : List (Fin 2 → ℤ)) {S : Set (Fin 2 → ℤ)} (hS : S.Finite)
    (hξ : ∀ x ∈ S, (moveList ρ (StackState.init (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ))) l).σ x ≤ 1)
    {z : Fin 2 → ℤ} (hz : z ∈ S) :
    -((odometer l z : ℝ) / 4) - β * ∑ x ∈ hS.toFinset, ∑ y ∈ zdNbrs 2 x,
        |(zdKilledGreen 2 S y z).toReal - (zdKilledGreen 2 S x z).toReal|
      ≤ ∑ x ∈ hS.toFinset, (zdKilledGreen 2 S x z).toReal - n * (zdKilledGreen 2 S 0 z).toReal
        - n * (zdKilledGreen 2 S b z).toReal := by
  set f : (Fin 2 → ℤ) → ℝ := fun x => (zdKilledGreen 2 S x z).toReal with hfdef
  set σ₀ : (Fin 2 → ℤ) → ℤ := Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ) with hσ₀
  set ξ := (moveList ρ (StackState.init σ₀) l).σ with hξdef
  set Sf := hS.toFinset with hSf
  set E := ∑ x ∈ Sf, ∑ y ∈ zdNbrs 2 x, |f y - f x| with hE
  show -((odometer l z : ℝ) / 4) - β * E ≤ ∑ x ∈ Sf, f x - n * f 0 - n * f b
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfS : ∀ x, x ∉ S → f x = 0 := fun x hx => by
    simp [hfdef, KilledGreen.killedGreen_of_not_mem S x z hx]
  have hlap : ∀ x ∈ S, (zd 2).laplacian f x = -(if x = z then 1 else 0) := fun x hx =>
    KilledGreen.killedGreen_poisson_fst (by norm_num) S hS x z hx
  -- the sites: those of `l` and those of `S`; `T` adds `0`, `b` and the neighbours
  set S' := l.toFinset ∪ Sf with hS'
  set T := insert 0 (insert b (S' ∪ S'.biUnion (zdNbrs 2))) with hT
  have hlS : ∀ x ∈ l, x ∈ S' := fun x hx => Finset.mem_union_left _ (List.mem_toFinset.2 hx)
  have hST : ∀ x ∈ S', x ∈ T ∧ ∀ i, (zd 2).head x i ∈ T := fun x hx =>
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)), fun i =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨x, hx, mem_zdNbrs.2 ⟨i, rfl⟩⟩)))⟩
  have hSfS : Sf ⊆ S' := Finset.subset_union_right
  have hSfT : Sf ⊆ T := fun x hx => (hST x (hSfS hx)).1
  have h0T : (0 : Fin 2 → ℤ) ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  -- `p.HPgeneral` in its arrow-count form (lines 646-657)
  have key := summationByParts ρ σ₀ ξ l rfl f S' T hlS hST
  -- the left side is at most `∑_{x ∈ S} φ(x) - nφ(0) - nφ(b)` (lines 663-665)
  have hLHS : ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ) ≤ ∑ x ∈ Sf, f x - n * f 0 - n * f b :=
    sum_killedGreen_mul_sub_le hS n b ξ hξ T hSfT h0T hbT
  -- the left side is at least `-m(z)/4 - β E_z` (lines 650-663)
  have hRHS : -((2 * (2 : ℕ) : ℝ)⁻¹ * odometer l z) - β * E
      ≤ ∑ x ∈ S', ∑ y ∈ Finset.univ.image ((zd 2).head x),
          (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x) := by
    rw [← Finset.sum_sdiff hSfS]
    -- the last sum of the display is nonnegative (lines 653-659)
    have hout : 0 ≤ ∑ x ∈ S' \ Sf, ∑ y ∈ Finset.univ.image ((zd 2).head x),
        (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x) := by
      refine Finset.sum_nonneg fun x hx => ?_
      have hxS : x ∉ S := fun h => (Finset.mem_sdiff.1 hx).2 (hS.mem_toFinset.2 h)
      exact RotorAggregate.sum_arrowCount_mul_sub_nonneg ρ hf0 (hfS x hxS) _
    -- the moves at sites of `S`: the first term `-m(z)/4` and the middle sum (lines 650-652)
    have hin : ∑ x ∈ Sf, ∑ y ∈ Finset.univ.image ((zd 2).head x),
          (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x)
        = -((2 * (2 : ℕ) : ℝ)⁻¹ * odometer l z)
          + ∑ x ∈ Sf, ∑ y ∈ zdNbrs 2 x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
      have h1 : ∀ x ∈ Sf, ∑ y ∈ Finset.univ.image ((zd 2).head x),
            (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x)
          = -((2 * (2 : ℕ) : ℝ)⁻¹ * (if x = z then (odometer l x : ℝ) else 0))
            + ∑ y ∈ zdNbrs 2 x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
        intro x hx
        rw [show Finset.univ.image ((zd 2).head x) = zdNbrs 2 x from rfl,
          RotorAggregate.sum_arrowCount_mul_sub_zd, hlap x (hS.mem_toFinset.1 hx)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Sf z, if_pos (hS.mem_toFinset.2 hz)]
    -- the middle sum has absolute value at most `β E_z` (lines 659-662)
    have hdisc : |∑ x ∈ Sf, ∑ y ∈ zdNbrs 2 x, stackDisc ρ x y (odometer l x) * (f y - f x)| ≤ β * E := by
      rw [hE, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hβ x y (mem_zdNbrs.1 hy) _) (abs_nonneg _)
    rw [hin]
    have := neg_abs_le (∑ x ∈ Sf, ∑ y ∈ zdNbrs 2 x, stackDisc ρ x y (odometer l x) * (f y - f x))
    linarith
  rw [key] at hLHS
  have e5 : (2 * (2 : ℕ) : ℝ)⁻¹ * odometer l z = (odometer l z : ℝ) / 4 := by
    push_cast
    ring
  rw [e5] at hRHS
  linarith

/-- Lines 659-662, the middle sum: "symmetry of `𝒢_{S_n}` and the gradient bound of Lemma `l.greengradient-local`,
applied in the disk `𝔹^∙(0, C√n) ⊃ S_n` of `eq:ms-toppled-outer`". For a finite `S ⊂ 𝔹^∙(0, R)` with `R ≥ 1` and
`z ∈ S`, `E_z = ∑_{x ∈ S} ∑_{y∼x} |𝒢_S(y, z) - 𝒢_S(x, z)| ≤ C R`, where `C` is the constant of
`l.greengradient-local` (hypothesis `hC`, its statement in the plane): by symmetry
(`RotorAggregate.sum_abs_killedGreen_sub_eq`) `E_z = ∑_{x ∈ S} ∑_{y∼x} |𝒢_S(z, x) - 𝒢_S(z, y)|`, at most the sum over
the disk `𝔹^∙(0, R) ⊃ S`. -/
theorem sum_abs_killedGreen_sub_le {C : ℝ}
    (hC : ∀ A : Set (Fin 2 → ℤ), A.Finite → ∀ x ∈ A, ∀ p : Fin 2 → ℤ, ∀ s : ℝ, 1 ≤ s →
      ∑ᶠ y ∈ zdBallAt 2 p s, ∑ z ∈ zdNbrs 2 y,
        |(zdKilledGreen 2 A x y).toReal - (zdKilledGreen 2 A x z).toReal| ≤ C * s)
    {S : Set (Fin 2 → ℤ)} (hS : S.Finite) {R : ℝ} (hR : 1 ≤ R) (hSR : S ⊆ zdBall 2 R) {z : Fin 2 → ℤ}
    (hz : z ∈ S) :
    ∑ x ∈ hS.toFinset, ∑ y ∈ zdNbrs 2 x, |(zdKilledGreen 2 S y z).toReal - (zdKilledGreen 2 S x z).toReal|
      ≤ C * R := by
  rw [RotorAggregate.sum_abs_killedGreen_sub_eq (by norm_num) hS z]
  refine le_trans ?_ (hC S hS z hz 0 R hR)
  have hB : (zdBallAt 2 0 R).Finite := PolynomialGrowth.finite_zdBallAt 0 R
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finsum_mem_eq_finite_toFinset_sum _ hB]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  intro x hx
  rw [Set.Finite.mem_toFinset] at hx ⊢
  show zdNorm (x - 0) < R
  rw [sub_zero]
  exact hSR hx

/-- Step 1 (lines 644-666): `m(z)/4 ≥ u_n(z) - C√n` for every `z ∈ S_n`, written with `R` for the radius `C√n` of the
disk `𝔹^∙(0, R) ⊃ S_n` of `eq:ms-toppled-outer` (line 662) and `C_g` for the constant of `l.greengradient-local`
(hypothesis `hC`). Here `m` is the odometer of finitely many stack moves `l` from `σ_n` leaving at most one particle at
each site (the rotor aggregation, line 640), and `ρ` a rotor stack, so `|Disc_ρ| ≤ 3/4` (`eq:rotor-discrepancy-bound`,
`IsRotorStack.abs_stackDisc_le`). The bound is `u_n(z) - (3/4) C_g R ≤ m(z)/4`.

Proof (lines 646-666): by `neg_odometer_sub_le` the left side of the display is at least `-m(z)/4 - (3/4) E_z` and at
most `∑_{x ∈ S_n} φ(x) - nφ(0) - nφ(b_n)`, which is `-u_n(z)` by `eq:ms-green-gap` (`odometer_eq_greenGap`); and
`E_z ≤ C_g R` (`sum_abs_killedGreen_sub_le`). -/
theorem odometer_sub_le_rotorOdometer {C : ℝ}
    (hC : ∀ A : Set (Fin 2 → ℤ), A.Finite → ∀ x ∈ A, ∀ p : Fin 2 → ℤ, ∀ s : ℝ, 1 ≤ s →
      ∑ᶠ y ∈ zdBallAt 2 p s, ∑ z ∈ zdNbrs 2 y,
        |(zdKilledGreen 2 A x y).toReal - (zdKilledGreen 2 A x z).toReal| ≤ C * s)
    {n : ℕ} {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v)
    {S : Set (Fin 2 → ℤ)} (hS : S.Finite)
    (hSu : ∀ x, x ∈ S ↔ 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x)
    {R : ℝ} (hR : 1 ≤ R) (hSR : S ⊆ zdBall 2 R)
    {ρ : Stacks (zd 2)} (hρ : IsRotorStack ρ) (l : List (Fin 2 → ℤ))
    (hξ : ∀ x, (moveList ρ (StackState.init (Pi.single 0 (n : ℤ) + Pi.single b (n : ℤ))) l).σ x ≤ 1)
    {z : Fin 2 → ℤ} (hz : z ∈ S) :
    ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v z).toReal - 3 / 4 * C * R
      ≤ (odometer l z : ℝ) / 4 := by
  have hβ : ∀ x y : Fin 2 → ℤ, (zd 2).Adj x y → ∀ k : ℕ, |stackDisc ρ x y k| ≤ 3 / 4 := by
    intro x y hxy k
    have h := hρ.abs_stackDisc_le hxy k
    norm_num at h
    linarith
  have h1 := neg_odometer_sub_le ρ hβ n b l hS (fun x _ => hξ x) hz
  have h2 := sum_abs_killedGreen_sub_le hC hS hR hSR hz
  rw [odometer_eq_greenGap hv hS hSu z]
  nlinarith

/-! ### Step 2 and the lemma (lines 668-672) -/

/-- `l.ms-rotor-inner` (MS line 633, statement lines 634-636, proof lines 639-673), the body of the frozen
`Statement.l_ms_rotor_inner`: let `p ∈ ℝ²` and `b_n ∈ ℤ²` with
`b_n/√n → p`, and let `K` be a compact subset of `Ω(p)`. Then for all sufficiently large `n`, uniformly over the rotor
stacks `ρ`, the rotor aggregate `A^R_n` of `σ_n = nδ_0 + nδ_{b_n}` exists (a complete sequence of legal moves exists,
`IsRotorStack.exists_isStackAggregate`) and contains `√n K ∩ ℤ²`.

Proof, Step 2 (lines 668-672): for `z ∈ √n K ∩ ℤ²`, `eq:ms-odometer-inner` (`DivisibleLimit.exists_odometer_inner`)
gives `u_n(z) ≥ c_K n > 0`, so `z ∈ S_n`; Step 1 (`odometer_sub_le_rotorOdometer`, with the disk
`𝔹^∙(0, C√n) ⊃ S_n` of `eq:ms-toppled-outer`, `DivisibleLimit.exists_toppled_outer`, and `l.greengradient-local`,
`RotorAggregate.greengradient_local`) gives `m(z)/4 ≥ c_K n - C√n > 0` for `n ≥ N`, with `N` independent of `ρ`; so a
legal move is made at `z`, and "a site at which a legal move is made stays occupied"
(`RotorAggregate.one_le_moveList_σ_of_mem`). `t.ms-oval` is discharged by `OvalTheorem.t_ms_oval`; `S_n` is finite by
`l.odom-support` (lines 69-70, `Digraph.divStabilizes_of_finite_support`). FILL: `u_n` is taken for one thorough toppling
sequence (`Digraph.exists_isThorough`); the threshold `N` (`√N ≥ C/c_K + 1`, `N ≥ 1`). -/
theorem ms_rotor_inner :
    ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ limitShape p →
        ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
          (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v) ∧
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v →
              ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → x ∈ A := by
  intro p b hp K hK hKΩ
  -- `t.ms-oval`, discharged in the library
  have hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2 := fun _ ha => OvalTheorem.volume_oval ha
  have hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a) :=
    fun _ ha _ h1 h2 => OvalTheorem.potentialW_nonneg_and_pos_iff ha h1 h2
  have hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z :=
    fun a ha z h1 h2 => (hsign a ha z h1 h2).1
  have hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z :=
    fun _ ha _ hz => OvalTheorem.potentialW_eq_zero_and_hasFDerivAt ha hz
  -- `eq:ms-odometer-inner`, `eq:ms-toppled-outer` and `l.greengradient-local`
  obtain ⟨c, hc, N₁, hN₁⟩ := exists_odometer_inner hvol hsign hext hp hK hKΩ
  obtain ⟨C₃, hC₃⟩ := exists_toppled_outer hvol hW hext hp
  obtain ⟨Cg, hCg⟩ := RotorAggregate.greengradient_local (d := 2) le_rfl
  -- the odometer `u_n` of one thorough toppling sequence
  haveI : Countable (Fin 2 → ℤ) := Digraph.countable_of_isStronglyConnected (zd 2) (zd_isStronglyConnected 2)
  obtain ⟨v, hv⟩ : ∃ v : ℕ → (Fin 2 → ℤ), IsThorough v := Digraph.exists_isThorough
  set R₀ := max C₃ 1 with hR₀
  set D := 3 / 4 * Cg * R₀ with hD
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_le_sqrt (|D| / c + 1))
  refine ⟨max (max N₁ N₂) 1, fun n hn ρ hρ => ⟨?_, ?_⟩⟩
  · -- the aggregate exists (rotor aggregation ends, RR 15-20)
    refine hρ.exists_isStackAggregate (fun x => ?_)
      (((Set.finite_singleton (0 : Fin 2 → ℤ)).union (Set.finite_singleton (b n))).subset
        ((Function.support_add _ _).trans (Set.union_subset_union Pi.support_single_subset Pi.support_single_subset)))
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · -- Step 2 (lines 668-672)
    rintro A m ⟨l, hl, hcomp, rfl, rfl⟩ x hx
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hs := sqrt_pos_of_one_le hn1
    have hfin := twoSources_support_finite n (b n)
    haveI : Infinite (Fin 2 → ℤ) := zd_infinite 2 (by norm_num)
    -- the toppled set `S_n` is finite (`l.odom-support`, lines 69-70)
    set S := {y | 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v y} with hSdef
    have hS : S.Finite := ((zd 2).divStabilizes_of_finite_support (zd_isSimple 2) (zd_isSymmetric 2)
      (zd_isStronglyConnected 2) _ hfin).2 v hv
    -- `u_n(x) ≥ c_K n > 0`, so `x ∈ S_n` (lines 668-670)
    have hu := hN₁ n (le_of_max_le_left (le_of_max_le_left hn)) v hv x hx
    have hcn : 0 < c * n := mul_pos hc (by exact_mod_cast hn1)
    have hxS : x ∈ S := (toReal_pos_iff hfin hv x).1 (hcn.trans_le hu)
    -- the disk `𝔹^∙(0, C√n) ⊃ S_n` of `eq:ms-toppled-outer` (line 662)
    have hR : 1 ≤ R₀ * Real.sqrt n :=
      one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_sqrt_of_one_le hn1)
    have hSR : S ⊆ zdBall 2 (R₀ * Real.sqrt n) := fun y hy => by
      have h1 : zdNorm y < C₃ * Real.sqrt n := (hC₃ n hn1 v hv y hy).2
      show zdNorm y < R₀ * Real.sqrt n
      exact h1.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
    -- Step 1: `m(x)/4 ≥ u_n(x) - C√n` (lines 644-666)
    have h1 := odometer_sub_le_rotorOdometer hCg hv hS (fun y => Iff.rfl) hR hSR hρ l hcomp hxS
    -- `m(x)/4 ≥ c_K n - C√n > 0` for `n ≥ N` (line 670)
    have hN := hN₂ n (le_of_max_le_right (le_of_max_le_left hn))
    have hcs : |D| < c * Real.sqrt n := by
      have h2 : |D| / c < Real.sqrt n := by linarith
      rw [div_lt_iff₀ hc] at h2
      linarith
    have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    have h3 : 3 / 4 * Cg * (R₀ * Real.sqrt n) = D * Real.sqrt n := by rw [hD]; ring
    have h4 : D * Real.sqrt n < c * n := by
      calc D * Real.sqrt n < c * Real.sqrt n * Real.sqrt n :=
            mul_lt_mul_of_pos_right ((le_abs_self D).trans_lt hcs) hs
        _ = c * n := by rw [mul_assoc, ← hnn]
    have hpos : 0 < odometer l x := by
      have : (0 : ℝ) < (odometer l x : ℝ) / 4 := by linarith
      exact_mod_cast (by linarith : (0 : ℝ) < odometer l x)
    -- a site at which a legal move is made stays occupied (lines 671-672)
    have hxl : x ∈ l := List.mem_toFinset.1 ((odometer_pos_iff l x).1 hpos)
    exact le_antisymm (hcomp x) (RotorAggregate.one_le_moveList_σ_of_mem ρ x _ l hl (Or.inl hxl))

end RotorInner

end LaplacianGrowth.MultipleSources
