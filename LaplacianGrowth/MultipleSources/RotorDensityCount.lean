import LaplacianGrowth.MultipleSources.GrowthLemma
import LaplacianGrowth.Growth.RotorAggregate.GreenGradient
import LaplacianGrowth.Growth.RotorAggregate.InnerBound
import LaplacianGrowth.Stack.Discrepancy

/-!
# No Thin Tentacles, Step 1: `l.ms-rotor-density` (the odometer, the counting, the two uses of `l.ms-growth`)

`chapter-multiple-sources.tex` (pin `65beea4`, "MS"), Lemma `l.ms-rotor-density` (label line 680, statement lines 681-689,
proof lines 692-754). This file holds the start of the proof (lines 693-707) and its Step 1 (lines 709-729); Step 2 and
the lemma are in `MultipleSources.RotorDensity`.

Objects (as in the frozen `Statement.l_ms_rotor_density`): the rotor stacks are `ρ : Stacks (zd 2)` with
`IsRotorStack ρ`; the rotor aggregate of `σ₀` is `IsStackAggregate ρ σ₀ A v` (a complete sequence `l` of legal moves,
`A` the sites it leaves occupied, `v = odometer l` the odometer `m` of line 695); `f = m/4` is `fun y => (v y : ℝ) / 4`;
`e(v, w) = Disc_ρ(v, w, m(v))` is `stackDisc ρ v w (v v)`; `𝔹^∙(x, r) = zdBallAt 2 x r`; `|·| = zdNorm`.

The proof follows the book's, step by step:

* Lines 695-707 (the odometer). `abs_stackDisc_le_three_quarters`: `|e| ≤ 3/4` (lines 696-697, by
  `eq:rotor-discrepancy-bound`, `IsRotorStack.abs_stackDisc_le`). `sum_stackDisc_head`: `∑_{w∼v} e(v, w) = 0`, since `m(v)`
  particles leave `v` in all (lines 697-698). `laplacian_odometer`: the display of lines 700-703,
  `Δf(v) = 𝟙_A(v) - σ(v) - ∑_{w∼v} e(w, v)`, by counting the particles that arrive at and leave `v` (lines 698-699, the
  mass balance `massBalance_zd`). `abs_laplacian_odometer_le`: `|Δf| ≤ 4` where `σ = 0` (line 704).
  `mem_of_odometer_pos`, `odometer_eq_zero_of_not_mem`: `f = 0` off `A`, since a site at which a legal move is made
  stays occupied (lines 704-705; `RotorAggregate.one_le_moveList_σ_of_mem`). `exists_growth_const`: `l.ms-growth` with
  `λ = 3/4` applies to `f` on every disk without sources; `C₀` is its constant (lines 705-707).
* Step 1 (lines 709-729). `ncard_inter_le_sum_odometer`: every particle that ends in a set `D` without sources entered
  `D` by a move from an occupied site outside `D` next to it (lines 712-714), so the occupied sites of `D` number at most
  the moves made at those sites. `count_step`: `a_{j-1} ≤ T (a_j - a_{j-1})` (lines 710-715; the closed disks
  `{u : |u - x| ≤ j}` are the sites "at distance at most `j` from `x`", line 711). `one_add_inv_pow_le`: multiplying
  `a_j/a_{j-1} ≥ 1 + 1/T` gives `(1 + 1/T)^j ≤ a_j` (lines 715-717). `ncard_closedBall_le`: `a_j ≤ (2j + 1)²` (line 717).
  `le_odometerMax`: with `j = ⌈s/4⌉ - 1 ≥ s/8` and `log(1 + 1/T) ≥ 1/(2T)`, `T ≥ s/(32 log(2 + s))` (lines 717-718).
  `exists_large_odometer`: the two uses of `l.ms-growth`, with centre `z₁` and radius `r₁ = s/(512 C₀ log(2 + s))`, then
  with centre `y₁` and radius `s/4`, give `y` with `|y - x| < 3s/4` and `f(y) > s²/64` (`eq:ms-rotor-large`,
  lines 719-729).

Total mass (MS 72 and 769): each aggregate of `σ_n = n δ_0 + n δ_{b_n}` has `2n` sites
(`RotorLimit.move_total`, `RotorLimit.moveList_total`, `RotorLimit.ncard_aggregate`, used by `t.multiple-sources` (ii),
MS 785-787).

FILL (steps the book leaves to the reader): `zdNorm_sub_le_add` (the triangle inequality on `ℤ²`), `closedBall_zero`
(the only site at distance `0` from `x` is `x`, behind "`a_0 = 1`", line 715), `ncard_closedBall_le` (the lattice
points of a closed disk of radius `j` lie in a box of side `2j + 1`), the finiteness of the sets counted, the bookkeeping
of finite sums in `ncard_inter_le_sum_odometer`, the choice of the threshold for "large `s`" (line 720) in
`exists_large_odometer` (through `Real.tendsto_pow_log_div_mul_add_atTop`), and `log(2 + s) ≥ 1` for `s ≥ 1`.
-/

open Filter Topology

namespace LaplacianGrowth.MultipleSources.RotorDensity

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### Elementary facts on `ℤ²` (FILL) -/

/-- The triangle inequality `|a - c| ≤ |a - b| + |b - c|` on `ℤ²`. -/
theorem zdNorm_sub_le_add (a b c : Fin 2 → ℤ) : zdNorm (a - c) ≤ zdNorm (a - b) + zdNorm (b - c) := by
  have := KilledGreen.zdNorm_add_le (a - b) (b - c)
  rwa [sub_add_sub_cancel] at this

/-- `|a - b| = |b - a|` on `ℤ²`. -/
theorem zdNorm_sub_comm (a b : Fin 2 → ℤ) : zdNorm (a - b) = zdNorm (b - a) := by
  rw [← KilledGreen.zdNorm_neg, neg_sub]

/-- The only site at distance at most `0` from `x` is `x`. -/
theorem closedBall_zero (x : Fin 2 → ℤ) : {u : Fin 2 → ℤ | zdNorm (u - x) ≤ ((0 : ℕ) : ℝ)} = {x} := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Nat.cast_zero]
  constructor
  · intro h
    have h0 : zdNorm (u - x) = 0 := le_antisymm h (PotentialKernel.zdNorm_nonneg' _)
    have hsq := PotentialKernel.zdNorm_sq (u - x)
    rw [h0] at hsq
    have h1 : (((u - x) 0 : ℤ) : ℝ) = 0 := by nlinarith [sq_nonneg (((u - x) 0 : ℤ) : ℝ), sq_nonneg (((u - x) 1 : ℤ) : ℝ)]
    have h2 : (((u - x) 1 : ℤ) : ℝ) = 0 := by nlinarith [sq_nonneg (((u - x) 0 : ℤ) : ℝ), sq_nonneg (((u - x) 1 : ℤ) : ℝ)]
    funext i
    fin_cases i
    · have := h1; simp only [Pi.sub_apply, Int.cast_sub, sub_eq_zero] at this; exact_mod_cast this
    · have := h2; simp only [Pi.sub_apply, Int.cast_sub, sub_eq_zero] at this; exact_mod_cast this
  · rintro rfl
    rw [GrowthLemma.zdNorm_sub_self]

/-- The closed disk `{u : |u - x| ≤ r}` is finite (it lies in `𝔹^∙(x, r + 1)`). -/
theorem finite_closedBall (x : Fin 2 → ℤ) (r : ℝ) : {u : Fin 2 → ℤ | zdNorm (u - x) ≤ r}.Finite :=
  (PolynomialGrowth.finite_zdBallAt x (r + 1)).subset fun u hu => show zdNorm (u - x) < r + 1 by
    have : zdNorm (u - x) ≤ r := hu
    linarith

/-- `a_j ≤ (2j + 1)²` (line 717): the lattice points at distance at most `j` from `x` lie in the box of side `2j + 1`
about `x`. -/
theorem ncard_closedBall_le (x : Fin 2 → ℤ) (j : ℕ) :
    ({u : Fin 2 → ℤ | zdNorm (u - x) ≤ j}.ncard : ℝ) ≤ (2 * j + 1) ^ 2 := by
  set box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun i => Finset.Icc (x i - j) (x i + j) with hbox
  have hsub : {u : Fin 2 → ℤ | zdNorm (u - x) ≤ j} ⊆ (box : Set (Fin 2 → ℤ)) := by
    intro u hu
    have hu' : zdNorm (u - x) ≤ j := hu
    rw [Finset.mem_coe, hbox, Fintype.mem_piFinset]
    intro i
    have h := (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (u - x) i).trans hu'
    rw [abs_le] at h
    have h1 : -(j : ℤ) ≤ (u - x) i := by exact_mod_cast h.1
    have h2 : (u - x) i ≤ (j : ℤ) := by exact_mod_cast h.2
    simp only [Pi.sub_apply] at h1 h2
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hcard : box.card = (2 * j + 1) ^ 2 := by
    rw [hbox, Fintype.card_piFinset]
    simp only [Int.card_Icc, Fin.prod_univ_two]
    have : ∀ a : ℤ, (a + j + 1 - (a - j)).toNat = 2 * j + 1 := fun a => by omega
    rw [this, this]
    ring
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet box)
  rw [Set.ncard_coe_finset, hcard] at hle
  exact_mod_cast hle

/-! ### The odometer of the rotor aggregate (lines 695-707) -/

variable {ρ : Stacks (zd 2)} {σ₀ : (Fin 2 → ℤ) → ℤ} {A : Set (Fin 2 → ℤ)} {v : (Fin 2 → ℤ) → ℕ}

/-- A site at which a legal move is made stays occupied (lines 704-705): a site with positive odometer lies in the
aggregate (`RotorAggregate.one_le_moveList_σ_of_mem`, with the completeness of the sequence). -/
theorem mem_of_odometer_pos (hagg : IsStackAggregate ρ σ₀ A v) {x : Fin 2 → ℤ} (hx : 0 < v x) : x ∈ A := by
  obtain ⟨l, hl, hc, hA, rfl⟩ := hagg
  rw [hA]
  have hxl : x ∈ l := List.count_pos_iff.1 hx
  exact le_antisymm (hc x) (RotorAggregate.one_le_moveList_σ_of_mem ρ x _ l hl (Or.inl hxl))

/-- `f = 0` off `A` (line 704). -/
theorem odometer_eq_zero_of_not_mem (hagg : IsStackAggregate ρ σ₀ A v) {x : Fin 2 → ℤ} (hx : x ∉ A) : v x = 0 := by
  by_contra h
  exact hx (mem_of_odometer_pos hagg (Nat.pos_of_ne_zero h))

/-- `|e| ≤ 3/4` (lines 696-697), by `eq:rotor-discrepancy-bound` (`IsRotorStack.abs_stackDisc_le` at `d = 2`); a pair
that is not an edge has discrepancy zero. -/
theorem abs_stackDisc_le_three_quarters (hρ : IsRotorStack ρ) (x y : Fin 2 → ℤ) (m : ℕ) :
    |stackDisc ρ x y m| ≤ 3 / 4 := by
  by_cases h : (zd 2).Adj x y
  · have := hρ.abs_stackDisc_le h m
    norm_num at this ⊢
    linarith
  · rw [stackDisc_eq_zero_of_not_adj ρ h]
    norm_num

/-- `∑_{w∼v} e(v, w) = 0` (lines 697-698): the `m` particles that leave `v` go to its four neighbours, and so do
`4 · m/4` of the walk's. -/
theorem sum_stackDisc_head (ρ : Stacks (zd 2)) (x : Fin 2 → ℤ) (m : ℕ) :
    ∑ i : Fin ((zd 2).deg x), stackDisc ρ x ((zd 2).head x i) m = 0 := by
  have h1 : ∀ i : Fin ((zd 2).deg x),
      stackDisc ρ x ((zd 2).head x i) m = (arrowCount ρ x ((zd 2).head x i) m : ℝ) - m / 4 := by
    intro i
    rw [stackDisc_zd ρ ⟨i, rfl⟩ m]
    unfold arrowCount
    norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
    zd_sum_head_nbrs (fun y => (arrowCount ρ x y m : ℝ)) x]
  have h2 : ∑ y ∈ zdNbrs 2 x, (arrowCount ρ x y m : ℝ) = m := by
    exact_mod_cast sum_arrowCount ρ x m
  rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, zd_deg, nsmul_eq_mul]
  push_cast
  ring

/-- The display of lines 700-703: `Δf(v) = 𝟙_A(v) - σ(v) - ∑_{w∼v} e(w, v)` with `f = m/4`. Counting the particles that
arrive at and leave `v` (lines 698-699) is the mass balance `massBalance_zd`; the final configuration is `𝟙_A`
(`moveList_σ_eq_zero_or_one`). -/
theorem laplacian_odometer (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun y => (v y : ℝ) / 4) x =
      A.indicator (fun _ => (1 : ℝ)) x - σ₀ x -
        ∑ i : Fin ((zd 2).deg x), stackDisc ρ ((zd 2).head x i) x (v ((zd 2).head x i)) := by
  obtain ⟨l, hl, hc, hA, rfl⟩ := hagg
  have hmb := massBalance_zd ρ σ₀ l x
  have hind : (((moveList ρ (StackState.init σ₀) l).σ x : ℤ) : ℝ) = A.indicator (fun _ => (1 : ℝ)) x := by
    rcases moveList_σ_eq_zero_or_one ρ h₀ hl hc x with h | h
    · have hx : x ∉ A := by rw [hA]; simp [h]
      rw [h, Set.indicator_of_notMem hx]
      simp
    · have hx : x ∈ A := by rw [hA]; simp [h]
      rw [h, Set.indicator_of_mem hx]
      simp
  have hlap : (zd 2).laplacian (fun y => (odometer l y : ℝ) / 4) x =
      (zd 2).laplacian (fun y => (odometer l y : ℝ)) x / 4 := by
    unfold Digraph.laplacian
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlap, zd_sum_head_nbrs (fun y => stackDisc ρ y x (odometer l y)) x, ← hind]
  push_cast at hmb
  norm_num at hmb
  linarith

/-- `|Δf| ≤ 4` where `σ = 0` (line 704): `|𝟙_A| ≤ 1` and `|e| ≤ 3/4` on the four neighbours. -/
theorem abs_laplacian_odometer_le (hρ : IsRotorStack ρ) (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x)
    {x : Fin 2 → ℤ} (hx : σ₀ x = 0) : |(zd 2).laplacian (fun y => (v y : ℝ) / 4) x| ≤ 4 := by
  rw [laplacian_odometer hagg h₀ x, hx]
  have hsum : |∑ i : Fin ((zd 2).deg x), stackDisc ρ ((zd 2).head x i) x (v ((zd 2).head x i))| ≤ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_stackDisc_le_three_quarters hρ _ x _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, zd_deg, nsmul_eq_mul]
    norm_num
  have hind : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]; norm_num
    · rw [Set.indicator_of_notMem hxA]; norm_num
  have := abs_sub (A.indicator (fun _ => (1 : ℝ)) x - ((0 : ℤ) : ℝ))
    (∑ i : Fin ((zd 2).deg x), stackDisc ρ ((zd 2).head x i) x (v ((zd 2).head x i)))
  simp only [Int.cast_zero, sub_zero] at this ⊢
  linarith

/-- The hypothesis of `l.ms-growth` for `f = m/4` at a site without source (lines 705-707): where `f > 0` the site is
occupied (`mem_of_odometer_pos`), so `Δf = 1 - ∑_{w∼v} e(w, v)` by `laplacian_odometer`. -/
theorem laplacian_odometer_of_pos (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x) {x : Fin 2 → ℤ}
    (hx : σ₀ x = 0) (hf : 0 < (v x : ℝ) / 4) :
    (zd 2).laplacian (fun y => (v y : ℝ) / 4) x =
      1 - ∑ i : Fin ((zd 2).deg x), stackDisc ρ ((zd 2).head x i) x (v ((zd 2).head x i)) := by
  have hv : 0 < v x := by
    have : (0 : ℝ) < v x := by linarith
    exact_mod_cast this
  rw [laplacian_odometer hagg h₀ x, hx, Set.indicator_of_mem (mem_of_odometer_pos hagg hv)]
  simp

/-- Lines 705-707: `l.ms-growth` (`GrowthLemma.ms_growth`, with `l.greengradient-local` in the plane,
`RotorAggregate.greengradient_local`), with `λ = 3/4` and `e(v, w) = Disc_ρ(v, w, m(v))`, applies to `f = m/4` on every
disk without sources; `C₀ ≥ 1` is its constant. -/
theorem exists_growth_const :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (ρ : Stacks (zd 2)) (σ₀ : (Fin 2 → ℤ) → ℤ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsRotorStack ρ → IsStackAggregate ρ σ₀ A v → (∀ x, 0 ≤ σ₀ x) →
        ∀ (z : Fin 2 → ℤ) (r : ℝ), 1 ≤ r → (∀ y ∈ zdBallAt 2 z r, σ₀ y = 0) → C₀ * (3 / 4) * r < (v z : ℝ) / 4 →
          ∃ y ∈ (zd 2).outerBoundary (zdBallAt 2 z r), r ^ 2 / 4 < (v y : ℝ) / 4 := by
  obtain ⟨C₀, hC₀, hgrowth⟩ := GrowthLemma.ms_growth (RotorAggregate.greengradient_local (by norm_num))
  refine ⟨C₀, hC₀, fun ρ σ₀ A v hρ hagg h₀ z r hr hσ hz => ?_⟩
  exact hgrowth z r (3 / 4) hr (by norm_num) (fun a b => stackDisc ρ a b (v a))
    (fun a i => abs_stackDisc_le_three_quarters hρ a _ _) (fun a => sum_stackDisc_head ρ a (v a))
    (fun y => (v y : ℝ) / 4) hz (fun y hy hfy => laplacian_odometer_of_pos hagg h₀ (hσ y hy) hfy)

/-! ### Step 1: the counting (lines 710-718) -/

/-- Lines 712-714: if `σ = 0` on a finite set `D`, every particle that ends in `D` entered `D` by a move from a site
outside `D` next to it, and such a site has made a move; so the occupied sites of `D` number at most the moves made at
the sites of any `E` that contains every site `y ∉ D` with `m(y) > 0` next to `D`. (The bookkeeping of the finite sums,
through the per-site count of particles `moveList_σ_eq_sum`, is a FILL.) -/
theorem ncard_inter_le_sum_odometer (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x)
    (D E : Finset (Fin 2 → ℤ)) (hD : ∀ x ∈ D, σ₀ x = 0)
    (hE : ∀ y, 0 < v y → y ∉ D → (∃ x ∈ D, (zd 2).Adj y x) → y ∈ E) :
    ((D : Set (Fin 2 → ℤ)) ∩ A).ncard ≤ ∑ y ∈ E, v y := by
  classical
  obtain ⟨l, hl, hc, hA, rfl⟩ := hagg
  set F := (moveList ρ (StackState.init σ₀) l).σ with hF
  have h01 : ∀ x, F x = 0 ∨ F x = 1 := fun x => moveList_σ_eq_zero_or_one ρ h₀ hl hc x
  -- the occupied sites of `D` are the particles that end in `D`
  have hcard : ((((D : Set (Fin 2 → ℤ)) ∩ A).ncard : ℕ) : ℤ) = ∑ x ∈ D, F x := by
    have e : (D : Set (Fin 2 → ℤ)) ∩ A = ↑(D.filter fun x => F x = 1) := by
      ext x
      simp [hA, F]
    rw [e, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases h01 x with h | h <;> simp [h]
  -- the count of particles at each site (`moveList_σ_eq_sum`), with the sites `S = D ∪ l`
  set L := l.toFinset with hL
  set S := D ∪ L with hS
  have hSl : ∀ y ∈ l, y ∈ S := fun y hy => Finset.mem_union_right _ (List.mem_toFinset.2 hy)
  have hbal : ∀ x, F x = σ₀ x - odometer l x + ∑ y ∈ S, (arrowCount ρ y x (odometer l y) : ℤ) :=
    fun x => moveList_σ_eq_sum ρ σ₀ l S hSl x
  -- `c(y) = ∑_{x ∈ D} arrowCount ρ y x (m y)`: the particles sent from `y` into `D`
  have hc1 : ∀ y, ∑ x ∈ D, arrowCount ρ y x (odometer l y) ≤ odometer l y := by
    intro y
    unfold arrowCount
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hc2 : ∀ y, (¬ ∃ x ∈ D, (zd 2).Adj y x) → ∑ x ∈ D, arrowCount ρ y x (odometer l y) = 0 := by
    intro y hy
    exact Finset.sum_eq_zero fun x hx => arrowCount_eq_zero_of_not_adj ρ (fun h => hy ⟨x, hx, h⟩) _
  -- the particles sent into `D` from sites outside `D`
  have hout : ∑ y ∈ L \ D, ∑ x ∈ D, arrowCount ρ y x (odometer l y) ≤ ∑ y ∈ E, odometer l y := by
    calc ∑ y ∈ L \ D, ∑ x ∈ D, arrowCount ρ y x (odometer l y)
        ≤ ∑ y ∈ L \ D, if y ∈ E then odometer l y else 0 := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨hyL, hyD⟩ := Finset.mem_sdiff.1 hy
          split_ifs with hyE
          · exact hc1 y
          · have hpos : 0 < odometer l y := (odometer_pos_iff l y).2 hyL
            exact (hc2 y fun hadj => hyE (hE y hpos hyD hadj)).le
      _ = ∑ y ∈ (L \ D).filter (· ∈ E), odometer l y := (Finset.sum_filter _ _).symm
      _ ≤ ∑ y ∈ E, odometer l y := Finset.sum_le_sum_of_subset fun y hy => (Finset.mem_filter.1 hy).2
  have hsplit : S = D ∪ (L \ D) := by rw [hS, Finset.union_sdiff_self_eq_union]
  have hdisj : Disjoint D (L \ D) := Finset.disjoint_sdiff
  have hin : ∑ y ∈ S, ∑ x ∈ D, arrowCount ρ y x (odometer l y) ≤ ∑ y ∈ D, odometer l y + ∑ y ∈ E, odometer l y := by
    rw [hsplit, Finset.sum_union hdisj]
    exact Nat.add_le_add (Finset.sum_le_sum fun y _ => hc1 y) hout
  have hinZ : ∑ y ∈ S, ∑ x ∈ D, (arrowCount ρ y x (odometer l y) : ℤ) ≤
      ∑ y ∈ D, (odometer l y : ℤ) + ∑ y ∈ E, (odometer l y : ℤ) := by
    exact_mod_cast hin
  have hsumF : ∑ x ∈ D, F x = ∑ x ∈ D, σ₀ x - ∑ x ∈ D, (odometer l x : ℤ) +
      ∑ y ∈ S, ∑ x ∈ D, (arrowCount ρ y x (odometer l y) : ℤ) := by
    rw [Finset.sum_congr rfl fun x _ => hbal x, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have hσD : ∑ x ∈ D, σ₀ x = 0 := Finset.sum_eq_zero fun x hx => hD x hx
  have key : ((((D : Set (Fin 2 → ℤ)) ∩ A).ncard : ℕ) : ℤ) ≤ ∑ y ∈ E, (odometer l y : ℤ) := by
    rw [hcard, hsumF, hσD]
    linarith
  exact_mod_cast key

/-- Lines 710-715: `a_j ≤ T (a_{j+1} - a_j)`, where `a_j` counts the occupied sites at distance at most `j` from `x`
(the book's `a_{j-1} ≤ T (a_j - a_{j-1})` with `j` shifted by one). Every particle that ends within distance `j` of `x`
entered that disk by a move from an occupied site at distance in `(j, j + 1]` (`ncard_inter_le_sum_odometer`; the site is
occupied by `mem_of_odometer_pos`, and a neighbour of a site at distance at most `j` is at distance at most `j + 1`), and
at most `T` moves are made at each such site. -/
theorem count_step (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x) (x : Fin 2 → ℤ) (j T : ℕ)
    (hσ : ∀ u, zdNorm (u - x) ≤ j → σ₀ u = 0) (hT : ∀ u, zdNorm (u - x) ≤ (j + 1 : ℕ) → v u ≤ T) :
    ((A ∩ {u | zdNorm (u - x) ≤ j}).ncard : ℝ) ≤
      T * (((A ∩ {u | zdNorm (u - x) ≤ (j + 1 : ℕ)}).ncard : ℝ) - (A ∩ {u | zdNorm (u - x) ≤ j}).ncard) := by
  set Dj := {u : Fin 2 → ℤ | zdNorm (u - x) ≤ j} with hDj
  set Dj1 := {u : Fin 2 → ℤ | zdNorm (u - x) ≤ (j + 1 : ℕ)} with hDj1
  have hfinD : Dj.Finite := finite_closedBall x j
  have hfinD1 : Dj1.Finite := finite_closedBall x (j + 1 : ℕ)
  have hsub : A ∩ Dj ⊆ A ∩ Dj1 := fun u hu => ⟨hu.1, show zdNorm (u - x) ≤ (j + 1 : ℕ) by
    have : zdNorm (u - x) ≤ j := hu.2
    push_cast
    linarith⟩
  have hfinE : ((A ∩ Dj1) \ Dj).Finite := (hfinD1.inter_of_right A).sdiff
  have hE := ncard_inter_le_sum_odometer hagg h₀ hfinD.toFinset hfinE.toFinset
    (fun u hu => hσ u (hfinD.mem_toFinset.1 hu)) (by
      intro y hy hyD hadj
      obtain ⟨u, hu, hyu⟩ := hadj
      have hu' : zdNorm (u - x) ≤ j := hfinD.mem_toFinset.1 hu
      have hyD' : ¬ zdNorm (y - x) ≤ j := fun h => hyD (hfinD.mem_toFinset.2 h)
      have hle := GrowthLemma.zdNorm_sub_le_of_adj ((zd_isSymmetric 2 y u).1 hyu) x
      refine hfinE.mem_toFinset.2 ⟨⟨mem_of_odometer_pos hagg hy, show zdNorm (y - x) ≤ (j + 1 : ℕ) by
        push_cast; linarith⟩, hyD'⟩)
  have e1 : (hfinD.toFinset : Set (Fin 2 → ℤ)) ∩ A = A ∩ Dj := by
    rw [Set.Finite.coe_toFinset, Set.inter_comm]
  rw [e1] at hE
  have hsumT : ∑ y ∈ hfinE.toFinset, v y ≤ T * ((A ∩ Dj1) \ Dj).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinE, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => hT y ?_
    exact ((hfinE.mem_toFinset.1 hy).1).2
  have hdiff : (A ∩ Dj1) \ Dj = (A ∩ Dj1) \ (A ∩ Dj) := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hncard := Set.ncard_sdiff_add_ncard_of_subset hsub (hfinD1.inter_of_right A)
  rw [← hdiff] at hncard
  have hR : ((A ∩ Dj).ncard : ℝ) ≤ T * ((A ∩ Dj1) \ Dj).ncard := by exact_mod_cast hE.trans hsumT
  have hR' : (((A ∩ Dj1) \ Dj).ncard : ℝ) = (A ∩ Dj1).ncard - (A ∩ Dj).ncard := by
    rw [← hncard]; push_cast; ring
  rw [hR'] at hR
  exact hR

/-- Lines 715-717: multiplying the inequalities `a_{j+1}/a_j ≥ 1 + 1/T` from `a_0 = 1` gives `(1 + 1/T)^k ≤ a_k`. -/
theorem one_add_inv_pow_le (a : ℕ → ℝ) {T : ℝ} (hT : 0 < T) (h0 : a 0 = 1) (k : ℕ)
    (hstep : ∀ j < k, a j ≤ T * (a (j + 1) - a j)) : (1 + 1 / T) ^ k ≤ a k := by
  induction k with
  | zero => rw [pow_zero, h0]
  | succ k ih =>
    have ih' := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hk := hstep k (Nat.lt_succ_self k)
    have hpos : 0 < (1 + 1 / T) ^ k := pow_pos (by positivity) k
    have hak : 0 < a k := lt_of_lt_of_le hpos ih'
    have h1 : a k * (1 + 1 / T) ≤ a (k + 1) := by
      have : a k / T ≤ a (k + 1) - a k := by rw [div_le_iff₀ hT]; linarith
      have e : a k * (1 + 1 / T) = a k + a k / T := by ring
      linarith
    calc (1 + 1 / T) ^ (k + 1) = (1 + 1 / T) ^ k * (1 + 1 / T) := pow_succ _ _
      _ ≤ a k * (1 + 1 / T) := mul_le_mul_of_nonneg_right ih' (by positivity)
      _ ≤ a (k + 1) := h1

/-- `log(2 + s) ≥ 1` for `s ≥ 1` (FILL). -/
theorem one_le_log_two_add {s : ℝ} (hs : 1 ≤ s) : 1 ≤ Real.log (2 + s) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Lines 717-718: with `j = ⌈s/4⌉ - 1 ≥ s/8` and `log(1 + 1/T) ≥ 1/(2T)`, `(1 + 1/T)^j ≤ (2j + 1)²` gives
`T ≥ s/(32 log(2 + s))`. (Here `j` is any integer in `[s/8, s/4)`.) -/
theorem le_odometerMax {s T : ℝ} (hs : 8 ≤ s) (hT : 1 ≤ T) {j : ℕ} (hj1 : s / 8 ≤ j) (hj2 : (j : ℝ) < s / 4)
    (h : (1 + 1 / T) ^ j ≤ (2 * j + 1) ^ 2) : s / (32 * Real.log (2 + s)) ≤ T := by
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log (2 + s) := one_le_log_two_add (by linarith)
  -- `log(1 + 1/T) ≥ 1/(2T)` (line 718), from `log y ≥ 1 - 1/y`
  have hlog1 : 1 / (2 * T) ≤ Real.log (1 + 1 / T) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    have e : 1 - (1 + 1 / T)⁻¹ = 1 / (T + 1) := by field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- take logarithms
  have hj0 : (0 : ℝ) < j := by linarith
  have hlog : (j : ℝ) * Real.log (1 + 1 / T) ≤ 2 * Real.log (2 * j + 1) := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have h2j : Real.log (2 * j + 1) ≤ Real.log (2 + s) := Real.log_le_log (by positivity) (by linarith)
  have hmain : (j : ℝ) / (2 * T) ≤ 2 * Real.log (2 + s) := by
    have := mul_le_mul_of_nonneg_left hlog1 hj0.le
    rw [mul_one_div] at this
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hmain
  nlinarith

/-! ### Step 1: a site with a large odometer (lines 709-729) -/

/-- "For large `s`" (lines 720-721): with `r₁ = s/(512 C₀ log(2 + s))`, for all large `s` we have `C₀ s < r₁²`; this is
`512² C₀³ log(2 + s)² < s`. (FILL: through `Real.tendsto_pow_log_div_mul_add_atTop`.) -/
theorem eventually_sq_radius (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ s in atTop, 512 ^ 2 * C₀ ^ 3 * Real.log (2 + s) ^ 2 < s := by
  have hK : 0 < 512 ^ 2 * C₀ ^ 3 := by positivity
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop 2 tendsto_id)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (512 ^ 2 * C₀ ^ 3) by positivity)))
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with s hs hs0
  simp only [Function.comp, id] at hs
  have e : 1 * (2 + s) + -2 = s := by ring
  rw [e, div_lt_div_iff₀ hs0 hK] at hs
  linarith

/-- Lines 710-718: if `σ = 0` on `𝔹^∙(x, 2s)`, `x ∈ A`, `s ≥ 16`, and `T = m(z₁)` is the maximum of `m` on
`𝔹^∙(x, s/4)`, then `T ≥ s/(32 log(2 + s))`. With `a_j` the number of occupied sites within distance `j` of `x`:
`a_{j-1} ≤ T(a_j - a_{j-1})` (`count_step`, lines 712-715), `a_0 = 1` so `T ≥ 1` (line 715),
`(1 + 1/T)^j ≤ a_j ≤ (2j + 1)²` (`one_add_inv_pow_le`, `ncard_closedBall_le`, lines 715-717), and `j = ⌈s/4⌉ - 1 ≥ s/8`
with `log(1 + 1/T) ≥ 1/(2T)` (`le_odometerMax`, lines 717-718). -/
theorem le_odometerMax_of_max (hagg : IsStackAggregate ρ σ₀ A v) (h₀ : ∀ x, 0 ≤ σ₀ x) {x : Fin 2 → ℤ} (hxA : x ∈ A)
    {s : ℝ} (hs16 : 16 ≤ s) (hσ : ∀ y ∈ zdBallAt 2 x (2 * s), σ₀ y = 0) {z₁ : Fin 2 → ℤ}
    (hTle : ∀ u, zdNorm (u - x) < s / 4 → v u ≤ v z₁) :
    s / (32 * Real.log (2 + s)) ≤ (v z₁ : ℝ) := by
  -- `a_j` and `j₀ = ⌈s/4⌉ - 1` (lines 711, 717)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j : ℕ => ((A ∩ {u | zdNorm (u - x) ≤ (j : ℝ)}).ncard : ℝ) := ⟨_, rfl⟩
  have haj : ∀ j : ℕ, a j = ((A ∩ {u | zdNorm (u - x) ≤ j}).ncard : ℝ) := fun j => by rw [ha]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = ⌈s / 4⌉₊ - 1 := ⟨_, rfl⟩
  have hceil1 : s / 4 ≤ (⌈s / 4⌉₊ : ℝ) := Nat.le_ceil _
  have hceil2 : (⌈s / 4⌉₊ : ℝ) < s / 4 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil_pos : 1 ≤ ⌈s / 4⌉₊ := by
    have : (1 : ℝ) ≤ ⌈s / 4⌉₊ := by linarith
    exact_mod_cast this
  have hj₀R : (j₀ : ℝ) = ⌈s / 4⌉₊ - 1 := by rw [hj₀, Nat.cast_sub hceil_pos]; simp
  have hj₀1 : s / 8 ≤ (j₀ : ℝ) := by rw [hj₀R]; linarith
  have hj₀2 : (j₀ : ℝ) < s / 4 := by rw [hj₀R]; linarith
  have hj₀pos : 1 ≤ j₀ := by
    have : (1 : ℝ) ≤ j₀ := by linarith
    exact_mod_cast this
  -- `a_j ≤ T (a_{j+1} - a_j)` for `j + 1 ≤ j₀` (lines 712-715)
  have hstep : ∀ j < j₀, a j ≤ (v z₁ : ℝ) * (a (j + 1) - a j) := by
    intro j hj
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ j₀ := by exact_mod_cast hj
    rw [haj, haj]
    refine count_step hagg h₀ x j (v z₁) (fun u hu => hσ u ?_) (fun u hu => hTle u ?_)
    · show zdNorm (u - x) < 2 * s
      push_cast at hjR
      linarith
    · linarith
  -- `a_0 = 1` and `T ≥ 1` (line 715)
  have ha0 : a 0 = 1 := by
    rw [haj, closedBall_zero, Set.inter_singleton_of_mem hxA, Set.ncard_singleton, Nat.cast_one]
  have hT1 : (1 : ℝ) ≤ v z₁ := by
    have h := hstep 0 hj₀pos
    rw [ha0] at h
    have hTpos : (0 : ℝ) < v z₁ := by
      by_contra hT0
      have : (v z₁ : ℝ) = 0 := le_antisymm (not_lt.1 hT0) (Nat.cast_nonneg _)
      rw [this, zero_mul] at h
      linarith
    have : 0 < v z₁ := by exact_mod_cast hTpos
    exact_mod_cast this
  -- `(1 + 1/T)^j₀ ≤ a_{j₀} ≤ (2 j₀ + 1)²` and `T ≥ s/(32 log(2 + s))` (lines 715-718)
  have hpow := one_add_inv_pow_le a (by linarith) ha0 j₀ hstep
  have hcount : a j₀ ≤ (2 * j₀ + 1) ^ 2 := by
    rw [haj]
    refine le_trans ?_ (ncard_closedBall_le x j₀)
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (finite_closedBall x j₀)
  have hTlow := le_odometerMax (by linarith) hT1 hj₀1 hj₀2 (hpow.trans hcount)
  exact hTlow

/-- Lines 719-721, "for large `s` we have `1 ≤ r₁ ≤ s/4 - 2` and `r₁² > C₀ s`", for
`r₁ = s/(512 C₀ log(2 + s))` (with `L = log(2 + s) ≥ 1`), once `512² C₀³ L² < s` (`eventually_sq_radius`) and
`s ≥ 16`. -/
theorem radius_bounds {C₀ L s r₁ : ℝ} (hC₀ : 1 ≤ C₀) (hL : 1 ≤ L) (hs16 : 16 ≤ s)
    (hsK : 512 ^ 2 * C₀ ^ 3 * L ^ 2 < s) (hr₁ : r₁ = s / (512 * C₀ * L)) :
    0 < r₁ ∧ C₀ * s < r₁ ^ 2 ∧ 1 ≤ r₁ ∧ r₁ ≤ s / 4 - 2 := by
  have hL0 : 0 < L := by linarith
  have hr₁pos : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁sq : C₀ * s < r₁ ^ 2 := by
    rw [hr₁, div_pow, lt_div_iff₀ (by positivity)]
    have e : C₀ * s * (512 * C₀ * L) ^ 2 = s * (512 ^ 2 * C₀ ^ 3 * L ^ 2) := by ring
    rw [e]
    have hs0 : 0 < s := by linarith
    calc s * (512 ^ 2 * C₀ ^ 3 * L ^ 2) < s * s := mul_lt_mul_of_pos_left hsK hs0
      _ = s ^ 2 := by ring
  have hr₁1 : 1 ≤ r₁ := by
    rw [hr₁, le_div_iff₀ (by positivity)]
    have hC3 : C₀ ≤ C₀ ^ 3 := le_self_pow₀ hC₀ (by norm_num)
    have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
    have h1 : 512 * C₀ * L ≤ 512 ^ 2 * C₀ ^ 3 * L ^ 2 := by
      have := mul_le_mul hC3 hL2 hL0.le (by positivity)
      nlinarith
    linarith
  have hr₁2 : r₁ ≤ s / 4 - 2 := by
    have : r₁ ≤ s / 512 := by
      rw [hr₁, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 1 ≤ C₀ * L := by nlinarith
      have hs0 : 0 ≤ s := by linarith
      nlinarith
    linarith
  exact ⟨hr₁pos, hr₁sq, hr₁1, hr₁2⟩

/-- Step 1 (lines 709-729), `eq:ms-rotor-large`: there is an absolute threshold `S₁` such that, for `s ≥ S₁`, `x ∈ A`
and `σ = 0` on `𝔹^∙(x, 2s)`, some site `y` has `|y - x| < 3s/4` and `f(y) > s²/64`.

`T` is the maximum of `m` on `𝔹^∙(x, s/4)`, attained at `z₁` (lines 710, 719); `count_step`, `one_add_inv_pow_le`,
`ncard_closedBall_le` and `le_odometerMax` give `T ≥ s/(32 log(2 + s))` (lines 710-718, `le_odometerMax_of_max`), so
`f(z₁) ≥ 4C₀r₁` with `r₁ = s/(512 C₀ log(2 + s))` (lines 719-720). For large `s`, `1 ≤ r₁ ≤ s/4 - 2` and
`r₁² > C₀ s` (lines 720-721, `radius_bounds`).
`l.ms-growth` with centre `z₁` and radius `r₁` gives `y₁`, `|y₁ - z₁| < r₁ + 1`, `f(y₁) > r₁²/4 > C₀ s/4`
(lines 721-723); with centre `y₁` and radius `s/4` it gives `y` (lines 723-728). Both disks lie in `𝔹^∙(x, 2s)`, where
`σ = 0` (line 729). -/
theorem exists_large_odometer :
    ∃ S₁ : ℝ, 1 ≤ S₁ ∧ ∀ (ρ : Stacks (zd 2)) (σ₀ : (Fin 2 → ℤ) → ℤ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsRotorStack ρ → IsStackAggregate ρ σ₀ A v → (∀ x, 0 ≤ σ₀ x) →
        ∀ x ∈ A, ∀ s : ℝ, S₁ ≤ s → (∀ y ∈ zdBallAt 2 x (2 * s), σ₀ y = 0) →
          ∃ y : Fin 2 → ℤ, zdNorm (y - x) < 3 * s / 4 ∧ s ^ 2 / 64 < (v y : ℝ) / 4 := by
  obtain ⟨C₀, hC₀, hgrowth⟩ := exists_growth_const
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_sq_radius C₀ hC₀)
  refine ⟨max S 16, le_trans (by norm_num) (le_max_right S 16), fun ρ σ₀ A v hρ hagg h₀ x hxA s hs hσ => ?_⟩
  have hs16 : 16 ≤ s := le_trans (le_max_right _ _) hs
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (2 + s) := ⟨_, rfl⟩
  have hsK : 512 ^ 2 * C₀ ^ 3 * L ^ 2 < s := hLdef ▸ hS s (le_trans (le_max_left _ _) hs)
  have hL : 1 ≤ L := hLdef ▸ one_le_log_two_add (by linarith)
  have hL0 : 0 < L := by linarith
  -- `T = m(z₁)`, the maximum of `m` on `𝔹^∙(x, s/4)` (lines 710, 719)
  have hfinQ := PolynomialGrowth.finite_zdBallAt x (s / 4)
  have hxQ : x ∈ hfinQ.toFinset := hfinQ.mem_toFinset.2 (GrowthLemma.mem_zdBallAt_self x (by linarith))
  obtain ⟨z₁, hz₁Q, hz₁max⟩ := hfinQ.toFinset.exists_max_image v ⟨x, hxQ⟩
  have hz₁ : zdNorm (z₁ - x) < s / 4 := hfinQ.mem_toFinset.1 hz₁Q
  have hTle : ∀ u, zdNorm (u - x) < s / 4 → v u ≤ v z₁ := fun u hu => hz₁max u (hfinQ.mem_toFinset.2 hu)
  -- `T ≥ s/(32 log(2 + s))` (lines 710-718)
  have hTlow := le_odometerMax_of_max hagg h₀ hxA hs16 hσ hTle
  rw [← hLdef] at hTlow
  -- `r₁ = s/(512 C₀ log(2 + s))`: `f(z₁) ≥ 4C₀r₁`, and `1 ≤ r₁ ≤ s/4 - 2`, `r₁² > C₀ s` (lines 719-721)
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = s / (512 * C₀ * L) := ⟨_, rfl⟩
  obtain ⟨hr₁pos, hr₁sq, hr₁1, hr₁2⟩ := radius_bounds hC₀ hL hs16 hsK hr₁
  have hfz₁ : C₀ * (3 / 4) * r₁ < (v z₁ : ℝ) / 4 := by
    have e : 4 * C₀ * r₁ = s / (32 * L) / 4 := by
      rw [hr₁]; field_simp; ring
    have h4 : 4 * C₀ * r₁ ≤ (v z₁ : ℝ) / 4 := by rw [e]; linarith
    have : 0 < C₀ * r₁ := by positivity
    linarith
  -- `l.ms-growth` with centre `z₁` and radius `r₁` (lines 721-723)
  obtain ⟨y₁, ⟨-, u, hu, hy₁u⟩, hfy₁⟩ := hgrowth ρ σ₀ A v hρ hagg h₀ z₁ r₁ hr₁1 (fun y hy => hσ y (by
      have h1 : zdNorm (y - z₁) < r₁ := hy
      have := zdNorm_sub_le_add y z₁ x
      show zdNorm (y - x) < 2 * s
      linarith)) hfz₁
  have hy₁z₁ : zdNorm (y₁ - z₁) < r₁ + 1 := by
    have h1 : zdNorm (u - z₁) < r₁ := hu
    have := GrowthLemma.zdNorm_sub_le_of_adj hy₁u z₁
    linarith
  -- `f(y₁) > r₁²/4 > C₀ s/4`, and `l.ms-growth` with centre `y₁` and radius `s/4` (lines 723-728)
  have hfy₁' : C₀ * (3 / 4) * (s / 4) < (v y₁ : ℝ) / 4 := by
    have : 0 < C₀ * s := by positivity
    linarith
  obtain ⟨y, ⟨-, u', hu', hyu'⟩, hfy⟩ := hgrowth ρ σ₀ A v hρ hagg h₀ y₁ (s / 4) (by linarith)
    (fun y hy => hσ y (by
      have h1 : zdNorm (y - y₁) < s / 4 := hy
      have h2 := zdNorm_sub_le_add y y₁ z₁
      have h3 := zdNorm_sub_le_add y z₁ x
      show zdNorm (y - x) < 2 * s
      linarith)) hfy₁'
  have hyy₁ : zdNorm (y - y₁) < s / 4 + 1 := by
    have h1 : zdNorm (u' - y₁) < s / 4 := hu'
    have := GrowthLemma.zdNorm_sub_le_of_adj hyu' y₁
    linarith
  refine ⟨y, ?_, by linarith⟩
  -- `|y - x| < s/2 + r₁ + 2 ≤ 3s/4` (line 726)
  have h2 := zdNorm_sub_le_add y y₁ z₁
  have h3 := zdNorm_sub_le_add y z₁ x
  linarith

end LaplacianGrowth.MultipleSources.RotorDensity
