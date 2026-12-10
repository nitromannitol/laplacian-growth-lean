import LaplacianGrowth.Growth.DivisibleScaling.AbelianBallBoundsCube
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.Thorough

/-!
# `p.abelian-ball-bounds`: the abelian sandpile from a point source lies between two balls

`chapter-divisible-zd-scaling.tex` (book pin `65beea4`), Section `s.abelian-ball-bounds`: the proposition
`p.abelian-ball-bounds` (statement lines 488-497, proof lines 499-632), by the chapter's own proof. Start the abelian
sandpile on `ℤ^d` (`d ≥ 2`) with `n ≥ 1` grains at `0`, let `S_n` be the set of sites that topple, `r = (n/ω_d)^{1/d}` and
`0 < a < d`; then `𝔹^∙_{(2d-1)^{-1/d} r - c} ⊆ S_n ⊆ 𝔹^∙_{a^{-1/d} r + C}` with `c = c(d) > 0` and `C = C(d, a) > 0`.

As in the frozen statement (`Book.Statement.p_abelian_ball_bounds`), `S_n = {x | 0 < zdCnt l x}` for a legal sequence `l`
ending in a stable sandpile, `u = zdCnt l` is the odometer and `σ° = toppleList` the stable sandpile it reaches. The
divisible sandpile from `m δ₀` is `(zd d).divOdometerLim (Pi.single 0 m) v` for a thorough sequence `v`.

`t.divsandcirc` (being proved elsewhere) is the hypothesis `hcirc` of `abelian_ball_bounds`, the body of the frozen
`Book.Statement.t_divsandcirc` copied verbatim; the constant `c` of the proposition is the constant `c` of that theorem
(lines 522-523 and line 607).

Route, in the book's order:
* Lines 506-510: the mass balance `Δu = σ° - nδ₀` (`laplacian_zdCnt`, from `eq:abelian-mass-balance`), `0 ≤ σ°`
  (`toppleList_nonneg_real`) and `σ° ≤ 2d - 1` (`toppleList_le_of_isStable`).
* Step 1 (lines 512-525): `u/(2d-1)` lies in the class `𝓕` of the mass `n/(2d-1)`, so by the least action principle
  (`t.LAP` (i), `Digraph.divOdometerLim_le_of_mem_divF`) the divisible odometer is at most `u/(2d-1)`, and by
  `t.divsandcirc` (i) it is positive on `𝔹^∙_{(2d-1)^{-1/d} r - c}` (`inner_inclusion`); the radius of the mass `m/b` is
  `b^{-1/d}` times the radius of `m` (`pointSourceRadius_div`).
* Step 2 (lines 527-601): the choice of `k` (`exists_k`), the cube count `eq:abelian-cube-count` from
  `l.finite-source-topplings` (i) and the `2dk(2k+1)^{d-1}` internal edges (`cube_count`), and the comparison
  `u^{(k)} ≤ v^{(k)} + C₀` (`AbelianBallBoundsCube.lean`, `cubeAverage_le_add`).
* Step 3 (lines 603-631): `v^{(k)} = 0` and `u ≤ C₁` outside `𝔹^∙_R` (`far_bound`, lines 608-612); a site `x` of `S_n` of
  maximal norm and its neighbour `x ± e_1` of larger norm (`zdNorm_lt_add_single_or_sub_single`, lines 614-616); a
  neighbour where `u` is larger by at least `1` (`exists_adj_succ_le`, lines 616-619); the walk from `x` (`exists_walk`,
  lines 619-621); `u ≥ 1 + j` after `j` steps and the walk reaches `𝔹^∙_R` within `C₁` steps (`walk_le`,
  `walk_reaches_zdBall`, lines 623-625), so `|x| < R + C₁` (`zdNorm_lt_of_walk`, lines 625-628), giving
  `S_n ⊆ 𝔹^∙_{R + C₁}` (`outer_of_far`, `outer_inclusion`).

FILLs (steps the book leaves out): an explicit `k > a/(2(d - a))` for the limit `2dk/(2k+1) → d` (lines 528-529); a thorough
toppling sequence exists (`Digraph.exists_isThorough`), so the divisible sandpile of `t.divsandcirc` can be named;
`|x ± e_1|² = |x|² ± 2x_1 + 1` for the neighbour of larger norm (lines 614-615); each step of the walk of lines 619-621
is possible because the current site has a neighbour where `u` is smaller (at `x` the neighbour outside `S_n`, at a
later site the previous site), and the walk is a sequence `x_0 = x, x_1, …` in which `x_{j+1}` is such a neighbour of
`x_j` whenever `x_j ≠ 0`; while the walk is outside `𝔹^∙_R` it is not at the origin (`R > 0`), and `u(x_j) ≥ 1 + j`,
`|x_0| ≤ |x_j| + j` by induction on `j` (lines 623-627); the first index at which the walk is in `𝔹^∙_R` is `Nat.find`.
-/

namespace LaplacianGrowth.DivisibleScaling

open LaplacianGrowth Digraph

namespace AbelianBall

variable {d : ℕ}

/-! ### The radius -/

/-- Lines 521-522 and 604-606: the radius of the mass `m/b` is `b^{-1/d}` times the radius of the mass `m`:
`((m/b)/ω_d)^{1/d} = b^{-1/d} (m/ω_d)^{1/d}`. -/
theorem pointSourceRadius_div {b : ℝ} (hb : 0 < b) {m : ℝ} (hm : 0 ≤ m) :
    pointSourceRadius d (m / b) = b ^ (-(1 / (d : ℝ))) * pointSourceRadius d m := by
  have hω := GreenContinuum.unitBallVolume_pos d
  unfold pointSourceRadius
  rw [show m / b / unitBallVolume d = b⁻¹ * (m / unitBallVolume d) by ring,
    Real.mul_rpow (inv_nonneg.2 hb.le) (div_nonneg hm hω.le), Real.inv_rpow hb.le, Real.rpow_neg hb.le]

/-! ### The abelian sandpile from `n δ₀` (lines 506-510) -/

/-- Lines 506-510 (`eq:abelian-mass-balance`): `Δu = σ° - nδ₀` for the odometer `u = zdCnt l`. -/
theorem laplacian_zdCnt (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => (zdCnt l y : ℝ)) x =
      ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ : ℝ) -
        (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ) : ℝ) := by
  rw [laplacian_eq_sum_nbrs, height_formula]
  simp only [zdSandpile]
  push_cast
  ring

/-- Line 508: `0 ≤ σ°`. FILL: the book cites mass balance and stability; nonnegativity holds since every toppling
is legal. -/
theorem toppleList_nonneg_real (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (x : Fin d → ℤ) :
    (0 : ℝ) ≤ ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ : ℝ) := by
  have h := Digraph.toppleList_nonneg (zd d) _ l (zdSandpile_single_nonneg n) hl ⟨x, zd_deg_ne_zero hd x⟩
  rw [Pi.zero_apply] at h
  exact_mod_cast h

/-- Line 508: `σ° ≤ 2d - 1` (stability). -/
theorem toppleList_le_of_isStable (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l)) (x : Fin d → ℤ) :
    ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ : ℝ) ≤ 2 * d - 1 := by
  have h : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ < ((2 * d : ℕ) : ℤ) :=
    hst ⟨x, zd_deg_ne_zero hd x⟩
  have h' : (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨x, zd_deg_ne_zero hd x⟩ ≤ 2 * (d : ℤ) - 1 := by
    push_cast at h
    omega
  exact_mod_cast h'

/-! ### Step 1: the inner inclusion (lines 512-525) -/

/-- Step 1 (lines 512-525): `u/(2d-1) ≥ 0` and `(n/(2d-1)) δ₀ + Δ(u/(2d-1)) = σ°/(2d-1) ≤ 1`, so by the least action
principle (`t.LAP` (i)) the odometer of the divisible sandpile from `(n/(2d-1)) δ₀` is at most `u/(2d-1)`; its radius is
`(2d-1)^{-1/d} r`, and by `t.divsandcirc` (i) (the hypothesis `hin`) it is positive on `𝔹^∙_{(2d-1)^{-1/d} r - c}`, hence
so is `u`. -/
theorem inner_inclusion (hd : 2 ≤ d) (c : ℝ) (v : ℕ → (Fin d → ℤ))
    (hin : ∀ m : ℝ, 0 < m →
      zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x})
    (n : ℕ) (hn : 1 ≤ n) (l : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l)) :
    zdBall d ((2 * d - 1 : ℝ) ^ (-(1 / (d : ℝ))) * pointSourceRadius d n - c) ⊆ {x | 0 < zdCnt l x} := by
  have hd1 : 1 ≤ d := by omega
  have hq : (0 : ℝ) < 2 * d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `u/(2d-1) ∈ 𝓕` for the mass `n/(2d-1)` (lines 512-518)
  have hF : (fun y => (zdCnt l y : ℝ) / (2 * d - 1)) ∈ (zd d).divF (Pi.single 0 ((n : ℝ) / (2 * d - 1))) := by
    refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) hq.le, fun x => ?_⟩
    have hlap : (zd d).laplacian (fun y => (zdCnt l y : ℝ) / (2 * d - 1)) x =
        (zd d).laplacian (fun y => (zdCnt l y : ℝ)) x / (2 * d - 1) := by
      unfold Digraph.laplacian
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsrc : (Pi.single 0 ((n : ℝ) / (2 * d - 1)) : (Fin d → ℤ) → ℝ) x =
        (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ) : ℝ) / (2 * d - 1) := by
      by_cases hx : x = 0
      · subst hx
        rw [Pi.single_eq_same, Pi.single_eq_same]
        push_cast
        rfl
      · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx]
        simp
    simp only [Pi.add_apply, Pi.one_apply]
    rw [hlap, laplacian_zdCnt hd1 n l x, hsrc, ← add_div, div_le_one hq]
    have h1 := toppleList_le_of_isStable hd1 n l hst x
    linarith
  intro x hx
  have hr : pointSourceRadius d ((n : ℝ) / (2 * d - 1)) =
      (2 * d - 1 : ℝ) ^ (-(1 / (d : ℝ))) * pointSourceRadius d n := pointSourceRadius_div hq hn'.le
  -- the divisible odometer is positive at `x` (lines 523-524) and at most `u(x)/(2d-1)` (lines 519-521)
  have h1 : 0 < (zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / (2 * d - 1))) v x :=
    hin _ (div_pos hn' hq) (by rw [hr]; exact hx)
  have h2 := (zd d).divOdometerLim_le_of_mem_divF (fun y => by rw [zd_deg]; omega) _ _ hF v x
  have h3 : 0 < (zdCnt l x : ℝ) / (2 * d - 1) := ENNReal.ofReal_pos.1 (lt_of_lt_of_le h1 h2)
  have h4 : (0 : ℝ) < zdCnt l x := by
    have := mul_pos h3 hq
    rwa [div_mul_cancel₀ _ hq.ne'] at this
  exact_mod_cast h4

/-! ### Step 2: the choice of `k` and the cube count (lines 527-548) -/

/-- Lines 528-529: an integer `k ≥ 1` with `2dk/(2k+1) ≥ a`, which exists because `2dk/(2k+1) → d > a`; FILL: any
integer `k > a/(2(d - a))` will do. -/
theorem exists_k {a : ℝ} (had : a < d) : ∃ k : ℕ, 1 ≤ k ∧ a ≤ 2 * d * k / (2 * k + 1 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (a / (2 * (d - a)))
  have hda : 0 < (d : ℝ) - a := by linarith
  have hk' := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (d - a))).1 hk
  refine ⟨k + 1, by omega, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- `eq:abelian-cube-count` (lines 540-548): if `𝒬(x, k) ⊆ S_n`, then `l.finite-source-topplings` (i) at the end of the
stabilization and the `2dk(2k+1)^{d-1}` internal edges of the cube (lines 540-541) give
`σ°^{(k)}(x) ≥ 2dk(2k+1)^{d-1}/(2k+1)^d = 2dk/(2k+1)`. -/
theorem cube_count (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) (k : ℕ) (x : Fin d → ℤ)
    (hx : ∀ y ∈ zdCube d x k, (0 : ℝ) < zdCnt l y) :
    2 * d * k / (2 * k + 1 : ℝ) ≤
      cubeAverage k (fun y => ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨y, zd_deg_ne_zero hd y⟩ : ℝ))
        x := by
  have hA : ∀ y ∈ zdCube d x k, 0 < zdCnt l y := fun y hy => by exact_mod_cast hx y hy
  have h1 := edge_count_le hd _ (zdSandpile_single_nonneg n) (zdCube d x k) l hl hA
  have h2 := card_internal_edges_zdCube x k
  have h3 : ((2 * d * k * (2 * k + 1) ^ (d - 1) : ℕ) : ℝ) ≤
      ∑ y ∈ zdCube d x k, ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨y, zd_deg_ne_zero hd y⟩ : ℝ) := by
    have : ((2 * d * k * (2 * k + 1) ^ (d - 1) : ℕ) : ℤ) ≤
        ∑ y ∈ zdCube d x k, (zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨y, zd_deg_ne_zero hd y⟩ :=
      le_trans (by exact_mod_cast h2.le) h1
    exact_mod_cast this
  unfold cubeAverage
  rw [le_div_iff₀ (cube_card_pos k)]
  have hpow : (2 * k + 1 : ℝ) ^ d = (2 * k + 1) * (2 * k + 1) ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  push_cast at h3
  exact h3

/-! ### Step 3: the outer inclusion (lines 603-631) -/

/-- Lines 608-612: if `v` vanishes outside `𝔹^∙_ρ`, then `v^{(k)}(x) = 0` for `|x| ≥ R = ρ + √d k` (every site of
`𝒬(x, k)` lies within distance `√d k` of `x`), and since `u ≥ 0`,
`u(x) ≤ (2k+1)^d u^{(k)}(x) ≤ (2k+1)^d C₀ = C₁` by Step 2. -/
theorem far_bound (k : ℕ) {u v : (Fin d → ℤ) → ℝ} (hu : 0 ≤ u) {C₀ ρ : ℝ}
    (hcmp : ∀ x, cubeAverage k u x ≤ cubeAverage k v x + C₀) (hvzero : ∀ y, ρ ≤ zdNorm y → v y = 0)
    (x : Fin d → ℤ) (hx : ρ + Real.sqrt d * k ≤ zdNorm x) : u x ≤ (2 * k + 1 : ℝ) ^ d * C₀ := by
  have hv0 : cubeAverage k v x ≤ 0 := by
    refine cubeAverage_le_of_forall k x fun y hy => ?_
    have h1 := zdNorm_le_add_zdNorm_sub x y
    have h2 := zdNorm_sub_le_of_mem_zdCube hy
    rw [hvzero y (by linarith)]
  have h1 := le_mul_cubeAverage k hu x
  have h2 := hcmp x
  calc u x ≤ (2 * k + 1 : ℝ) ^ d * cubeAverage k u x := h1
    _ ≤ (2 * k + 1 : ℝ) ^ d * C₀ := mul_le_mul_of_nonneg_left (by linarith) (cube_card_pos k).le

/-- Lines 616-619: at a site `z ≠ 0`, `Δu(z) = σ°(z) ≥ 0` by `eq:abelian-mass-balance`, so if `u` is smaller at a
neighbour of `z` than at `z`, then `u` is larger at another neighbour, and so at least `u(z) + 1` there, because `u` is
integer-valued. -/
theorem exists_adj_succ_le (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) {z : Fin d → ℤ} (hz : z ≠ 0)
    (hlow : ∃ w, (zd d).Adj z w ∧ zdCnt l w < zdCnt l z) :
    ∃ z', (zd d).Adj z z' ∧ zdCnt l z + 1 ≤ zdCnt l z' := by
  obtain ⟨w, hw, hlt⟩ := hlow
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h0 : 0 ≤ (zd d).laplacian (fun y => (zdCnt l y : ℝ)) z := by
    rw [laplacian_zdCnt hd n l z, Pi.single_eq_of_ne hz]
    simpa using toppleList_nonneg_real hd n l hl z
  rw [laplacian_eq_sum_nbrs] at h0
  have hsum : ∑ y ∈ zdNbrs d z, ((zdCnt l y : ℝ) - zdCnt l z) < ∑ y ∈ zdNbrs d z, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun y hy => ?_) ⟨w, mem_zdNbrs.2 hw, ?_⟩
    · have h := hcon y (mem_zdNbrs.1 hy)
      have h' : zdCnt l y ≤ zdCnt l z := by omega
      have : (zdCnt l y : ℝ) ≤ zdCnt l z := by exact_mod_cast h'
      linarith
    · have : (zdCnt l w : ℝ) < zdCnt l z := by exact_mod_cast hlt
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, zd_card_nbrs, Finset.sum_const_zero, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

/-- Lines 619-621: the walk from `x`: walk from `x` to a neighbour where `u` is larger by at least `1`, and repeat as
long as the current site is not the origin. Here `hstep` is the sentence of lines 617-619, and the walk is a sequence
`x_0 = x, x_1, …` in which `x_{j+1}` is a neighbour of `x_j` with `u(x_{j+1}) ≥ u(x_j) + 1` whenever `x_j ≠ 0`. FILL
(the book does not say why each step is possible): the current site has a neighbour where `u` is smaller, at `x` by
`hx` and at a later site because the previous site is such a neighbour. -/
theorem exists_walk (u : (Fin d → ℤ) → ℕ)
    (hstep : ∀ z, z ≠ 0 → (∃ w, (zd d).Adj z w ∧ u w < u z) → ∃ z', (zd d).Adj z z' ∧ u z + 1 ≤ u z')
    (x : Fin d → ℤ) (hx : ∃ w, (zd d).Adj x w ∧ u w < u x) :
    ∃ p : ℕ → Fin d → ℤ, p 0 = x ∧
      ∀ j, p j ≠ 0 → (zd d).Adj (p j) (p (j + 1)) ∧ u (p j) + 1 ≤ u (p (j + 1)) := by
  -- one step, from a site that has a neighbour where `u` is smaller
  have hnext : ∀ z : {z : Fin d → ℤ // ∃ w, (zd d).Adj z w ∧ u w < u z},
      ∃ z' : {z : Fin d → ℤ // ∃ w, (zd d).Adj z w ∧ u w < u z},
        z.1 ≠ 0 → (zd d).Adj z.1 z'.1 ∧ u z.1 + 1 ≤ u z'.1 := by
    intro z
    by_cases hz : z.1 = 0
    · exact ⟨z, fun h => absurd hz h⟩
    · obtain ⟨z', hadj, hle⟩ := hstep z.1 hz z.2
      exact ⟨⟨z', z.1, (zd_isSymmetric d z.1 z').1 hadj, by omega⟩, fun _ => ⟨hadj, hle⟩⟩
  choose next hnext using hnext
  refine ⟨fun j => (next^[j] ⟨x, hx⟩).1, rfl, fun j hj => ?_⟩
  have h := hnext (next^[j] ⟨x, hx⟩) hj
  rw [← Function.iterate_succ_apply' next j] at h
  exact h

/-- Lines 623-624: "the value of `u` is at least `1` at `x` and increases by at least `1` at each step": if the sites
`x_0, …, x_{j-1}` of the walk lie outside `𝔹^∙_R`, then `u(x_j) ≥ 1 + j`. FILL: none of these sites is the origin
(`R > 0`), so the walk has made `j` steps, and the bound is an induction on `j`; each step changes the norm by at most
`1`, so also `|x_0| ≤ |x_j| + j` (used for the display of lines 626-628). -/
theorem walk_le (u : (Fin d → ℤ) → ℕ) {R : ℝ} (hR : 0 < R) (p : ℕ → Fin d → ℤ)
    (hp : ∀ j, p j ≠ 0 → (zd d).Adj (p j) (p (j + 1)) ∧ u (p j) + 1 ≤ u (p (j + 1))) (h1 : 1 ≤ u (p 0))
    (j : ℕ) (hout : ∀ i < j, R ≤ zdNorm (p i)) : 1 + j ≤ u (p j) ∧ zdNorm (p 0) ≤ zdNorm (p j) + j := by
  induction j with
  | zero => exact ⟨by omega, by simp⟩
  | succ j ih =>
    obtain ⟨h2, h3⟩ := ih fun i hi => hout i (by omega)
    have hj0 : p j ≠ 0 := by
      intro h
      have := hout j (by omega)
      rw [h, zdNorm_zero'] at this
      linarith
    obtain ⟨hadj, hle⟩ := hp j hj0
    have := DiscreteHarnack.zdNorm_le_of_adj ((zd_isSymmetric d _ _).1 hadj)
    refine ⟨by omega, ?_⟩
    push_cast
    linarith

/-- Lines 623-625: `u ≥ 1` at `x` and `u` increases by at least `1` at each step (`walk_le`), while `u ≤ C₁` outside
`𝔹^∙_R`, so the walk reaches `𝔹^∙_R` within `C₁` steps: there is `m ≤ C₁` with `x_m ∈ 𝔹^∙_R` and `x_0, …, x_{m-1}`
outside `𝔹^∙_R`. FILL: `m` is the first index at which the walk is in `𝔹^∙_R` (`Nat.find`). -/
theorem walk_reaches_zdBall (u : (Fin d → ℤ) → ℕ) {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 0 ≤ C₁)
    (hfar : ∀ y, R ≤ zdNorm y → (u y : ℝ) ≤ C₁) (p : ℕ → Fin d → ℤ)
    (hp : ∀ j, p j ≠ 0 → (zd d).Adj (p j) (p (j + 1)) ∧ u (p j) + 1 ≤ u (p (j + 1))) (h1 : 1 ≤ u (p 0)) :
    ∃ m : ℕ, (m : ℝ) ≤ C₁ ∧ zdNorm (p m) < R ∧ ∀ i < m, R ≤ zdNorm (p i) := by
  classical
  -- if `x_0, …, x_j` lie outside `𝔹^∙_R`, then `1 + j ≤ u(x_j) ≤ C₁`
  have hcount : ∀ j, (∀ i ≤ j, R ≤ zdNorm (p i)) → (j : ℝ) + 1 ≤ C₁ := by
    intro j hj
    have h2 : ((1 + j : ℕ) : ℝ) ≤ u (p j) := by
      exact_mod_cast (walk_le u hR p hp h1 j fun i hi => hj i hi.le).1
    have h3 := hfar (p j) (hj j le_rfl)
    push_cast at h2
    linarith
  -- so the walk reaches `𝔹^∙_R`
  have hex : ∃ m, zdNorm (p m) < R := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h2 := hcount ⌊C₁⌋₊ fun i _ => hcon i
    have h3 := Nat.lt_floor_add_one C₁
    linarith
  obtain ⟨m, hm, hmin⟩ : ∃ m, zdNorm (p m) < R ∧ ∀ i < m, R ≤ zdNorm (p i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.1 (Nat.find_min hex hi)⟩
  refine ⟨m, ?_, hm, hmin⟩
  -- within `C₁` steps
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]
    simpa using hC₁
  · have h2 := hcount (m - 1) fun i hi => hmin i (by omega)
    have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
      rw [Nat.cast_sub hpos]
      simp
    linarith

/-- Lines 623-628: the walk reaches `𝔹^∙_R` within `C₁` steps (`walk_reaches_zdBall`), so
`|x| < R + C₁`. FILL: `|x| ≤ |x_m| + m` after `m` steps (`walk_le`). -/
theorem zdNorm_lt_of_walk (u : (Fin d → ℤ) → ℕ) {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 0 ≤ C₁)
    (hfar : ∀ y, R ≤ zdNorm y → (u y : ℝ) ≤ C₁) (p : ℕ → Fin d → ℤ)
    (hp : ∀ j, p j ≠ 0 → (zd d).Adj (p j) (p (j + 1)) ∧ u (p j) + 1 ≤ u (p (j + 1))) (h1 : 1 ≤ u (p 0)) :
    zdNorm (p 0) < R + C₁ := by
  obtain ⟨m, hmC, hmR, hout⟩ := walk_reaches_zdBall u hR hC₁ hfar p hp h1
  have := (walk_le u hR p hp h1 m hout).2
  linarith

/-- Lines 614-628: if `u ≤ C₁` outside `𝔹^∙_R` (lines 611-612), then `S_n ⊆ 𝔹^∙_{R + C₁}`. Let `x` be a site of `S_n` of
maximal Euclidean norm (line 614); one of the neighbours `x ± e_1` has larger norm, so it lies outside `S_n`, and `u`
vanishes there (lines 614-616); the walk from `x` (lines 616-621) reaches `𝔹^∙_R` within `C₁` steps, so `|x| < R + C₁`
(lines 623-628). FILL: `S_n` is finite (the sites of `l`), and if it is empty there is nothing to prove. -/
theorem outer_of_far (hd : 1 ≤ d) (n : ℕ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l) {R C₁ : ℝ} (hR : 0 < R) (hC₁ : 0 ≤ C₁)
    (hfar : ∀ y, R ≤ zdNorm y → (zdCnt l y : ℝ) ≤ C₁) : {x | 0 < zdCnt l x} ⊆ zdBall d (R + C₁) := by
  intro x hx
  have hxS : x ∈ (l.map Subtype.val).toFinset := List.mem_toFinset.2 ((zdCnt_pos_iff l x).1 hx)
  -- a site `x₀` of `S_n` of maximal Euclidean norm (line 614)
  obtain ⟨x₀, hx₀S, hmax⟩ := (l.map Subtype.val).toFinset.exists_max_image zdNorm ⟨x, hxS⟩
  -- one of the neighbours `x₀ ± e_1` has larger norm, so it lies outside `S_n`, and `u` vanishes there (lines 614-616)
  obtain ⟨y, hadj, hy⟩ : ∃ y, (zd d).Adj x₀ y ∧ zdNorm x₀ < zdNorm y := by
    rcases zdNorm_lt_add_single_or_sub_single hd x₀ with h | h
    · exact ⟨_, PolynomialGrowth.adj_add_single x₀ _, h⟩
    · exact ⟨_, adj_sub_single x₀ _, h⟩
  have hyS : y ∉ (l.map Subtype.val).toFinset := fun h => absurd (hmax y h) (not_le.2 hy)
  have hy0 : zdCnt l y = 0 := (zdCnt_eq_zero_iff l y).2 fun h => hyS (List.mem_toFinset.2 h)
  have hx₀pos : 0 < zdCnt l x₀ := (zdCnt_pos_iff l x₀).2 (List.mem_toFinset.1 hx₀S)
  -- the walk from `x₀` (lines 616-621)
  obtain ⟨p, hp0, hp⟩ := exists_walk (zdCnt l) (fun z hz hlow => exists_adj_succ_le hd n l hl hz hlow) x₀
    ⟨y, hadj, by omega⟩
  -- `u(x₀) ≥ 1`, and the walk reaches `𝔹^∙_R` within `C₁` steps, so `|x₀| < R + C₁` (lines 623-628)
  have key := zdNorm_lt_of_walk (zdCnt l) hR hC₁ hfar p hp (by rw [hp0]; exact hx₀pos)
  rw [hp0] at key
  exact lt_of_le_of_lt (hmax x hxS) key

/-- Steps 2 and 3 (lines 561-631): with `v = a u_∞` for the divisible sandpile from `(n/a) δ₀` (lines 561-563), whose
final mass is at most `1` and which vanishes outside `𝔹^∙_{a^{-1/d} r + c}` by `t.divsandcirc` (i) (lines 604-608), and
`R = a^{-1/d} r + c + √d k`, `C₁ = (2k+1)^d C₀` (lines 608-609), `C₀ = (2d)^{2dk} - 1` (line 586):
`S_n ⊆ 𝔹^∙_{a^{-1/d} r + C}` with `C = c + √d k + C₁` (lines 626-628). -/
theorem outer_inclusion (hd : 2 ≤ d) (c : ℝ) (v : ℕ → (Fin d → ℤ))
    (hdiv : ∀ m : ℝ, 0 < m →
      (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
        0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
      {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
      {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c))
    (hc : 0 < c) {a : ℝ} (ha : 0 < a) {k : ℕ} (hka : a ≤ 2 * d * k / (2 * k + 1 : ℝ))
    (n : ℕ) (hn : 1 ≤ n) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l)) :
    {x | 0 < zdCnt l x} ⊆ zdBall d (a ^ (-(1 / (d : ℝ))) * pointSourceRadius d n +
      (c + Real.sqrt d * k + (2 * k + 1 : ℝ) ^ d * ((2 * d : ℝ) ^ (2 * d * k) - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (0 : ℝ) < n / a := div_pos hn' ha
  obtain ⟨hfin, hpos, hball⟩ := hdiv _ hm
  -- `v = a u_∞` for the mass `n/a`: `v ≥ 0` and `Δv ≤ a - nδ₀` (lines 561-563)
  have hV0 : 0 ≤ (fun x => a * ((zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v x).toReal) :=
    fun x => mul_nonneg ha.le ENNReal.toReal_nonneg
  have hΔV : ∀ x, (zd d).laplacian (fun x => a * ((zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v x).toReal) x ≤
      a - (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ) : ℝ) := by
    intro x
    have h1 := (hfin x).2.2
    unfold Digraph.divFinal at h1
    rw [Pi.add_apply] at h1
    have hlap : (zd d).laplacian (fun x => a * ((zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v x).toReal) x =
        a * (zd d).laplacian (fun y => ((zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v y).toReal) x := by
      simp only [Digraph.laplacian, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsrc : a * (Pi.single 0 ((n : ℝ) / a) : (Fin d → ℤ) → ℝ) x = (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ) : ℝ) := by
      by_cases hx : x = 0
      · subst hx
        rw [Pi.single_eq_same, Pi.single_eq_same]
        push_cast
        field_simp
      · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx]
        simp
    rw [hlap, ← hsrc]
    have := mul_le_mul_of_nonneg_left h1 ha.le
    rw [mul_add, mul_one] at this
    linarith
  -- `v` vanishes outside `𝔹^∙_{a^{-1/d} r + c}` (lines 604-608)
  have hVzero : ∀ y, pointSourceRadius d ((n : ℝ) / a) + c ≤ zdNorm y →
      (fun x => a * ((zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v x).toReal) y = 0 := by
    intro y hy
    have h0 : (zd d).divOdometerLim (Pi.single 0 ((n : ℝ) / a)) v y = 0 := by
      by_contra hne
      have h1 : y ∈ zdBall d (pointSourceRadius d ((n : ℝ) / a) + c) := hball (hpos (pos_iff_ne_zero.2 hne))
      exact absurd h1 (not_lt.2 hy)
    simp [h0]
  -- Step 2 for the abelian sandpile (lines 527-601)
  have hs : 0 ≤ (fun y => (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) y : ℤ) : ℝ)) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp
    · simp [Pi.single_eq_of_ne hy]
  have hA : {x | ∀ y ∈ zdCube d x k, 0 < (fun y => (zdCnt l y : ℝ)) y}.Finite := by
    refine (l.map Subtype.val).toFinset.finite_toSet.subset fun x hx => ?_
    have h : (0 : ℝ) < zdCnt l x := hx x (self_mem_zdCube x k)
    have h' : 0 < zdCnt l x := by exact_mod_cast h
    exact Finset.mem_coe.2 (List.mem_toFinset.2 ((zdCnt_pos_iff l x).1 h'))
  have hcmp := cubeAverage_le_add hd1 k a (u := fun y => (zdCnt l y : ℝ))
    (σ := fun y => ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l ⟨y, zd_deg_ne_zero hd1 y⟩ : ℝ))
    (s := fun y => (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) y : ℤ) : ℝ)) (fun y => Nat.cast_nonneg _)
    (laplacian_zdCnt hd1 n l) (toppleList_le_of_isStable hd1 n l hst) hs hA
    (fun x hx => hka.trans (cube_count hd1 n l hl k x hx)) hV0 hΔV
  -- `u ≤ C₁` outside `𝔹^∙_R`, `R = a^{-1/d} r + c + √d k`, `C₁ = (2k+1)^d C₀` (lines 608-612)
  have hfar : ∀ y, pointSourceRadius d ((n : ℝ) / a) + c + Real.sqrt d * k ≤ zdNorm y →
      (zdCnt l y : ℝ) ≤ (2 * k + 1 : ℝ) ^ d * ((2 * d : ℝ) ^ (2 * d * k) - 1) :=
    fun y hy => far_bound k (fun y => Nat.cast_nonneg _) hcmp hVzero y hy
  have hR : 0 < pointSourceRadius d ((n : ℝ) / a) + c + Real.sqrt d * k := by
    have := pointSourceRadius_pos d hm
    have : 0 ≤ Real.sqrt d * k := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h2d : (1 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hC₁ : 0 ≤ (2 * k + 1 : ℝ) ^ d * ((2 * d : ℝ) ^ (2 * d * k) - 1) :=
    mul_nonneg (cube_card_pos k).le (by linarith [one_le_pow₀ (n := 2 * d * k) h2d])
  -- the outer inclusion (lines 614-631)
  have hout := outer_of_far hd1 n l hl hR hC₁ hfar
  rw [pointSourceRadius_div ha hn'.le] at hout
  intro x hx
  have h := hout hx
  simp only [zdBall, Set.mem_setOf_eq] at h ⊢
  linarith

end AbelianBall

/-- `p.abelian-ball-bounds` (65beea4 line 489, statement lines 488-497, proof lines 499-632): let `d ≥ 2`, start the
abelian sandpile on `ℤ^d` with `n ≥ 1` grains at `0`, let `S_n` be the set of sites that topple when it is stabilized by
legal topplings (`{x | 0 < zdCnt l x}` for every legal `l` ending in a stable sandpile) and `r = (n/ω_d)^{1/d}`. There is
`c = c(d) > 0` (the constant of `t.divsandcirc`), and for every `0 < a < d` a constant `C = C(d, a) > 0`, with
`𝔹^∙_{(2d-1)^{-1/d} r - c} ⊆ S_n ⊆ 𝔹^∙_{a^{-1/d} r + C}`. The hypothesis `hcirc` is the body of the frozen
`Book.Statement.t_divsandcirc` (`t.divsandcirc`, lines 85-111), and the conclusion is the body of the frozen
`Book.Statement.p_abelian_ball_bounds`. Step 1 is `AbelianBall.inner_inclusion`, Steps 2 and 3 are
`AbelianBall.outer_inclusion` with `k` from `AbelianBall.exists_k` and `C = c + √d k + (2k+1)^d ((2d)^{2dk} - 1)`
(lines 626-628). -/
theorem abelian_ball_bounds
    (hcirc :
      ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ m : ℝ, 0 < m → ∀ v : ℕ → (Fin d → ℤ), IsThorough v →
        (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤ ∧
          0 ≤ (zd d).divFinal (Pi.single 0 m) v x ∧ (zd d).divFinal (Pi.single 0 m) v x ≤ 1) ∧
        (zdBall d (pointSourceRadius d m - c) ⊆ {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ∧
          {x | 0 < (zd d).divOdometerLim (Pi.single 0 m) v x} ⊆ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
          {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ zdBall d (pointSourceRadius d m + c)) ∧
        ∀ x ∈ zdBall d (pointSourceRadius d m + c),
          |((zd d).divOdometerLim (Pi.single 0 m) v x).toReal -
              (m * zdGreen d x - m * contGreen d (pointSourceRadius d m • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) +
                (zdNorm x ^ 2 - pointSourceRadius d m ^ 2) / (2 * d) + (if d = 2 then m * potentialKappa else 0))| ≤ C) :
  ∀ d : ℕ, 2 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a < d → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ l : List (zd d).NonSink,
      (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l →
      (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l) →
        zdBall d ((2 * d - 1 : ℝ) ^ (-(1 / (d : ℝ))) * pointSourceRadius d n - c) ⊆ {x | 0 < zdCnt l x} ∧
          {x | 0 < zdCnt l x} ⊆ zdBall d (a ^ (-(1 / (d : ℝ))) * pointSourceRadius d n + C) := by
  intro d hd
  obtain ⟨c, hc, _C, hdiv⟩ := hcirc d hd
  obtain ⟨v, hv⟩ := Digraph.exists_isThorough (V := Fin d → ℤ)
  refine ⟨c, hc, fun a ha had => ?_⟩
  obtain ⟨k, -, hka⟩ := AbelianBall.exists_k had
  have h2d : (1 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hC₁ : 0 ≤ (2 * k + 1 : ℝ) ^ d * ((2 * d : ℝ) ^ (2 * d * k) - 1) :=
    mul_nonneg (AbelianBall.cube_card_pos k).le (by linarith [one_le_pow₀ (n := 2 * d * k) h2d])
  have hk0 : 0 ≤ Real.sqrt d * k := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  refine ⟨c + Real.sqrt d * k + (2 * k + 1 : ℝ) ^ d * ((2 * d : ℝ) ^ (2 * d * k) - 1), by linarith,
    fun n hn l hl hst => ⟨?_, ?_⟩⟩
  · exact AbelianBall.inner_inclusion hd c v (fun m hm => (hdiv m hm v hv).2.1.1) n hn l hst
  · exact AbelianBall.outer_inclusion hd c v
      (fun m hm => ⟨(hdiv m hm v hv).1, (hdiv m hm v hv).2.1.2.1, (hdiv m hm v hv).2.1.2.2⟩) hc ha hka n hn l hl hst

end LaplacianGrowth.DivisibleScaling
