import LaplacianGrowth.Potential.ExitDistribution

/-!
# Three facts about the killed Green function of `ℤ^d`: monotone in the set, translation invariant, total mass

The killed Green function `𝒢_A(x, y) = (1/2d) ∑_{n ≥ 0} P_x{X_n = y, n < τ_{A^c}}` is the library's `zdKilledGreen` (the book's
`eq:thegreenkernel`, `chapter-discrete-potential-theory.tex` lines 826-835, pin `65beea4`).  The multiple-sources chapter
(`chapter-multiple-sources.tex`, pin `65beea4`) uses three of its properties without proof; all three are FILLs (the book states them as evident).

* (a) `killedGreen_mono`: "domain monotonicity of the killed Green function" (`chapter-multiple-sources.tex` line 841): `A ⊆ A'` gives
  `𝒢_A(x, y) ≤ 𝒢_{A'}(x, y)`, because `τ_{A'^c} ≥ τ_{A^c}` along every path.
* (b) `killedGreen_translate`: translation invariance, used when the value of the killed Green function of a disk at its centre
  (`l.ballgreens`(b)) is applied "in a disk of radius `2C√n` centered at each `y ∈ S_n`" (`chapter-multiple-sources.tex` lines 842-844):
  `𝒢_{A + z}(x + z, y + z) = 𝒢_A(x, y)`.  The form of the translated set is `{w | w - z ∈ A}`, which is the ball `zdBallAt d z r` when `A = zdBall d r`.
  The input is `walkPath_add`: simple random walk from `x + z` is the walk
  from `x` shifted by `z` (the same driver instructions select the same out-edge at every site of `ℤ^d`).
* (c) `tsum_killedGreen`: the normalization `∑_y 𝒢_A(z, y) = (1/2d) E_z[τ_{A^c}]` (swap the two sums, `∑_y P_z{X_n = y, n < τ} = P_z{n < τ}`,
  `∑_n P_z{n < τ} = E_z τ`), used in `chapter-multiple-sources.tex` lines 742-743 (the display `4 ∑_{v ∈ B} 𝒢_B(z, v) = E_z[τ_{∂B}]`, with the citation
  of `eq:thegreenkernel` at line 739) and lines 844-847 (`∑_{y ∈ S_n} φ(y) = ¼ E_z[τ_{∂S_n}]`, "by symmetry and the normalization").
  There the sum is over the first argument of the killed Green function (`φ(y) = 𝒢_{S_n}(y, z)`), and it is turned into the sum over the
  second argument, as exported here, by the symmetry `KilledGreen.killedGreen_symm` (`chapter-discrete-potential-theory.tex` lines 840-841).  For `z ∈ A` the time is `τ_{∂A}` (`tsum_killedGreen_bdry`,
  from `ExitDistribution.hitTime_bdry_eq_compl`), and for finite `A` the sum is the `Finset` sum over `A` (`sum_killedGreen_toReal`,
  `sum_killedGreen_toReal_bdry`), the killed Green function vanishing off `A` (`killedGreen_of_not_mem_right`; book line 837 of
  `chapter-discrete-potential-theory.tex`: "`𝒢_A(x, y) = 0` whenever `x ∉ A` or `y ∉ A`").
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.KilledGreenFacts

open BallExit KilledGreen ExitDistribution

variable {d : ℕ}

/-! ### (a) Domain monotonicity (`chapter-multiple-sources.tex` line 841, FILL) -/

/-- (a, FILL) Domain monotonicity of the killed Green function (`chapter-multiple-sources.tex` line 841): `A ⊆ A'` gives
`𝒢_A(x, y) ≤ 𝒢_{A'}(x, y)`.  Every path with `X_n = y` and `n < τ_{A^c}` has `n < τ_{A'^c}`, since `A'^c ⊆ A^c`. -/
theorem killedGreen_mono {A A' : Set (Fin d → ℤ)} (h : A ⊆ A') (x y : Fin d → ℤ) :
    zdKilledGreen d A x y ≤ zdKilledGreen d A' x y := by
  unfold zdKilledGreen
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun n => measure_mono fun ω hω => ?_)
  exact ⟨hω.1, lt_of_lt_of_le hω.2 (FiniteVolume.hitTime_mono (Set.compl_subset_compl.2 h) _)⟩

/-- (a, FILL) The real-valued form of `killedGreen_mono` for a finite larger set `A'` (where `𝒢_{A'}` is finite, `killedGreen_lt_top`). -/
theorem killedGreen_toReal_mono (hd : 1 ≤ d) {A A' : Set (Fin d → ℤ)} (h : A ⊆ A') (hA' : A'.Finite) (x y : Fin d → ℤ) :
    (zdKilledGreen d A x y).toReal ≤ (zdKilledGreen d A' x y).toReal :=
  ENNReal.toReal_mono (killedGreen_lt_top hd A' hA' x y).ne (killedGreen_mono h x y)

/-! ### (b) Translation invariance (`chapter-multiple-sources.tex` lines 842-844, FILL) -/

/-- The `k`-th neighbour of `y + z` is the `k`-th neighbour of `y`, shifted by `z`. -/
theorem head_add (y z : Fin d → ℤ) (k : Fin (2 * d)) : (zd d).head (y + z) k = (zd d).head y k + z := by
  show (if h : k.val < d then y + z + Pi.single ⟨k.val, h⟩ 1 else y + z - Pi.single ⟨k.val - d, by omega⟩ 1) =
    (if h : k.val < d then y + Pi.single ⟨k.val, h⟩ 1 else y - Pi.single ⟨k.val - d, by omega⟩ 1) + z
  split_ifs
  · abel
  · abel

/-- One step of simple random walk on `ℤ^d` commutes with translation: the out-edge selected by the instruction `u` is the same at `y` and at `y + z`. -/
theorem stepTo_add (y z : Fin d → ℤ) (u : ℝ) : (zd d).stepTo (y + z) u = (zd d).stepTo y u + z := by
  unfold Digraph.stepTo
  by_cases h : 0 < (zd d).deg y
  · have h' : 0 < (zd d).deg (y + z) := h
    rw [dif_pos h', dif_pos h]
    exact head_add y z _
  · rw [dif_neg h, dif_neg (show ¬ 0 < (zd d).deg (y + z) from h)]

/-- (b, FILL) Simple random walk from `x + z` driven by the instructions `ω` is the walk from `x` driven by `ω`, shifted by `z`. -/
theorem walkPath_add (x z : Fin d → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    (zd d).walkPath (x + z) ω n = (zd d).walkPath x ω n + z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (zd d).stepTo ((zd d).walkPath (x + z) ω n) (ω n) = (zd d).stepTo ((zd d).walkPath x ω n) (ω n) + z
    rw [ih, stepTo_add]

/-- The path form of `walkPath_add`. -/
theorem walkPath_add_fun (x z : Fin d → ℤ) (ω : ℕ → ℝ) :
    (zd d).walkPath (x + z) ω = fun n => (zd d).walkPath x ω n + z :=
  funext (walkPath_add x z ω)

/-- The hitting time of the translate `{w | w - z ∈ S}` along the shifted path `p + z` is the hitting time of `S` along `p`. -/
theorem hitTime_translate (S : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) :
    Digraph.hitTime {w | w - z ∈ S} (fun n => p n + z) = Digraph.hitTime S p := by
  unfold Digraph.hitTime
  simp only [Set.mem_setOf_eq, add_sub_cancel_right]

/-- (b, FILL) Translation invariance of the killed Green function (`chapter-multiple-sources.tex` lines 842-844): for the translate
`{w | w - z ∈ A}` of `A` by `z`, `𝒢_{A + z}(x + z, y + z) = 𝒢_A(x, y)`.  (For `A = zdBall d r` the translate is `zdBallAt d z r`.) -/
theorem killedGreen_translate (A : Set (Fin d → ℤ)) (z x y : Fin d → ℤ) :
    zdKilledGreen d {w | w - z ∈ A} (x + z) (y + z) = zdKilledGreen d A x y := by
  unfold zdKilledGreen
  congr 1
  refine tsum_congr fun n => congrArg driverLaw ?_
  ext ω
  have hc : ({w | w - z ∈ A} : Set (Fin d → ℤ))ᶜ = {w | w - z ∈ Aᶜ} := rfl
  simp only [Set.mem_setOf_eq, walkPath_add_fun, hc, hitTime_translate, add_left_inj]

/-! ### (c) The normalization `∑_y 𝒢_A(z, y) = (2d)⁻¹ E_z[τ_{A^c}]` (`chapter-multiple-sources.tex` lines 742-743 and 844-847, FILL) -/

/-- `∑_y P_z{X_n = y, n < τ_{A^c}} = P_z{n < τ_{A^c}}`: the events `{X_n = y} ∩ {n < τ_{A^c}}`, `y ∈ ℤ^d`, partition `{n < τ_{A^c}}`. -/
theorem tsum_kP_eq (A : Set (Fin d → ℤ)) (n : ℕ) (z : Fin d → ℤ) :
    ∑' y, kP d A n z y = driverLaw {ω | (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath z ω)} := by
  unfold kP
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  · intro y y' hyy'
    refine Set.disjoint_left.2 fun ω h h' => hyy' (h.1.symm.trans h'.1)
  · exact fun y => measurableSet_kP A n z y

/-- (c, FILL) The normalization of the killed Green function: `∑_y 𝒢_A(z, y) = (1/2d) E_z[τ_{A^c}]` in `ℝ≥0∞` (`expHitTime Aᶜ z` is `E_z[τ_{A^c}]`).
Swap the two sums, `∑_y P_z{X_n = y, n < τ} = P_z{n < τ}` (`tsum_kP_eq`), and `∑_n P_z{n < τ} = E_z τ` (`KilledGreen.lintegral_enat_eq`).
The sum is over the second argument; the book's sum at lines 844-847 is over the first argument, and the two agree by
`KilledGreen.killedGreen_symm`. -/
theorem tsum_killedGreen (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    ∑' y, zdKilledGreen d A z y = (2 * d : ℝ≥0∞)⁻¹ * (zd d).expHitTime Aᶜ z := by
  simp_rw [zdKilledGreen_eq_tsum]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  congr 1
  simp_rw [tsum_kP_eq]
  exact (lintegral_enat_eq (fun ω => Digraph.hitTime Aᶜ ((zd d).walkPath z ω))
    ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) z))).symm

/-- (c, FILL) For `z ∈ A` the exit time is `τ_{∂A}`: `∑_y 𝒢_A(z, y) = (1/2d) E_z[τ_{∂A}]` (`chapter-multiple-sources.tex` lines 742-743 and 844-847; the book's sum at 844-847 is over the first argument,
turned into this sum over the second argument by `KilledGreen.killedGreen_symm`, `chapter-discrete-potential-theory.tex` lines 840-841),
by `ExitDistribution.hitTime_bdry_eq_compl` (`τ_{∂A} = τ_{A^c}` for walks started in `A`).  No finiteness of `A` is needed for this identity in `ℝ≥0∞`. -/
theorem tsum_killedGreen_bdry (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {z : Fin d → ℤ} (hz : z ∈ A) :
    ∑' y, zdKilledGreen d A z y = (2 * d : ℝ≥0∞)⁻¹ * (zd d).expHitTime ((zd d).outerBoundary A) z := by
  rw [tsum_killedGreen]
  simp only [Digraph.expHitTime, hitTime_bdry_eq_compl hd A hz]

/-! ### The real-valued form for finite `A` -/

/-- The killed Green function vanishes at a second argument outside `A` (`chapter-discrete-potential-theory.tex` line 837: `𝒢_A(x, y) = 0` whenever
`y ∉ A`): `n < τ_{A^c}` forces `X_n ∈ A`, so the event `{X_n = y, n < τ_{A^c}}` is empty for `y ∉ A`.
This is a restatement of what the book calls true "by definition" (line 837), not a FILL for a gap; the library has the same fact for the
first argument (`KilledGreen.killedGreen_of_not_mem`).
(The library had this only inline, via `killedGreen_symm`, in `ExitDistribution.sum_head_killedGreen_eq`.) -/
theorem killedGreen_of_not_mem_right (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) (hy : y ∉ A) : zdKilledGreen d A x y = 0 := by
  unfold zdKilledGreen
  have : ∀ n : ℕ, {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} = ∅ := by
    intro n
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hn
    exact Digraph.hitT_le_of_mem Aᶜ _ n (by rw [hn]; exact hy)
  simp [this]

/-- For finite `A`, `∑_y 𝒢_A(z, y)` is the sum over `y ∈ A`. -/
theorem tsum_killedGreen_eq_sum (A : Set (Fin d → ℤ)) (hA : A.Finite) (z : Fin d → ℤ) :
    ∑' y, zdKilledGreen d A z y = ∑ y ∈ hA.toFinset, zdKilledGreen d A z y :=
  tsum_eq_sum fun y hy => killedGreen_of_not_mem_right A z y (by simpa using hy)

/-- For finite `A`, the expected exit time `E_z[τ_{A^c}]` is finite (from the normalization `tsum_killedGreen` and `killedGreen_lt_top`). -/
theorem expHitTime_compl_lt_top (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (z : Fin d → ℤ) :
    (zd d).expHitTime Aᶜ z < ⊤ := by
  have h : (2 * d : ℝ≥0∞)⁻¹ * (zd d).expHitTime Aᶜ z < ⊤ := by
    rw [← tsum_killedGreen, tsum_killedGreen_eq_sum A hA]
    exact ENNReal.sum_lt_top.2 fun y _ => killedGreen_lt_top hd A hA z y
  have hne : (2 * d : ℝ≥0∞)⁻¹ ≠ 0 := by
    refine ENNReal.inv_ne_zero.2 ?_
    exact ENNReal.mul_ne_top (by simp) (by simp)
  by_contra hE
  rw [not_lt, top_le_iff] at hE
  rw [hE, ENNReal.mul_top hne] at h
  exact lt_irrefl _ h

/-- (c, FILL) The normalization in real form, for finite `A` (`chapter-multiple-sources.tex` lines 742-743 and 845-847):
`∑_{y ∈ A} 𝒢_A(z, y) = (2d)⁻¹ E_z[τ_{A^c}]`, with `E_z[τ_{A^c}] = (expHitTime Aᶜ z).toReal`. -/
theorem sum_killedGreen_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (z : Fin d → ℤ) :
    ∑ y ∈ hA.toFinset, (zdKilledGreen d A z y).toReal = (2 * d : ℝ)⁻¹ * ((zd d).expHitTime Aᶜ z).toReal := by
  rw [← ENNReal.toReal_sum fun y _ => (killedGreen_lt_top hd A hA z y).ne, ← tsum_killedGreen_eq_sum A hA z,
    tsum_killedGreen, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp

/-- (c, FILL) The normalization in real form, for finite `A` and `z ∈ A`, with the exit time `τ_{∂A}` of the book:
`∑_{y ∈ A} 𝒢_A(z, y) = (2d)⁻¹ E_z[τ_{∂A}]`. -/
theorem sum_killedGreen_toReal_bdry (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z : Fin d → ℤ} (hz : z ∈ A) :
    ∑ y ∈ hA.toFinset, (zdKilledGreen d A z y).toReal =
      (2 * d : ℝ)⁻¹ * ((zd d).expHitTime ((zd d).outerBoundary A) z).toReal := by
  rw [sum_killedGreen_toReal hd A hA z]
  simp only [Digraph.expHitTime, hitTime_bdry_eq_compl hd A hz]

end LaplacianGrowth.KilledGreenFacts

/-! Moved from `Growth/IDLA/InnerBound.lean` (shared by several modules). -/

namespace LaplacianGrowth.IDLA

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- The second fact of Step 2 (line 366): `f = 0` on `∂B`, and indeed off `B`, since `𝒢_B(y, x) = 0` for `x ∉ B`
(`KilledGreenFacts.killedGreen_of_not_mem_right`). -/
theorem idla_fn_eq_zero_of_notMem {B : Set (Fin d → ℤ)} (hB : B.Finite) (m : ℝ) {x : Fin d → ℤ} (hx : x ∉ B) :
    m * (zdKilledGreen d B 0 x).toReal - ∑ y ∈ hB.toFinset, (zdKilledGreen d B y x).toReal = 0 := by
  simp [KilledGreenFacts.killedGreen_of_not_mem_right B _ x hx]

end

end LaplacianGrowth.IDLA

/-! Moved from `Growth/RotorAggregate/GreenGradBoundFlux.lean` (shared by several modules). -/

namespace LaplacianGrowth.RotorAggregate

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

theorem measurableSet_visitEvent (A : Set (Fin d → ℤ)) (w : Fin d → ℤ) (n : ℕ) :
    MeasurableSet {q : ℕ → Fin d → ℤ | q n = w ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q} := by
  show MeasurableSet ({q : ℕ → Fin d → ℤ | q n = w} ∩ {q | (n : ℕ∞) < Digraph.hitTime Aᶜ q})
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_pi_apply n : Measurable fun q : ℕ → Fin d → ℤ => q n) (measurableSet_singleton w)
  · exact (Digraph.measurable_hitTime Aᶜ) (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet

end

end LaplacianGrowth.RotorAggregate

/-! Moved from `Potential/ExercisesKilledSplit.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesKilledSplit

noncomputable section

open MeasureTheory
open scoped ENNReal
open BallExit KilledGreen ExitDistribution KilledGreenFacts
variable {d : ℕ}

/-- The hitting time of `S` by the path after a time `k < τ_S`: `n < τ_S(p(k + ·))` exactly when `k + n < τ_S(p)`. -/
theorem lt_hitTime_shift {V : Type*} (S : Set V) (p : ℕ → V) (k n : ℕ) (hk : (k : ℕ∞) < Digraph.hitTime S p) :
    (n : ℕ∞) < Digraph.hitTime S (fun j => p (k + j)) ↔ ((k + n : ℕ) : ℕ∞) < Digraph.hitTime S p := by
  rw [RotorAggregate.lt_hitTime_iff, RotorAggregate.lt_hitTime_iff]
  rw [RotorAggregate.lt_hitTime_iff] at hk
  constructor
  · intro h j hj
    by_cases hjk : j ≤ k
    · exact hk j hjk
    · have h1 : p (k + (j - k)) ∉ S := h (j - k) (by omega)
      rwa [show k + (j - k) = j by omega] at h1
  · intro h j hj
    exact h (k + j) (by omega)

end

end LaplacianGrowth.ExercisesKilledSplit

/-! Moved from `Growth/IDLA/InnerBound.lean` (shared by several modules). -/

namespace LaplacianGrowth.IDLA

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- The second fact of Step 2 (lines 360-366): `f(x) = m 𝒢_B(0, x) - ∑_{y ∈ B} 𝒢_B(y, x)` satisfies `Δf = 1 - m δ₀` in
`B`, by the Poisson equation `Δ_x 𝒢_B(y, x) = -δ_y(x)` for `x ∈ B` (`KilledGreen.killedGreen_poisson`, book
`eq:discrete-killed-green-laplacian`) and linearity. -/
theorem laplacian_idla_fn (hd : 1 ≤ d) {B : Set (Fin d → ℤ)} (hB : B.Finite) (m : ℝ) {x : Fin d → ℤ}
    (hx : x ∈ B) :
    (zd d).laplacian (fun w => m * (zdKilledGreen d B 0 w).toReal -
        ∑ y ∈ hB.toFinset, (zdKilledGreen d B y w).toReal) x = 1 - m * (if x = 0 then 1 else 0) := by
  have hlin : (zd d).laplacian (fun w => m * (zdKilledGreen d B 0 w).toReal -
        ∑ y ∈ hB.toFinset, (zdKilledGreen d B y w).toReal) x =
      m * (zd d).laplacian (fun w => (zdKilledGreen d B 0 w).toReal) x -
        ∑ y ∈ hB.toFinset, (zd d).laplacian (fun w => (zdKilledGreen d B y w).toReal) x := by
    unfold Digraph.laplacian
    rw [Finset.mul_sum, Finset.sum_comm (s := hB.toFinset), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [Finset.sum_sub_distrib]
    ring
  have hs : ∑ y ∈ hB.toFinset, (zd d).laplacian (fun w => (zdKilledGreen d B y w).toReal) x = -1 := by
    rw [Finset.sum_congr rfl fun y _ => KilledGreen.killedGreen_poisson hd B hB y x hx, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, if_pos (hB.mem_toFinset.2 hx)]
  rw [hlin, hs, KilledGreen.killedGreen_poisson hd B hB 0 x hx]
  ring

end

end LaplacianGrowth.IDLA
