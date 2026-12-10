import LaplacianGrowth.Sandpile.ExercisesGroupDefs
import LaplacianGrowth.Sandpile.ExercisesGroupPivot
import LaplacianGrowth.Sandpile.Nonsingular
import LaplacianGrowth.Sandpile.BurnHeight
import LaplacianGrowth.Sandpile.ResistanceBound
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The sandpile group is isomorphic to the group of harmonic functions modulo `1` that vanish at the sink

Exercise `x.moduloh` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2430-2436), on the route of its solution
(`chapter-solutions.tex`, lines 4021-4052):

* lines 4022-4025, a function that vanishes at the sink is a vector of `(ℝ/ℤ)^{n-1}` indexed by the non-sink vertices,
  and harmonicity modulo `1` is the condition `L' f = 0`: `mem_harmonicModOne_iff_pair`, where `pair x g` is
  `∑_w x(w) g(w)` and `x` runs over the rows of the reduced Laplacian;
* lines 4025-4033, the reduction of `L'` to a diagonal matrix with diagonal entries `q_i ≥ 1` by integer row and column
  operations: `IntegerPivot.exists_reach_diagonal_nonneg` (the pivoting), and `diagonal_ne_zero` with
  `l.lemma:rLap-nonsingular`;
* lines 4035-4036, integer row operations preserve the integer row-span and the condition `L' f = 0`:
  `exists_vecMul_iff`, `pair_mul_row`, `pair_rows_iff`;
* lines 4036-4037, integer column operations induce automorphisms of `ℤ^{n-1}` and of `(ℝ/ℤ)^{n-1}`, a change of
  variables in `f`: `exists_vecMul_iff`, `changeVar`, `changeVar_changeVar`;
* lines 4038-4044, the sandpile group is isomorphic to `ℤ^{n-1}/ℤ^{n-1} diag(q) ≅ ∏ ℤ/q_i ℤ`: `toPiZMod`,
  `mem_ker_toPiZMod`, `toPiZMod_surjective`;
* lines 4045-4051, the group of functions harmonic modulo `1` is isomorphic to `{f : q_i f_i = 0} ≅ ∏ ℤ/q_i ℤ`:
  `harmonicToCircles`, `mem_range_harmonicToCircles`, `piToCircle`, `mem_range_piToCircle`.
-/

namespace LaplacianGrowth.HarmonicModOne

open Digraph Matrix

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The product of an integer row vector `x` with a column vector `g` of `(ℝ/ℤ)^ι`: `∑_i x_i g_i`. For a row `x` of the
reduced Laplacian this is the corresponding entry of `L' g` (`chapter-solutions.tex`, lines 4024-4025). -/
noncomputable def pair (x : ι → ℤ) (g : ι → UnitAddCircle) : UnitAddCircle := ∑ i, x i • g i

theorem pair_zero_right (x : ι → ℤ) : pair x (0 : ι → UnitAddCircle) = 0 := by
  simp [pair]

theorem pair_add_right (x : ι → ℤ) (g g' : ι → UnitAddCircle) : pair x (g + g') = pair x g + pair x g' := by
  simp [pair, smul_add, Finset.sum_add_distrib]

/-- The entry of `(M g)` paired with `y` is `y M` paired with `g`: associativity of the products. -/
theorem pair_vecMul (y : ι → ℤ) (M : Matrix ι ι ℤ) (g : ι → UnitAddCircle) :
    pair (y ᵥ* M) g = pair y (fun k => pair (M k) g) := by
  have h : ∀ j, (y ᵥ* M) j • g j = ∑ k, y k • (M k j • g j) := fun j => by
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, mul_smul]
  unfold pair
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.smul_sum.symm

/-- Row `i` of a product of matrices. -/
theorem mul_row (A B : Matrix ι ι ℤ) (i : ι) : (A * B) i = A i ᵥ* B := rfl

variable [DecidableEq ι]

theorem pair_one_row (g : ι → UnitAddCircle) (i : ι) : pair ((1 : Matrix ι ι ℤ) i) g = g i := by
  unfold pair
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem pair_diagonal_row (d : ι → ℤ) (g : ι → UnitAddCircle) (i : ι) : pair (diagonal d i) g = d i • g i := by
  unfold pair
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The change of variables in `f` induced by integer column operations (`chapter-solutions.tex`, lines 4036-4037):
the column vector `g` of `(ℝ/ℤ)^ι` becomes `U g`. -/
noncomputable def changeVar (U : Matrix ι ι ℤ) : (ι → UnitAddCircle) →+ (ι → UnitAddCircle) where
  toFun g i := pair (U i) g
  map_zero' := funext fun i => pair_zero_right (U i)
  map_add' g g' := funext fun i => pair_add_right (U i) g g'

omit [DecidableEq ι] in
theorem changeVar_apply (U : Matrix ι ι ℤ) (g : ι → UnitAddCircle) (i : ι) : changeVar U g i = pair (U i) g := rfl

omit [DecidableEq ι] in
theorem pair_changeVar (y : ι → ℤ) (Q : Matrix ι ι ℤ) (g : ι → UnitAddCircle) :
    pair y (changeVar Q g) = pair (y ᵥ* Q) g :=
  (pair_vecMul y Q g).symm

/-- The change of variables is an automorphism of `(ℝ/ℤ)^ι` (`chapter-solutions.tex`, lines 4036-4037): the inverse
column operations undo it. -/
theorem changeVar_changeVar {Q U : Matrix ι ι ℤ} (h : Q * U = 1) (g : ι → UnitAddCircle) :
    changeVar Q (changeVar U g) = g := by
  funext i
  rw [changeVar_apply, pair_changeVar, ← mul_row Q U i, h, pair_one_row]

omit [DecidableEq ι] in
/-- Integer row operations preserve the condition `M g = 0` (`chapter-solutions.tex`, lines 4035-4036). -/
theorem pair_mul_row {M : Matrix ι ι ℤ} {g : ι → UnitAddCircle} (h : ∀ v, pair (M v) g = 0) (P : Matrix ι ι ℤ)
    (i : ι) : pair ((P * M) i) g = 0 := by
  rw [mul_row, pair_vecMul, funext h]
  exact pair_zero_right (P i)

/-- With `diag(q) = P M Q`, the condition `M g = 0` is the condition `q_i g'_i = 0` for every `i` on the new variables
`g' = Q⁻¹ g` (`chapter-solutions.tex`, lines 4035-4037 and 4046). -/
theorem pair_rows_iff {M P P' Q U : Matrix ι ι ℤ} {d : ι → ℤ} (hP'P : P' * P = 1) (hQU : Q * U = 1)
    (hD : diagonal d = P * M * Q) (g : ι → UnitAddCircle) :
    (∀ v, pair (M v) g = 0) ↔ ∀ i, d i • changeVar U g i = 0 := by
  have hMQ : ∀ v, pair ((M * Q) v) (changeVar U g) = pair (M v) g := fun v => by
    rw [mul_row, ← pair_changeVar, changeVar_changeVar hQU]
  constructor
  · intro h i
    have h' : ∀ v, pair ((M * Q) v) (changeVar U g) = 0 := fun v => by rw [hMQ v, h v]
    rw [← pair_diagonal_row d (changeVar U g) i, hD, Matrix.mul_assoc]
    exact pair_mul_row h' P i
  · intro h v
    have h' : ∀ i, pair (diagonal d i) (changeVar U g) = 0 := fun i => by rw [pair_diagonal_row, h i]
    have e : P' * diagonal d = M * Q := by
      rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
    rw [← hMQ v, ← e]
    exact pair_mul_row h' P' v

/-- Integer row operations preserve the integer row-span, and integer column operations induce an automorphism of
`ℤ^ι` (`chapter-solutions.tex`, lines 4035-4037): with `diag(q) = P M Q`, the vector `x` is in the row-span of `M`
exactly when `x Q` is in the row-span of `diag(q)`. -/
theorem exists_vecMul_iff {M P P' Q U : Matrix ι ι ℤ} {d : ι → ℤ} (hP'P : P' * P = 1) (hQU : Q * U = 1)
    (hD : diagonal d = P * M * Q) (x : ι → ℤ) :
    (∃ y : ι → ℤ, y ᵥ* M = x) ↔ ∃ c : ι → ℤ, x ᵥ* Q = c ᵥ* diagonal d := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ᵥ* P', ?_⟩
    have e : P' * (P * M * Q) = M * Q := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
    rw [hD, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, e]
  · rintro ⟨c, hc⟩
    refine ⟨c ᵥ* P, ?_⟩
    have hx : x = (x ᵥ* Q) ᵥ* U := by rw [Matrix.vecMul_vecMul, hQU, Matrix.vecMul_one]
    rw [hx, hc, hD, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc, hQU, Matrix.mul_one]

/-- The map `ℤ^ι → ∏ ℤ/q_i ℤ` in the variables changed by the column operations `Q`
(`chapter-solutions.tex`, lines 4038-4044). -/
noncomputable def toPiZMod (Q : Matrix ι ι ℤ) (d : ι → ℤ) : (ι → ℤ) →+ ∀ i, ZMod (d i).natAbs where
  toFun x i := ((Matrix.vecMulLinear Q x i : ℤ) : ZMod (d i).natAbs)
  map_zero' := funext fun i => by
    show (((Matrix.vecMulLinear Q 0) i : ℤ) : ZMod (d i).natAbs) = 0
    rw [map_zero]
    exact Int.cast_zero
  map_add' x y := funext fun i => by
    show (((Matrix.vecMulLinear Q (x + y)) i : ℤ) : ZMod (d i).natAbs) =
      (((Matrix.vecMulLinear Q x) i : ℤ) : ZMod (d i).natAbs) + (((Matrix.vecMulLinear Q y) i : ℤ) : ZMod (d i).natAbs)
    rw [map_add]
    exact Int.cast_add _ _

omit [DecidableEq ι] in
theorem toPiZMod_apply (Q : Matrix ι ι ℤ) (d : ι → ℤ) (x : ι → ℤ) (i : ι) :
    toPiZMod Q d x i = (((x ᵥ* Q) i : ℤ) : ZMod (d i).natAbs) := rfl

/-- The kernel is the row-span of `diag(q)` in the new variables: `ℤ^ι / ℤ^ι diag(q) ≅ ∏ ℤ/q_i ℤ`
(`chapter-solutions.tex`, lines 4040-4043). -/
theorem mem_ker_toPiZMod (Q : Matrix ι ι ℤ) (d : ι → ℤ) (x : ι → ℤ) :
    x ∈ (toPiZMod Q d).ker ↔ ∃ c : ι → ℤ, x ᵥ* Q = c ᵥ* diagonal d := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h' : ∀ i, d i ∣ (x ᵥ* Q) i := fun i => by
      have hi : (((x ᵥ* Q) i : ℤ) : ZMod (d i).natAbs) = 0 := congrFun h i
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
      exact Int.natAbs_dvd.1 hi
    choose c hc using h'
    exact ⟨c, funext fun i => by rw [Matrix.vecMul_diagonal, hc i, mul_comm]⟩
  · rintro ⟨c, hc⟩
    funext i
    rw [toPiZMod_apply, hc, Matrix.vecMul_diagonal]
    show ((c i * d i : ℤ) : ZMod (d i).natAbs) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.2 (dvd_mul_left (d i) (c i))

theorem toPiZMod_surjective {Q U : Matrix ι ι ℤ} (hUQ : U * Q = 1) (d : ι → ℤ) :
    Function.Surjective (toPiZMod Q d) := by
  intro z
  choose c hc using fun i => ZMod.intCast_surjective (z i)
  refine ⟨c ᵥ* U, funext fun i => ?_⟩
  rw [toPiZMod_apply, Matrix.vecMul_vecMul, hUQ, Matrix.vecMul_one]
  exact hc i

/-- By `l.lemma:rLap-nonsingular` every diagonal entry of the reduced matrix is nonzero
(`chapter-solutions.tex`, lines 4030-4032). -/
theorem diagonal_ne_zero {M P Q : Matrix ι ι ℤ} {d : ι → ℤ} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hM : M.det ≠ 0) (hD : diagonal d = P * M * Q) (i : ι) : d i ≠ 0 := by
  have hdet : ∏ j, d j ≠ 0 := by
    have h := congrArg Matrix.det hD
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul] at h
    rw [h]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
  exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)

/-- The elements of `ℝ/ℤ` killed by `n ≥ 1` are the classes of the fractions `j/n`: the image of `ℤ/nℤ`
(`chapter-solutions.tex`, lines 4047-4049). FILL: the solution states the isomorphism `{f ∈ (ℝ/ℤ)^{n-1} : q_i f_i = 0}
≅ ∏ ℤ/q_iℤ` without proof; this is its step, the `q`-torsion of `ℝ/ℤ`. -/
theorem nsmul_eq_zero_iff (n : ℕ) [NeZero n] (t : UnitAddCircle) :
    n • t = 0 ↔ ∃ z : ZMod n, ZMod.toAddCircle z = t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    refine ⟨(m : ZMod n), ?_⟩
    rw [ZMod.toAddCircle_intCast]
    congr 1
    rw [hm]
    field_simp
  · rintro ⟨z, rfl⟩
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨j, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]
    field_simp

/-- The same for a nonzero integer `a`, with `n = |a|`. -/
theorem zsmul_eq_zero_iff (a : ℤ) [NeZero a.natAbs] (t : UnitAddCircle) :
    a • t = 0 ↔ ∃ z : ZMod a.natAbs, ZMod.toAddCircle z = t := by
  rw [← nsmul_eq_zero_iff]
  exact natAbs_nsmul_eq_zero.symm

/-- The map `∏ ℤ/q_i ℤ → (ℝ/ℤ)^ι` that sends `(j_i)` to `(j_i / q_i)` (`chapter-solutions.tex`, lines 4047-4049). -/
noncomputable def piToCircle (a : ι → ℤ) [∀ i, NeZero (a i).natAbs] :
    (∀ i, ZMod (a i).natAbs) →+ (ι → UnitAddCircle) where
  toFun z i := ZMod.toAddCircle (z i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem piToCircle_injective (a : ι → ℤ) [∀ i, NeZero (a i).natAbs] : Function.Injective (piToCircle a) :=
  fun _ _ h => funext fun i => ZMod.toAddCircle_injective _ (congrFun h i)

omit [Fintype ι] [DecidableEq ι] in
/-- The image of `∏ ℤ/q_i ℤ` in `(ℝ/ℤ)^ι` is `{f : q_i f_i = 0 for all i}` (`chapter-solutions.tex`, lines 4047-4049). -/
theorem mem_range_piToCircle (a : ι → ℤ) [∀ i, NeZero (a i).natAbs] (h : ι → UnitAddCircle) :
    h ∈ (piToCircle a).range ↔ ∀ i, a i • h i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact (zsmul_eq_zero_iff (a i) _).2 ⟨z i, rfl⟩
  · intro hh
    choose z hz using fun i => (zsmul_eq_zero_iff (a i) (h i)).1 (hh i)
    exact ⟨z, funext hz⟩

end Lattice

section Graph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [DecidableEq V] in
/-- A function that vanishes at the sink is summed over the non-sink vertices only. -/
theorem sum_nonSink {s : V} (hs : G.IsGlobalSink s) (F : V → UnitAddCircle) (hF : F s = 0) :
    ∑ w : G.NonSink, F w.1 = ∑ w, F w :=
  (Finset.sum_subtype (p := fun w => G.deg w ≠ 0) (Finset.univ.filter fun w => G.deg w ≠ 0) (fun w => by simp)
    F).symm.trans
    (Finset.sum_filter_of_ne fun w _ hw h0 => hw (by rw [eq_of_isSink_of_isGlobalSink G hs h0]; exact hF))

/-- The entry at the non-sink vertex `v` of `L' f` (in the sign of `rLap`), for a function `f` that vanishes at the sink:
`deg(v) f(v) - ∑_w a_{vw} f(w)` (`chapter-solutions.tex`, lines 4022-4025). -/
theorem pair_rLap {s : V} (hs : G.IsGlobalSink s) {f : V → UnitAddCircle} (hf : f s = 0) (v : G.NonSink) :
    pair (G.rLap v) (fun w : G.NonSink => f w.1) = G.deg v.1 • f v.1 - ∑ w, G.adj v.1 w • f w := by
  have hrow : ∀ w : G.NonSink,
      G.rLap v w = (if v.1 = w.1 then (G.deg v.1 : ℤ) else 0) - (G.adj v.1 w.1 : ℤ) := fun _ => rfl
  have h1 : ∑ w : G.NonSink, (if v.1 = w.1 then (G.deg v.1 : ℤ) else 0) • f w.1 = G.deg v.1 • f v.1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      rw [if_neg (fun h => hw (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ v) h
  have h2 : ∑ w : G.NonSink, (G.adj v.1 w.1 : ℤ) • f w.1 = ∑ w, G.adj v.1 w • f w := by
    refine Eq.trans ?_ (sum_nonSink G hs (fun w => G.adj v.1 w • f w) (by simp [hf]))
    exact Finset.sum_congr rfl fun w _ => by simp
  unfold pair
  calc ∑ w : G.NonSink, G.rLap v w • f w.1
      = ∑ w : G.NonSink, ((if v.1 = w.1 then (G.deg v.1 : ℤ) else 0) • f w.1 - (G.adj v.1 w.1 : ℤ) • f w.1) :=
        Finset.sum_congr rfl fun w _ => by rw [hrow w, sub_smul]
    _ = G.deg v.1 • f v.1 - ∑ w, G.adj v.1 w • f w := by rw [Finset.sum_sub_distrib, h1, h2]

/-- Harmonicity modulo `1` of a function that vanishes at the sink is the condition `L' f = 0` on its restriction to the
non-sink vertices (`chapter-solutions.tex`, lines 4022-4025). At a sink both sides of the book's condition are `0`. -/
theorem mem_harmonicModOne_iff_pair {s : V} (hs : G.IsGlobalSink s) (f : V → UnitAddCircle) :
    f ∈ G.harmonicModOne s ↔ f s = 0 ∧ ∀ v : G.NonSink, pair (G.rLap v) (fun w : G.NonSink => f w.1) = 0 := by
  constructor
  · rintro ⟨hf0, hf⟩
    exact ⟨hf0, fun v => by rw [pair_rLap G hs hf0, hf v.1, sub_self]⟩
  · rintro ⟨hf0, hf⟩
    refine ⟨hf0, fun v => ?_⟩
    by_cases hv : G.deg v = 0
    · rw [hv, zero_smul]
      exact (Finset.sum_eq_zero fun w _ => by rw [adj_eq_zero_of_deg_eq_zero G hv, zero_smul]).symm
    · have h := hf ⟨v, hv⟩
      rw [pair_rLap G hs hf0] at h
      exact sub_eq_zero.1 h

/-- The restriction of a function on the vertices to the non-sink vertices (`chapter-solutions.tex`, lines 4022-4024). -/
def restrictNonSink : (V → UnitAddCircle) →+ (G.NonSink → UnitAddCircle) where
  toFun f w := f w.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A function harmonic modulo `1` that vanishes at the sink, restricted to the non-sink vertices and written in the new
variables of the column operations (`chapter-solutions.tex`, lines 4022-4024 and 4036-4037). -/
noncomputable def harmonicToCircles (s : V) (U : Matrix G.NonSink G.NonSink ℤ) :
    G.harmonicModOne s →+ (G.NonSink → UnitAddCircle) :=
  (changeVar U).comp ((restrictNonSink G).comp (G.harmonicModOne s).subtype)

theorem harmonicToCircles_apply (s : V) (U : Matrix G.NonSink G.NonSink ℤ) (f : G.harmonicModOne s) :
    harmonicToCircles G s U f = changeVar U (fun w : G.NonSink => f.1 w.1) := rfl

/-- A function that vanishes at the sink is determined by its values at the non-sink vertices, and the change of
variables is injective. -/
theorem harmonicToCircles_injective {s : V} (hs : G.IsGlobalSink s) {Q U : Matrix G.NonSink G.NonSink ℤ}
    (hQU : Q * U = 1) : Function.Injective (harmonicToCircles G s U) := by
  intro f f' h
  rw [harmonicToCircles_apply, harmonicToCircles_apply] at h
  have h' : (fun w : G.NonSink => f.1 w.1) = fun w : G.NonSink => f'.1 w.1 := by
    rw [← changeVar_changeVar hQU (fun w : G.NonSink => f.1 w.1), h, changeVar_changeVar hQU]
  apply Subtype.ext
  funext v
  by_cases hv : G.deg v = 0
  · rw [eq_of_isSink_of_isGlobalSink G hs hv, ((mem_harmonicModOne G).1 f.2).1,
      ((mem_harmonicModOne G).1 f'.2).1]
  · exact congrFun h' ⟨v, hv⟩

/-- The group of functions harmonic modulo `1` that vanish at the sink is carried onto `{h : q_i h_i = 0 for all i}`
(`chapter-solutions.tex`, lines 4045-4047), when `diag(q) = P L' Q`. -/
theorem mem_range_harmonicToCircles {s : V} (hs : G.IsGlobalSink s) {P P' Q U : Matrix G.NonSink G.NonSink ℤ}
    {d : G.NonSink → ℤ} (hP'P : P' * P = 1) (hQU : Q * U = 1) (hUQ : U * Q = 1)
    (hD : diagonal d = P * G.rLap * Q) (h : G.NonSink → UnitAddCircle) :
    h ∈ (harmonicToCircles G s U).range ↔ ∀ i, d i • h i = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [harmonicToCircles_apply]
    exact (pair_rows_iff hP'P hQU hD _).1 ((mem_harmonicModOne_iff_pair G hs f.1).1 f.2).2
  · intro hh
    have hsymm : changeVar U (changeVar Q h) = h := changeVar_changeVar hUQ h
    have key : ∀ v, pair (G.rLap v) (changeVar Q h) = 0 :=
      (pair_rows_iff hP'P hQU hD _).2 fun i => by rw [hsymm]; exact hh i
    let f : V → UnitAddCircle := fun v => if hv : G.deg v ≠ 0 then changeVar Q h ⟨v, hv⟩ else 0
    have hfg : (fun w : G.NonSink => f w.1) = changeVar Q h := funext fun w => dif_pos w.2
    have hf : f ∈ G.harmonicModOne s :=
      (mem_harmonicModOne_iff_pair G hs f).2 ⟨dif_neg (not_not.2 hs.1), fun v => by rw [hfg]; exact key v⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    rw [harmonicToCircles_apply]
    show changeVar U (fun w : G.NonSink => f w.1) = h
    rw [hfg]
    exact hsymm

/-- Exercise `x.moduloh` (`chapter-solutions.tex`, lines 4021-4052): on a finite digraph with a global sink, the sandpile
group is isomorphic to the additive group of functions harmonic modulo `1` that vanish at the sink. The proof
identifies both with `∏ ℤ/q_i ℤ`, with `q_i` the diagonal entries of the reduced Laplacian after integer row and column
operations. -/
theorem nonempty_sandpileGroup_addEquiv {s : V} (hs : G.IsGlobalSink s) :
    Nonempty (G.SandpileGroup ≃+ G.harmonicModOne s) := by
  obtain ⟨d, -, P, Q, hP, hQ, hD⟩ := IntegerPivot.exists_reach_diagonal_nonneg G.rLap
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hQU : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
  have hUQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ
  haveI : ∀ i, NeZero (d i).natAbs := fun i =>
    ⟨Int.natAbs_ne_zero.2 (diagonal_ne_zero hP hQ (G.rLap_det_ne_zero hs) hD i)⟩
  have hker : (toPiZMod Q d).ker = G.rowLattice := by
    ext x
    rw [mem_ker_toPiZMod, ← exists_vecMul_iff hP'P hQU hD]
    exact Iff.rfl
  have e1 : G.SandpileGroup ≃+ (∀ i, ZMod (d i).natAbs) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (toPiZMod Q d) (toPiZMod_surjective hUQ d))
  have hrange : (piToCircle d).range = (harmonicToCircles G s Q⁻¹).range := by
    ext h
    rw [mem_range_piToCircle, mem_range_harmonicToCircles G hs hP'P hQU hUQ hD]
  exact ⟨e1.trans ((AddMonoidHom.ofInjective (piToCircle_injective d)).trans
    ((AddEquiv.addSubgroupCongr hrange).trans
      (AddMonoidHom.ofInjective (harmonicToCircles_injective G hs hQU)).symm))⟩

end Graph

end LaplacianGrowth.HarmonicModOne
