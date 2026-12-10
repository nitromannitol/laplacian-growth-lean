import LaplacianGrowth.Graph.UndirectedLemmas
import LaplacianGrowth.Graph.MatrixTreeReduce
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# The sign of the reduced Laplacian (`x.reduced-laplacian-positive-definite`)

`chapter-sandpile.tex` (pin `65beea4`), exercise lines 2411-2427, solution `chapter-solutions.tex` lines 3987-4019.

(a) For a finite simple graph `H` and a vertex `s`, let `G = H.toDigraph.deleteOut s`. The solution's steps:

| solution step (lines) | Lean |
|---|---|
| entries of `L'` (3987-3989): `-deg v` on the diagonal, `1` on edges | `rLap_deleteOut_cast` |
| left side as `∑ deg v x(v)² - ∑_{ordered adjacent pairs} x(v) x(w)` over `v, w ≠ s`; adding the sink's terms, which vanish as `x(s) = 0` (3989-3996) | `sum_nonSink_eq_quad` |
| each edge contributes `(x(v) - x(w))²` (3995-3999) | `quad_eq_sum_edges` (Mathlib's `lapMatrix_toLinearMap₂'` is this expansion over ordered pairs; `sum_adj_eq_two_mul_sum_edges` counts each edge twice) |
| the right side vanishes only if `x` is constant on edges, hence constant (connected), hence `0` (3999-4002) | `posDef_rLap_deleteOut` |
| `det(-L') > 0`: positive eigenvalues (4002-4003) | `det_rLap_deleteOut_pos` (Mathlib's `Matrix.PosDef.det_pos` is this step) |

(b) The solution's digraph `exampleDigraph` on `Fin 3` (vertices `v = 0`, `w = 1`, sink `s = 2`): one edge `v → w`, ten
edges `w → v`, one edge `w → s`; the quadratic form at `x = (3, 1, 0)` is `-13`.
-/

namespace LaplacianGrowth.ExercisesDefinite

open LaplacianGrowth Matrix

section PartA

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The integer Laplacian `diag(deg) - A` of `H` as a digraph, read in `ℝ`, is Mathlib's `lapMatrix`. -/
theorem toDigraph_lap_cast (v w : V) : ((H.toDigraph.lap v w : ℤ) : ℝ) = H.lapMatrix ℝ v w := by
  simp only [LaplacianGrowth.Digraph.lap, H.toDigraph_adj, SimpleGraph.toDigraph_deg, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The sink `s` has no out-edge after deleting its out-edges. -/
theorem deleteOut_deg_self (s : V) : (H.toDigraph.deleteOut s).deg s = 0 := by
  show (if s = s then 0 else H.toDigraph.deg s) = 0
  exact if_pos rfl

/-- A non-sink vertex of `H.toDigraph.deleteOut s` is not `s`. -/
theorem nonSink_ne (s : V) (v : (H.toDigraph.deleteOut s).NonSink) : v.1 ≠ s := by
  intro h
  apply v.2
  rw [h]
  exact deleteOut_deg_self H s

/-- A sink of `H.toDigraph.deleteOut s` is `s` or an isolated vertex of `H`. -/
theorem deleteOut_deg_eq_zero {s v : V} (h : (H.toDigraph.deleteOut s).deg v = 0) : v = s ∨ H.degree v = 0 := by
  by_cases hv : v = s
  · exact Or.inl hv
  · right
    have h' : (H.toDigraph.deleteOut s).deg v = H.degree v := by
      show (if v = s then 0 else H.toDigraph.deg v) = H.degree v
      exact if_neg hv
    rw [← h']
    exact h

/-- At an isolated vertex the row and the column of the Laplacian vanish. -/
theorem lapMatrix_eq_zero_of_degree {v : V} (h : H.degree v = 0) (w : V) :
    H.lapMatrix ℝ v w = 0 ∧ H.lapMatrix ℝ w v = 0 := by
  have hn : ∀ u, ¬ H.Adj v u := fun u hu => by
    have h1 := Finset.card_pos.2 ⟨u, (H.mem_neighborFinset v u).2 hu⟩
    rw [H.card_neighborFinset_eq_degree] at h1
    omega
  have hn' : ¬ H.Adj w v := fun hw => hn w hw.symm
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, if_neg (hn w), if_neg hn']
  rcases eq_or_ne v w with rfl | hvw
  · simp [h]
  · simp [hvw, hvw.symm]

/-- Step 1 (solution lines 3988-3990): the entries of the reduced Laplacian of `G = H.toDigraph.deleteOut s` (here
`rLap = -L'`) are those of the Laplacian of `H`: `deg v` on the diagonal, `-1` for an edge, `0` otherwise. -/
theorem rLap_deleteOut_cast (s : V) (v w : (H.toDigraph.deleteOut s).NonSink) :
    (((H.toDigraph.deleteOut s).rLap v w : ℤ) : ℝ) = H.lapMatrix ℝ v.1 w.1 := by
  rw [← toDigraph_lap_cast]
  show ((((H.toDigraph.deleteOut s).lap v.1 w.1 : ℤ)) : ℝ) = _
  rw [LaplacianGrowth.Digraph.deleteOut_lap_of_ne _ (nonSink_ne H s v)]

/-- Step 2 (solution lines 3990-3997): for `x(s) = 0`, the sum `∑_{v,w ≠ s} x(v) (-L'_{vw}) x(w)` over the non-sink
vertices equals the same sum over all of `V` with the Laplacian of `H`, since the added terms (those at `s`, and those at
isolated vertices, where the row and the column vanish) are `0`. -/
theorem sum_nonSink_eq_quad (s : V) (x : V → ℝ) (hx : x s = 0) :
    ∑ v : (H.toDigraph.deleteOut s).NonSink, ∑ w : (H.toDigraph.deleteOut s).NonSink,
        x v.1 * (((H.toDigraph.deleteOut s).rLap v w : ℤ) : ℝ) * x w.1 =
      Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ) x x := by
  have hzero : ∀ v : V, (H.toDigraph.deleteOut s).deg v = 0 → ∀ w : V,
      x v * H.lapMatrix ℝ v w * x w = 0 ∧ x w * H.lapMatrix ℝ w v * x v = 0 := by
    intro v hv w
    rcases deleteOut_deg_eq_zero H hv with rfl | hd
    · simp [hx]
    · obtain ⟨h1, h2⟩ := lapMatrix_eq_zero_of_degree H hd w
      simp [h1, h2]
  have hq : ∀ v w : V, x v • x w • H.lapMatrix ℝ v w = x v * H.lapMatrix ℝ v w * x w := fun v w => by
    simp only [smul_eq_mul]
    ring
  rw [Matrix.toLinearMap₂'_apply]
  simp_rw [hq, rLap_deleteOut_cast]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => (H.toDigraph.deleteOut s).deg u ≠ 0)]
  have hz1 : ∑ i : {u // ¬ ((H.toDigraph.deleteOut s).deg u ≠ 0)}, ∑ w : V, x i.1 * H.lapMatrix ℝ i.1 w * x w = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun w _ => (hzero i.1 (not_not.1 i.2) w).1
  rw [hz1, add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => (H.toDigraph.deleteOut s).deg u ≠ 0)]
  have hz2 : ∑ i : {u // ¬ ((H.toDigraph.deleteOut s).deg u ≠ 0)}, x v.1 * H.lapMatrix ℝ v.1 i.1 * x i.1 = 0 :=
    Finset.sum_eq_zero fun i _ => (hzero i.1 (not_not.1 i.2) v.1).2
  rw [hz2, add_zero]

/-- Each edge is counted twice among the ordered adjacent pairs: `∑_{v ~ w} g({v,w}) = 2 ∑_{e ∈ E} g(e)`. -/
theorem sum_adj_eq_two_mul_sum_edges (g : Sym2 V → ℝ) :
    ∑ i, ∑ j, (if H.Adj i j then g s(i, j) else 0) = 2 * ∑ e ∈ H.edgeFinset, g e := by
  have h1 : ∑ p : V × V, (if H.Adj p.1 p.2 then g s(p.1, p.2) else 0) = ∑ d : H.Dart, g d.edge := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij' (fun p hp => (⟨p, (Finset.mem_filter.1 hp).2⟩ : H.Dart)) (fun d _ => d.toProd)
      (fun _ _ => Finset.mem_univ _) (fun d _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have h2 : ∑ d : H.Dart, g d.edge = 2 * ∑ e ∈ H.edgeFinset, g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := H.edgeFinset) (g := SimpleGraph.Dart.edge)
      (fun d _ => SimpleGraph.mem_edgeFinset.2 d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hc : ∀ d ∈ Finset.univ.filter (fun d : H.Dart => d.edge = e), g d.edge = g e := fun d hd => by
      rw [(Finset.mem_filter.1 hd).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, H.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he),
      nsmul_eq_mul]
    norm_num
  rw [← h2, ← h1]
  exact (Fintype.sum_prod_type (fun p : V × V => if H.Adj p.1 p.2 then g s(p.1, p.2) else 0)).symm

/-- Step 3 (solution lines 3996-4000): the quadratic form of the Laplacian of `H` is `∑_{{v,w} ∈ E} (x(v) - x(w))²`. -/
theorem quad_eq_sum_edges (x : V → ℝ) :
    Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ) x x =
      ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun v w => (x v - x w) ^ 2, fun v w => by ring⟩ e := by
  rw [SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := H) x]
  have h := sum_adj_eq_two_mul_sum_edges H (Sym2.lift ⟨fun v w => (x v - x w) ^ 2, fun v w => by ring⟩)
  simp only [Sym2.lift_mk] at h
  rw [h]
  ring

/-- The identity of (a): `-∑_{v,w ≠ s} x(v) L'_{vw} x(w) = ∑_{{v,w} ∈ E} (x(v) - x(w))²` (with `rLap = -L'`). -/
theorem sum_nonSink_eq_sum_edges (s : V) (x : V → ℝ) (hx : x s = 0) :
    ∑ v : (H.toDigraph.deleteOut s).NonSink, ∑ w : (H.toDigraph.deleteOut s).NonSink,
        x v.1 * (((H.toDigraph.deleteOut s).rLap v w : ℤ) : ℝ) * x w.1 =
      ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun v w => (x v - x w) ^ 2, fun v w => by ring⟩ e :=
  (sum_nonSink_eq_quad H s x hx).trans (quad_eq_sum_edges H x)

/-- `star y ⬝ᵥ (N *ᵥ y)` for an integer matrix `N` read in `ℝ` is the double sum `∑_{v,w} y(v) N_{vw} y(w)`. -/
theorem dotProduct_map_cast {ι : Type*} [Fintype ι] (N : Matrix ι ι ℤ) (y : ι → ℝ) :
    star y ⬝ᵥ (N.map (Int.cast : ℤ → ℝ) *ᵥ y) = ∑ v, ∑ w, y v * (N v w : ℝ) * y w := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

/-- Step 4 (solution lines 4000-4003): on a connected `H`, `-L' = rLap` is positive definite: it is symmetric, and for
`y ≠ 0`, extended by `0` at the sink to `x`, the quadratic form is `∑_{v ~ w} (x(v) - x(w))² / 2 ≥ 0`, and it vanishes
only if `x` is constant along edges, hence constant (`H` connected), hence `0` (as `x(s) = 0`). -/
theorem posDef_rLap_deleteOut (hc : H.Connected) (s : V) :
    ((H.toDigraph.deleteOut s).rLap.map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) fun y hy => ?_
  · rw [star_trivial, Matrix.map_apply, Matrix.map_apply, rLap_deleteOut_cast, rLap_deleteOut_cast]
    exact (H.isSymm_lapMatrix ℝ).apply i.1 j.1
  · let x : V → ℝ := fun v => if h : (H.toDigraph.deleteOut s).deg v ≠ 0 then y ⟨v, h⟩ else 0
    have hxs : x s = 0 := dif_neg (fun h => h (deleteOut_deg_self H s))
    have hxy : ∀ v : (H.toDigraph.deleteOut s).NonSink, x v.1 = y v := fun v => dif_pos v.2
    have hq : star y ⬝ᵥ ((H.toDigraph.deleteOut s).rLap.map (Int.cast : ℤ → ℝ) *ᵥ y) =
        Matrix.toLinearMap₂' ℝ (H.lapMatrix ℝ) x x := by
      rw [← sum_nonSink_eq_quad H s x hxs, dotProduct_map_cast]
      simp only [hxy]
    rw [hq]
    refine lt_of_le_of_ne ?_ fun h0 => hy ?_
    · rw [SimpleGraph.lapMatrix_toLinearMap₂' (R := ℝ) (G := H) x]
      positivity
    · have hall := (H.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable x).1 h0.symm
      funext v
      have hv : y v = 0 := by
        rw [← hxy v, hall v.1 s (hc.preconnected v.1 s), hxs]
      exact hv

/-- Step 5 (solution lines 4003-4004): `det(-L') = det(rLap) > 0`: the determinant of the positive definite real matrix
is the product of its eigenvalues, all positive (`Matrix.PosDef.det_pos`), and it is the integer determinant read in `ℝ`. -/
theorem det_rLap_deleteOut_pos (hc : H.Connected) (s : V) : 0 < (H.toDigraph.deleteOut s).rLap.det := by
  have h := (posDef_rLap_deleteOut H hc s).det_pos
  have hcast : (((H.toDigraph.deleteOut s).rLap.det : ℤ) : ℝ) =
      ((H.toDigraph.deleteOut s).rLap.map (Int.cast : ℤ → ℝ)).det :=
    RingHom.map_det (Int.castRingHom ℝ) (H.toDigraph.deleteOut s).rLap
  rw [← hcast] at h
  exact_mod_cast h

end PartA

section PartB

/-- The digraph of the solution of (b) (lines 4006-4008) on `Fin 3`: `v = 0`, `w = 1`, sink `s = 2`; one edge
`v → w`; out of `w`, ten edges to `v` (indices `0, …, 9`) and one edge to `s` (index `10`). -/
def exampleDigraph : Digraph (Fin 3) where
  deg v := if v = 0 then 1 else if v = 1 then 11 else 0
  head v i := if v = 0 then 1 else if i.1 < 10 then 0 else 2

/-- The function `x` of the solution: `x(v) = 3`, `x(w) = 1`, `x(s) = 0`. -/
def exampleX : Fin 3 → ℤ := ![3, 1, 0]

/-- `s = 2` is a global sink of the example: `v → w → s`. -/
theorem example_isGlobalSink : exampleDigraph.IsGlobalSink 2 := by
  have h01 : exampleDigraph.Adj 0 1 := ⟨⟨0, by decide⟩, by decide⟩
  have h12 : exampleDigraph.Adj 1 2 := ⟨⟨10, by decide⟩, by decide⟩
  refine ⟨(by decide : exampleDigraph.deg 2 = 0), fun v => ?_⟩
  fin_cases v
  · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.single h12)
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.refl

/-- Solution lines 4008-4017: with `-L' = rLap = [[1, -1], [-10, 11]]`, the form `∑_{v,w ≠ s} x(v) (-L'_{vw}) x(w)`
at `x = (3, 1, 0)` is `x(v)² - 11 x(v) x(w) + 11 x(w)² = -13`. -/
theorem example_quad :
    ∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink, exampleX v.1 * exampleDigraph.rLap v w * exampleX w.1 =
      -13 := by
  decide

/-- The same value with the matrix written `-(-rLap)` (the book's `-L'`). -/
theorem example_quad' :
    ∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink,
      exampleX v.1 * (-(-exampleDigraph.rLap)) v w * exampleX w.1 = -13 := by
  decide

/-- The vertex `v = 0` of the example is not a sink. -/
theorem example_deg_zero : exampleDigraph.deg 0 ≠ 0 := by
  decide

/-- `x.reduced-laplacian-positive-definite` (b): the solution's digraph on three vertices and `x = (3, 1, 0)`. The
statement is the Book statement with the book's `L'` (`Statement.reducedLaplacian G`, the abbreviation `-G.rLap`)
written out. -/
theorem x_reduced_laplacian_positive_definite_b :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (s : V), G.IsGlobalSink s ∧
      (∃ x : V → ℝ, x s = 0 ∧
        -∑ v : G.NonSink, ∑ w : G.NonSink, x v.1 * ((-G.rLap) v w : ℝ) * x w.1 < 0) ∧
      ¬ ((-(-G.rLap)).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine ⟨Fin 3, inferInstance, inferInstance, exampleDigraph, 2, example_isGlobalSink,
    ⟨fun v => (exampleX v : ℝ), by beta_reduce; exact_mod_cast (show exampleX 2 = 0 by decide), ?_⟩, ?_⟩
  · have hz : (-∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink,
        exampleX v.1 * (-exampleDigraph.rLap) v w * exampleX w.1 : ℤ) = -13 := by
      decide
    have h : ((-∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink,
        exampleX v.1 * (-exampleDigraph.rLap) v w * exampleX w.1 : ℤ) : ℝ) < 0 := by
      rw [hz]
      norm_num
    beta_reduce
    exact_mod_cast h
  · intro hP
    have hy : (fun v : exampleDigraph.NonSink => (exampleX v.1 : ℝ)) ≠ 0 := by
      intro h
      have h0 : ((exampleX 0 : ℤ) : ℝ) = 0 := congrFun h ⟨0, example_deg_zero⟩
      have h0' : exampleX 0 = 0 := by exact_mod_cast h0
      exact absurd h0' (by decide)
    have hpos := hP.dotProduct_mulVec_pos hy
    rw [dotProduct_map_cast] at hpos
    have hz : (∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink,
        exampleX v.1 * (-(-exampleDigraph.rLap)) v w * exampleX w.1 : ℤ) = -13 :=
      example_quad'
    have h : (0 : ℝ) < ((∑ v : exampleDigraph.NonSink, ∑ w : exampleDigraph.NonSink,
        exampleX v.1 * (-(-exampleDigraph.rLap)) v w * exampleX w.1 : ℤ) : ℝ) := by
      exact_mod_cast hpos
    rw [hz] at h
    norm_num at h

end PartB

end LaplacianGrowth.ExercisesDefinite
