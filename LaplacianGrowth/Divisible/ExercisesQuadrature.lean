import LaplacianGrowth.Divisible.Quadrature
import LaplacianGrowth.Divisible.LeastAction
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The summation identities and the quadrature inequality on graphs

Exercises `x.sum-laplacian-zero` and `x.topplinginv` of `chapter-divisible-sandpile.tex`; the solutions are in
`chapter-solutions.tex`, lines 4439-4463 and 4465-4494 (book pin `65beea4`). The graph is undirected (simple and
symmetric) and locally finite; `Δ` is `Digraph.laplacian`.

* `exQuad_hasSum_laplacian`: `∑_v Δf(v) = 0` for finitely supported `f`, by pairing the two orientations of each edge.
* `exQuad_edge_sum`, `exQuad_sum_parts`: `∑_v Δf(v) h(v) = ∑_{edges} (f(w) - f(v))(h(v) - h(w)) = ∑_v f(v) Δh(v)`
  when `f` or `h` has finite support; both sums have finitely many nonzero terms.
* `exQuad_finsum_divTopple_mul_le`: a toppling at `x` does not increase `⟨σ, h⟩` when `Δh(x) ≤ 0`.
* `exQuad_finsum_divFinal_le`: `⟨σ_∞, h⟩ ≤ ⟨σ, h⟩` when `Δh ≤ 0` on `{u_∞ > 0}`.
-/

open Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### `x.sum-laplacian-zero` -/

/-- Local finiteness (solution lines 4449-4450 and 4459-4461: "only finitely many terms are nonzero because `f` has
finite support and the graph is locally finite"): a finitely supported `u` vanishes off a finite set `F` that contains
the neighbours of the support of `u`, and off `F` the neighbours of a vertex carry no value of `u` either. -/
theorem exQuad_exists_finset (hsymm : G.IsSymmetric) (u : V → ℝ) (hu : (Function.support u).Finite) :
    ∃ F : Finset V, (∀ x, u x ≠ 0 → x ∈ F) ∧ (∀ x, u x ≠ 0 → ∀ y, G.Adj x y → y ∈ F) ∧
      ∀ x, x ∉ F → ∀ i, u (G.head x i) = 0 := by
  refine ⟨hu.toFinset ∪ hu.toFinset.biUnion (fun s => Finset.univ.image (G.head s)),
    fun x hx => ?_, fun x hx y hxy => ?_, fun x hx i => ?_⟩
  · exact Finset.mem_union_left _ (hu.mem_toFinset.2 (Function.mem_support.2 hx))
  · obtain ⟨i, rfl⟩ := hxy
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨x, hu.mem_toFinset.2 (Function.mem_support.2 hx), Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
  · by_contra h0
    obtain ⟨j, hj⟩ := (hsymm x (G.head x i)).1 ⟨i, rfl⟩
    exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨G.head x i, hu.mem_toFinset.2 (Function.mem_support.2 h0),
        Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩⟩))

/-- `x.sum-laplacian-zero` (a) (solution lines 4440-4450): for finitely supported `f`, expanding the Laplacian as a sum
over the oriented edges inside a finite set and pairing the two orientations of each edge (the term `f(w) - f(v)` of
the edge `(v, w)` with the term `f(v) - f(w)` of `(w, v)`) gives `∑_v Δf(v) = 0`. -/
theorem exQuad_finsum_laplacian_eq_zero (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f : V → ℝ)
    (hf : (Function.support f).Finite) : ∑ᶠ x, G.laplacian f x = 0 := by
  classical
  obtain ⟨F, hF1, hF2, hF3⟩ := exQuad_exists_finset G hsymm f hf
  have hf0 : ∀ x, x ∉ F → f x = 0 := fun x hx => by
    by_contra h0
    exact hx (hF1 x h0)
  have hsupp : Function.support (fun x => G.laplacian f x) ⊆ ↑F := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx (by simp [laplacian, hF3 x hxF, hf0 x hxF])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  -- `Δf(x)` as a sum over the oriented edges `(x, y)` with `y ∈ F`
  have hA : ∀ x, G.laplacian f x = ∑ y ∈ F, if G.Adj x y then f y - f x else 0 := by
    intro x
    show ∑ i : Fin (G.deg x), (f (G.head x i) - f x) = ∑ y ∈ F, if G.Adj x y then f y - f x else 0
    refine divHM_sum_head G x (hsimple.2 x) F (fun y => f y - f x) (fun y hxy hyF => ?_)
    by_cases hfx : f x = 0
    · simp [hfx, hf0 y hyF]
    · exact absurd (hF2 x hfx y hxy) hyF
  -- the two orientations of each edge
  have hswap : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f y - f x else 0)
      = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f x - f y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr (hsymm y x) rfl rfl
  have hneg : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f x - f y else 0)
      = -∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f y - f x else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  simp only [hA]
  linarith [hswap, hneg]

/-- `x.sum-laplacian-zero` (a) (solution lines 4440-4450), with the convergence: the family `(Δf(v))_v` has finitely
many nonzero terms, so it is summable, and its sum is `0`. -/
theorem exQuad_hasSum_laplacian (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f : V → ℝ)
    (hf : (Function.support f).Finite) : HasSum (fun v => G.laplacian f v) 0 := by
  have hs : (Function.support fun v => G.laplacian f v).Finite := quad_support_laplacian G hsymm f hf
  have hsum : HasSum (fun v => G.laplacian f v) (∑' v, G.laplacian f v) :=
    (summable_of_hasFiniteSupport hs).hasSum
  rw [tsum_eq_finsum hs, exQuad_finsum_laplacian_eq_zero G hsimple hsymm f hf] at hsum
  exact hsum

omit [DecidableEq V] in
/-- `x.sum-laplacian-zero` (b), finiteness (solution lines 4459-4461): if `f` has finite support, then by local
finiteness `(Δf)(v) h(v)` is nonzero for finitely many `v` only. -/
theorem exQuad_support_laplacian_mul (hsymm : G.IsSymmetric) (f h : V → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun v => G.laplacian f v * h v).Finite := by
  refine (quad_support_laplacian G hsymm f hf).subset fun x hx => ?_
  have hx' : G.laplacian f x * h x ≠ 0 := Function.mem_support.1 hx
  exact Function.mem_support.2 (left_ne_zero_of_mul hx')

omit [DecidableEq V] in
/-- `x.sum-laplacian-zero` (b), finiteness (solution lines 4459-4461): if `f` has finite support, then `f(v) (Δh)(v)`
is nonzero for finitely many `v` only. -/
theorem exQuad_support_mul_laplacian (f h : V → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun v => f v * G.laplacian h v).Finite := by
  refine hf.subset fun x hx => ?_
  have hx' : f x * G.laplacian h x ≠ 0 := Function.mem_support.1 hx
  exact Function.mem_support.2 (left_ne_zero_of_mul hx')

open scoped Classical in
/-- `x.sum-laplacian-zero` (b), the pairing (solution lines 4452-4457): for finitely supported `f` there is a finite
set `F` carrying both sums such that
`∑_v (Δf)(v) h(v) = ∑_{{v,w} ∈ E} (f(w) - f(v))(h(v) - h(w)) = ∑_v f(v) (Δh)(v)`. The sum over the edges `{v, w}` is
written as half the sum over the oriented edges `(x, y)` inside `F` (each edge has two orientations, with equal
terms), so each of the two sums over vertices appears with the factor `2`. Each identity is obtained by expanding the
Laplacian over the oriented edges and pairing the two orientations of each edge. -/
theorem exQuad_edge_sum (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f h : V → ℝ)
    (hf : (Function.support f).Finite) :
    ∃ F : Finset V, Function.support (fun v => G.laplacian f v * h v) ⊆ ↑F ∧
      Function.support (fun v => f v * G.laplacian h v) ⊆ ↑F ∧
      2 * ∑ x ∈ F, G.laplacian f x * h x
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * (h x - h y) else 0) ∧
      2 * ∑ x ∈ F, f x * G.laplacian h x
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * (h x - h y) else 0) := by
  classical
  obtain ⟨F, hF1, hF2, hF3⟩ := exQuad_exists_finset G hsymm f hf
  have hf0 : ∀ x, x ∉ F → f x = 0 := fun x hx => by
    by_contra h0
    exact hx (hF1 x h0)
  have hlap0 : ∀ x, x ∉ F → G.laplacian f x = 0 := by
    intro x hx
    simp [laplacian, hF3 x hx, hf0 x hx]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx (by simp [hlap0 x hxF])
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx (by simp [hf0 x hxF])
  · have hA : ∀ x, G.laplacian f x * h x = ∑ y ∈ F, if G.Adj x y then (f y - f x) * h x else 0 := by
      intro x
      have e : G.laplacian f x * h x = ∑ i : Fin (G.deg x), (f (G.head x i) - f x) * h x := by
        unfold laplacian
        rw [Finset.sum_mul]
      rw [e]
      refine divHM_sum_head G x (hsimple.2 x) F (fun y => (f y - f x) * h x) (fun y hxy hyF => ?_)
      by_cases hfx : f x = 0
      · simp [hfx, hf0 y hyF]
      · exact absurd (hF2 x hfx y hxy) hyF
    have hswap : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * h x else 0)
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f x - f y) * h y else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr (hsymm y x) rfl rfl
    have hadd : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * (h x - h y) else 0)
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * h x else 0)
          + ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f x - f y) * h y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp only [hA]
    linarith [hswap, hadd]
  · have hB : ∀ x, f x * G.laplacian h x = ∑ y ∈ F, if G.Adj x y then f x * (h y - h x) else 0 := by
      intro x
      have e : f x * G.laplacian h x = ∑ i : Fin (G.deg x), f x * (h (G.head x i) - h x) := by
        unfold laplacian
        rw [Finset.mul_sum]
      rw [e]
      refine divHM_sum_head G x (hsimple.2 x) F (fun y => f x * (h y - h x)) (fun y hxy hyF => ?_)
      by_cases hfx : f x = 0
      · simp [hfx]
      · exact absurd (hF2 x hfx y hxy) hyF
    have hswap : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f x * (h y - h x) else 0)
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f y * (h x - h y) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr (hsymm y x) rfl rfl
    have hadd : ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then (f y - f x) * (h x - h y) else 0)
        = ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f x * (h y - h x) else 0)
          + ∑ x ∈ F, ∑ y ∈ F, (if G.Adj x y then f y * (h x - h y) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp only [hB]
    linarith [hswap, hadd]

/-- `x.sum-laplacian-zero` (b) (solution lines 4452-4457): for finitely supported `f`,
`∑_v (Δf)(v) h(v) = ∑_v f(v) (Δh)(v)`, both being the sum over the edges of `exQuad_edge_sum`. -/
theorem exQuad_finsum_laplacian_mul_eq (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f h : V → ℝ)
    (hf : (Function.support f).Finite) :
    ∑ᶠ x, G.laplacian f x * h x = ∑ᶠ x, f x * G.laplacian h x := by
  obtain ⟨F, s1, s2, e1, e2⟩ := exQuad_edge_sum G hsimple hsymm f h hf
  rw [finsum_eq_sum_of_support_subset _ s1, finsum_eq_sum_of_support_subset _ s2]
  linarith

/-- `x.sum-laplacian-zero` (b) (solution lines 4452-4461): if `f` or `h` has finite support, both sums
`∑_v (Δf)(v) h(v)` and `∑_v f(v) (Δh)(v)` have finitely many nonzero terms, and they are equal by the pairing
(`exQuad_finsum_laplacian_mul_eq`; when `h` is the finitely supported one, with the roles of `f` and `h`
exchanged). -/
theorem exQuad_sum_parts (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f h : V → ℝ)
    (hfh : (Function.support f).Finite ∨ (Function.support h).Finite) :
    (Function.support fun v => G.laplacian f v * h v).Finite ∧
      (Function.support fun v => f v * G.laplacian h v).Finite ∧
        ∑ᶠ v, G.laplacian f v * h v = ∑ᶠ v, f v * G.laplacian h v := by
  rcases hfh with hf | hh
  · exact ⟨exQuad_support_laplacian_mul G hsymm f h hf, exQuad_support_mul_laplacian G f h hf,
      exQuad_finsum_laplacian_mul_eq G hsimple hsymm f h hf⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine (exQuad_support_mul_laplacian G h f hh).subset fun x hx => ?_
      have hx' : G.laplacian f x * h x ≠ 0 := Function.mem_support.1 hx
      have hx'' : h x * G.laplacian f x ≠ 0 := by
        rw [mul_comm]
        exact hx'
      exact Function.mem_support.2 hx''
    · refine (exQuad_support_laplacian_mul G hsymm h f hh).subset fun x hx => ?_
      have hx' : f x * G.laplacian h x ≠ 0 := Function.mem_support.1 hx
      have hx'' : G.laplacian h x * f x ≠ 0 := by
        rw [mul_comm]
        exact hx'
      exact Function.mem_support.2 hx''
    · have e : ∑ᶠ v, G.laplacian h v * f v = ∑ᶠ v, h v * G.laplacian f v :=
        exQuad_finsum_laplacian_mul_eq G hsimple hsymm h f hh
      calc ∑ᶠ v, G.laplacian f v * h v = ∑ᶠ v, h v * G.laplacian f v :=
            finsum_congr fun v => mul_comm _ _
        _ = ∑ᶠ v, G.laplacian h v * f v := e.symm
        _ = ∑ᶠ v, f v * G.laplacian h v := finsum_congr fun v => mul_comm _ _

/-! ### `x.topplinginv` (a) -/

/-- The support of `δ_x` is finite. -/
theorem exQuad_support_single (x : V) : (Function.support (Pi.single x (1 : ℝ) : V → ℝ)).Finite := by
  refine (Set.finite_singleton x).subset fun y hy => ?_
  by_contra hne
  have hyx : y ≠ x := hne
  exact Function.mem_support.1 hy (Pi.single_eq_of_ne hyx _)

/-- `x.topplinginv` (a) (solution lines 4467-4471): by `x.sum-laplacian-zero` (b) with `f = δ_x`,
`⟨Δδ_x, h⟩ = ⟨δ_x, Δh⟩ = Δh(x)`. -/
theorem exQuad_finsum_laplacian_single_mul (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (x : V) (h : V → ℝ) :
    ∑ᶠ v, G.laplacian (Pi.single x (1 : ℝ)) v * h v = G.laplacian h x := by
  obtain ⟨-, -, e⟩ := exQuad_sum_parts G hsimple hsymm (Pi.single x (1 : ℝ)) h (Or.inl (exQuad_support_single x))
  have e1 : ∑ᶠ v, (Pi.single x (1 : ℝ) : V → ℝ) v * G.laplacian h v
      = (Pi.single x (1 : ℝ) : V → ℝ) x * G.laplacian h x :=
    finsum_eq_single (fun v => (Pi.single x (1 : ℝ) : V → ℝ) v * G.laplacian h v) x
      (fun y hy => by simp [Pi.single_eq_of_ne hy])
  rw [e, e1, Pi.single_eq_same, one_mul]

/-- FILL (the solution does not say that `σ_1` has finite support): a toppling of a finitely supported configuration
has finite support, since `σ_1 - σ = q Δδ_x` (solution line 4467) and the graph is locally finite. -/
theorem exQuad_support_divTopple (hsymm : G.IsSymmetric) (σ : V → ℝ) (hσ : (Function.support σ).Finite) (x : V) :
    (Function.support (G.divTopple σ x)).Finite := by
  have hL : (Function.support (G.laplacian (Pi.single x (1 : ℝ)))).Finite :=
    quad_support_laplacian G hsymm _ (exQuad_support_single x)
  refine (hσ.union hL).subset fun y hy => ?_
  by_contra hno
  have h1 : σ y = 0 := by
    by_contra h1
    exact hno (Set.mem_union_left _ (Function.mem_support.2 h1))
  have h2 : G.laplacian (Pi.single x (1 : ℝ)) y = 0 := by
    by_contra h2
    exact hno (Set.mem_union_right _ (Function.mem_support.2 h2))
  have h3 : G.divTopple σ x y = 0 := by
    rw [divSupp_topple_apply, h1, h2]
    ring
  exact Function.mem_support.1 hy h3

/-- `x.topplinginv` (a) (solution lines 4466-4474): the toppling at `x` emits `q = (σ(x) - 1)_+ / deg x` along each
incident edge, `σ_1 - σ = q Δδ_x`, and `⟨σ_1 - σ, h⟩ = q ⟨Δδ_x, h⟩ = q Δh(x)`. -/
theorem exQuad_finsum_divTopple_mul (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (x : V) (h : V → ℝ) :
    ∑ᶠ v, G.divTopple σ x v * h v
      = ∑ᶠ v, σ v * h v + max (σ x - 1) 0 / (G.deg x : ℝ) * G.laplacian h x := by
  have hfin1 : (Function.support fun v => σ v * h v).Finite := by
    refine hσ.subset fun y hy => ?_
    have hy' : σ y * h y ≠ 0 := Function.mem_support.1 hy
    exact Function.mem_support.2 (left_ne_zero_of_mul hy')
  have hfin2 : (Function.support fun v => G.laplacian (Pi.single x (1 : ℝ)) v * h v).Finite :=
    exQuad_support_laplacian_mul G hsymm _ h (exQuad_support_single x)
  have hfin3 : (Function.support fun v =>
      max (σ x - 1) 0 / (G.deg x : ℝ) * (G.laplacian (Pi.single x (1 : ℝ)) v * h v)).Finite := by
    refine hfin2.subset fun y hy => ?_
    have hy' : max (σ x - 1) 0 / (G.deg x : ℝ) * (G.laplacian (Pi.single x (1 : ℝ)) y * h y) ≠ 0 :=
      Function.mem_support.1 hy
    exact Function.mem_support.2 (right_ne_zero_of_mul hy')
  have e : ∀ v, G.divTopple σ x v * h v
      = σ v * h v + max (σ x - 1) 0 / (G.deg x : ℝ) * (G.laplacian (Pi.single x (1 : ℝ)) v * h v) := by
    intro v
    rw [divSupp_topple_apply]
    ring
  have e2 : ∑ᶠ v, max (σ x - 1) 0 / (G.deg x : ℝ) * (G.laplacian (Pi.single x (1 : ℝ)) v * h v)
      = max (σ x - 1) 0 / (G.deg x : ℝ) * ∑ᶠ v, G.laplacian (Pi.single x (1 : ℝ)) v * h v :=
    (mul_finsum (fun v => G.laplacian (Pi.single x (1 : ℝ)) v * h v) (max (σ x - 1) 0 / (G.deg x : ℝ))).symm
  rw [finsum_congr e, finsum_add_distrib hfin1 hfin3, e2, exQuad_finsum_laplacian_single_mul G hsimple hsymm x h]

/-- `x.topplinginv` (a) (solution lines 4466-4474): if `Δh(x) ≤ 0`, then `⟨σ_1, h⟩ ≤ ⟨σ, h⟩` for the configuration
`σ_1` obtained from `σ` by a toppling at `x`, because `⟨σ_1 - σ, h⟩ = q Δh(x) ≤ 0` with `q ≥ 0`. -/
theorem exQuad_finsum_divTopple_mul_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (x : V) (h : V → ℝ) (hx : G.laplacian h x ≤ 0) :
    ∑ᶠ v, G.divTopple σ x v * h v ≤ ∑ᶠ v, σ v * h v := by
  rw [exQuad_finsum_divTopple_mul G hsimple hsymm σ hσ x h]
  have hq : 0 ≤ max (σ x - 1) 0 / (G.deg x : ℝ) := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  linarith [mul_nonpos_of_nonneg_of_nonpos hq hx]

/-! ### `x.topplinginv` (b) -/

/-- FILL (used at solution lines 4480-4481): every configuration `σ_k` of a toppling sequence of a finitely supported
`σ` has finite support. -/
theorem exQuad_support_divConfig (hsymm : G.IsSymmetric) (σ : V → ℝ) (hσ : (Function.support σ).Finite)
    (v : ℕ → V) (k : ℕ) : (Function.support (G.divConfig σ v k)).Finite := by
  induction k with
  | zero => exact hσ
  | succ k ih => exact exQuad_support_divTopple G hsymm _ ih (v k)

/-- `x.topplinginv` (b) (solution line 4478: "only vertices of `{u_∞ > 0}` emit mass"): if `u_∞(v_k) = 0`, the
toppling of `v_k` at step `k` emits nothing. FILL: the emitted amount is the increment of the odometer at `v_k`, and
`0 ≤ u_k ≤ u_{k+1} ≤ u_∞`. -/
theorem exQuad_emit_eq_zero (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (h0 : G.divOdometerLim σ v (v k) = 0) :
    max (G.divConfig σ v k (v k) - 1) 0 / (G.deg (v k) : ℝ) = 0 := by
  have hle : ENNReal.ofReal (G.divOdometer σ v (k + 1) (v k)) ≤ G.divOdometerLim σ v (v k) :=
    le_iSup (fun j => ENNReal.ofReal (G.divOdometer σ v j (v k))) (k + 1)
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  have hsucc : G.divOdometer σ v (k + 1) (v k)
      = G.divOdometer σ v k (v k) + max (G.divConfig σ v k (v k) - 1) 0 / (G.deg (v k) : ℝ) := by
    rw [divOdometer_succ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have hnn : 0 ≤ G.divOdometer σ v k (v k) := Pi.le_def.1 (G.divOdometer_nonneg σ v k) (v k)
  have hq : 0 ≤ max (G.divConfig σ v k (v k) - 1) 0 / (G.deg (v k) : ℝ) :=
    div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  exact le_antisymm (by linarith) hq

/-- `x.topplinginv` (b) (solution lines 4478-4480): only vertices of `{u_∞ > 0}` emit mass, and `Δh ≤ 0` there, so by
part (a) `⟨σ_{k+1}, h⟩ ≤ ⟨σ_k, h⟩`. -/
theorem exQuad_finsum_divConfig_succ_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (v : ℕ → V) (h : V → ℝ)
    (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x ≤ 0) (k : ℕ) :
    ∑ᶠ x, G.divConfig σ v (k + 1) x * h x ≤ ∑ᶠ x, G.divConfig σ v k x * h x := by
  have hk : (Function.support (G.divConfig σ v k)).Finite := exQuad_support_divConfig G hsymm σ hσ v k
  show ∑ᶠ x, G.divTopple (G.divConfig σ v k) (v k) x * h x ≤ ∑ᶠ x, G.divConfig σ v k x * h x
  by_cases hpos : 0 < G.divOdometerLim σ v (v k)
  · exact exQuad_finsum_divTopple_mul_le G hsimple hsymm _ hk (v k) h (hh _ hpos)
  · have h0 : G.divOdometerLim σ v (v k) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hpos)
    rw [exQuad_finsum_divTopple_mul G hsimple hsymm _ hk (v k) h, exQuad_emit_eq_zero G σ v k h0, zero_mul,
      add_zero]

/-- `x.topplinginv` (b) (solution lines 4478-4480): `⟨σ_k, h⟩` is nonincreasing in `k`, so `⟨σ_k, h⟩ ≤ ⟨σ, h⟩`. -/
theorem exQuad_finsum_divConfig_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (v : ℕ → V) (h : V → ℝ)
    (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x ≤ 0) (k : ℕ) :
    ∑ᶠ x, G.divConfig σ v k x * h x ≤ ∑ᶠ x, σ x * h x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (exQuad_finsum_divConfig_succ_le G hsimple hsymm σ hσ v h hh k).trans ih

/-- `x.topplinginv` (b) (solution lines 4480-4482): every `σ_k`, and `σ_∞`, is supported in a fixed finite set (the
support of `σ`, the set `{u_∞ > 0}` and the neighbours of that set). -/
theorem exQuad_common_support (hsymm : G.IsSymmetric) (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V)
    (hfin : ∀ x, G.divOdometerLim σ v x < ⊤) (hP : {x | 0 < G.divOdometerLim σ v x}.Finite) :
    ∃ F : Finset V, (∀ k x, x ∉ F → G.divConfig σ v k x = 0) ∧ ∀ x, x ∉ F → G.divFinal σ v x = 0 := by
  have hU : (Function.support fun y => (G.divOdometerLim σ v y).toReal).Finite := by
    refine hP.subset fun x hx => ?_
    have hne : (G.divOdometerLim σ v x).toReal ≠ 0 := Function.mem_support.1 hx
    show 0 < G.divOdometerLim σ v x
    exact pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
  obtain ⟨F, hF1, -, hF3⟩ := exQuad_exists_finset G hsymm _ hU
  have hU0 : ∀ x, x ∉ F → (G.divOdometerLim σ v x).toReal = 0 := fun x hx => by
    by_contra h0
    exact hx (hF1 x h0)
  have hle : ∀ k y, G.divOdometer σ v k y ≤ (G.divOdometerLim σ v y).toReal := fun k y =>
    (ENNReal.ofReal_le_iff_le_toReal (hfin y).ne).1
      (le_iSup (fun j => ENNReal.ofReal (G.divOdometer σ v j y)) k)
  have hk0 : ∀ k y, (G.divOdometerLim σ v y).toReal = 0 → G.divOdometer σ v k y = 0 := by
    intro k y hy
    have hnn : 0 ≤ G.divOdometer σ v k y := Pi.le_def.1 (G.divOdometer_nonneg σ v k) y
    exact le_antisymm ((hle k y).trans hy.le) hnn
  refine ⟨F ∪ hσ.toFinset, fun k x hx => ?_, fun x hx => ?_⟩
  · have hxF : x ∉ F := fun h' => hx (Finset.mem_union_left _ h')
    have hσx : σ x = 0 := by
      by_contra h0
      exact hx (Finset.mem_union_right _ (hσ.mem_toFinset.2 (Function.mem_support.2 h0)))
    have h1 : G.divOdometer σ v k x = 0 := hk0 k x (hU0 x hxF)
    have h2 : ∀ i, G.divOdometer σ v k (G.head x i) = 0 := fun i => hk0 k _ (hF3 x hxF i)
    rw [divConfig_eq, Pi.add_apply, hσx, zero_add]
    show ∑ i : Fin (G.deg x), (G.divOdometer σ v k (G.head x i) - G.divOdometer σ v k x) = 0
    exact Finset.sum_eq_zero fun i _ => by rw [h2 i, h1, sub_zero]
  · have hxF : x ∉ F := fun h' => hx (Finset.mem_union_left _ h')
    have hσx : σ x = 0 := by
      by_contra h0
      exact hx (Finset.mem_union_right _ (hσ.mem_toFinset.2 (Function.mem_support.2 h0)))
    have h1 : (G.divOdometerLim σ v x).toReal = 0 := hU0 x hxF
    have h2 : ∀ i, (G.divOdometerLim σ v (G.head x i)).toReal = 0 := fun i => hF3 x hxF i
    show σ x + ∑ i : Fin (G.deg x),
      ((G.divOdometerLim σ v (G.head x i)).toReal - (G.divOdometerLim σ v x).toReal) = 0
    rw [hσx, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [h2 i, h1, sub_zero]

/-- `x.topplinginv` (b) (solution lines 4477-4483), for a toppling sequence with finite odometer of finite support:
`⟨σ_k, h⟩` is nonincreasing in `k`, all `σ_k` are supported in a fixed finite set and `σ_k → σ_∞` pointwise
(`tendsto_divConfig`), so `⟨σ_k, h⟩ → ⟨σ_∞, h⟩` and `⟨σ_∞, h⟩ ≤ ⟨σ, h⟩`. -/
theorem exQuad_finsum_divFinal_le_of_finite (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (v : ℕ → V) (hfin : ∀ x, G.divOdometerLim σ v x < ⊤)
    (hP : {x | 0 < G.divOdometerLim σ v x}.Finite) (h : V → ℝ)
    (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x ≤ 0) :
    ∑ᶠ x, G.divFinal σ v x * h x ≤ ∑ᶠ x, σ x * h x := by
  obtain ⟨F, hFk, hFlim⟩ := exQuad_common_support G hsymm σ hσ v hfin hP
  have hk : ∀ k, ∑ᶠ x, G.divConfig σ v k x * h x = ∑ x ∈ F, G.divConfig σ v k x * h x := by
    intro k
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hx' : G.divConfig σ v k x * h x ≠ 0 := Function.mem_support.1 hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx' (by rw [hFk k x hxF, zero_mul])
  have hlimsum : ∑ᶠ x, G.divFinal σ v x * h x = ∑ x ∈ F, G.divFinal σ v x * h x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hx' : G.divFinal σ v x * h x ≠ 0 := Function.mem_support.1 hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx' (by rw [hFlim x hxF, zero_mul])
  have hlim : Tendsto (fun k => ∑ x ∈ F, G.divConfig σ v k x * h x) atTop
      (𝓝 (∑ x ∈ F, G.divFinal σ v x * h x)) :=
    tendsto_finsetSum F fun x _ => (tendsto_divConfig G σ v hfin x).mul_const (h x)
  rw [hlimsum]
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
  rw [← hk k]
  exact exQuad_finsum_divConfig_le G hsimple hsymm σ hσ v h hh k

/-- `x.topplinginv` (b) (solution lines 4476-4483): on a connected graph, if the finitely supported `σ` stabilizes,
then for a thorough toppling sequence the odometer `u_∞` is finite (`t.LAP` (ii)) and has finite support (trivially if
`V` is finite, by `l.odom-support` (ii) if `V` is infinite), and `⟨σ_∞, h⟩ ≤ ⟨σ, h⟩` whenever `Δh ≤ 0` on
`{u_∞ > 0}`. -/
theorem exQuad_finsum_divFinal_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Nontrivial V] (σ : V → ℝ) (hσ : (Function.support σ).Finite) (hst : G.DivStabilizes σ) (v : ℕ → V)
    (hv : IsThorough v) (h : V → ℝ) (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x ≤ 0) :
    ∑ᶠ x, G.divFinal σ v x * h x ≤ ∑ᶠ x, σ x * h x := by
  have hdeg : ∀ x, 1 ≤ G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  obtain ⟨hfin, -, -⟩ := divOdometerLim_isLeast G hsimple hdeg σ hst v hv
  have hP : {x | 0 < G.divOdometerLim σ v x}.Finite := by
    rcases finite_or_infinite V with hV | hV
    · exact Set.toFinite _
    · exact (divStabilizes_of_finite_support G hsimple hsymm hc σ hσ).2 v hv
  exact exQuad_finsum_divFinal_le_of_finite G hsimple hsymm σ hσ v hfin hP h hh

end LaplacianGrowth.Digraph
