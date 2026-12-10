import LaplacianGrowth.Sandpile.ExercisesPlanarDualBidir
import LaplacianGrowth.Sandpile.ExercisesGroupHarmonic
import LaplacianGrowth.Graph.EulerianSink

/-!
# The sandpile groups of a plane graph and of its dual are isomorphic (`x.planardualiso`)

The solution of `x.planardualiso` (`chapter-solutions.tex`, book pin `65beea4`, lines 4156-4188), in its order. All
values are in `ℝ/ℤ` (`UnitAddCircle`, line 4157). For a function `f` harmonic modulo `1` on `G` with `f(s) = 0`:

1. lines 4158-4162: the dual edge crossing `e` (from `left e` to `right e`) gets the value `f(head e) - f(tail e)`;
2. lines 4164-4167: the signed sums `edgeDiv f v` vanish at every vertex, the sink included (`edgeDiv_eq_zero`);
3. lines 4169-4176: the values sum to zero along every closed walk of `G^*`, i.e. against every integer circulation of
   `G^*`, which is a cut combination of `G` (`PlaneDualPair.dual_cycle`) (`sum_circulation_smul_eq_zero`);
4. lines 4176-4179: summing along paths of `G^*` from its sink gives `g : F → ℝ/ℤ`, independent of the paths
   (`exists_potential`, with flows `exists_flow` in place of paths, and `potential_unique`), with `g` at the sink `0`;
5. lines 4181-4184: `g` is harmonic modulo `1`, since the values are differences of values of `f`, whose signed sum
   around the boundary of every face is zero (`PlaneDualPair.orthogonal`) (`edgeDiv_dualPot`);
6. lines 4184-4186: `f ↦ g` is additive, and the same construction from `G^*` to `G` (`PlaneDualPair.swap`) gives `-f`
   (`harmonicAddEquiv`);
7. lines 4186-4187: by `x.moduloh` (`HarmonicModOne.nonempty_sandpileGroup_addEquiv`), the sandpile groups are
   isomorphic (`nonempty_sandpileGroup_addEquiv`).
-/

open Finset

namespace LaplacianGrowth

namespace Digraph

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- The bidirected multigraph does not depend on the orientation of the edges, up to its adjacency relation. -/
theorem adj_bidirected_comm {tail head : E → V} {v w : V} (h : (bidirected tail head).Adj v w) :
    (bidirected head tail).Adj v w := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_of_adj h
  · subst h1 h2; exact (adj_bidirected head tail e).2
  · subst h1 h2; exact (adj_bidirected head tail e).1

theorem isStronglyConnected_bidirected_comm {tail head : E → V} (h : (bidirected tail head).IsStronglyConnected) :
    (bidirected head tail).IsStronglyConnected := by
  intro v w
  have hvw : (bidirected tail head).Reaches v w := h v w
  induction hvw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (adj_bidirected_comm hbc)

/-- `edgeDiv` does not depend on the orientation of the edges. -/
theorem edgeDiv_comm {M : Type*} [AddCommGroup M] (tail head : E → V) (f : V → M) (v : V) :
    edgeDiv head tail f v = edgeDiv tail head f v := by
  unfold edgeDiv
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← neg_sub (f (tail e)), smul_neg, ← neg_smul, neg_sub]

/-- The net outflow at `v` of an integer flow `z` on the edges (out of `v` counted `+1`, into `v` counted `-1`). -/
def flowDiv (tail head : E → V) (z : E → ℤ) (v : V) : ℤ :=
  ∑ e, z e * ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

/-- A path from `x` to `y` gives an integer flow from `x` to `y` (FILL: the book sums the values along a path; a path is
recorded by the number of times it traverses each edge forwards minus backwards). -/
theorem exists_flow [Fintype V] {tail head : E → V} {x y : V} (h : (bidirected tail head).Reaches x y) :
    ∃ z : E → ℤ, ∀ v, flowDiv tail head z v = (if x = v then 1 else 0) - (if y = v then 1 else 0) := by
  classical
  induction h with
  | refl => exact ⟨0, fun v => by simp [flowDiv]⟩
  | tail _ hbc ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_of_adj hbc
    · refine ⟨z + Pi.single e 1, fun v => ?_⟩
      have : flowDiv tail head (z + Pi.single e 1) v = flowDiv tail head z v +
          ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0)) := by
        simp only [flowDiv, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hz, h1, h2]; ring
    · refine ⟨z - Pi.single e 1, fun v => ?_⟩
      have : flowDiv tail head (z - Pi.single e 1) v = flowDiv tail head z v -
          ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0)) := by
        simp only [flowDiv, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hz, h1, h2]; ring

/-- Summing along paths from `s` (`chapter-solutions.tex` lines 4176-4179): if the values `a e` sum to zero along every
closed walk (against every integer circulation), there is `g` with `g(s) = 0` and `g(head e) - g(tail e) = a e`. -/
theorem exists_potential [Fintype V] {M : Type*} [AddCommGroup M] {tail head : E → V}
    (hc : (bidirected tail head).IsStronglyConnected) (a : E → M)
    (ha : ∀ z : E → ℤ, (∀ v, flowDiv tail head z v = 0) → ∑ e, z e • a e = 0) (s : V) :
    ∃ g : V → M, g s = 0 ∧ ∀ e, g (head e) - g (tail e) = a e := by
  classical
  choose z hz using fun y => exists_flow (hc s y)
  have key : ∀ (z₁ z₂ : E → ℤ), (∀ v, flowDiv tail head z₁ v = flowDiv tail head z₂ v) →
      ∑ e, z₁ e • a e = ∑ e, z₂ e • a e := by
    intro z₁ z₂ h
    have h0 := ha (z₁ - z₂) fun v => by
      simp only [flowDiv, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h ⊢
      rw [h v, sub_self]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.1 h0
  refine ⟨fun y => ∑ e, z y e • a e, ?_, fun e => ?_⟩
  · have := ha (z s) fun v => by rw [hz s v, sub_self]
    exact this
  · have h := key (z (tail e) + Pi.single e 1) (z (head e)) fun v => by
      have : flowDiv tail head (z (tail e) + Pi.single e 1) v = flowDiv tail head (z (tail e)) v +
          ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0)) := by
        simp only [flowDiv, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this, hz, hz]; ring
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    show ∑ e', z (head e) e' • a e' - ∑ e', z (tail e) e' • a e' = a e
    rw [← h]; abel

/-- The function `g` of `exists_potential` is unique (`chapter-solutions.tex` line 4178, "independent of the chosen
paths"): two functions with the same differences along the edges of a connected multigraph and the same value at `s`
agree. -/
theorem potential_unique {M : Type*} [AddCommGroup M] {tail head : E → V}
    (hc : (bidirected tail head).IsStronglyConnected) {s : V} {g₁ g₂ : V → M} (hs : g₁ s = g₂ s)
    (h : ∀ e, g₁ (head e) - g₁ (tail e) = g₂ (head e) - g₂ (tail e)) : g₁ = g₂ := by
  funext v
  have hd : ∀ e, g₁ (head e) - g₂ (head e) = g₁ (tail e) - g₂ (tail e) := fun e => by
    have := h e; rw [sub_eq_sub_iff_sub_eq_sub] at this; rw [this]
  have key : ∀ w, (bidirected tail head).Reaches s w → g₁ w - g₂ w = g₁ s - g₂ s := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_of_adj hbc
      · rw [← h2, hd e, h1, ih]
      · rw [← h2, ← hd e, h1, ih]
  have := key v (hc s v)
  rw [hs, sub_self, sub_eq_zero] at this
  exact this

/-- `∑_e (c(head e) - c(tail e)) a(e) = ∑_v c(v) ∑_e ([head e = v] - [tail e = v]) a(e)`. -/
theorem sum_cut_smul [Fintype V] {M : Type*} [AddCommGroup M] (tail head : E → V) (c : V → ℤ) (a : E → M) :
    ∑ e, (c (head e) - c (tail e)) • a e =
      ∑ v, c v • ∑ e, ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0) : ℤ) • a e := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [mul_sub, Finset.sum_sub_distrib]

end Digraph

namespace PlaneDualPair

open Digraph

variable {V F E : Type*} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq F]
  (P : PlaneDualPair V F E)

/-- The pair seen from the dual side (`chapter-solutions.tex` lines 4184-4185, "the same construction from `G^*` to `G`"):
`G^*` with each edge oriented from `left e` to `right e`, and `G` as its plane dual, the edge crossing it oriented from
the vertex `head e` on its left to the vertex `tail e` on its right. -/
def swap : PlaneDualPair F V E where
  tail := P.left
  head := P.right
  left := P.head
  right := P.tail
  connected := P.dual_connected
  dual_connected := isStronglyConnected_bidirected_comm P.connected
  orthogonal := by
    intro φ v
    have h := P.orthogonal v φ
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h
    ring
  dual_cycle := by
    intro z hz
    obtain ⟨c, hc⟩ := P.primal_cycle z fun v => by
      have h := hz v
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
      refine (Finset.sum_congr rfl fun e _ => ?_).trans h
      ring
    exact ⟨c, hc⟩
  primal_cycle := by
    intro z hz
    obtain ⟨c, hc⟩ := P.dual_cycle z hz
    exact ⟨-c, fun e => by rw [hc e]; simp only [Pi.neg_apply]; ring⟩

variable {P}

/-- Step 2 (`chapter-solutions.tex` lines 4164-4167): for `f` harmonic modulo `1` with `f(s) = 0`, the signed sums
`edgeDiv f v` vanish at every vertex, the sink included. -/
theorem edgeDiv_eq_zero {s : V} {f : V → UnitAddCircle}
    (hf : f ∈ ((bidirected P.tail P.head).deleteOut s).harmonicModOne s) (v : V) :
    edgeDiv P.tail P.head f v = 0 := by
  have h := ((mem_harmonicModOne_bidirected P.tail P.head s f).1 hf).2
  by_cases hv : v = s
  · subst hv; exact edgeDiv_sink P.tail P.head f v h
  · exact h v hv

/-- Step 3 (`chapter-solutions.tex` lines 4169-4176): the values `f(head e) - f(tail e)` sum to zero along every closed
walk of `G^*`: an integer circulation of `G^*` is a cut combination `c(head e) - c(tail e)` of `G` (the vertices on one
side of each simple closed walk, `PlaneDualPair.dual_cycle`), and the sum is then `∑_v c(v) edgeDiv f v = 0`.
DIFFERENCE OF FORM (E-073): the
Jordan-curve fact (the vertices on one side of a simple closed walk of G*), with the decomposition of closed walks into simple
ones, is the field `PlaneDualPair.dual_cycle` (an integer circulation of G* is a cut combination of G); the printed sum
over one side is the case c = indicator -/
theorem sum_circulation_smul_eq_zero {s : V} {f : V → UnitAddCircle}
    (hf : f ∈ ((bidirected P.tail P.head).deleteOut s).harmonicModOne s) (z : E → ℤ)
    (hz : ∀ φ, flowDiv P.left P.right z φ = 0) : ∑ e, z e • (f (P.head e) - f (P.tail e)) = 0 := by
  obtain ⟨c, hc⟩ := P.dual_cycle z hz
  simp_rw [hc]
  rw [sum_cut_smul]
  exact Finset.sum_eq_zero fun v _ => by
    have := edgeDiv_eq_zero hf v
    unfold edgeDiv at this
    rw [this, smul_zero]

/-- `g` is a dual potential of `f` with value `0` at `φ₀`: `g(right e) - g(left e) = f(head e) - f(tail e)` for every
edge (`chapter-solutions.tex` lines 4158-4162 and 4176-4179). -/
def IsDualPot (φ₀ : F) (f : V → UnitAddCircle) (g : F → UnitAddCircle) : Prop :=
  g φ₀ = 0 ∧ ∀ e, g (P.right e) - g (P.left e) = f (P.head e) - f (P.tail e)

variable (P)

/-- Step 4 (`chapter-solutions.tex` lines 4176-4179): summing the values along paths of `G^*` from `φ₀`. -/
theorem exists_isDualPot {s : V} (φ₀ : F) {f : V → UnitAddCircle}
    (hf : f ∈ ((bidirected P.tail P.head).deleteOut s).harmonicModOne s) : ∃ g, P.IsDualPot φ₀ f g :=
  exists_potential P.dual_connected _ (fun z hz => sum_circulation_smul_eq_zero hf z hz) φ₀

theorem isDualPot_unique {φ₀ : F} {f : V → UnitAddCircle} {g₁ g₂ : F → UnitAddCircle} (h₁ : P.IsDualPot φ₀ f g₁)
    (h₂ : P.IsDualPot φ₀ f g₂) : g₁ = g₂ :=
  potential_unique P.dual_connected (h₁.1.trans h₂.1.symm) fun e => (h₁.2 e).trans (h₂.2 e).symm

/-- Step 5 (`chapter-solutions.tex` lines 4181-4184): a dual potential is harmonic modulo `1` at every face: its signed
sum at `φ` is the sum of `f(head e) - f(tail e)` around the boundary of `φ`, which is zero (`PlaneDualPair.orthogonal`). -/
theorem edgeDiv_dualPot {φ₀ : F} {f : V → UnitAddCircle} {g : F → UnitAddCircle} (h : P.IsDualPot φ₀ f g) (φ : F) :
    edgeDiv P.left P.right g φ = 0 := by
  unfold edgeDiv
  simp_rw [h.2]
  have hf : ∀ e, f (P.head e) - f (P.tail e) =
      ∑ v, ((if P.head e = v then 1 else 0) - (if P.tail e = v then 1 else 0) : ℤ) • f v := by
    intro e
    simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
  simp_rw [hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_smul]
  have h0 := P.orthogonal v φ
  have : ∑ e, ((if P.right e = φ then 1 else 0) - (if P.left e = φ then 1 else 0) : ℤ) *
      ((if P.head e = v then 1 else 0) - (if P.tail e = v then 1 else 0)) = 0 := by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h0
    ring
  rw [this, zero_smul]

theorem mem_harmonicModOne_of_isDualPot {φ₀ : F} {f : V → UnitAddCircle} {g : F → UnitAddCircle}
    (h : P.IsDualPot φ₀ f g) : g ∈ ((bidirected P.left P.right).deleteOut φ₀).harmonicModOne φ₀ :=
  (mem_harmonicModOne_bidirected P.left P.right φ₀ g).2 ⟨h.1, fun φ _ => P.edgeDiv_dualPot h φ⟩

/-- Membership in the harmonic group does not depend on the orientation of the edges. -/
theorem mem_harmonicModOne_bidirected_comm {W : Type*} [Fintype W] [DecidableEq W] (tail head : E → W) (s : W)
    (f : W → UnitAddCircle) :
    f ∈ ((bidirected head tail).deleteOut s).harmonicModOne s ↔
      f ∈ ((bidirected tail head).deleteOut s).harmonicModOne s := by
  rw [mem_harmonicModOne_bidirected, mem_harmonicModOne_bidirected]
  simp only [edgeDiv_comm]

/-- Step 6 (`chapter-solutions.tex` lines 4184-4186): `f ↦ g` is an isomorphism of the groups of functions harmonic
modulo `1` vanishing at the sinks; its inverse is the same construction from `G^*` to `G` (`P.swap`) followed by
negation. FILL: the book's inverse "by the same construction" carries the sign of the reversed orientation of `G^**`. -/
noncomputable def harmonicAddEquiv (s : V) (φ₀ : F) :
    ((bidirected P.tail P.head).deleteOut s).harmonicModOne s ≃+
      ((bidirected P.left P.right).deleteOut φ₀).harmonicModOne φ₀ where
  toFun f := ⟨Classical.choose (P.exists_isDualPot φ₀ f.2),
    P.mem_harmonicModOne_of_isDualPot (Classical.choose_spec (P.exists_isDualPot φ₀ f.2))⟩
  invFun g := ⟨-Classical.choose (P.swap.exists_isDualPot s g.2), by
    have h := P.swap.mem_harmonicModOne_of_isDualPot (Classical.choose_spec (P.swap.exists_isDualPot s g.2))
    rw [← mem_harmonicModOne_bidirected_comm] at h
    exact neg_mem h⟩
  left_inv f := by
    apply Subtype.ext
    have hg := Classical.choose_spec (P.exists_isDualPot φ₀ f.2)
    have hf' := Classical.choose_spec (P.swap.exists_isDualPot s
      (P.mem_harmonicModOne_of_isDualPot hg))
    have hneg : P.swap.IsDualPot s (Classical.choose (P.exists_isDualPot φ₀ f.2)) (-f.1) := by
      refine ⟨by
        have := ((mem_harmonicModOne_bidirected P.tail P.head s f.1).1 f.2).1
        simp [this], fun e => ?_⟩
      have := hg.2 e
      simp only [swap, Pi.neg_apply] at this ⊢
      rw [this]; abel
    have := P.swap.isDualPot_unique hf' hneg
    simp only [this, neg_neg]
  right_inv g := by
    apply Subtype.ext
    set f' := Classical.choose (P.swap.exists_isDualPot s g.2) with hf'def
    have hf' : P.swap.IsDualPot s g.1 f' := Classical.choose_spec (P.swap.exists_isDualPot s g.2)
    have hmem : -f' ∈ ((bidirected P.tail P.head).deleteOut s).harmonicModOne s := by
      have h := P.swap.mem_harmonicModOne_of_isDualPot hf'
      rw [← mem_harmonicModOne_bidirected_comm] at h
      exact neg_mem h
    have hg' := Classical.choose_spec (P.exists_isDualPot φ₀ hmem)
    have hgg : P.IsDualPot φ₀ (-f') g.1 := by
      refine ⟨((mem_harmonicModOne_bidirected P.left P.right φ₀ g.1).1 g.2).1, fun e => ?_⟩
      have := hf'.2 e
      simp only [swap, Pi.neg_apply] at this ⊢
      rw [← this]; abel
    exact P.isDualPot_unique hg' hgg
  map_add' f₁ f₂ := by
    apply Subtype.ext
    have h₁ := Classical.choose_spec (P.exists_isDualPot φ₀ f₁.2)
    have h₂ := Classical.choose_spec (P.exists_isDualPot φ₀ f₂.2)
    have h₃ := Classical.choose_spec (P.exists_isDualPot φ₀ (f₁ + f₂).2)
    have hsum : P.IsDualPot φ₀ (f₁ + f₂).1 (Classical.choose (P.exists_isDualPot φ₀ f₁.2) +
        Classical.choose (P.exists_isDualPot φ₀ f₂.2)) := by
      refine ⟨by simp [h₁.1, h₂.1], fun e => ?_⟩
      simp only [Pi.add_apply, AddSubgroup.coe_add]
      rw [add_sub_add_comm, h₁.2 e, h₂.2 e]; abel
    exact P.isDualPot_unique h₃ hsum

/-- Step 7 (`chapter-solutions.tex` lines 4186-4187): by `x.moduloh`, the two sandpile groups are isomorphic. -/
theorem nonempty_sandpileGroup_addEquiv (s : V) (φ₀ : F) :
    Nonempty (((bidirected P.tail P.head).deleteOut s).SandpileGroup ≃+
      ((bidirected P.left P.right).deleteOut φ₀).SandpileGroup) := by
  obtain ⟨e₁⟩ := HarmonicModOne.nonempty_sandpileGroup_addEquiv _
    (isGlobalSink_deleteOut (bidirected P.tail P.head) P.connected s)
  obtain ⟨e₂⟩ := HarmonicModOne.nonempty_sandpileGroup_addEquiv _
    (isGlobalSink_deleteOut (bidirected P.left P.right) P.dual_connected φ₀)
  exact ⟨(e₁.trans (P.harmonicAddEquiv s φ₀)).trans e₂.symm⟩

end PlaneDualPair

end LaplacianGrowth
