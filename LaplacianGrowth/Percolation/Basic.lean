import LaplacianGrowth.Percolation.Harris
import LaplacianGrowth.Rotor.HalfDual

/-!
# Bond percolation on `ℤ²`: the definitions behind the solution of `x.percolation-annulus-cycle`

`chapter-solutions.tex` at `65beea4`, lines 5203-5276 (the solution) and `chapter-rotor-basic.tex` lines 2495-2500 (the exercise): independent bond
percolation on `ℤ²`, rectangles, crossings, the dual lattice `ℤ² + (1/2, 1/2)`, the crossing probability `Π(m, n)`, and the symmetries of the
edge field. A vertex is a pair of integers; the dual vertex `(x + 1/2, y + 1/2)` is stored as `(x, y)`. An edge is its base vertex together with a
direction (`true`: horizontal, from `(x, y)` to `(x + 1, y); `false`: vertical, to `(x, y + 1)`).
A configuration `ω : Edge → Bool` has `ω e = true` iff the edge `e` is open.
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-- A vertex of `ℤ²`; the dual vertex `(x + 1/2, y + 1/2)` is stored as `(x, y)`. -/
abbrev Vtx := ℤ × ℤ

/-- An edge of `ℤ²`: its base vertex `(x, y)` and its direction (`true`: from `(x, y)` to `(x + 1, y)`; `false`: to `(x, y + 1)`). -/
abbrev Edge := (ℤ × ℤ) × Bool

/-- The two endpoints of an edge. -/
def Edge.ends (e : Edge) : Vtx × Vtx := (e.1, if e.2 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1))

/-- Two vertices are adjacent in `ℤ²` (the edge between them is a unit step). -/
def VAdj (u v : Vtx) : Prop :=
  (u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨ (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1))

/-- The edge of `ℤ²` between two adjacent vertices (junk value for non-adjacent ones). -/
def edgeOf (u v : Vtx) : Edge := if u.2 = v.2 then ((min u.1 v.1, u.2), true) else ((u.1, min u.2 v.2), false)

/-- Sanity: `edgeOf u v` is the edge with endpoints `u` and `v`, in either order. -/
theorem edgeOf_ends {u v : Vtx} (h : VAdj u v) : (edgeOf u v).ends = (u, v) ∨ (edgeOf u v).ends = (v, u) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · simp [edgeOf, Edge.ends, h1, Prod.ext_iff]
    omega
  · simp [edgeOf, Edge.ends, h1, Prod.ext_iff]
    omega

/-- A configuration: `ω e = true` iff the edge `e` is open. -/
abbrev Config := Edge → Bool

/-- Independent bond percolation on `ℤ²` at parameter `p` (`chapter-rotor-basic.tex` line 2496; the solution, `chapter-solutions.tex` line 5204, takes
`p = 1/2`): the edge states are the coordinates of the product measure of `bernoulliLaw p` over all the edges. -/
noncomputable def percLaw (p : ℝ) : Measure Config := Measure.infinitePi fun _ : Edge => bernoulliLaw p

theorem percLaw_isProb {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (percLaw p) := by
  haveI := bernoulliLaw_isProb h0 h1
  unfold percLaw
  infer_instance

/-- Events depending on finitely many edges: the restriction of `percLaw p` to a finite set of edges `E` is the finite product law `prodLaw`
of `Harris.lean` (the setting of the Harris inequality, `chapter-solutions.tex` line 5203). -/
theorem percLaw_map_restrict {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset Edge) :
    (percLaw p).map E.restrict = prodLaw (bernoulliLaw p) E := by
  haveI := bernoulliLaw_isProb h0 h1
  exact Measure.infinitePi_map_restrict (fun _ : Edge => bernoulliLaw p)

/-- The probability of an event that depends on the edges of `E` only is computed in the finite product space. -/
theorem percLaw_restrict_event {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset Edge) {A : Set (E → Bool)} (hA : MeasurableSet A) :
    percLaw p {ω | E.restrict ω ∈ A} = prodLaw (bernoulliLaw p) E A := by
  rw [← percLaw_map_restrict h0 h1, Measure.map_apply (Finset.measurable_restrict _) hA]
  rfl

/-! ### Rectangles and paths -/

/-- The vertex `v` lies in the rectangle `[a, b] × [c, d]` (`chapter-rotor-basic.tex` line 2496: all vertices in a product of two closed
intervals with integer endpoints). -/
def InRect (a b c d : ℤ) (v : Vtx) : Prop := a ≤ v.1 ∧ v.1 ≤ b ∧ c ≤ v.2 ∧ v.2 ≤ d

/-- The edge `e` belongs to the rectangle `[a, b] × [c, d]` (boundary edges included): both endpoints do. -/
def EdgeInRect (a b c d : ℤ) (e : Edge) : Prop := InRect a b c d e.ends.1 ∧ InRect a b c d e.ends.2

/-- `γ` is a path of open edges, with `k` steps (`chapter-rotor-basic.tex` line 2496: "a path of open edges"). -/
def IsOpenPath (ω : Config) {k : ℕ} (γ : Fin (k + 1) → Vtx) : Prop :=
  ∀ i : Fin k, VAdj (γ i.castSucc) (γ i.succ) ∧ ω (edgeOf (γ i.castSucc) (γ i.succ)) = true

/-- `[a, b] × [c, d]` has a horizontal crossing: an open path inside it from the left side `x = a` to the right side `x = b` that meets these two
sides only at its endpoints, so that it uses no edge along either side (`chapter-solutions.tex` line 5204, first paragraph). -/
def HCrossing (ω : Config) (a b c d : ℤ) : Prop :=
  ∃ (k : ℕ) (γ : Fin (k + 1) → Vtx), IsOpenPath ω γ ∧ (∀ i, InRect a b c d (γ i)) ∧ (γ 0).1 = a ∧ (γ (Fin.last k)).1 = b ∧
    (∀ i, (γ i).1 = a → i = 0) ∧ (∀ i, (γ i).1 = b → i = Fin.last k)

/-- `[a, b] × [c, d]` has a vertical crossing: the same, joining the bottom side `y = c` and the top side `y = d`. -/
def VCrossing (ω : Config) (a b c d : ℤ) : Prop :=
  ∃ (k : ℕ) (γ : Fin (k + 1) → Vtx), IsOpenPath ω γ ∧ (∀ i, InRect a b c d (γ i)) ∧ (γ 0).2 = c ∧ (γ (Fin.last k)).2 = d ∧
    (∀ i, (γ i).2 = c → i = 0) ∧ (∀ i, (γ i).2 = d → i = Fin.last k)

/-- `Π(m, n)` (`chapter-rotor-basic.tex` line 2496): the probability that `[0, m] × [0, n]` has a crossing joining its left and right sides. -/
noncomputable def crossProb (p : ℝ) (m n : ℤ) : ENNReal := percLaw p {ω | HCrossing ω 0 m 0 n}

/-- Sanity: when every edge is open, `[0, 1] × [0, 0]` has a horizontal crossing (the single edge), so `Π(1, 0) = 1`. -/
example : HCrossing (fun _ => true) 0 1 0 0 := by
  refine ⟨1, ![(0, 0), (1, 0)], ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [VAdj]
  · intro i; fin_cases i <;> simp [InRect]
  · intro i hi; fin_cases i <;> simp_all
  · intro i hi; fin_cases i <;> simp_all

/-! ### The dual lattice -/

/-- The edge of `ℤ²` crossed by the dual edge between the adjacent dual vertices `u` and `v` (`(x, y)` stands for `(x + 1/2, y + 1/2)`): the dual
edge `(x, y) - (x + 1, y)` crosses the vertical edge based at `(x + 1, y)`, and `(x, y) - (x, y + 1)` the horizontal edge based at `(x, y + 1)`. -/
def dualCrossed (u v : Vtx) : Edge := if u.2 = v.2 then ((max u.1 v.1, u.2), false) else ((u.1, max u.2 v.2), true)

/-- A path of open dual edges, with `k` steps: a dual edge is open iff the edge of `ℤ²` that it crosses is closed
(`chapter-rotor-basic.tex` line 2499, part (b)). -/
def IsDualOpenPath (ω : Config) {k : ℕ} (γ : Fin (k + 1) → Vtx) : Prop :=
  ∀ i : Fin k, VAdj (γ i.castSucc) (γ i.succ) ∧ ω (dualCrossed (γ i.castSucc) (γ i.succ)) = false

/-- The dual rectangle `R* = [1/2, m - 1/2] × [-1/2, n + 1/2]`, keeping only the duals of edges of `R = [0, m] × [0, n]`, has a vertical crossing:
a dual open path from the bottom side `y = -1/2` to the top side `y = n + 1/2` (stored as `y = -1` and `y = n`) in the dual vertices
`[0, m - 1] × [-1, n]`, crossing edges of `R` only, and meeting the two sides only at its endpoints (`chapter-rotor-basic.tex` line 2499, and
`chapter-solutions.tex` line 5206, Step 1). -/
def DualVCrossing (ω : Config) (m n : ℤ) : Prop :=
  ∃ (k : ℕ) (γ : Fin (k + 1) → Vtx), IsDualOpenPath ω γ ∧ (∀ i, InRect 0 (m - 1) (-1) n (γ i)) ∧
    (∀ i : Fin k, EdgeInRect 0 m 0 n (dualCrossed (γ i.castSucc) (γ i.succ))) ∧ (γ 0).2 = -1 ∧ (γ (Fin.last k)).2 = n ∧
    (∀ i, (γ i).2 = -1 → i = 0) ∧ (∀ i, (γ i).2 = n → i = Fin.last k)

/-- Sanity: when every edge is closed, the rectangle `[0, 1] × [0, 0]` has a dual vertical crossing: the dual edge from `(1/2, -1/2)` to
`(1/2, 1/2)` crosses the edge `(0, 0) - (1, 0)`. -/
example : DualVCrossing (fun _ => false) 1 0 := by
  refine ⟨1, ![(0, -1), (0, 0)], ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro i; fin_cases i; simp [VAdj]
  · intro i; fin_cases i <;> simp [InRect]
  · intro i; fin_cases i; simp [dualCrossed, EdgeInRect, InRect, Edge.ends]
  · intro i hi; fin_cases i <;> simp_all
  · intro i hi; fin_cases i <;> simp_all

/-! ### Symmetries of the edge field -/

/-- The configuration `ω` seen through the bijection `σ` of the edges: `e` is open iff `σ e` is open in `ω`. -/
def Config.reindex (σ : Edge ≃ Edge) (ω : Config) : Config := fun e => ω (σ e)

/-- Every bijection of the edges preserves the law of independent bond percolation (the edge variables are i.i.d.). -/
theorem measurePreserving_reindex {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (σ : Edge ≃ Edge) :
    MeasurePreserving (Config.reindex σ) (percLaw p) (percLaw p) := by
  haveI := bernoulliLaw_isProb h0 h1
  refine ⟨measurable_pi_lambda _ fun e => measurable_pi_apply _, ?_⟩
  have := Measure.infinitePi_map_piCongrLeft (X := fun _ : Edge => Bool) (fun _ : Edge => bernoulliLaw p) σ.symm
  have hf : Config.reindex σ = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Edge => Bool) σ.symm) := by
    funext ω e
    simp [Config.reindex, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  unfold percLaw
  rw [hf]
  exact this

/-- Translation of the edges by `t ∈ ℤ²` (the translation `v ↦ v + t` of the vertices). -/
def Edge.translate (t : ℤ × ℤ) : Edge ≃ Edge where
  toFun e := ((e.1.1 + t.1, e.1.2 + t.2), e.2)
  invFun e := ((e.1.1 - t.1, e.1.2 - t.2), e.2)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; simp
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; simp

/-- Reflection of the edges in the horizontal line `y = c` (`c ∈ ℤ`; the reflection `(x, y) ↦ (x, 2c - y)` of the vertices), as in the
reflection in the line `y = n` of Step 3 of the solution (`chapter-solutions.tex` line 5229). -/
def Edge.reflY (c : ℤ) : Edge ≃ Edge where
  toFun e := if e.2 then ((e.1.1, 2 * c - e.1.2), true) else ((e.1.1, 2 * c - e.1.2 - 1), false)
  invFun e := if e.2 then ((e.1.1, 2 * c - e.1.2), true) else ((e.1.1, 2 * c - e.1.2 - 1), false)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp; omega
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp; omega

/-- Reflection of the edges in the diagonal (the reflection `(x, y) ↦ (y, x)` of the vertices, which exchanges horizontal and vertical edges). -/
def Edge.swap : Edge ≃ Edge where
  toFun e := ((e.1.2, e.1.1), !e.2)
  invFun e := ((e.1.2, e.1.1), !e.2)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; simp
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; simp

/-- The edge between two adjacent vertices is carried to the edge between their images, for translations. -/
theorem edgeOf_translate (t : ℤ × ℤ) {u v : Vtx} (h : VAdj u v) :
    edgeOf (u.1 + t.1, u.2 + t.2) (v.1 + t.1, v.2 + t.2) = Edge.translate t (edgeOf u v) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · simp [edgeOf, Edge.translate, h1]
  · simp [edgeOf, Edge.translate, h1]

theorem edgeOf_reflY (c : ℤ) {u v : Vtx} (h : VAdj u v) :
    edgeOf (u.1, 2 * c - u.2) (v.1, 2 * c - v.2) = Edge.reflY c (edgeOf u v) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · have h2 : 2 * c - y = 2 * c - y' := by omega
    simp [edgeOf, Edge.reflY, h1]
  · have h2 : ¬ 2 * c - y = 2 * c - y' := by omega
    simp [edgeOf, Edge.reflY, h1, h2]; omega

theorem edgeOf_swap {u v : Vtx} (h : VAdj u v) : edgeOf (u.2, u.1) (v.2, v.1) = Edge.swap (edgeOf u v) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · have h2 : ¬ x = x' := by omega
    simp [edgeOf, Edge.swap, h1, h2]
  · have h2 : x = x' := by omega
    simp [edgeOf, Edge.swap, h1, h2]

/-! ### The frozen estimate -/

/-- `t.layer` as a library proposition (`chapter-rotor-basic.tex` line 1474; the same content as the frozen `Statement.t_layer`): there is `δ > 0` such that
for every `ℓ ≥ 1`, critical bond percolation on the half-dual lattice (independent closed edges `e_v`, `v ∈ ℤ²`, with probability `1/2`) contains a cycle of
closed edges surrounding the origin in `ccube(0, 3ℓ) ∖ ccube(0, ℓ)` with probability at least `δ`. -/
def LayerEstimate : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ENNReal.ofReal δ ≤ percHalf
      {ω | ∃ Λ : HalfCycle, Λ.IsClosedFor ω ∧ Λ.Surrounds ∧ Λ.curve ⊆ ccube (3 * ℓ) \ ccube ℓ}

end LaplacianGrowth.Percolation
