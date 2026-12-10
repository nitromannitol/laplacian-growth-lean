import LaplacianGrowth.Percolation.Square
import Mathlib.Algebra.CharP.Two

/-!
# Finitely determined events, mixed paths and the event of equal maxima

Moved unchanged from `LaplacianGrowth.Percolation.Reflection`, which imports this file. Sections: Events determined by
finitely many edges; Discrete (P): a mixed primal/dual path cannot cross a primal bottom-to-top walk; The set `F` and
the event `{M_K = M_0}`.
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-! ### Events determined by finitely many edges -/

/-- The event `A` is determined by the edges of `S`: changing the edges outside `S` does not affect membership in `A`. -/
def DetBy (S : Finset Edge) (A : Set Config) : Prop :=
  ∀ ω ω' : Config, (∀ e ∈ S, ω e = ω' e) → (ω ∈ A ↔ ω' ∈ A)

theorem DetBy.inter {S : Finset Edge} {A B : Set Config} (hA : DetBy S A) (hB : DetBy S B) : DetBy S (A ∩ B) :=
  fun ω ω' hω => and_congr (hA ω ω' hω) (hB ω ω' hω)

theorem DetBy.eq_preimage {S : Finset Edge} {A : Set Config} (hA : DetBy S A) :
    A = S.restrict ⁻¹' (S.restrict '' A) := by
  ext ω
  constructor
  · intro h; exact ⟨ω, h, rfl⟩
  · rintro ⟨ω', h', he⟩
    refine (hA ω' ω fun e he' => ?_).1 h'
    exact congrFun he ⟨e, he'⟩

theorem DetBy.measurableSet {S : Finset Edge} {A : Set Config} (hA : DetBy S A) : MeasurableSet A := by
  rw [hA.eq_preimage]
  exact (Finset.measurable_restrict S) (Set.toFinite _).measurableSet

/-- Events determined by disjoint finite sets of edges are independent under independent bond percolation. -/
theorem percLaw_inter_of_detBy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {S T : Finset Edge} (hST : Disjoint S T)
    {A B : Set Config} (hA : DetBy S A) (hB : DetBy T B) :
    percLaw p (A ∩ B) = percLaw p A * percLaw p B := by
  haveI := bernoulliLaw_isProb h0 h1
  haveI := percLaw_isProb h0 h1
  have hind : ProbabilityTheory.iIndepFun (fun (e : Edge) (ω : Config) => ω e) (percLaw p) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : Edge => fun b : Bool => b) (fun _ => measurable_id)
  have hI := hind.indepFun_finset S T hST (fun e => measurable_pi_apply e)
  have hA' := (Set.toFinite (S.restrict '' A)).measurableSet
  have hB' := (Set.toFinite (T.restrict '' B)).measurableSet
  have := hI.measure_inter_preimage_eq_mul _ _ hA' hB'
  have eA := hA.eq_preimage
  have eB := hB.eq_preimage
  rw [eA, eB]
  exact this

/-- Conditioning on a partition (`chapter-solutions.tex` lines 5232 and 5249-5250: "summing over the values `M_0` of `M_K`"):
if `V` is covered by disjoint events `A i`, each event `A i` is independent of an event `Y i` of probability at least `c`, and
`A i ∩ Y i ⊆ X`, then `c * P(V) ≤ P(X)`. -/
theorem mul_le_of_partition {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} [Countable ι]
    {A Y : ι → Set Ω} {X V : Set Ω} {c : ENNReal} (hAm : ∀ i, MeasurableSet (A i)) (hYm : ∀ i, MeasurableSet (Y i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hV : V ⊆ ⋃ i, A i)
    (hind : ∀ i, μ (A i ∩ Y i) = μ (A i) * μ (Y i)) (hY : ∀ i, μ (A i) ≠ 0 → c ≤ μ (Y i))
    (hX : ∀ i, A i ∩ Y i ⊆ X) : c * μ V ≤ μ X := by
  calc c * μ V ≤ c * μ (⋃ i, A i) := by gcongr
    _ = c * ∑' i, μ (A i) := by rw [measure_iUnion hdisj hAm]
    _ = ∑' i, c * μ (A i) := by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' i, μ (A i ∩ Y i) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [hind i]
        by_cases h : μ (A i) = 0
        · simp [h]
        · calc c * μ (A i) = μ (A i) * c := mul_comm _ _
            _ ≤ μ (A i) * μ (Y i) := by gcongr; exact hY i h
    _ = μ (⋃ i, A i ∩ Y i) := by
        rw [measure_iUnion]
        · intro i j hij
          exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        · exact fun i => (hAm i).inter (hYm i)
    _ ≤ μ X := measure_mono (Set.iUnion_subset hX)

/-! ### Discrete (P): a mixed primal/dual path cannot cross a primal bottom-to-top walk

The solution uses (P) (Jordan curve theorem) for a continuous path made of a primal path, a segment from a corner `w` to the center `q` of a
unit square, and a dual path (line 5245). The substitute is a mod-2 count of the vertical steps of the barrier walk `W`. -/

section Mixed

open Finset Classical

/-- The number (mod 2) of vertical steps of the walk `W` at a column `< x` between the rows `s` and `s + 1`. -/
noncomputable def vcnt (k : ℕ) (W : ℕ → Vtx) (x s : ℤ) : ZMod 2 :=
  ∑ i ∈ range k, if (W i).1 = (W (i + 1)).1 ∧ (W i).1 < x ∧ min (W i).2 (W (i + 1)).2 = s then 1 else 0

/-- A walk of `k` steps from the row `0` to the row `N` in the columns `[0, M - 1]` (the barrier: a path joining the bottom and the top). -/
structure BarrierWalk (k : ℕ) (W : ℕ → Vtx) (N M : ℤ) : Prop where
  mem : ∀ i ≤ k, 0 ≤ (W i).1 ∧ (W i).1 < M ∧ 0 ≤ (W i).2 ∧ (W i).2 ≤ N
  step : ∀ i < k, VAdj (W i) (W (i + 1))
  start : (W 0).2 = 0
  stop : (W k).2 = N

variable {k : ℕ} {W : ℕ → Vtx} {N M : ℤ}

theorem vcnt_col {x s : ℤ}
    (hno : ∀ i < k, (W i).1 = (W (i + 1)).1 → (W i).1 = x → min (W i).2 (W (i + 1)).2 = s → False) :
    vcnt k W (x + 1) s = vcnt k W x s := by
  unfold vcnt
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hno i (Finset.mem_range.1 hi)
  have h' : ¬ ((W i).1 = (W (i + 1)).1 ∧ (W i).1 = x ∧ min (W i).2 (W (i + 1)).2 = s) := fun hh => h hh.1 hh.2.1 hh.2.2
  split_ifs <;> first | rfl | (exfalso; omega)

theorem term_row (u v : Vtx) (x s : ℤ) (hadj : VAdj u v) (hno : u.2 = s + 1 → v.2 = s + 1 → (u.1 < x ↔ v.1 < x)) :
    (if ((u.1 < x ∧ u.2 = s + 1) ↔ (v.1 < x ∧ v.2 = s + 1)) then (0 : ZMod 2) else 1) =
      (if u.1 = v.1 ∧ u.1 < x ∧ min u.2 v.2 = s then 1 else 0) + (if u.1 = v.1 ∧ u.1 < x ∧ min u.2 v.2 = s + 1 then 1 else 0) := by
  unfold VAdj at hadj
  split_ifs <;> first | rfl | (exfalso; omega)

theorem vcnt_row (hW : BarrierWalk k W N M) {x s : ℤ} (hs0 : 0 ≤ s) (hs1 : s + 2 ≤ N)
    (hno : ∀ i < k, (W i).2 = s + 1 → (W (i + 1)).2 = s + 1 → ((W i).1 < x ↔ (W (i + 1)).1 < x)) :
    vcnt k W x s = vcnt k W x (s + 1) := by
  have h := walk_boundary_parity2 W (fun v => v.1 < x ∧ v.2 = s + 1) k
  have h0 : ¬ ((W 0).1 < x ∧ (W 0).2 = s + 1) := by have := hW.start; omega
  have hk : ¬ ((W k).1 < x ∧ (W k).2 = s + 1) := by have := hW.stop; omega
  rw [if_pos (iff_of_false h0 hk)] at h
  have h2 : vcnt k W x s + vcnt k W x (s + 1) = 0 := by
    rw [← h]
    unfold vcnt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    convert (term_row _ _ x s (hW.step i (Finset.mem_range.1 hi)) (hno i (Finset.mem_range.1 hi))).symm using 2
  exact CharTwo.add_eq_zero.1 h2

theorem term_total (u v : Vtx) (M s : ℤ) (hadj : VAdj u v) (hu : u.1 < M) :
    (if (u.2 ≤ s ↔ v.2 ≤ s) then (0 : ZMod 2) else 1) = if u.1 = v.1 ∧ u.1 < M ∧ min u.2 v.2 = s then 1 else 0 := by
  unfold VAdj at hadj
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A bottom-to-top walk makes an odd number of vertical steps in each strip. -/
theorem vcnt_total (hW : BarrierWalk k W N M) {s : ℤ} (hs0 : 0 ≤ s) (hs1 : s + 1 ≤ N) : vcnt k W M s = 1 := by
  have h := walk_boundary_parity2 W (fun v => v.2 ≤ s) k
  have h0 : (W 0).2 ≤ s := by have := hW.start; omega
  have hk : ¬ (W k).2 ≤ s := by have := hW.stop; omega
  rw [if_neg (fun hh => hk (hh.1 h0))] at h
  rw [← h]
  unfold vcnt
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  convert (term_total _ _ M s (hW.step i hi') (hW.mem i hi'.le).2.1).symm using 2

theorem vcnt_nonpos (hW : BarrierWalk k W N M) {x : ℤ} (hx : x ≤ 0) (s : ℤ) : vcnt k W x s = 0 := by
  unfold vcnt
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hW.mem i (Finset.mem_range.1 hi).le
  rw [if_neg]
  omega

theorem vcnt_large (hW : BarrierWalk k W N M) {x : ℤ} (hx : M ≤ x) (s : ℤ) : vcnt k W x s = vcnt k W M s := by
  unfold vcnt
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hW.mem i (Finset.mem_range.1 hi).le
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The vertex `u` is not on the walk `W`. -/
def OffW (k : ℕ) (W : ℕ → Vtx) (u : Vtx) : Prop := ∀ i ≤ k, W i ≠ u

theorem vcnt_col_off (hW : BarrierWalk k W N M) {x s y : ℤ} (hy : y = s ∨ y = s + 1) (hoff : OffW k W (x, y)) :
    vcnt k W (x + 1) s = vcnt k W x s := by
  refine vcnt_col fun i hi h1 h2 h3 => ?_
  have hadj := hW.step i hi
  unfold VAdj at hadj
  by_cases h4 : (W i).2 = s
  · rcases hy with rfl | rfl
    · exact hoff i hi.le (Prod.ext (by simp; omega) (by simp; omega))
    · exact hoff (i + 1) hi (Prod.ext (by simp; omega) (by simp; omega))
  · rcases hy with rfl | rfl
    · exact hoff (i + 1) hi (Prod.ext (by simp; omega) (by simp; omega))
    · exact hoff i hi.le (Prod.ext (by simp; omega) (by simp; omega))

theorem vcnt_row_edge (hW : BarrierWalk k W N M) {x s : ℤ} (hs0 : 0 ≤ s) (hs1 : s + 2 ≤ N)
    (hedge : ∀ i < k, (W i).2 = s + 1 → (W (i + 1)).2 = s + 1 →
      ((W i).1 = x - 1 ∧ (W (i + 1)).1 = x ∨ (W i).1 = x ∧ (W (i + 1)).1 = x - 1) → False) :
    vcnt k W x s = vcnt k W x (s + 1) := by
  refine vcnt_row hW hs0 hs1 fun i hi h1 h2 => ?_
  have hadj := hW.step i hi
  have h := hedge i hi h1 h2
  unfold VAdj at hadj
  constructor <;> intro hh <;> by_contra hc <;> apply h <;> omega

theorem vcnt_row_off (hW : BarrierWalk k W N M) {x s : ℤ} (hs0 : 0 ≤ s) (hs1 : s + 2 ≤ N) (hoff : OffW k W (x, s + 1)) :
    vcnt k W x s = vcnt k W x (s + 1) := by
  refine vcnt_row_edge hW hs0 hs1 fun i hi h1 h2 h3 => ?_
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hoff (i + 1) hi (Prod.ext (by simp; omega) (by simp; omega))
  · exact hoff i hi.le (Prod.ext (by simp; omega) (by simp; omega))

/-- Primal vertices and dual vertices, the nodes of a mixed path: `(false, u)` is the vertex `u` and `(true, d)` the dual vertex `d`
(standing for `d + (1/2, 1/2)`). -/
abbrev Node := Bool × Vtx

/-- `w` is a corner of the unit square centered at the dual vertex `d`. -/
def Corner (d w : Vtx) : Prop := (w.1 = d.1 ∨ w.1 = d.1 + 1) ∧ (w.2 = d.2 ∨ w.2 = d.2 + 1)

/-- A step of a mixed path avoiding the barrier `W`: a step of `ℤ²` between vertices off `W`; a dual step crossing an edge not used by `W`; or the
segment between the center of a unit square and one of its corners, which is off `W`. -/
def NStep (k : ℕ) (W : ℕ → Vtx) : Node → Node → Prop
  | (false, u), (false, v) => VAdj u v ∧ OffW k W u ∧ OffW k W v
  | (true, d), (true, d') => VAdj d d' ∧ ∀ i < k, edgeOf (W i) (W (i + 1)) ≠ dualCrossed d d'
  | (true, d), (false, w) => Corner d w ∧ OffW k W w
  | (false, w), (true, d) => Corner d w ∧ OffW k W w

/-- The column bound of a node: `x` for a vertex `(x, y)`, `a + 1` for the dual vertex `(a, b)`. -/
def Node.xc : Node → ℤ
  | (false, u) => u.1
  | (true, d) => d.1 + 1

/-- The strip of a node. -/
def Node.sc (N : ℤ) : Node → ℤ
  | (false, u) => min u.2 (N - 1)
  | (true, d) => d.2

/-- The nodes lie between the rows `0` and `N` (vertices) and in the strips `0, …, N - 1` (dual vertices). -/
def Node.ok (N : ℤ) : Node → Prop
  | (false, u) => 0 ≤ u.2 ∧ u.2 ≤ N
  | (true, d) => 0 ≤ d.2 ∧ d.2 ≤ N - 1

/-- The parity attached to a node. -/
noncomputable def Node.par (k : ℕ) (W : ℕ → Vtx) (N : ℤ) (z : Node) : ZMod 2 := vcnt k W z.xc (z.sc N)

theorem pp_step_ordered (hW : BarrierWalk k W N M) {u v : Vtx} (hu : OffW k W u) (hv : OffW k W v)
    (hu' : 0 ≤ u.2 ∧ u.2 ≤ N) (hv' : 0 ≤ v.2 ∧ v.2 ≤ N) (h : (u.2 = v.2 ∧ v.1 = u.1 + 1) ∨ (u.1 = v.1 ∧ v.2 = u.2 + 1)) :
    vcnt k W u.1 (min u.2 (N - 1)) = vcnt k W v.1 (min v.2 (N - 1)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← h1]
    exact (vcnt_col_off hW (x := u.1) (s := min u.2 (N - 1)) (y := u.2) (by omega) hu).symm
  · rw [← h1]
    by_cases hc : v.2 ≤ N - 1
    · have := vcnt_row_off hW (x := u.1) (s := u.2) (by omega) (by omega) (by rw [h1, ← h2]; exact hv)
      rw [min_eq_left (by omega), min_eq_left hc, h2]
      exact this
    · rw [min_eq_right (by omega), min_eq_right (by omega)]

theorem pp_step (hW : BarrierWalk k W N M) {u v : Vtx} (hadj : VAdj u v) (hu : OffW k W u) (hv : OffW k W v)
    (hu' : 0 ≤ u.2 ∧ u.2 ≤ N) (hv' : 0 ≤ v.2 ∧ v.2 ≤ N) :
    vcnt k W u.1 (min u.2 (N - 1)) = vcnt k W v.1 (min v.2 (N - 1)) := by
  unfold VAdj at hadj
  by_cases h : (u.2 = v.2 ∧ v.1 = u.1 + 1) ∨ (u.1 = v.1 ∧ v.2 = u.2 + 1)
  · exact pp_step_ordered hW hu hv hu' hv' h
  · exact (pp_step_ordered hW hv hu hv' hu' (by omega)).symm

theorem dd_step_ordered (hW : BarrierWalk k W N M) {a b a' b' : ℤ} (hb : 0 ≤ b ∧ b ≤ N - 1) (hb' : 0 ≤ b' ∧ b' ≤ N - 1)
    (h : (b = b' ∧ a' = a + 1) ∨ (a = a' ∧ b' = b + 1))
    (hd : ∀ i < k, edgeOf (W i) (W (i + 1)) ≠ dualCrossed (a, b) (a', b')) :
    vcnt k W (a + 1) b = vcnt k W (a' + 1) b' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    refine (vcnt_col (x := a + 1) (s := b) fun i hi e1 e2 e3 => hd i hi ?_).symm
    have hadj := hW.step i hi
    unfold VAdj at hadj
    have hne : (W i).2 ≠ (W (i + 1)).2 := by omega
    rw [dc_h1]
    simp only [edgeOf, if_neg hne]
    exact Prod.ext (Prod.ext (by simp; omega) (by simp; omega)) rfl
  · subst h1; subst h2
    refine vcnt_row_edge hW (x := a + 1) (s := b) hb.1 (by omega) fun i hi e1 e2 e3 => hd i hi ?_
    rw [dc_v1]
    simp only [edgeOf, if_pos (e1.trans e2.symm)]
    exact Prod.ext (Prod.ext (by simp; omega) (by simp; omega)) rfl

theorem dd_step (hW : BarrierWalk k W N M) {a b a' b' : ℤ} (hb : 0 ≤ b ∧ b ≤ N - 1) (hb' : 0 ≤ b' ∧ b' ≤ N - 1)
    (hadj : VAdj (a, b) (a', b'))
    (hd : ∀ i < k, edgeOf (W i) (W (i + 1)) ≠ dualCrossed (a, b) (a', b')) :
    vcnt k W (a + 1) b = vcnt k W (a' + 1) b' := by
  unfold VAdj at hadj
  simp only at hadj
  by_cases h : (b = b' ∧ a' = a + 1) ∨ (a = a' ∧ b' = b + 1)
  · exact dd_step_ordered hW hb hb' h hd
  · refine (dd_step_ordered hW hb' hb (by omega) ?_).symm
    rw [dualCrossed_comm (by unfold VAdj; simp only; omega)]
    exact hd

theorem dp_step (hW : BarrierWalk k W N M) {a b x y : ℤ} (hb : 0 ≤ b ∧ b ≤ N - 1) (hy : 0 ≤ y ∧ y ≤ N)
    (hc : (x = a ∨ x = a + 1) ∧ (y = b ∨ y = b + 1)) (hoff : OffW k W (x, y)) :
    vcnt k W (a + 1) b = vcnt k W x (min y (N - 1)) := by
  obtain ⟨hx, hy'⟩ := hc
  rcases hx with rfl | rfl <;> rcases hy' with rfl | rfl
  · rw [min_eq_left (by omega)]
    exact vcnt_col_off hW (x := x) (s := y) (y := y) (Or.inl rfl) hoff
  · rw [vcnt_col_off hW (x := x) (s := b) (y := b + 1) (Or.inr rfl) hoff]
    by_cases hb1 : b + 1 ≤ N - 1
    · rw [min_eq_left hb1]
      exact vcnt_row_off hW (x := x) (s := b) hb.1 (by omega) hoff
    · rw [min_eq_right (by omega), show N - 1 = b by omega]
  · rw [min_eq_left (by omega)]
  · by_cases hb1 : b + 1 ≤ N - 1
    · rw [min_eq_left hb1]
      exact vcnt_row_off hW (x := a + 1) (s := b) hb.1 (by omega) hoff
    · rw [min_eq_right (by omega), show N - 1 = b by omega]

/-- Along a step of a mixed path the parity does not change. -/
theorem nstep_par (hW : BarrierWalk k W N M) {z z' : Node} (hz : Node.ok N z) (hz' : Node.ok N z') (h : NStep k W z z') :
    Node.par k W N z = Node.par k W N z' := by
  obtain ⟨b1, u⟩ := z
  obtain ⟨b2, v⟩ := z'
  cases b1 <;> cases b2
  · exact pp_step hW h.1 h.2.1 h.2.2 hz hz'
  · obtain ⟨a, b⟩ := v
    exact (dp_step hW hz' hz h.1 h.2).symm
  · obtain ⟨a, b⟩ := u
    exact dp_step hW hz hz' h.1 h.2
  · obtain ⟨a, b⟩ := u
    obtain ⟨a', b'⟩ := v
    exact dd_step hW hz hz' h.1 h.2

/-- **Discrete (P)** (`chapter-solutions.tex` lines 5213, 5244): a walk `W` from the bottom to the top of the rectangle
`[0, M - 1] × [0, N]` and a mixed path (primal steps off `W`, dual steps crossing edges not used by `W`, and segments from the center of a unit
square to a corner off `W`) cannot join the left side to the right side: the parity of vertical steps of `W` to the left of the path is
constant along it, `0` at the start and `1` at the end.

DIFFERENCE OF FORM (E-064): (P) at line 5245, proved for this instance by a mod-2 count along the barrier walk. -/
theorem no_mixed_path (hW : BarrierWalk k W N M) (hN : 1 ≤ N) {l : ℕ} (z : ℕ → Node) (hz : ∀ i < l, NStep k W (z i) (z (i + 1)))
    (hok : ∀ i ≤ l, Node.ok N (z i)) (h0 : (z 0).xc ≤ 0) (hl : M ≤ (z l).xc) : False := by
  have hconst : ∀ i ≤ l, Node.par k W N (z i) = Node.par k W N (z 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact (nstep_par hW (hok i (by omega)) (hok (i + 1) hi) (hz i (by omega))).symm
  have e0 : Node.par k W N (z 0) = 0 := vcnt_nonpos hW h0 _
  have e1 : Node.par k W N (z l) = 1 := by
    unfold Node.par
    rw [vcnt_large hW hl]
    have hokl := hok l le_rfl
    rcases hzl : z l with ⟨b, u⟩
    rw [hzl] at hokl
    cases b
    · simp only [Node.ok] at hokl
      exact vcnt_total hW (by simp only [Node.sc]; omega) (by simp only [Node.sc]; omega)
    · simp only [Node.ok] at hokl
      exact vcnt_total hW (by simp only [Node.sc]; omega) (by simp only [Node.sc]; omega)
  have := hconst l le_rfl
  rw [e1, e0] at this
  exact absurd this (by decide)

end Mixed

/-- The bijection of the edges behind the passage from the dual lattice to `ℤ²` for `K`: it sends the edge of `K' = [0, n + 1] × [0, n - 1]`
(the rectangle `K` translated by `(1/2, -1/2)`) to the edge of `ℤ²` that its dual crosses in the original frame. -/
def Edge.kap : Edge ≃ Edge where
  toFun e := if e.2 then (e.1, false) else ((e.1.1 - 1, e.1.2 + 1), true)
  invFun e := if e.2 then ((e.1.1 + 1, e.1.2 - 1), false) else (e.1, true)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp

/-- The configuration of `K'` obtained from `ω`: an edge of `K'` is open iff the edge of `ℤ²` crossed by its dual is closed
(`chapter-solutions.tex` line 5231: "Step 1 applies to rectangles of the dual lattice, with the roles of the two lattices exchanged"). -/
def Config.kT (ω : Config) : Config := fun e => !ω (Edge.kap e)

/-- The vertices of the dual of `K'` are the vertices of `ℤ²`, shifted by `(0, -1)`. -/
def dn (v : Vtx) : Vtx := (v.1, v.2 - 1)

/-- The edge of `K'` crossed by the dual edge `d d'` is carried by `kap` to the edge of `ℤ²` between the shifted vertices. -/
theorem kap_dualCrossed {d d' : Vtx} (h : VAdj d d') : Edge.kap (dualCrossed d d') = edgeOf (d.1, d.2 + 1) (d'.1, d'.2 + 1) := by
  obtain ⟨x, y⟩ := d
  obtain ⟨x', y'⟩ := d'
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · have h2 : ¬ x = x' := by omega
    simp [dualCrossed, edgeOf, Edge.kap, h1]
    omega
  · have h2 : x = x' := by omega
    simp [dualCrossed, edgeOf, Edge.kap, h1]
    omega

theorem kT_dualCrossed {d d' : Vtx} (h : VAdj d d') (ω : Config) :
    Config.kT ω (dualCrossed d d') = !ω (edgeOf (d.1, d.2 + 1) (d'.1, d'.2 + 1)) := by
  simp only [Config.kT, kap_dualCrossed h]

theorem edgeInRect_dualCrossed' {m' n' : ℤ} {a b : Vtx} (hab : VAdj a b) (ha : InRect 0 (m' - 1) (-1) n' a)
    (hb : InRect 0 (m' - 1) (-1) n' b) (h1 : ¬ (a.2 = -1 ∧ b.2 = -1)) (h2 : ¬ (a.2 = n' ∧ b.2 = n')) :
    EdgeInRect 0 m' 0 n' (dualCrossed a b) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  simp only [InRect, VAdj] at ha hb hab h1 h2
  by_cases hy : y = y'
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega

/-- A vertical crossing of `Q = [0, n] × [0, n]` is a vertical crossing of the dual of `K'` (`chapter-solutions.tex` line 5231: "a vertical crossing of `Q`
uses no edge along its top or bottom side"). -/
theorem dualVCrossing_kT {n : ℤ} {ω : Config} (h : VCrossing ω 0 n 0 n) : DualVCrossing (Config.kT ω) (n + 1) (n - 1) := by
  obtain ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩ := h
  have hR' : ∀ i, InRect 0 (n + 1 - 1) (-1) (n - 1) (dn (γ i)) := fun i => by
    have := hR i
    simp only [InRect, dn, add_sub_cancel_right] at this ⊢
    omega
  have hadj : ∀ i : Fin k, VAdj (dn (γ i.castSucc)) (dn (γ i.succ)) := fun i => by
    have := (hγ i).1
    simp only [VAdj, dn] at this ⊢
    omega
  refine ⟨k, fun i => dn (γ i), fun i => ⟨hadj i, ?_⟩, hR', fun i => ?_, by simp [dn, h0], by simp [dn, hl], fun i hi => ?_, fun i hi => ?_⟩
  · rw [kT_dualCrossed (hadj i)]
    have := (hγ i).2
    simp only [dn, sub_add_cancel]
    simp [this]
  · refine edgeInRect_dualCrossed' (hadj i) (hR' _) (hR' _) ?_ ?_
    · rintro ⟨e1, e2⟩
      have a1 := hb i.castSucc (by simp only [dn] at e1; omega)
      have a2 := hb i.succ (by simp only [dn] at e2; omega)
      exact absurd (a1.trans a2.symm) (Fin.castSucc_lt_succ).ne
    · rintro ⟨e1, e2⟩
      have a1 := ht i.castSucc (by simp only [dn] at e1; omega)
      have a2 := ht i.succ (by simp only [dn] at e2; omega)
      exact absurd (a1.trans a2.symm) (Fin.castSucc_lt_succ).ne
  · exact hb i (by simp only [dn] at hi; omega)
  · exact ht i (by simp only [dn] at hi; omega)

/-- `MSet_closed` with the hypothesis that `M` misses the right side instead of the absence of a horizontal crossing. -/
theorem MSet_closed' {ω : Config} {m n : ℤ} (hright : ∀ y, ¬ MSet ω m n (m, y)) {u v : Vtx} (hu : InRect 0 m 0 n u)
    (hv : InRect 0 m 0 n v) (hadj : VAdj u v) (hopen : ω (edgeOf u v) = true) : MSet ω m n u ↔ MSet ω m n v := by
  by_cases hside : u.1 = v.1 ∧ (u.1 = 0 ∨ u.1 = m)
  · obtain ⟨h1, h2 | h2⟩ := hside
    · have hu' : u = (0, u.2) := Prod.ext h2 rfl
      have hv' : v = (0, v.2) := Prod.ext (by rw [← h1, h2]) rfl
      unfold InRect at hu hv
      exact iff_of_true (hu' ▸ MSet_left (by omega) _ hu.2.2.1 hu.2.2.2) (hv' ▸ MSet_left (by omega) _ hv.2.2.1 hv.2.2.2)
    · have hu' : u = (m, u.2) := Prod.ext h2 rfl
      have hv' : v = (m, v.2) := Prod.ext (by rw [← h1, h2]) rfl
      exact iff_of_false (hu' ▸ hright _) (hv' ▸ hright _)
  · constructor
    · intro h
      obtain ⟨u0, hu0, h0, hr⟩ := h
      exact ⟨u0, hu0, h0, hr.tail ⟨hu, hv, hadj, hopen, hside⟩⟩
    · intro h
      obtain ⟨u0, hu0, h0, hr⟩ := h
      refine ⟨u0, hu0, h0, hr.tail ⟨hv, hu, vadj_symm hadj, by rw [edgeOf_comm (vadj_symm hadj)]; exact hopen, ?_⟩⟩
      rintro ⟨h1, h2⟩
      exact hside ⟨h1.symm, by omega⟩

/-- An edge of `K'` with exactly one endpoint in the set `P`. -/
def BndP (n : ℤ) (P : Vtx → Prop) (e : Edge) : Prop :=
  EdgeInRect 0 (n + 1) 0 (n - 1) e ∧ ¬ (P e.ends.1 ↔ P e.ends.2)

/-- A vertical crossing of `Q = [0, n]²`, as a walk, all of whose edges are duals of edges of `K` with exactly one endpoint in `P` (`chapter-solutions.tex`
line 5234: "a vertical crossing `γ` of `Q` whose edges are duals of edges of `K` with exactly one endpoint in `M_0`"). -/
structure GoodFor (n : ℤ) (P : Vtx → Prop) (k : ℕ) (γ : ℕ → Vtx) : Prop where
  mem : ∀ i ≤ k, InRect 0 n 0 n (γ i)
  start : (γ 0).2 = 0
  stop : (γ k).2 = n
  first : ∀ t ≤ k, (γ t).2 = 0 → t = 0
  last : ∀ t ≤ k, (γ t).2 = n → t = k
  step : ∀ i < k, VAdj (γ i) (γ (i + 1)) ∧ BndP n P (dualCrossed (dn (γ i)) (dn (γ (i + 1))))

/-- If `Q` has a vertical crossing, there is a good walk for `M_K` (`chapter-solutions.tex` lines 5231 and 5233). -/
theorem exists_good {n : ℤ} (hn : 1 ≤ n) {ω : Config} (hV : VCrossing ω 0 n 0 n) :
    ∃ (k : ℕ) (γ : ℕ → Vtx), GoodFor n (MSet (Config.kT ω) (n + 1) (n - 1)) k γ := by
  have hno : ¬ HCrossing (Config.kT ω) 0 (n + 1) 0 (n - 1) := fun h =>
    not_hcrossing_and_dualVCrossing (n + 1) (n - 1) _ h (dualVCrossing_kT hV)
  obtain ⟨k, γ, hmem, hstep, h0, hk, hfirst, hlast⟩ := exists_boundary_walk hno (by omega) (by omega)
  have hdn : ∀ i, dn ((γ i).1, (γ i).2 + 1) = γ i := fun i => by simp [dn]
  refine ⟨k, fun i => ((γ i).1, (γ i).2 + 1), ⟨fun i hi => ?_, by simpa using h0 ▸ rfl, ?_, fun t ht h => hfirst t ht (by simp at h; omega),
    fun t ht h => hlast t ht (by simp at h; omega), fun i hi => ?_⟩⟩
  · have := hmem i hi
    simp only [InRect, add_sub_cancel_right] at this ⊢
    omega
  · simp [hk]
  · have h := hstep i hi
    have hm1 := hmem i hi.le
    have hm2 := hmem (i + 1) hi
    refine ⟨?_, ?_⟩
    · have := h.1
      simp only [VAdj] at this ⊢
      omega
    · rw [hdn, hdn]
      exact h.2

/-- The edges of `Q` along a good walk are open for every configuration whose `M_K` is `P` (and `P` misses the right side): the edges with exactly one
endpoint in `M_K` are closed in the exchanged configuration, i.e. open in `ω'` (`chapter-solutions.tex` lines 5231 and 5234: "`γ` is open on `{M_K = M_0}`"). -/
theorem GoodFor.open_of {n : ℤ} {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} {ω' : Config}
    (hP : ∀ v, P v ↔ MSet (Config.kT ω') (n + 1) (n - 1) v) (hright : ∀ y, ¬ P (n + 1, y)) (hg : GoodFor n P k γ) :
    ∀ i < k, ω' (edgeOf (γ i) (γ (i + 1))) = true := by
  intro i hi
  obtain ⟨hadj, hE, hne⟩ := hg.step i hi
  have hadj' : VAdj (dn (γ i)) (dn (γ (i + 1))) := by
    have := hadj
    simp only [VAdj, dn] at this ⊢
    omega
  by_contra hf
  have hfalse : ω' (edgeOf (γ i) (γ (i + 1))) = false := by simpa using hf
  have hcl : Config.kT ω' (edgeOf (dualCrossed (dn (γ i)) (dn (γ (i + 1)))).ends.1 (dualCrossed (dn (γ i)) (dn (γ (i + 1)))).ends.2) = true := by
    rw [edgeOf_ends_self, kT_dualCrossed hadj']
    simp [dn, hfalse]
  apply hne
  exact MSet_closed' (fun y h => hright y ((hP _).2 h)) hE.1 hE.2 (vadj_ends _) hcl |> fun h => by
    rw [hP, hP]; exact h

/-! ### The set `F` and the event `{M_K = M_0}` -/

theorem kap_edgeOf {u v : Vtx} (h : VAdj u v) : Edge.kap (edgeOf u v) = dualCrossed (u.1 - 1, u.2) (v.1 - 1, v.2) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · have h2 : ¬ x = x' := by omega
    simp [dualCrossed, edgeOf, Edge.kap, h1]
    omega
  · have h2 : x = x' := by omega
    simp [dualCrossed, edgeOf, Edge.kap, h1]
    omega

theorem kap_edgeOf_inQ {n : ℤ} {u v : Vtx} (hu : InRect 0 (n + 1) 0 (n - 1) u) (hv : InRect 0 (n + 1) 0 (n - 1) v) (hadj : VAdj u v)
    (hside : ¬ (u.1 = v.1 ∧ (u.1 = 0 ∨ u.1 = n + 1))) : EdgeInRect 0 n 0 n (Edge.kap (edgeOf u v)) := by
  rw [kap_edgeOf hadj]
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [InRect, VAdj] at hu hv hadj hside
  by_cases hy : y = y'
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega
  · simp [dualCrossed, EdgeInRect, InRect, Edge.ends, hy]
    omega

/-- The set `F` of the solution (`chapter-solutions.tex` line 5231): the edges of `Q` whose duals are edges of `K` with an endpoint in `P`. -/
def InF (n : ℤ) (P : Vtx → Prop) (e : Edge) : Prop :=
  EdgeInRect 0 n 0 n e ∧ EdgeInRect 0 (n + 1) 0 (n - 1) (Edge.kap.symm e) ∧ (P (Edge.kap.symm e).ends.1 ∨ P (Edge.kap.symm e).ends.2)

open Classical in
/-- `F` as a finite set of edges. -/
noncomputable def Fset (n : ℤ) (P : Vtx → Prop) : Finset Edge :=
  (((Finset.Icc 0 n) ×ˢ (Finset.Icc 0 n)) ×ˢ (Finset.univ : Finset Bool)).filter (InF n P)

theorem mem_Fset {n : ℤ} {P : Vtx → Prop} {e : Edge} : e ∈ Fset n P ↔ InF n P e := by
  classical
  unfold Fset
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : InRect 0 n 0 n e.ends.1 := h.1.1
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  simp only [InRect, Edge.ends] at h1
  omega

/-- If two configurations agree on `F`, the exchanged configurations agree on every edge of `K'` between vertices of `K'` one of which is in `P`. -/
theorem kT_agree {n : ℤ} {P : Vtx → Prop} {ω ω' : Config} (hag : ∀ e ∈ Fset n P, ω e = ω' e) {u v : Vtx}
    (hu : InRect 0 (n + 1) 0 (n - 1) u) (hv : InRect 0 (n + 1) 0 (n - 1) v) (hadj : VAdj u v)
    (hside : ¬ (u.1 = v.1 ∧ (u.1 = 0 ∨ u.1 = n + 1))) (hP : P u ∨ P v) :
    Config.kT ω (edgeOf u v) = Config.kT ω' (edgeOf u v) := by
  have hmem : Edge.kap (edgeOf u v) ∈ Fset n P := by
    rw [mem_Fset]
    refine ⟨kap_edgeOf_inQ hu hv hadj hside, ?_⟩
    rw [Equiv.symm_apply_apply]
    rcases edgeOf_ends hadj with h | h
    · refine ⟨by rw [EdgeInRect, h]; exact ⟨hu, hv⟩, ?_⟩
      rw [h]; exact hP
    · refine ⟨by rw [EdgeInRect, h]; exact ⟨hv, hu⟩, ?_⟩
      rw [h]; exact hP.symm
  unfold Config.kT
  rw [hag _ hmem]

/-- The event `{M_K = M_0}` is determined by the edges of `F` (`chapter-solutions.tex` line 5231). -/
theorem detBy_Mevent (n : ℤ) (P : Vtx → Prop) :
    DetBy (Fset n P) {ω | ∀ v, P v ↔ MSet (Config.kT ω) (n + 1) (n - 1) v} := by
  have key : ∀ ω ω' : Config, (∀ e ∈ Fset n P, ω e = ω' e) →
      (∀ v, P v ↔ MSet (Config.kT ω) (n + 1) (n - 1) v) → (∀ v, P v ↔ MSet (Config.kT ω') (n + 1) (n - 1) v) := by
    intro ω ω' hag hω v
    constructor
    · intro hv
      obtain ⟨u0, hu0, h0, hr⟩ := (hω v).1 hv
      refine ⟨u0, hu0, h0, ?_⟩
      have : ∀ b, Relation.ReflTransGen (MStep (Config.kT ω) (n + 1) (n - 1)) u0 b →
          Relation.ReflTransGen (MStep (Config.kT ω') (n + 1) (n - 1)) u0 b := by
        intro b hb
        induction hb with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c hab hbc ih =>
          have hPb : P b := (hω b).2 ⟨u0, hu0, h0, hab⟩
          obtain ⟨hb1, hc1, hadj, hopen, hside⟩ := hbc
          refine ih.tail ⟨hb1, hc1, hadj, ?_, hside⟩
          rw [← kT_agree hag hb1 hc1 hadj hside (Or.inl hPb)]
          exact hopen
      exact this v hr
    · rintro ⟨u0, hu0, h0, hr⟩
      have : ∀ b, Relation.ReflTransGen (MStep (Config.kT ω') (n + 1) (n - 1)) u0 b →
          P b ∧ Relation.ReflTransGen (MStep (Config.kT ω) (n + 1) (n - 1)) u0 b := by
        intro b hb
        induction hb with
        | refl =>
          exact ⟨(hω u0).2 ⟨u0, hu0, h0, Relation.ReflTransGen.refl⟩, Relation.ReflTransGen.refl⟩
        | @tail b c hab hbc ih =>
          obtain ⟨hPb, hch⟩ := ih
          obtain ⟨hb1, hc1, hadj, hopen, hside⟩ := hbc
          have hstep : MStep (Config.kT ω) (n + 1) (n - 1) b c := by
            refine ⟨hb1, hc1, hadj, ?_, hside⟩
            rw [kT_agree hag hb1 hc1 hadj hside (Or.inl hPb)]
            exact hopen
          exact ⟨(hω c).2 ⟨u0, hu0, h0, hch.tail hstep⟩, hch.tail hstep⟩
      exact (this v hr).1
  intro ω ω' hag
  exact ⟨key ω ω' hag, key ω' ω (fun e he => (hag e he).symm)⟩

end LaplacianGrowth.Percolation
