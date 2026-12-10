import LaplacianGrowth.Graph.EulerianSink
import LaplacianGrowth.Sandpile.Group

/-!
# The sandpile group of an Eulerian digraph does not depend on the sink (`p.eulerian-sink`)

`chapter-sandpile.tex`, line 1225: `𝒮(G_v) ≅ ℤ^n_0 / ℤ^n Δ(G)` for every `v`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (H : Digraph V)

/-- Integer vectors with sum zero. -/
def sumZero : AddSubgroup (V → ℤ) where
  carrier := {x | ∑ v, x v = 0}
  add_mem' := by intro a b ha hb; simp_all [Finset.sum_add_distrib]
  zero_mem' := by simp
  neg_mem' := by intro a ha; simp_all

/-- The lattice spanned by the rows of the full Laplacian. -/
def lapRowLattice : AddSubgroup (V → ℤ) := (LinearMap.range (Matrix.vecMulLinear H.lap)).toAddSubgroup

theorem sum_adj_eq_deg (u : V) : ∑ w, H.adj u w = H.deg u := by
  unfold adj
  have := Finset.card_eq_sum_card_fiberwise (f := H.head u) (s := Finset.univ) (t := Finset.univ)
    (fun i _ => Finset.mem_univ _)
  simpa using this.symm

theorem lap_row_sum (u : V) : ∑ w, H.lap u w = 0 := by
  have h := sum_adj_eq_deg H u
  have h2 : ∑ w, ((H.adj u w : ℕ) : ℤ) = (H.deg u : ℤ) := by rw [← Nat.cast_sum, h]
  unfold lap
  rw [Finset.sum_sub_distrib, h2]
  simp

theorem lap_col_sum (hE : H.IsEulerian) (w : V) : ∑ u, H.lap u w = 0 := by
  have h : ∑ u, H.adj u w = H.deg w := hE.2 w
  have h2 : ∑ u, ((H.adj u w : ℕ) : ℤ) = (H.deg w : ℤ) := by rw [← Nat.cast_sum, h]
  unfold lap
  rw [Finset.sum_sub_distrib, h2]
  simp

theorem mem_lapRowLattice_iff (x : V → ℤ) : x ∈ H.lapRowLattice ↔ ∃ c : V → ℤ, Matrix.vecMul c H.lap = x := by
  unfold lapRowLattice
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  simp

theorem lapRowLattice_le_sumZero : H.lapRowLattice ≤ sumZero := by
  intro x hx
  obtain ⟨c, rfl⟩ := (mem_lapRowLattice_iff H x).1 hx
  have e : ∀ w, Matrix.vecMul c H.lap w = ∑ j, c j * H.lap j w := fun w => rfl
  show ∑ w, Matrix.vecMul c H.lap w = 0
  simp only [e]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, lap_row_sum]

omit [Fintype V] in
/-- With at least two vertices, every vertex of a strongly connected digraph has an out-edge. -/
theorem deg_ne_zero_of_stronglyConnected (hH : H.IsStronglyConnected) {a b : V} (hab : a ≠ b) (u : V) :
    H.deg u ≠ 0 := by
  have key : ∀ t, t ≠ u → H.Reaches u t → H.deg u ≠ 0 := by
    intro t ht hr
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, ⟨i, _⟩, _⟩
    · exact absurd h.symm ht
    · intro h0
      have := i.2
      omega
  by_cases hua : a = u
  · exact key b (fun h => hab (hua.trans h.symm)) (hH u b)
  · exact key a hua (hH u a)


omit [Fintype V] in
/-- The non-sink vertices of `H.deleteOut v` are the vertices other than `v`. -/
theorem deg_deleteOut_ne_zero_iff (v : V) (hdeg : ∀ u, H.deg u ≠ 0) (u : V) :
    (H.deleteOut v).deg u ≠ 0 ↔ u ≠ v := by
  show (if u = v then 0 else H.deg u) ≠ 0 ↔ u ≠ v
  by_cases h : u = v <;> simp [h, hdeg]

omit [Fintype V] in
theorem nonSink_ne {v : V} (hdeg : ∀ u, H.deg u ≠ 0) (m : (H.deleteOut v).NonSink) : (m : V) ≠ v :=
  (deg_deleteOut_ne_zero_iff H v hdeg m.1).1 m.2

omit [Fintype V] in
theorem rLap_eq_lap {v : V} {m n : (H.deleteOut v).NonSink} (hm : (m : V) ≠ v) :
    (H.deleteOut v).rLap m n = H.lap m.1 n.1 :=
  deleteOut_lap_of_ne H hm n.1

/-- Splitting a sum over `V` into the sink `v` and the non-sink vertices. -/
theorem sum_eq_add_sum_nonSink (v : V) (hdeg : ∀ u, H.deg u ≠ 0) (f : V → ℤ) :
    ∑ u, f u = f v + ∑ m : (H.deleteOut v).NonSink, f m.1 := by
  have hS : ∀ u, u ∈ Finset.univ.erase v ↔ (H.deleteOut v).deg u ≠ 0 := fun u => by
    rw [deg_deleteOut_ne_zero_iff H v hdeg u, Finset.mem_erase]
    simp
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase v) hS f

/-- Two sum-zero vectors that agree off `v` agree at `v`. -/
theorem eq_at_v_of_sum_zero (v : V) {f g : V → ℤ} (hf : ∑ u, f u = 0) (hg : ∑ u, g u = 0)
    (h : ∀ u, u ≠ v → f u = g u) : f v = g v := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ v)
  have h3 : ∑ u ∈ Finset.univ.erase v, f u = ∑ u ∈ Finset.univ.erase v, g u :=
    Finset.sum_congr rfl fun u hu => h u (Finset.ne_of_mem_erase hu)
  linarith

theorem mem_rowLattice_iff (v : V) (x : (H.deleteOut v).NonSink → ℤ) :
    x ∈ (H.deleteOut v).rowLattice ↔ ∃ c : (H.deleteOut v).NonSink → ℤ, Matrix.vecMul c (H.deleteOut v).rLap = x := by
  unfold Digraph.rowLattice
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  simp

/-- Restriction of a sum-zero vector to the non-sink vertices of `H.deleteOut v`. -/
def sumZeroRestr (v : V) : sumZero (V := V) →+ ((H.deleteOut v).NonSink → ℤ) where
  toFun z n := z.1 n.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sumZeroRestr_bijective (v : V) (hdeg : ∀ u, H.deg u ≠ 0) :
    Function.Bijective (sumZeroRestr H v) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : ∀ m : (H.deleteOut v).NonSink, z.1 m.1 = 0 := fun m => congrFun hz m
    have hN : ∑ m : (H.deleteOut v).NonSink, z.1 m.1 = 0 := Finset.sum_eq_zero fun m _ => hz' m
    have hsum : ∑ u, z.1 u = 0 := z.2
    have hv0 : z.1 v = 0 := by
      have h := sum_eq_add_sum_nonSink H v hdeg z.1
      rw [hsum, hN, add_zero] at h
      exact h.symm
    apply Subtype.ext
    funext u
    show z.1 u = 0
    by_cases hu : u = v
    · rw [hu]
      exact hv0
    · exact hz' ⟨u, (deg_deleteOut_ne_zero_iff H v hdeg u).2 hu⟩
  · intro y
    obtain ⟨z, hzN, hzv⟩ : ∃ z : V → ℤ, (∀ m : (H.deleteOut v).NonSink, z m.1 = y m) ∧
        z v = -∑ m : (H.deleteOut v).NonSink, y m :=
      ⟨fun u => if h : u = v then -∑ m : (H.deleteOut v).NonSink, y m
          else y ⟨u, (deg_deleteOut_ne_zero_iff H v hdeg u).2 h⟩,
        fun m => dif_neg (nonSink_ne H hdeg m), dif_pos rfl⟩
    have hzsum : ∑ u, z u = 0 := by
      rw [sum_eq_add_sum_nonSink H v hdeg z, hzv]
      simp [hzN]
    refine ⟨⟨z, hzsum⟩, ?_⟩
    funext m
    exact hzN m

theorem sumZeroRestr_mem_iff (hE : H.IsEulerian) (v : V) (hdeg : ∀ u, H.deg u ≠ 0)
    (x : sumZero (V := V)) :
    sumZeroRestr H v x ∈ (H.deleteOut v).rowLattice ↔ x.1 ∈ H.lapRowLattice := by
  rw [mem_rowLattice_iff, mem_lapRowLattice_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨w, hwv, hwc⟩ : ∃ w : V → ℤ, w v = 0 ∧ ∀ m : (H.deleteOut v).NonSink, w m.1 = c m :=
      ⟨fun u => if h : u = v then 0 else c ⟨u, (deg_deleteOut_ne_zero_iff H v hdeg u).2 h⟩,
        dif_pos rfl, fun m => dif_neg (nonSink_ne H hdeg m)⟩
    have hA : ∀ n, n ≠ v → Matrix.vecMul w H.lap n = x.1 n := by
      intro n hn
      have hnN : (H.deleteOut v).deg n ≠ 0 := (deg_deleteOut_ne_zero_iff H v hdeg n).2 hn
      calc Matrix.vecMul w H.lap n = ∑ u, w u * H.lap u n := rfl
        _ = w v * H.lap v n + ∑ m : (H.deleteOut v).NonSink, w m.1 * H.lap m.1 n :=
            sum_eq_add_sum_nonSink H v hdeg (fun u => w u * H.lap u n)
        _ = ∑ m : (H.deleteOut v).NonSink, c m * (H.deleteOut v).lap m.1 n := by
            rw [hwv, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hwc m, deleteOut_lap_of_ne H (nonSink_ne H hdeg m)]
        _ = Matrix.vecMul c (H.deleteOut v).rLap ⟨n, hnN⟩ := rfl
        _ = x.1 n := congrFun hc ⟨n, hnN⟩
    have hz : Matrix.vecMul w H.lap ∈ sumZero :=
      lapRowLattice_le_sumZero H ((mem_lapRowLattice_iff H _).2 ⟨w, rfl⟩)
    refine ⟨w, ?_⟩
    funext n
    by_cases hn : n = v
    · rw [hn]
      exact eq_at_v_of_sum_zero v hz x.2 (fun u hu => hA u hu)
    · exact hA n hn
  · rintro ⟨c, hc⟩
    refine ⟨fun m => c m.1 - c v, ?_⟩
    funext n
    calc Matrix.vecMul (fun m : (H.deleteOut v).NonSink => c m.1 - c v) (H.deleteOut v).rLap n
        = ∑ m : (H.deleteOut v).NonSink, (c m.1 - c v) * H.lap m.1 n.1 :=
          Finset.sum_congr rfl fun m _ => by
            show (c m.1 - c v) * (H.deleteOut v).rLap m n = (c m.1 - c v) * H.lap m.1 n.1
            rw [rLap_eq_lap H (nonSink_ne H hdeg m)]
      _ = ∑ u, (c u - c v) * H.lap u n.1 := by
          rw [sum_eq_add_sum_nonSink H v hdeg]
          simp
      _ = ∑ u, c u * H.lap u n.1 - c v * ∑ u, H.lap u n.1 := by
          simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = x.1 n.1 := by
          rw [lap_col_sum H hE n.1, mul_zero, sub_zero]
          exact congrFun hc n.1

/-- `𝒮(G_v) ≃ ℤ^n_0 / ℤ^n Δ(H)`, for `H` Eulerian with at least two vertices. -/
noncomputable def sandpileGroupEquivSumZero (hE : H.IsEulerian) (v : V) (hv : ∃ w, w ≠ v) :
    (H.deleteOut v).SandpileGroup ≃+ (sumZero (V := V)) ⧸ (H.lapRowLattice.addSubgroupOf sumZero) := by
  have hdeg : ∀ u, H.deg u ≠ 0 := by
    obtain ⟨w, hw⟩ := hv
    exact fun u => deg_ne_zero_of_stronglyConnected H hE.1 hw u
  have hbij := sumZeroRestr_bijective H v hdeg
  have hmap : ((H.deleteOut v).rowLattice).map (AddEquiv.ofBijective (sumZeroRestr H v) hbij).symm.toAddMonoidHom
      = H.lapRowLattice.addSubgroupOf sumZero := by
    ext x
    rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_addSubgroupOf]
    exact sumZeroRestr_mem_iff H hE v hdeg x
  exact QuotientAddGroup.congr _ _ (AddEquiv.ofBijective (sumZeroRestr H v) hbij).symm hmap

/-- `p.eulerian-sink`, library form. -/
theorem nonempty_sandpileGroup_deleteOut_equiv (hE : H.IsEulerian) (v w : V) :
    Nonempty ((H.deleteOut v).SandpileGroup ≃+ (H.deleteOut w).SandpileGroup) := by
  by_cases h : v = w
  · subst h
    exact ⟨AddEquiv.refl _⟩
  · have hv : ∃ x, x ≠ v := ⟨w, fun e => h e.symm⟩
    have hw : ∃ x, x ≠ w := ⟨v, h⟩
    exact ⟨(sandpileGroupEquivSumZero H hE v hv).trans (sandpileGroupEquivSumZero H hE w hw).symm⟩

end LaplacianGrowth.Digraph
