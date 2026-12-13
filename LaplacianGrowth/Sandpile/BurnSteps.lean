import LaplacianGrowth.Sandpile.Forbidden
import LaplacianGrowth.Sandpile.BurnHeight
import LaplacianGrowth.Graph.AdjSum
import LaplacianGrowth.Graph.Distance

/-!
# Steps of the burning algorithm on a finite digraph with a global sink

`chapter-sandpile.tex`, lines 1119-1143 (at 65beea4). Throughout, `σ` is stable and `l` is a legal toppling sequence from `σ + β`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [Fintype V] in
/-- Row sums of edge counts over a finite set of non-sink vertices are at most the out-degree (in `ℤ`). -/
theorem sum_adj_le_nonSink (u : G.NonSink) (F : Finset G.NonSink) :
    ∑ w ∈ F, (G.adj u.1 w.1 : ℤ) ≤ (G.deg u.1 : ℤ) := by
  have h := sum_adj_le G (Subtype.val : G.NonSink → V) Subtype.val_injective u.1 F (fun _ => True)
  simp only [↓reduceIte] at h
  exact_mod_cast h

omit [Fintype V] in
/-- A row sum over a finite set of non-sink vertices is below the out-degree if one out-edge avoids the set (in `ℤ`). -/
theorem sum_adj_lt_nonSink (u : G.NonSink) (F : Finset G.NonSink) (i : Fin (G.deg u.1))
    (hi : ∀ w ∈ F, G.head u.1 i ≠ w.1) :
    ∑ w ∈ F, (G.adj u.1 w.1 : ℤ) < (G.deg u.1 : ℤ) := by
  have h := sum_adj_lt G (Subtype.val : G.NonSink → V) Subtype.val_injective u.1 F (fun _ => True) i
    (fun w hw _ => hi w hw)
  simp only [↓reduceIte] at h
  exact_mod_cast h

omit [Fintype V] in
/-- A vertex that topples in a legal sequence ends with a nonnegative height. -/
theorem toppleList_nonneg_of_mem (η : G.Sandpile) (l : List G.NonSink) (hl : G.IsLegal η l) (v : G.NonSink)
    (hv : v ∈ l) : 0 ≤ G.toppleList η l v := by
  obtain ⟨w, hw, hle⟩ := exists_mem_le_toppleList G η l hl {v} (Finset.singleton_nonempty v)
    (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hv)
  have h0 : (0 : ℤ) ≤ ∑ u ∈ ({v} : Finset G.NonSink), (G.adj u.1 w.1 : ℤ) :=
    Finset.sum_nonneg (fun u _ => by positivity)
  rw [Finset.mem_singleton.1 hw] at h0 hle
  linarith

/-- If the stabilizing sequence misses some vertex, the missed vertices form a forbidden subconfiguration of `σ`. -/
theorem hasForbidden_of_not_mem {σ : G.Sandpile} (hσ : G.IsStable σ) (l : List G.NonSink)
    (hl : G.IsLegal (σ + G.burnVec) l) (hst : G.IsStable (G.toppleList (σ + G.burnVec) l)) (w : G.NonSink)
    (hw : w ∉ l) : G.HasForbidden σ := by
  have hnd : l.Nodup := nodup_of_isLegal_burnVec G hσ l hl
  unfold HasForbidden
  refine ⟨Finset.univ.filter (· ∉ l), ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩, ?_⟩
  intro v hv
  have hvl : v ∉ l := (Finset.mem_filter.1 hv).2
  have h2 := hst v
  rw [toppleList_burnVec_apply G σ l hnd v, if_neg hvl] at h2
  linarith

/-- If the sequence from `σ + β` ends at `σ`, every non-sink vertex topples (uses the global sink). -/
theorem mem_of_toppleList_burnVec_eq {s : V} (hs : G.IsGlobalSink s) {σ : G.Sandpile} (hσ : G.IsStable σ)
    (l : List G.NonSink) (hl : G.IsLegal (σ + G.burnVec) l) (heq : G.toppleList (σ + G.burnVec) l = σ)
    (v : G.NonSink) : v ∈ l := by
  by_contra hv
  have hnd : l.Nodup := nodup_of_isLegal_burnVec G hσ l hl
  obtain ⟨U, hU⟩ : ∃ U : Finset G.NonSink, U = Finset.univ.filter (· ∉ l) := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ U ↔ x ∉ l := by
    intro x
    rw [hU]
    simp
  have hUne : U.Nonempty := ⟨v, (hmem v).2 hv⟩
  -- every vertex of `U` receives exactly its out-degree from `U`
  have hcol : ∀ x ∈ U, ∑ u ∈ U, (G.adj u.1 x.1 : ℤ) = (G.deg x.1 : ℤ) := by
    intro x hx
    have h1 := toppleList_burnVec_apply G σ l hnd x
    rw [← hU, if_neg ((hmem x).1 hx), heq] at h1
    linarith
  -- a vertex of `U` closest to the sink
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image U (fun u : G.NonSink => G.distTo s u.1) hUne
  have hmin' : ∀ x ∈ U, G.distTo s u₀.1 ≤ G.distTo s x.1 := hmin
  have hne : u₀.1 ≠ s := fun h => u₀.2 (by rw [h]; exact hs.1)
  obtain ⟨i, hi⟩ := G.exists_head_distTo hs hne
  -- the out-edge `i` of `u₀` leaves `U`, so `u₀` has a strict deficit inside `U`
  have hlt : ∑ w ∈ U, (G.adj u₀.1 w.1 : ℤ) < (G.deg u₀.1 : ℤ) := by
    apply sum_adj_lt_nonSink G u₀ U i
    intro w hw hh
    have h1 := hmin' w hw
    rw [hh] at hi
    omega
  have hle : ∀ x ∈ U, ∑ w ∈ U, (G.adj x.1 w.1 : ℤ) ≤ (G.deg x.1 : ℤ) :=
    fun x _ => sum_adj_le_nonSink G x U
  have hstrict : ∑ x ∈ U, ∑ w ∈ U, (G.adj x.1 w.1 : ℤ) < ∑ x ∈ U, (G.deg x.1 : ℤ) :=
    Finset.sum_lt_sum hle ⟨u₀, hu₀, hlt⟩
  have hsum : ∑ x ∈ U, ∑ u ∈ U, (G.adj u.1 x.1 : ℤ) = ∑ x ∈ U, (G.deg x.1 : ℤ) :=
    Finset.sum_congr rfl hcol
  rw [Finset.sum_comm] at hsum
  linarith

/-- If every non-sink vertex topples (once), the sequence from `σ + β` ends at `σ`. -/
theorem toppleList_burnVec_eq_of_mem {σ : G.Sandpile} (hσ : G.IsStable σ) (l : List G.NonSink)
    (hl : G.IsLegal (σ + G.burnVec) l) (hall : ∀ v, v ∈ l) : G.toppleList (σ + G.burnVec) l = σ := by
  funext v
  have hnd : l.Nodup := nodup_of_isLegal_burnVec G hσ l hl
  have hempty : Finset.univ.filter (· ∉ l) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact hx (hall x)
  rw [toppleList_burnVec_apply G σ l hnd v, if_pos (hall v), hempty, Finset.sum_empty, add_zero, sub_zero]

end LaplacianGrowth.Digraph
