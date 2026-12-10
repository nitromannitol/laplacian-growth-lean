import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.CircuitConverse
import LaplacianGrowth.Rotor.SymmetricEulerian

/-!
# The Eulerian walker

The solution of `x.eulerian-walker` (`chapter-solutions.tex` at `65beea4`, lines 5147-5171): on a finite connected
undirected graph with each edge replaced by its two orientations, the sequence `e_n = G.rotorEdge ρ o n` of the directed
edges traversed by the rotor walk is eventually periodic, and its eventual period traverses every directed edge exactly
once.

A block `e_r, …, e_{r+L-1}` of consecutive distinct edges is `IsDistinctBlock G ρ o r L`.
-/

namespace LaplacianGrowth.Digraph.ExercisesWalker

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `e_r, …, e_{r+L-1}` are distinct (`chapter-solutions.tex` line 5149). -/
def IsDistinctBlock (ρ : G.RotorConfig (∅ : Set V)) (o : V) (r L : ℕ) : Prop :=
  ∀ a b, a < L → b < L → G.rotorEdge ρ o (r + a) = G.rotorEdge ρ o (r + b) → a = b

/-- If the first `L` edges of a walk are distinct, the walk leaves `u` at most `deg u` times in its first `L` steps. -/
theorem count_le_deg (ρ : G.RotorConfig (∅ : Set V)) (x u : V) (L : ℕ)
    (hinj : ∀ a b, a < L → b < L → G.rotorEdge ρ x a = G.rotorEdge ρ x b → a = b) :
    Nat.count (fun j => G.rotorWalk ρ x j = u) L ≤ G.deg u := by
  rw [Nat.count_eq_card_filter_range]
  have h := Finset.card_le_card_of_injOn (s := (Finset.range L).filter fun j => G.rotorWalk ρ x j = u)
    (t := Finset.range (G.deg u)) (fun t => ((G.rotorEdge ρ x t).2 : ℕ))
    (fun t ht => by
      have ht' := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      have hlt : ((G.rotorEdge ρ x t).2 : ℕ) < G.deg (G.rotorWalk ρ x t) := (G.rotorEdge ρ x t).2.2
      rw [ht'] at hlt
      exact Finset.mem_coe.2 (Finset.mem_range.2 hlt))
    (fun t ht t' ht' htt => by
      have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
      have hfst : (G.rotorEdge ρ x t).1 = (G.rotorEdge ρ x t').1 := h1.2.trans h2.2.symm
      exact hinj t t' (Finset.mem_range.1 h1.1) (Finset.mem_range.1 h2.1) (Digraph.lpNR_sigma_ext _ hfst htt))
  rw [Finset.card_range] at h
  exact h

/-- If the first `L` edges of a walk are distinct and the walk leaves `u` at least `deg u` times in its first `L` steps,
then every edge leaving `u` is among the first `L` edges. -/
theorem exists_edge_of_deg_le_count (ρ : G.RotorConfig (∅ : Set V)) (x u : V) (L : ℕ)
    (hinj : ∀ a b, a < L → b < L → G.rotorEdge ρ x a = G.rotorEdge ρ x b → a = b)
    (hdeg : G.deg u ≤ Nat.count (fun j => G.rotorWalk ρ x j = u) L) (i : Fin (G.deg u)) :
    ∃ t, t < L ∧ G.rotorEdge ρ x t = ⟨u, i⟩ := by
  rw [Nat.count_eq_card_filter_range] at hdeg
  have hinjOn : Set.InjOn (fun t => ((G.rotorEdge ρ x t).2 : ℕ))
      (((Finset.range L).filter fun j => G.rotorWalk ρ x j = u : Finset ℕ) : Set ℕ) := by
    intro t ht t' ht' htt
    have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
    have hfst : (G.rotorEdge ρ x t).1 = (G.rotorEdge ρ x t').1 := h1.2.trans h2.2.symm
    exact hinj t t' (Finset.mem_range.1 h1.1) (Finset.mem_range.1 h2.1) (Digraph.lpNR_sigma_ext _ hfst htt)
  have hsub : ((Finset.range L).filter fun j => G.rotorWalk ρ x j = u).image
      (fun t => ((G.rotorEdge ρ x t).2 : ℕ)) ⊆ Finset.range (G.deg u) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
    have ht' := (Finset.mem_filter.1 ht).2
    have hlt : ((G.rotorEdge ρ x t).2 : ℕ) < G.deg (G.rotorWalk ρ x t) := (G.rotorEdge ρ x t).2.2
    rw [ht'] at hlt
    exact Finset.mem_range.2 hlt
  have hcard : (Finset.range (G.deg u)).card ≤ (((Finset.range L).filter fun j => G.rotorWalk ρ x j = u).image
      (fun t => ((G.rotorEdge ρ x t).2 : ℕ))).card := by
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
    exact hdeg
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hi : (i : ℕ) ∈ Finset.range (G.deg u) := Finset.mem_range.2 i.2
  rw [← heq] at hi
  obtain ⟨t, ht, hti⟩ := Finset.mem_image.1 hi
  have ht' := Finset.mem_filter.1 ht
  exact ⟨t, Finset.mem_range.1 ht'.1, Digraph.lpNR_sigma_ext _ ht'.2 hti⟩

/-- The rotor at `u` cycles through the edges leaving `u` (`chapter-solutions.tex` lines 5156-5158): if the walk leaves `u`
along the same edge at the times `a < b`, the number of departures from `u` between them is a positive multiple of
`deg u`. -/
theorem deg_dvd_count_sub (ρ : G.RotorConfig (∅ : Set V)) (x u : V) (a b : ℕ) (hab : a < b)
    (ha : G.rotorWalk ρ x a = u) (hb : G.rotorWalk ρ x b = u) (h : G.rotorEdge ρ x a = G.rotorEdge ρ x b) :
    G.deg u ∣ Nat.count (fun j => G.rotorWalk ρ x j = u) b - Nat.count (fun j => G.rotorWalk ρ x j = u) a ∧
      Nat.count (fun j => G.rotorWalk ρ x j = u) a < Nat.count (fun j => G.rotorWalk ρ x j = u) b := by
  have hu' : u ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg u) := ⟨(Fin.pos (ρ ⟨u, hu'⟩)).ne'⟩
  have hidx : ((G.rotorEdge ρ x a).2 : ℕ) = ((G.rotorEdge ρ x b).2 : ℕ) :=
    congrArg (fun p : (u : V) × Fin (G.deg u) => (p.2 : ℕ)) h
  rw [rotorEdge_snd_val G ρ x a u ha hu', rotorEdge_snd_val G ρ x b u hb hu', finRotate_iterate_eq,
    finRotate_iterate_eq] at hidx
  have h2 : ((Nat.count (fun j => G.rotorWalk ρ x j = u) a + 1 : ℕ) : Fin (G.deg u)) =
      ((Nat.count (fun j => G.rotorWalk ρ x j = u) b + 1 : ℕ) : Fin (G.deg u)) :=
    add_left_cancel (Fin.ext hidx)
  have h3 : (Nat.count (fun j => G.rotorWalk ρ x j = u) a + 1) % G.deg u =
      (Nat.count (fun j => G.rotorWalk ρ x j = u) b + 1) % G.deg u := by
    have := congrArg Fin.val h2
    rwa [Fin.val_natCast, Fin.val_natCast] at this
  have hmod : Nat.ModEq (G.deg u) (Nat.count (fun j => G.rotorWalk ρ x j = u) a)
      (Nat.count (fun j => G.rotorWalk ρ x j = u) b) :=
    Nat.ModEq.add_right_cancel' 1 h3
  have hlt := Nat.count_strict_mono (p := fun j => G.rotorWalk ρ x j = u) ha hab
  exact ⟨(Nat.modEq_iff_dvd' hlt.le).1 hmod, hlt⟩

/-- `chapter-solutions.tex` lines 5153-5159, for the walk from `x`: if its first `L` edges are distinct and the edge at
time `L` is one of them, then by `l.first-repeated-edge` (`rotorEdge_fst_eq_of_first_repeat`) that edge leaves `x`; the
rotor at `x` cycles through the edges leaving `x` starting with the edge at time `0`, so the edge at time `L` is the edge
at time `0`, the `(deg x + 1)`st departure from `x`, and the first `L` edges contain every edge leaving `x`.

FILL: why the repeated edge is the one at time `0` and is the `(deg x + 1)`st departure. A repeat of the edge at time `j`
at time `L` means that `deg x` divides the number of departures from `x` between them (`deg_dvd_count_sub`); there are at
most `deg x` departures from `x` before time `L` (`count_le_deg`, the first `L` edges are distinct), and one at time `0`,
so `j = 0` and there are exactly `deg x` (`exists_edge_of_deg_le_count`). -/
theorem first_block (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (L : ℕ)
    (hinj : ∀ a b, a < L → b < L → G.rotorEdge ρ x a = G.rotorEdge ρ x b → a = b)
    (hcol : ∃ j, j < L ∧ G.rotorEdge ρ x j = G.rotorEdge ρ x L) :
    G.rotorEdge ρ x L = G.rotorEdge ρ x 0 ∧ ∀ i : Fin (G.deg x), ∃ t, t < L ∧ G.rotorEdge ρ x t = ⟨x, i⟩ := by
  obtain ⟨j, hj, hjL⟩ := hcol
  have hL : G.rotorWalk ρ x L = x :=
    G.rotorEdge_fst_eq_of_first_repeat hE ρ x j L hj hjL (fun n' hn' m' hm' h => by
      have := hinj m' n' (by omega) hn' h
      omega)
  have hjx : G.rotorWalk ρ x j = x := (congrArg Sigma.fst hjL).trans hL
  obtain ⟨hdvd, hlt⟩ := deg_dvd_count_sub G ρ x x j L hj hjx hL hjL
  have hle := count_le_deg G ρ x x L hinj
  have hdle := Nat.le_of_dvd (by omega) hdvd
  have hj0 : j = 0 := by
    by_contra hne
    have h0 : G.rotorWalk ρ x 0 = x := rfl
    have := Nat.count_strict_mono (p := fun j => G.rotorWalk ρ x j = x) h0 (Nat.pos_of_ne_zero hne)
    omega
  subst hj0
  exact ⟨hjL.symm, fun i => exists_edge_of_deg_le_count G ρ x x L hinj (by omega) i⟩

/-- `chapter-solutions.tex` lines 5153-5159: if `e_r, …, e_{r+L-1}` are distinct and `L` is as large as possible, then
`e_{r+L} = e_r` and `e_r, …, e_{r+L-1}` contains every edge leaving `X_r`. -/
theorem block_step (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (r L : ℕ)
    (hblock : IsDistinctBlock G ρ o r L) (hmax : ¬ IsDistinctBlock G ρ o r (L + 1)) :
    G.rotorEdge ρ o (r + L) = G.rotorEdge ρ o r ∧
      ∀ i : Fin (G.deg (G.rotorWalk ρ o r)), ∃ t, t < L ∧ G.rotorEdge ρ o (r + t) = ⟨G.rotorWalk ρ o r, i⟩ := by
  have hadd : ∀ k, G.rotorEdge ρ o (r + k) = G.rotorEdge (G.rotorAt ρ o r) (G.rotorWalk ρ o r) k :=
    fun k => G.rotorEdge_add ρ o r k
  have hcol : ∃ j, j < L ∧ G.rotorEdge ρ o (r + j) = G.rotorEdge ρ o (r + L) := by
    simp only [IsDistinctBlock, not_forall] at hmax
    obtain ⟨a, b, ha, hb, hab, hne⟩ := hmax
    by_cases haL : a < L
    · by_cases hbL : b < L
      · exact absurd (hblock a b haL hbL hab) hne
      · have hbe : b = L := by omega
        rw [hbe] at hab
        exact ⟨a, haL, hab⟩
    · have hae : a = L := by omega
      rw [hae] at hab
      exact ⟨b, by omega, hab.symm⟩
  obtain ⟨j, hj, hjL⟩ := hcol
  have hfirst := first_block G hE (G.rotorAt ρ o r) (G.rotorWalk ρ o r) L
    (fun a b ha hb h => hblock a b ha hb (by rw [hadd a, hadd b]; exact h))
    ⟨j, hj, by rw [← hadd j, ← hadd L]; exact hjL⟩
  refine ⟨?_, fun i => ?_⟩
  · rw [hadd L, hfirst.1, ← hadd 0, Nat.add_zero]
  · obtain ⟨t, ht, hti⟩ := hfirst.2 i
    exact ⟨t, ht, by rw [hadd t]; exact hti⟩

/-- `chapter-solutions.tex` line 5158: if `e_r, …, e_{r+L-1}` are distinct and `e_{r+L} = e_r`, then
`e_{r+1}, …, e_{r+L}` are distinct. -/
theorem block_succ (ρ : G.RotorConfig (∅ : Set V)) (o : V) (r L : ℕ) (hblock : IsDistinctBlock G ρ o r L)
    (hper : G.rotorEdge ρ o (r + L) = G.rotorEdge ρ o r) : IsDistinctBlock G ρ o (r + 1) L := by
  have key : ∀ a, a < L → ∃ a', a' < L ∧ G.rotorEdge ρ o (r + 1 + a) = G.rotorEdge ρ o (r + a') ∧
      (a' = 0 ∧ a + 1 = L ∨ a' = a + 1) := by
    intro a ha
    by_cases h : a + 1 = L
    · refine ⟨0, by omega, ?_, Or.inl ⟨rfl, h⟩⟩
      have h1 : r + 1 + a = r + L := by omega
      rw [h1, hper, Nat.add_zero]
    · refine ⟨a + 1, by omega, ?_, Or.inr rfl⟩
      have h1 : r + 1 + a = r + (a + 1) := by omega
      rw [h1]
  intro a b ha hb hab
  obtain ⟨a', ha', hea, hcasea⟩ := key a ha
  obtain ⟨b', hb', heb, hcaseb⟩ := key b hb
  have h' := hblock a' b' ha' hb' (by rw [← hea, ← heb]; exact hab)
  omega

/-- `chapter-solutions.tex` lines 5158-5159 and 5170: from time `s` on, every `L` consecutive edges are distinct, and
`e_{r+L} = e_r`. -/
theorem block_all (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s L : ℕ)
    (hblock : IsDistinctBlock G ρ o s L) (hmax : ∀ r, ¬ IsDistinctBlock G ρ o r (L + 1)) (k : ℕ) :
    IsDistinctBlock G ρ o (s + k) L := by
  induction k with
  | zero => exact hblock
  | succ k ih => exact block_succ G ρ o (s + k) L ih (block_step G hE ρ o (s + k) L ih (hmax _)).1

/-- `chapter-solutions.tex` line 5158 ("with the same edges"): every edge of a later block is an edge of the block at
`s`. -/
theorem edge_mem_first_block (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s L : ℕ)
    (hblock : IsDistinctBlock G ρ o s L) (hmax : ∀ r, ¬ IsDistinctBlock G ρ o r (L + 1)) (k : ℕ) :
    ∀ t, t < L → ∃ t', t' < L ∧ G.rotorEdge ρ o (s + k + t) = G.rotorEdge ρ o (s + t') := by
  induction k with
  | zero => exact fun t ht => ⟨t, ht, rfl⟩
  | succ k ih =>
    intro t ht
    by_cases h : t + 1 = L
    · have hper := (block_step G hE ρ o (s + k) L (block_all G hE ρ o s L hblock hmax k) (hmax _)).1
      obtain ⟨t', ht', h'⟩ := ih 0 (by omega)
      refine ⟨t', ht', ?_⟩
      have h1 : s + (k + 1) + t = s + k + L := by omega
      rw [h1, hper, ← h', Nat.add_zero]
    · obtain ⟨t', ht', h'⟩ := ih (t + 1) (by omega)
      refine ⟨t', ht', ?_⟩
      have h1 : s + (k + 1) + t = s + k + (t + 1) := by omega
      rw [h1, h']

/-- `chapter-solutions.tex` lines 5159-5162: applying `block_step` for `s ≤ r < s + L`, the edges `e_s, …, e_{s+L-1}`
include every edge leaving each of `X_s, …, X_{s+L-1}`, and `e_{s+L} = e_s` gives `X_{s+L} = X_s`; so these vertices are
closed under taking neighbors, and they are all of `V`, since `G` is connected. -/
theorem exists_visit (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s L : ℕ) (hL : 1 ≤ L)
    (hblock : IsDistinctBlock G ρ o s L) (hmax : ∀ r, ¬ IsDistinctBlock G ρ o r (L + 1)) (v : V) :
    ∃ k, k < L ∧ G.rotorWalk ρ o (s + k) = v := by
  have hpos : G.rotorWalk ρ o (s + L) = G.rotorWalk ρ o s :=
    congrArg Sigma.fst (block_step G hE ρ o s L hblock (hmax s)).1
  have key : ∀ y, Relation.ReflTransGen G.Adj (G.rotorWalk ρ o s) y → ∃ k, k < L ∧ G.rotorWalk ρ o (s + k) = y := by
    intro y hy
    induction hy with
    | refl => exact ⟨0, hL, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨i, hi⟩ := hyz
      obtain ⟨t, ht, hti⟩ := (block_step G hE ρ o (s + k) L (block_all G hE ρ o s L hblock hmax k) (hmax _)).2 i
      obtain ⟨t', ht', h'⟩ := edge_mem_first_block G hE ρ o s L hblock hmax k t ht
      have h2 := G.head_rotorEdge ρ o (s + t')
      rw [← h', hti] at h2
      have h3 : G.head (G.rotorWalk ρ o (s + k)) i = G.rotorWalk ρ o (s + t' + 1) := h2
      by_cases hend : t' + 1 = L
      · refine ⟨0, hL, ?_⟩
        have h1 : s + t' + 1 = s + L := by omega
        rw [h1, hpos] at h3
        rw [Nat.add_zero, ← h3, hi]
      · refine ⟨t' + 1, by omega, ?_⟩
        have h1 : s + (t' + 1) = s + t' + 1 := by omega
        rw [h1, ← h3, hi]
  exact key v (hE.1 _ v)

/-- `chapter-solutions.tex` lines 5163-5164: the walk traverses every directed edge between times `s` and
`s + L - 1`. -/
theorem exists_edge_in_block (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s L : ℕ) (hL : 1 ≤ L)
    (hblock : IsDistinctBlock G ρ o s L) (hmax : ∀ r, ¬ IsDistinctBlock G ρ o r (L + 1))
    (e : (u : V) × Fin (G.deg u)) : ∃ t, t < L ∧ G.rotorEdge ρ o (s + t) = e := by
  obtain ⟨v, i⟩ := e
  obtain ⟨k, -, rfl⟩ := exists_visit G hE ρ o s L hL hblock hmax v
  obtain ⟨t, ht, hti⟩ := (block_step G hE ρ o (s + k) L (block_all G hE ρ o s L hblock hmax k) (hmax _)).2 i
  obtain ⟨t', ht', h'⟩ := edge_mem_first_block G hE ρ o s L hblock hmax k t ht
  exact ⟨t', ht', by rw [← h', hti]⟩

/-- `chapter-solutions.tex` lines 5166-5167: if the first `L` edges of the walk from `x` are distinct and contain every
directed edge, each vertex is left `deg` times during these `L` steps, so every rotor makes a full turn: the rotors after
`L` steps are the initial rotors. -/
theorem rotorAt_eq_of_block (ρ : G.RotorConfig (∅ : Set V)) (x : V) (L : ℕ)
    (hinj : ∀ a b, a < L → b < L → G.rotorEdge ρ x a = G.rotorEdge ρ x b → a = b)
    (hall : ∀ e : (u : V) × Fin (G.deg u), ∃ t, t < L ∧ G.rotorEdge ρ x t = e) : G.rotorAt ρ x L = ρ := by
  funext ⟨u, hu⟩
  haveI : NeZero (G.deg u) := ⟨(Fin.pos (ρ ⟨u, hu⟩)).ne'⟩
  have hcount : Nat.count (fun j => G.rotorWalk ρ x j = u) L = G.deg u := by
    apply le_antisymm (count_le_deg G ρ x u L hinj)
    rw [Nat.count_eq_card_filter_range]
    choose f hf using fun i : Fin (G.deg u) => hall ⟨u, i⟩
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (G.deg u))))
      (t := (Finset.range L).filter fun j => G.rotorWalk ρ x j = u) f
      (fun i _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hf i).1,
        congrArg Sigma.fst (hf i).2⟩))
      (fun i _ i' _ hii => by
        have h1 := (hf i).2
        rw [hii, (hf i').2] at h1
        exact (eq_of_heq (Sigma.mk.inj h1).2).symm)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  show (G.walkStep^[L] (ρ, x)).1 ⟨u, hu⟩ = ρ ⟨u, hu⟩
  rw [rotor_formula G ρ x L u hu, hcount, finRotate_iterate_eq, Fin.natCast_self, add_zero]

/-- `chapter-solutions.tex` lines 5167-5168: the positions and rotors at times `s` and `s + L` agree, so the walk is
periodic from time `s` with period `L`. -/
theorem periodic_of_block (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (s L : ℕ) (hL : 1 ≤ L)
    (hblock : IsDistinctBlock G ρ o s L) (hmax : ∀ r, ¬ IsDistinctBlock G ρ o r (L + 1)) (n : ℕ) (hn : s ≤ n) :
    G.rotorEdge ρ o (n + L) = G.rotorEdge ρ o n := by
  have hadd : ∀ k, G.rotorEdge ρ o (s + k) = G.rotorEdge (G.rotorAt ρ o s) (G.rotorWalk ρ o s) k :=
    fun k => G.rotorEdge_add ρ o s k
  have hrot : G.rotorAt ρ o (s + L) = G.rotorAt ρ o s := by
    rw [G.rotorAt_add ρ o s L]
    exact rotorAt_eq_of_block G (G.rotorAt ρ o s) (G.rotorWalk ρ o s) L
      (fun a b ha hb h => hblock a b ha hb (by rw [hadd a, hadd b]; exact h))
      (fun e => by
        obtain ⟨t, ht, hte⟩ := exists_edge_in_block G hE ρ o s L hL hblock hmax e
        exact ⟨t, ht, by rw [← hadd t]; exact hte⟩)
  have hpos : G.rotorWalk ρ o (s + L) = G.rotorWalk ρ o s :=
    congrArg Sigma.fst (block_step G hE ρ o s L hblock (hmax s)).1
  obtain ⟨k, rfl⟩ : ∃ k, n = s + k := ⟨n - s, by omega⟩
  have h1 : s + k + L = s + L + k := by omega
  rw [h1, G.rotorEdge_add ρ o (s + L) k, hrot, hpos, ← hadd k]

/-- `chapter-solutions.tex` lines 5148-5150: since there are finitely many directed edges, there are `s` and `L` with
`e_s, …, e_{s+L-1}` distinct and `L` as large as possible. Here `n` bounds the number of edges not in the block. -/
theorem exists_longest_block_aux [Fintype V] (ρ : G.RotorConfig (∅ : Set V)) (o : V) :
    ∀ (n s L : ℕ), IsDistinctBlock G ρ o s L → Fintype.card ((u : V) × Fin (G.deg u)) ≤ L + n →
      ∃ s' L', L ≤ L' ∧ IsDistinctBlock G ρ o s' L' ∧ ∀ r, ¬ IsDistinctBlock G ρ o r (L' + 1) := by
  have hbound : ∀ r L', IsDistinctBlock G ρ o r L' → L' ≤ Fintype.card ((u : V) × Fin (G.deg u)) := by
    intro r L' h
    have := Fintype.card_le_of_injective (fun a : Fin L' => G.rotorEdge ρ o (r + a))
      (fun a b hab => Fin.ext (h a b a.2 b.2 hab))
    rwa [Fintype.card_fin] at this
  intro n
  induction n with
  | zero =>
    intro s L h hn
    refine ⟨s, L, le_rfl, h, fun r hr => ?_⟩
    have := hbound r (L + 1) hr
    omega
  | succ n ih =>
    intro s L h hn
    by_cases hex : ∃ r, IsDistinctBlock G ρ o r (L + 1)
    · obtain ⟨r, hr⟩ := hex
      obtain ⟨s', L', hle, h'⟩ := ih r (L + 1) hr (by omega)
      exact ⟨s', L', by omega, h'⟩
    · exact ⟨s, L, le_rfl, h, fun r hr => hex ⟨r, hr⟩⟩

/-- The solution of `x.eulerian-walker` (`chapter-solutions.tex` lines 5147-5171): there are a time `s` and a length
`L ≥ 1` such that the walk is periodic from time `s` with period `L`, no smaller `p ≥ 1` is a period from some time on
(line 5168: it would contradict the distinctness of every `L` consecutive edges from time `s` on), and every directed
edge is traversed exactly once between times `s` and `s + L - 1`. -/
theorem eulerian_walker [Fintype V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (ρ : G.RotorConfig (∅ : Set V)) (o : V) :
    ∃ s L : ℕ, 1 ≤ L ∧
      (∀ n, s ≤ n → G.rotorEdge ρ o (n + L) = G.rotorEdge ρ o n) ∧
      (∀ p, 1 ≤ p → (∃ t, ∀ n, t ≤ n → G.rotorEdge ρ o (n + p) = G.rotorEdge ρ o n) → L ≤ p) ∧
      ∀ e : (u : V) × Fin (G.deg u), ∃! i, i < L ∧ G.rotorEdge ρ o (s + i) = e := by
  have hE := G.isEulerianLF_of_isSymmetric hs hsym hc
  have h1 : IsDistinctBlock G ρ o 0 1 := by
    intro a b ha hb _
    omega
  obtain ⟨s, L, hL, hblock, hmax⟩ := exists_longest_block_aux G ρ o
    (Fintype.card ((u : V) × Fin (G.deg u))) 0 1 h1 (Nat.le_add_left _ _)
  refine ⟨s, L, hL, periodic_of_block G hE ρ o s L hL hblock hmax, ?_, fun e => ?_⟩
  · rintro p hp ⟨t, ht⟩
    by_contra hlt
    have hb := block_all G hE ρ o s L hblock hmax t
    have := hb p 0 (by omega) (by omega) (by rw [Nat.add_zero]; exact ht (s + t) (by omega))
    omega
  · obtain ⟨i, hi, hie⟩ := exists_edge_in_block G hE ρ o s L hL hblock hmax e
    exact ⟨i, ⟨hi, hie⟩, fun j hj => hblock j i hj.1 hi (hj.2.trans hie.symm)⟩

end LaplacianGrowth.Digraph.ExercisesWalker
