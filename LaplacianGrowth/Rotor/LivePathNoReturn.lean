import LaplacianGrowth.Rotor.LivePath
import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.SymmetricEulerian
import LaplacianGrowth.Rotor.ReflectingBoundary
import LaplacianGrowth.Graph.Konig

/-!
# A walk that never returns leaves an infinite live path (proof of `p.live-path-recurrence`)

`chapter-rotor-basic.tex`, lines 1847-1872.
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast Fin.CommRing

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Book lines 1849-1853: if the walk from `o` never returns to `o`, no directed edge is traversed twice. -/
theorem rotorEdge_injective_of_no_return (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hnr : ∀ t, 1 ≤ t → G.rotorWalk ρ o t ≠ o) :
    Function.Injective (G.rotorEdge ρ o) := by
  classical
  have hE : G.IsEulerianLF := G.isEulerianLF_of_isSymmetric hs hsym hc
  -- two equal edges at times `a < b` give a first repetition, whose tail is `o`, a return
  have key : ∀ a b : ℕ, a < b → G.rotorEdge ρ o a = G.rotorEdge ρ o b → False := by
    intro a b hab heq
    have hP : ∃ n, ∃ m, m < n ∧ G.rotorEdge ρ o m = G.rotorEdge ρ o n := ⟨b, a, hab, heq⟩
    obtain ⟨m, hm, hmeq⟩ := Nat.find_spec hP
    have hfirst : ∀ n' < Nat.find hP, ∀ m' < n', G.rotorEdge ρ o m' ≠ G.rotorEdge ρ o n' := by
      intro n' hn' m' hm' h
      exact Nat.find_min hP hn' ⟨m', hm', h⟩
    have htail := G.rotorEdge_fst_eq_of_first_repeat hE ρ o m (Nat.find hP) hm hmeq hfirst
    have h1 : 1 ≤ Nat.find hP := lt_of_le_of_lt (Nat.zero_le m) hm
    exact hnr _ h1 htail
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

/-! ### Positions of out-edges (book lines 1810-1812) -/

theorem lpNR_cast_mod (d c : ℕ) [NeZero d] : ((c % d : ℕ) : Fin d) = (c : Fin d) := by
  ext
  simp

theorem lpNR_natCast_inj {d p q : ℕ} [NeZero d] (hp1 : 1 ≤ p) (hpd : p ≤ d) (hq1 : 1 ≤ q) (hqd : q ≤ d)
    (h : (p : Fin d) = (q : Fin d)) : p = q := by
  have h' : p % d = q % d := by
    have := congrArg Fin.val h
    simpa [Fin.val_natCast] using this
  rcases Nat.lt_or_ge p d with hp | hp <;> rcases Nat.lt_or_ge q d with hq | hq
  · rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at h'
  · have hqd' : q = d := by omega
    rw [hqd', Nat.mod_self, Nat.mod_eq_of_lt hp] at h'
    omega
  · have hpd' : p = d := by omega
    rw [hpd', Nat.mod_self, Nat.mod_eq_of_lt hq] at h'
    omega
  · omega

omit [DecidableEq V] in
/-- Advancing the rotor `rotorPos i` times from `ρ v` reaches the out-edge `i`. -/
theorem lpNR_iterate_rotorPos (ρ : G.RotorConfig (∅ : Set V)) (v : V) (i : Fin (G.deg v)) :
    (finRotate (G.deg v))^[G.rotorPos ρ v i] (ρ ⟨v, by simp⟩) = i := by
  haveI : NeZero (G.deg v) := ⟨(Fin.pos i).ne'⟩
  rw [finRotate_iterate_eq]
  unfold rotorPos
  set r := ρ ⟨v, by simp⟩ with hr
  have hr1 : r.val + 1 ≤ i.val + G.deg v := by
    have hlt : r.val < G.deg v := r.isLt
    omega
  have hsub : ((i.val + G.deg v - r.val - 1 : ℕ) : Fin (G.deg v)) = (i : Fin (G.deg v)) - r - 1 := by
    have e : i.val + G.deg v - r.val - 1 = i.val + G.deg v - (r.val + 1) := by omega
    rw [e, Nat.cast_sub hr1]
    simp [sub_sub]
  rw [Nat.cast_succ, lpNR_cast_mod, hsub]
  ring

omit [DecidableEq V] in
theorem lpNR_rotorPos_mem (ρ : G.RotorConfig (∅ : Set V)) (v : V) (i : Fin (G.deg v)) :
    1 ≤ G.rotorPos ρ v i ∧ G.rotorPos ρ v i ≤ G.deg v := by
  unfold rotorPos
  have := Nat.mod_lt (i.val + G.deg v - (ρ ⟨v, by simp⟩).val - 1) (Fin.pos i)
  omega

omit [DecidableEq V] in
/-- The departure at count `c` uses the out-edge at position `c % deg v + 1`. -/
theorem lpNR_rotorPos_iterate_succ (ρ : G.RotorConfig (∅ : Set V)) (v : V) (c : ℕ) :
    G.rotorPos ρ v ((finRotate (G.deg v))^[c + 1] (ρ ⟨v, by simp⟩)) = c % G.deg v + 1 := by
  haveI : NeZero (G.deg v) := ⟨(Fin.pos (ρ ⟨v, by simp⟩)).ne'⟩
  set e := (finRotate (G.deg v))^[c + 1] (ρ ⟨v, by simp⟩) with he
  have h1 := G.lpNR_iterate_rotorPos ρ v e
  have hmem := G.lpNR_rotorPos_mem ρ v e
  have hmod : c % G.deg v < G.deg v := Nat.mod_lt c (Fin.pos (ρ ⟨v, by simp⟩))
  rw [finRotate_iterate_eq] at h1 he
  have h2 : ((G.rotorPos ρ v e : ℕ) : Fin (G.deg v)) = ((c + 1 : ℕ) : Fin (G.deg v)) :=
    add_left_cancel (h1.trans he)
  apply lpNR_natCast_inj hmem.1 hmem.2 (by omega) (by omega)
  rw [h2]
  simp only [Nat.cast_add, Nat.cast_one, lpNR_cast_mod]


/-- Discrete intermediate value: if the count of `P` up to `t` exceeds `c`, some visit to `P` has count `c`. -/
theorem lpNR_exists_count_eq (P : ℕ → Prop) [DecidablePred P] (t c : ℕ) (h : c < Nat.count P t) :
    ∃ s, P s ∧ Nat.count P s = c := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    rw [Nat.count_succ] at h
    by_cases hc : c < Nat.count P t
    · exact ih hc
    · by_cases hP : P t
      · refine ⟨t, hP, ?_⟩
        simp [hP] at h
        omega
      · exfalso
        simp [hP] at h
        omega

/-- Book lines 1811-1812 and 1866-1868: the walk leaves `v` along its out-edges in increasing order of `r_v`, so the traversed
out-edges of `v` form an initial segment. -/
theorem exists_rotorEdge_of_rotorPos_lt (ρ : G.RotorConfig (∅ : Set V)) (o v : V) (i j : Fin (G.deg v))
    (hi : ∃ t, G.rotorEdge ρ o t = ⟨v, i⟩) (hji : G.rotorPos ρ v j < G.rotorPos ρ v i) :
    ∃ t, G.rotorEdge ρ o t = ⟨v, j⟩ := by
  obtain ⟨t, ht⟩ := hi
  have hv' : v ∉ (∅ : Set V) := by simp
  have hwt : G.rotorWalk ρ o t = v := congrArg Sigma.fst ht
  have hval := G.rotorEdge_snd_val ρ o t v hwt hv'
  rw [ht] at hval
  have hi_eq : i = (finRotate (G.deg v))^[Nat.count (fun s => G.rotorWalk ρ o s = v) t + 1] (ρ ⟨v, hv'⟩) :=
    Fin.ext hval
  have hbound : G.rotorPos ρ v i ≤ Nat.count (fun s => G.rotorWalk ρ o s = v) t + 1 := by
    rw [hi_eq, G.lpNR_rotorPos_iterate_succ ρ v]
    have := Nat.mod_le (Nat.count (fun s => G.rotorWalk ρ o s = v) t) (G.deg v)
    omega
  have hjpos := G.lpNR_rotorPos_mem ρ v j
  obtain ⟨s, hs, hcs⟩ := lpNR_exists_count_eq (fun s => G.rotorWalk ρ o s = v) t (G.rotorPos ρ v j - 1) (by omega)
  refine ⟨s, ?_⟩
  have hsv := G.rotorEdge_snd_val ρ o s v hs hv'
  apply G.lpNR_sigma_ext
  · exact hs
  · rw [hsv, hcs, Nat.sub_add_cancel hjpos.1]
    exact congrArg Fin.val (G.lpNR_iterate_rotorPos ρ v j)

/-! ### Traversals (book lines 1854-1868) -/

/-- `T u w`: the walk steps from `u` to `w` at some time. -/
def lpNR_T (ρ : G.RotorConfig (∅ : Set V)) (o u w : V) : Prop :=
  ∃ t, G.rotorWalk ρ o t = u ∧ G.rotorWalk ρ o (t + 1) = w

/-- `R u w`: the traversal from `u` to `w` survives cancelling the opposite traversals (book lines 1855-1858). -/
def lpNR_R (ρ : G.RotorConfig (∅ : Set V)) (o u w : V) : Prop :=
  G.lpNR_T ρ o u w ∧ ¬ G.lpNR_T ρ o w u

theorem lpNR_T_adj (ρ : G.RotorConfig (∅ : Set V)) (o : V) {u w : V} (h : G.lpNR_T ρ o u w) : G.Adj u w := by
  obtain ⟨t, h1, h2⟩ := h
  subst h1
  subst h2
  exact G.adj_rotorWalk ρ o t

omit [DecidableEq V] in
theorem lpNR_exists_index (p : (u : V) × Fin (G.deg u)) (v : V) (hv : p.1 = v) :
    ∃ i : Fin (G.deg v), p = ⟨v, i⟩ := by
  obtain ⟨u, a⟩ := p
  dsimp only at hv
  subst hv
  exact ⟨a, rfl⟩

theorem lpNR_val_lt (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (v : V) (h : G.rotorWalk ρ o t = v) :
    ((G.rotorEdge ρ o t).2 : ℕ) < G.deg v := by
  obtain ⟨i, hi⟩ := G.lpNR_exists_index (G.rotorEdge ρ o t) v h
  rw [hi]
  exact i.isLt

/-- An edge traversed at time `t` gives a traversal. -/
theorem lpNR_T_of_traverse (ρ : G.RotorConfig (∅ : Set V)) (o : V) {u : V} (t : ℕ) (i : Fin (G.deg u))
    (h : G.rotorEdge ρ o t = ⟨u, i⟩) : G.lpNR_T ρ o u (G.head u i) := by
  have h1 : G.rotorWalk ρ o t = u := congrArg Sigma.fst h
  refine ⟨t, h1, ?_⟩
  have hh := G.head_rotorEdge ρ o t
  rw [h] at hh
  exact hh.symm

/-- A traversal from `u` to `w` along the out-edge `i` of `u` with head `w` traverses that edge. -/
theorem lpNR_exists_traverse (hs : G.IsSimple) (ρ : G.RotorConfig (∅ : Set V)) (o : V) {u w : V}
    (h : G.lpNR_T ρ o u w) (i : Fin (G.deg u)) (hi : G.head u i = w) : ∃ t, G.rotorEdge ρ o t = ⟨u, i⟩ := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨i', hi'⟩ := G.lpNR_exists_index (G.rotorEdge ρ o t) u h1
  have hh := G.head_rotorEdge ρ o t
  rw [hi'] at hh
  have hii : i' = i := hs.2 u (hh.trans (h2.trans hi.symm))
  exact ⟨t, by rw [hi', hii]⟩

/-- The time of a traversal is determined by its tail and head (the graph is simple). -/
theorem lpNR_time_eq (hs : G.IsSimple) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hinj : Function.Injective (G.rotorEdge ρ o)) {t t' : ℕ}
    (h1 : G.rotorWalk ρ o t = G.rotorWalk ρ o t') (h2 : G.rotorWalk ρ o (t + 1) = G.rotorWalk ρ o (t' + 1)) :
    t = t' := by
  apply hinj
  apply G.sigma_eq_of_head hs
  · exact h1
  · rw [G.head_rotorEdge ρ o t, G.head_rotorEdge ρ o t']
    exact h2

/-- The visits to `v` are finitely many: each departs along a distinct out-edge (book line 1849). -/
theorem lpNR_visits_finite (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hinj : Function.Injective (G.rotorEdge ρ o)) (v : V) : {t | G.rotorWalk ρ o t = v}.Finite := by
  have hfin : ((fun t => ((G.rotorEdge ρ o t).2 : ℕ)) '' {t | G.rotorWalk ρ o t = v}).Finite := by
    apply (Set.finite_Iio (G.deg v)).subset
    rintro _ ⟨t, ht, rfl⟩
    exact Set.mem_Iio.2 (G.lpNR_val_lt ρ o t v ht)
  refine Set.Finite.of_finite_image hfin ?_
  intro t ht t' ht' heq
  have ht2 : G.rotorWalk ρ o t = v := ht
  have ht2' : G.rotorWalk ρ o t' = v := ht'
  apply hinj
  exact G.lpNR_sigma_ext (ht2.trans ht2'.symm) heq

theorem lpNR_T_finite_out (ρ : G.RotorConfig (∅ : Set V)) (o v : V) : {w | G.lpNR_T ρ o v w}.Finite := by
  apply (Set.finite_range (G.head v)).subset
  intro w hw
  have hw' : G.lpNR_T ρ o v w := hw
  obtain ⟨i, hi⟩ := G.lpNR_T_adj ρ o hw'
  exact Set.mem_range.2 ⟨i, hi⟩

theorem lpNR_T_finite_in (hsym : G.IsSymmetric) (ρ : G.RotorConfig (∅ : Set V)) (o v : V) :
    {u | G.lpNR_T ρ o u v}.Finite := by
  apply (Set.finite_range (G.head v)).subset
  intro u hu
  have hu' : G.lpNR_T ρ o u v := hu
  obtain ⟨i, hi⟩ := (hsym u v).1 (G.lpNR_T_adj ρ o hu')
  exact Set.mem_range.2 ⟨i, hi⟩

/-- Book lines 1854-1857: the visits to `v` at times `s ≥ 1` number as many as all visits, less one at `o`. -/
theorem lpNR_ncard_visits (ρ : G.RotorConfig (∅ : Set V)) (o v : V)
    (hfin : {t | G.rotorWalk ρ o t = v}.Finite) :
    {t | G.rotorWalk ρ o t = v}.ncard = {t | G.rotorWalk ρ o (t + 1) = v}.ncard + if v = o then 1 else 0 := by
  classical
  have hw0 : G.rotorWalk ρ o 0 = o := rfl
  have hXA : (fun t => t + 1) '' {t | G.rotorWalk ρ o (t + 1) = v} =
      {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v} := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Nat.succ_pos t, ht⟩
    · rintro ⟨hs1, hs⟩
      refine ⟨s - 1, ?_, ?_⟩
      · show G.rotorWalk ρ o (s - 1 + 1) = v
        rw [Nat.sub_add_cancel hs1]
        exact hs
      · show s - 1 + 1 = s
        omega
  have hXc : {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v}.ncard = {t | G.rotorWalk ρ o (t + 1) = v}.ncard := by
    rw [← hXA]
    exact Set.ncard_image_of_injective _ (add_left_injective 1)
  by_cases hvo : v = o
  · rw [if_pos hvo]
    have hD : {t | G.rotorWalk ρ o t = v} = insert 0 {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v} := by
      ext s
      constructor
      · intro hs
        rcases Nat.eq_zero_or_pos s with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr ⟨hpos, hs⟩
      · rintro (rfl | ⟨_, hs⟩)
        · exact hw0.trans hvo.symm
        · exact hs
    have hXfin : {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v}.Finite := hfin.subset (fun s hs => hs.2)
    have h0 : (0 : ℕ) ∉ {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v} := fun h => absurd h.1 (by omega)
    rw [hD, Set.ncard_insert_of_notMem h0 hXfin, hXc]
  · rw [if_neg hvo, add_zero]
    have hD : {t | G.rotorWalk ρ o t = v} = {s | 1 ≤ s ∧ G.rotorWalk ρ o s = v} := by
      ext s
      constructor
      · intro hs
        have hs' : G.rotorWalk ρ o s = v := hs
        have hs1 : 1 ≤ s := by
          rcases Nat.eq_zero_or_pos s with h0 | hpos
          · subst h0
            exact absurd (hs'.symm.trans hw0) hvo
          · exact hpos
        exact ⟨hs1, hs'⟩
      · exact fun h => h.2
    rw [hD, hXc]

/-- Book lines 1855-1862: out- minus in-traversals of `R` is `1` at `o` and `0` elsewhere. -/
theorem lpNR_ncard_flow (hs : G.IsSimple) (hsym : G.IsSymmetric) (ρ : G.RotorConfig (∅ : Set V)) (o : V)
    (hinj : Function.Injective (G.rotorEdge ρ o)) (v : V) :
    ({w | G.lpNR_R ρ o v w}.ncard : ℤ) - ({u | G.lpNR_R ρ o u v}.ncard : ℤ) = if v = o then 1 else 0 := by
  classical
  have hOf := G.lpNR_T_finite_out ρ o v
  have hIf := G.lpNR_T_finite_in hsym ρ o v
  -- the traversals out of `v` and into `v`, counted by times
  have hO : {w | G.lpNR_T ρ o v w} = (fun t => G.rotorWalk ρ o (t + 1)) '' {t | G.rotorWalk ρ o t = v} :=
    Set.ext fun w => Iff.rfl
  have hI : {u | G.lpNR_T ρ o u v} = (fun t => G.rotorWalk ρ o t) '' {t | G.rotorWalk ρ o (t + 1) = v} := by
    ext u
    simp only [lpNR_T, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, h2, h1⟩
    · rintro ⟨t, h1, h2⟩
      exact ⟨t, h2, h1⟩
  have hOc : {w | G.lpNR_T ρ o v w}.ncard = {t | G.rotorWalk ρ o t = v}.ncard := by
    rw [hO]
    apply Set.InjOn.ncard_image
    intro t ht t' ht' heq
    have ht2 : G.rotorWalk ρ o t = v := ht
    have ht2' : G.rotorWalk ρ o t' = v := ht'
    exact G.lpNR_time_eq hs ρ o hinj (ht2.trans ht2'.symm) heq
  have hIc : {u | G.lpNR_T ρ o u v}.ncard = {t | G.rotorWalk ρ o (t + 1) = v}.ncard := by
    rw [hI]
    apply Set.InjOn.ncard_image
    intro t ht t' ht' heq
    have ht2 : G.rotorWalk ρ o (t + 1) = v := ht
    have ht2' : G.rotorWalk ρ o (t' + 1) = v := ht'
    exact G.lpNR_time_eq hs ρ o hinj heq (ht2.trans ht2'.symm)
  -- split each neighbourhood into the cancelled part `R` and the cancelling pairs `B`
  have hRout : {w | G.lpNR_R ρ o v w}.Finite := hOf.subset (fun w hw => hw.1)
  have hRin : {u | G.lpNR_R ρ o u v}.Finite := hIf.subset (fun u hu => hu.1)
  have hB : {w | G.lpNR_T ρ o v w ∧ G.lpNR_T ρ o w v}.Finite := hOf.subset (fun w hw => hw.1)
  have hB' : {u | G.lpNR_T ρ o v u ∧ G.lpNR_T ρ o u v}.Finite := hOf.subset (fun u hu => hu.1)
  have hOsplit : {w | G.lpNR_T ρ o v w} =
      {w | G.lpNR_R ρ o v w} ∪ {w | G.lpNR_T ρ o v w ∧ G.lpNR_T ρ o w v} := by
    ext w
    simp only [Set.mem_union, Set.mem_setOf_eq, lpNR_R]
    tauto
  have hOdisj : Disjoint {w | G.lpNR_R ρ o v w} {w | G.lpNR_T ρ o v w ∧ G.lpNR_T ρ o w v} := by
    rw [Set.disjoint_left]
    intro w h1 h2
    exact h1.2 h2.2
  have hOn : {w | G.lpNR_T ρ o v w}.ncard =
      {w | G.lpNR_R ρ o v w}.ncard + {w | G.lpNR_T ρ o v w ∧ G.lpNR_T ρ o w v}.ncard := by
    rw [hOsplit]
    exact Set.ncard_union_eq hOdisj hRout hB
  have hIsplit : {u | G.lpNR_T ρ o u v} =
      {u | G.lpNR_R ρ o u v} ∪ {u | G.lpNR_T ρ o v u ∧ G.lpNR_T ρ o u v} := by
    ext u
    simp only [Set.mem_union, Set.mem_setOf_eq, lpNR_R]
    tauto
  have hIdisj : Disjoint {u | G.lpNR_R ρ o u v} {u | G.lpNR_T ρ o v u ∧ G.lpNR_T ρ o u v} := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact h1.2 h2.1
  have hIn : {u | G.lpNR_T ρ o u v}.ncard =
      {u | G.lpNR_R ρ o u v}.ncard + {u | G.lpNR_T ρ o v u ∧ G.lpNR_T ρ o u v}.ncard := by
    rw [hIsplit]
    exact Set.ncard_union_eq hIdisj hRin hB'
  have hDA := G.lpNR_ncard_visits ρ o v (G.lpNR_visits_finite ρ o hinj v)
  by_cases hvo : v = o
  · rw [if_pos hvo] at hDA ⊢
    omega
  · rw [if_neg hvo] at hDA ⊢
    omega

/-- Book lines 1846-1868 (65beea4): if the walk from `o` never returns to `o`, there is an infinite live path starting at `o`. -/
theorem exists_isInfiniteLivePath_of_no_return (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (ρ : G.RotorConfig (∅ : Set V)) (o : V) (_hdeg : 1 ≤ G.deg o) (hnr : ∀ t, 1 ≤ t → G.rotorWalk ρ o t ≠ o) :
    ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x ∧ x 0 = o := by
  have hinj := G.rotorEdge_injective_of_no_return hs hsym hc ρ o hnr
  have hout : ∀ v, {w | G.lpNR_R ρ o v w}.Finite := fun v =>
    (G.lpNR_T_finite_out ρ o v).subset (fun w hw => hw.1)
  have hin : ∀ w, {v | G.lpNR_R ρ o v w}.Finite := fun w =>
    (G.lpNR_T_finite_in hsym ρ o w).subset (fun u hu => hu.1)
  have hflow : ∀ v, ((hout v).toFinset.card : ℤ) - (hin v).toFinset.card = if v = o then 1 else 0 := by
    intro v
    rw [← Set.ncard_eq_toFinset_card _ (hout v), ← Set.ncard_eq_toFinset_card _ (hin v)]
    exact G.lpNR_ncard_flow hs hsym ρ o hinj v
  have hinf := infinite_reachable_of_flow (G.lpNR_R ρ o) hout hin o hflow
  obtain ⟨x, hx0, hxinj, hxR⟩ := exists_injective_path_of_infinite_reachable (G.lpNR_R ρ o) hout o hinf
  refine ⟨x, ?_, hx0⟩
  unfold IsInfiniteLivePath
  refine ⟨hxinj, fun k => G.lpNR_T_adj ρ o (hxR k).1, ?_⟩
  intro k i j hi hj
  have hf : G.lpNR_R ρ o (x (k + 1)) (x (k + 2)) := hxR (k + 1)
  have hb : G.lpNR_R ρ o (x k) (x (k + 1)) := hxR k
  -- the forward edge is traversed; the backward edge is not
  have hfwd : ∃ t, G.rotorEdge ρ o t = ⟨x (k + 1), i⟩ :=
    G.lpNR_exists_traverse hs ρ o hf.1 i hi
  have hbwd : ¬ ∃ t, G.rotorEdge ρ o t = ⟨x (k + 1), j⟩ := by
    rintro ⟨t, ht⟩
    have h := G.lpNR_T_of_traverse ρ o t j ht
    rw [hj] at h
    exact hb.2 h
  -- so the forward edge does not come after the backward one
  have hlt : ¬ G.rotorPos ρ (x (k + 1)) j < G.rotorPos ρ (x (k + 1)) i :=
    fun h => hbwd (G.exists_rotorEdge_of_rotorPos_lt ρ o (x (k + 1)) i j hfwd h)
  -- and the two positions differ, since distinct out-edges have distinct positions
  have hne : G.rotorPos ρ (x (k + 1)) i ≠ G.rotorPos ρ (x (k + 1)) j := by
    intro heq
    have hij : i = j := by
      calc i = (finRotate (G.deg (x (k + 1))))^[G.rotorPos ρ (x (k + 1)) i] (ρ ⟨x (k + 1), by simp⟩) :=
            (G.lpNR_iterate_rotorPos ρ (x (k + 1)) i).symm
        _ = (finRotate (G.deg (x (k + 1))))^[G.rotorPos ρ (x (k + 1)) j] (ρ ⟨x (k + 1), by simp⟩) := by
            rw [heq]
        _ = j := G.lpNR_iterate_rotorPos ρ (x (k + 1)) j
    subst hij
    have h2 : x (k + 2) = x k := hi.symm.trans hj
    have h3 := hxinj h2
    omega
  omega

end LaplacianGrowth.Digraph
