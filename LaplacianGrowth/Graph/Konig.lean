import Mathlib

/-!
# Infinitely many reachable vertices and König's lemma (proof of `p.live-path-recurrence`)

`chapter-rotor-basic.tex`, lines 1855-1868: in the digraph of remaining traversals, out-degree minus in-degree is `1` at `o`
and `0` elsewhere, so infinitely many vertices are reachable from `o` (a finite reachable set would have no edge leaving it,
so its differences would sum to at most `0`); then the finite simple paths from `o` have unbounded lengths and finitely
many extensions at each step, so we can repeatedly choose an extension that has arbitrarily long continuations, which
gives an infinite simple path from `o` (`exists_injective_path_of_infinite_reachable`).
-/

namespace LaplacianGrowth

variable {V : Type*} [DecidableEq V]

/-- Book lines 1858-1862. -/
theorem infinite_reachable_of_flow (R : V → V → Prop) (hout : ∀ v, {w | R v w}.Finite) (hin : ∀ w, {v | R v w}.Finite)
    (o : V) (hflow : ∀ v, ((hout v).toFinset.card : ℤ) - (hin v).toFinset.card = if v = o then 1 else 0) :
    {w | Relation.ReflTransGen R o w}.Infinite := by
  classical
  by_contra hcon
  have hfin : {w | Relation.ReflTransGen R o w}.Finite := Set.not_infinite.1 hcon
  -- the finite reachable set, as a `Finset`
  obtain ⟨F, hF⟩ : ∃ F : Finset V, ∀ w, w ∈ F ↔ Relation.ReflTransGen R o w :=
    ⟨hfin.toFinset, fun w => hfin.mem_toFinset⟩
  -- reachability is closed under `R`
  have hclosed : ∀ v ∈ F, ∀ w, R v w → w ∈ F := fun v hv w hvw =>
    (hF w).2 (((hF v).1 hv).tail hvw)
  have hoF : o ∈ F := (hF o).2 Relation.ReflTransGen.refl
  -- out-degree of `v ∈ F`: all its out-neighbours lie in `F`
  have hout_sum : ∀ v ∈ F, ((hout v).toFinset.card : ℤ) = ∑ w ∈ F, (if R v w then (1 : ℤ) else 0) := by
    intro v hv
    have hset : (hout v).toFinset = F.filter (fun w => R v w) := by
      ext w
      rw [Set.Finite.mem_toFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨hclosed v hv w h, h⟩, fun h => h.2⟩
    rw [Finset.sum_boole, hset]
  -- in-degree of `v` dominates the in-edges coming from `F`
  have hin_sum : ∀ v, ∑ u ∈ F, (if R u v then (1 : ℤ) else 0) ≤ ((hin v).toFinset.card : ℤ) := by
    intro v
    have hsub : F.filter (fun u => R u v) ⊆ (hin v).toFinset := by
      intro u hu
      rw [Set.Finite.mem_toFinset]
      exact (Finset.mem_filter.1 hu).2
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card hsub
  -- the flow identity summed over `F` gives `1`
  have hsum1 : ∑ v ∈ F, (((hout v).toFinset.card : ℤ) - ((hin v).toFinset.card : ℤ)) = 1 := by
    rw [Finset.sum_congr rfl (fun v _ => hflow v)]
    simp [hoF]
  -- but the same sum is at most `0`: edges inside `F` are counted once at their tail and once at their head
  have hbound : ∑ v ∈ F, (((hout v).toFinset.card : ℤ) - ((hin v).toFinset.card : ℤ))
      ≤ ∑ v ∈ F, ((∑ w ∈ F, (if R v w then (1 : ℤ) else 0)) - ∑ u ∈ F, (if R u v then (1 : ℤ) else 0)) := by
    apply Finset.sum_le_sum
    intro v hv
    have h1 := hout_sum v hv
    have h2 := hin_sum v
    linarith
  have hzero : ∑ v ∈ F, ((∑ w ∈ F, (if R v w then (1 : ℤ) else 0)) - ∑ u ∈ F, (if R u v then (1 : ℤ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Finset.sum_comm
  linarith

/-! ### The infinite simple path (book lines 1861-1864 at 65beea4) -/

omit [DecidableEq V]

/-- `IsSPath R o n x`: `x 0, …, x n` is a finite simple directed path from `o`. -/
def IsSPath (R : V → V → Prop) (o : V) (n : ℕ) (x : ℕ → V) : Prop :=
  x 0 = o ∧ (∀ k < n, R (x k) (x (k + 1))) ∧ ∀ i ≤ n, ∀ j ≤ n, x i = x j → i = j

theorem IsSPath.mono {R : V → V → Prop} {o : V} {n m : ℕ} {x : ℕ → V} (h : IsSPath R o n x) (hm : m ≤ n) :
    IsSPath R o m x :=
  ⟨h.1, fun k hk => h.2.1 k (by omega), fun i hi j hj => h.2.2 i (by omega) j (by omega)⟩

/-- A simple path extends by a successor of its endpoint that it has not used. -/
theorem IsSPath.extend {R : V → V → Prop} {o : V} {n : ℕ} {x : ℕ → V} (h : IsSPath R o n x) {w : V}
    (hR : R (x n) w) (hw : ∀ k ≤ n, x k ≠ w) : IsSPath R o (n + 1) (Function.update x (n + 1) w) := by
  have hu : ∀ k ≤ n, Function.update x (n + 1) w k = x k := fun k hk =>
    Function.update_of_ne (by omega) _ _
  have hu' : Function.update x (n + 1) w (n + 1) = w := Function.update_self _ _ _
  refine ⟨by rw [hu 0 (Nat.zero_le _)]; exact h.1, fun k hk => ?_, fun i hi j hj hij => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [hu k hk.le, hu (k + 1) hk]; exact h.2.1 k hk
    · rw [hu k le_rfl, hu']; exact hR
  · by_cases hi' : i = n + 1
    · by_cases hj' : j = n + 1
      · omega
      · exfalso
        rw [hi', hu', hu j (by omega)] at hij
        exact hw j (by omega) hij.symm
    · by_cases hj' : j = n + 1
      · exfalso
        rw [hj', hu', hu i (by omega)] at hij
        exact hw i (by omega) hij
      · rw [hu i (by omega), hu j (by omega)] at hij
        exact h.2.2 i (by omega) j (by omega) hij

/-- Every vertex reachable from `o` is the endpoint of a finite simple path from `o` (a loop is cut off). -/
theorem exists_spath_of_reach (R : V → V → Prop) (o w : V) (h : Relation.ReflTransGen R o w) :
    ∃ m x, IsSPath R o m x ∧ x m = w := by
  induction h with
  | refl => exact ⟨0, fun _ => o, ⟨rfl, fun k hk => absurd hk (by omega), fun i hi j hj _ => by omega⟩, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, x, hx, hxm⟩ := ih
    by_cases hc : ∃ j ≤ m, x j = c
    · obtain ⟨j, hj, hxj⟩ := hc
      exact ⟨j, x, hx.mono hj, hxj⟩
    · push Not at hc
      refine ⟨m + 1, _, hx.extend (w := c) (by rw [hxm]; exact hbc) hc, Function.update_self _ _ _⟩

/-- The finite simple directed paths from `o` have unbounded lengths (infinitely many vertices are reachable, and each
vertex has finitely many out-neighbours). -/
theorem exists_spath_ge (R : V → V → Prop) (hout : ∀ v, {w | R v w}.Finite) (o : V)
    (hinf : {w | Relation.ReflTransGen R o w}.Infinite) (N : ℕ) : ∃ m ≥ N, ∃ x, IsSPath R o m x := by
  by_contra hcon
  push Not at hcon
  -- the endpoints of simple paths of length `m` form a finite set `W m`
  have hW : ∀ m, {w | ∃ x, IsSPath R o m x ∧ x m = w}.Finite := by
    intro m
    induction m with
    | zero =>
      refine (Set.finite_singleton o).subset ?_
      rintro w ⟨x, hx, rfl⟩
      exact hx.1
    | succ m ih =>
      refine (ih.biUnion (fun u _ => hout u)).subset ?_
      rintro w ⟨x, hx, rfl⟩
      exact Set.mem_iUnion₂.2 ⟨x m, ⟨x, hx.mono (Nat.le_succ m), rfl⟩, hx.2.1 m (Nat.lt_succ_self m)⟩
  refine hinf ((Set.finite_lt_nat N).biUnion (fun m _ => hW m) |>.subset ?_)
  intro w hw
  obtain ⟨m, x, hx, hxm⟩ := exists_spath_of_reach R o w hw
  have hmN : m < N := by
    by_contra h
    exact hcon m (by omega) x hx
  exact Set.mem_iUnion₂.2 ⟨m, hmN, x, hx, hxm⟩

/-- The invariant of the construction: `x 0, …, x n` is a simple path from `o` that has arbitrarily long simple
continuations. -/
def KInv (R : V → V → Prop) (o : V) (n : ℕ) (x : ℕ → V) : Prop :=
  IsSPath R o n x ∧ ∀ N, ∃ m ≥ N, ∃ y, IsSPath R o m y ∧ ∀ k ≤ n, y k = x k

/-- Finitely many extensions at each step: a path with arbitrarily long continuations has an extension with arbitrarily
long continuations. -/
theorem kInv_step (R : V → V → Prop) (hout : ∀ v, {w | R v w}.Finite) (o : V) (n : ℕ) (x : ℕ → V)
    (h : KInv R o n x) : ∃ w, R (x n) w ∧ KInv R o (n + 1) (Function.update x (n + 1) w) := by
  classical
  by_contra hno
  push Not at hno
  -- for each successor `w`, the continuations through `w` have bounded length
  have hb : ∀ w, ∃ N : ℕ, R (x n) w → ∀ m ≥ N, ∀ y, IsSPath R o m y → (∀ k ≤ n, y k = x k) → y (n + 1) ≠ w := by
    intro w
    by_cases hR : R (x n) w
    · by_cases hw : ∀ k ≤ n, x k ≠ w
      · have hnk := hno w hR
        have hpath := h.1.extend hR hw
        have : ¬ ∀ N, ∃ m ≥ N, ∃ y, IsSPath R o m y ∧ ∀ k ≤ n + 1, y k = Function.update x (n + 1) w k :=
          fun hall => hnk ⟨hpath, hall⟩
        push Not at this
        obtain ⟨N, hN⟩ := this
        refine ⟨N, fun _ m hm y hy hyx hyw => ?_⟩
        obtain ⟨k, hk, hne⟩ := hN m hm y hy
        apply hne
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hk | rfl
        · rw [Function.update_of_ne (by omega), hyx k (by omega)]
        · rw [Function.update_self]; exact hyw
      · push Not at hw
        obtain ⟨j, hj, hxj⟩ := hw
        refine ⟨n + 1, fun _ m hm y hy hyx hyw => ?_⟩
        have : y j = y (n + 1) := by rw [hyx j hj, hxj, hyw]
        have := hy.2.2 j (by omega) (n + 1) (by omega) this
        omega
    · exact ⟨0, fun h' => absurd h' hR⟩
  choose Nf hNf using hb
  obtain ⟨m, hm, y, hy, hyx⟩ := h.2 ((hout (x n)).toFinset.sup Nf + n + 1)
  have hyn : y n = x n := hyx n le_rfl
  have hRw : R (x n) (y (n + 1)) := by
    rw [← hyn]; exact hy.2.1 n (by omega)
  have hle : Nf (y (n + 1)) ≤ m := by
    have := Finset.le_sup (f := Nf) ((hout (x n)).mem_toFinset.2 hRw)
    omega
  exact hNf _ hRw m hle y hy hyx rfl

open Classical in
/-- The choice of the next vertex of the path `x 0, …, x n` (`o` if no extension with the invariant exists). -/
noncomputable def kPick (R : V → V → Prop) (o : V) (n : ℕ) (x : ℕ → V) : V :=
  if h : ∃ w, R (x n) w ∧ KInv R o (n + 1) (Function.update x (n + 1) w) then h.choose else o

/-- The paths built step by step, each extending the previous one by `kPick`. -/
noncomputable def kSeq (R : V → V → Prop) (o : V) : ℕ → ℕ → V
  | 0 => fun _ => o
  | n + 1 => Function.update (kSeq R o n) (n + 1) (kPick R o n (kSeq R o n))

theorem kSeq_agree (R : V → V → Prop) (o : V) (n k : ℕ) (hk : k ≤ n) : kSeq R o (n + 1) k = kSeq R o n k :=
  Function.update_of_ne (by omega) _ _

theorem kSeq_agree' (R : V → V → Prop) (o : V) (k : ℕ) : ∀ n, k ≤ n → kSeq R o n k = kSeq R o k k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [kSeq_agree R o n k hn, ih]

theorem kSeq_inv (R : V → V → Prop) (hout : ∀ v, {w | R v w}.Finite) (o : V)
    (hinf : {w | Relation.ReflTransGen R o w}.Infinite) :
    ∀ n, KInv R o n (kSeq R o n) ∧ (n = 0 ∨ R (kSeq R o (n - 1) (n - 1)) (kSeq R o n n)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨⟨⟨rfl, fun k hk => absurd hk (by omega), fun i hi j hj _ => by omega⟩, fun N => ?_⟩, Or.inl rfl⟩
    obtain ⟨m, hm, y, hy⟩ := exists_spath_ge R hout o hinf N
    exact ⟨m, hm, y, hy, fun k hk => by
      obtain rfl : k = 0 := by omega
      exact hy.1⟩
  | succ n ih =>
    have hex := kInv_step R hout o n _ ih.1
    have hpick : R (kSeq R o n n) (kPick R o n (kSeq R o n)) ∧
        KInv R o (n + 1) (Function.update (kSeq R o n) (n + 1) (kPick R o n (kSeq R o n))) := by
      unfold kPick
      rw [dif_pos hex]
      exact hex.choose_spec
    exact ⟨hpick.2, Or.inr (by
      rw [Nat.add_sub_cancel]
      show R (kSeq R o n n) (Function.update (kSeq R o n) (n + 1) (kPick R o n (kSeq R o n)) (n + 1))
      rw [Function.update_self]
      exact hpick.1)⟩

/-- Book lines 1861-1864 (König's lemma): repeatedly choose an extension that has arbitrarily long continuations. -/
theorem exists_injective_path_of_infinite_reachable (R : V → V → Prop) (hout : ∀ v, {w | R v w}.Finite) (o : V)
    (hinf : {w | Relation.ReflTransGen R o w}.Infinite) :
    ∃ x : ℕ → V, x 0 = o ∧ Function.Injective x ∧ ∀ k, R (x k) (x (k + 1)) := by
  have hinv := kSeq_inv R hout o hinf
  refine ⟨fun n => kSeq R o n n, rfl, ?_, ?_⟩
  · intro a b hab
    have hab' : kSeq R o a a = kSeq R o b b := hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := (hinv b).1.1.2.2 a h.le b le_rfl (by rw [kSeq_agree' R o a b h.le]; exact hab')
      omega
    · have := (hinv a).1.1.2.2 a le_rfl b h.le (by rw [kSeq_agree' R o b a h.le]; exact hab')
      omega
  · intro k
    have := (hinv (k + 1)).2
    simp only [Nat.add_sub_cancel] at this
    rcases this with h | h
    · omega
    · exact h

end LaplacianGrowth
