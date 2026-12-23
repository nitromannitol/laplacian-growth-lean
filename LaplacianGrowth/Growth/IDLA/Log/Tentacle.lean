import LaplacianGrowth.Growth.IDLA.Log.Link
import LaplacianGrowth.Potential.GreenZd

/-!
Logarithmic fluctuations of internal DLA: no thin tentacles.

If some particle visits the cube of radius `k` although the occupied set was empty in the cube of radius `3k`, then the
cube of radius `3k` holds more than `b k^d` sites of the cluster, except on an event of probability at most
`C exp(-c k² / ℓ(k))`. Three parts of the proof enter as hypotheses: the shell estimate, the choice of the shells and
the mean of the product of the trials, with the measurability of that product.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Tentacle

variable {d : ℕ}

/-- The lists of shells: ordered, disjoint, of depth less than `k`. -/
private def lists (h₀ k : ℕ) : Set (List (ℕ × ℕ)) :=
  {L | (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) ∧ ∀ s ∈ L, h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k}

/-- A list of nonempty ordered shells is determined by the set of its first depths and the set of its last depths. -/
theorem eq_of_ends : ∀ (L L' : List (ℕ × ℕ)),
    (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) → (∀ s ∈ L, 1 ≤ s.2) →
    (L'.Pairwise fun s t => s.1 + s.2 ≤ t.1) → (∀ s ∈ L', 1 ≤ s.2) →
    (L.map Prod.fst).toFinset = (L'.map Prod.fst).toFinset →
    (L.map fun s => s.1 + s.2 - 1).toFinset = (L'.map fun s => s.1 + s.2 - 1).toFinset → L = L'
  | [], [], _, _, _, _, _, _ => rfl
  | [], t :: L', _, _, _, _, h, _ => by
    have h' := congrArg (fun S => t.1 ∈ S) h
    simp at h'
  | s :: L, [], _, _, _, _, h, _ => by
    have h' := congrArg (fun S => s.1 ∈ S) h
    simp at h'
  | s :: L, t :: L', hp, h1, hp', h1', hf, hl => by
    rw [List.pairwise_cons] at hp hp'
    have hs := h1 s List.mem_cons_self
    have ht := h1' t List.mem_cons_self
    have first : ∀ (a b : ℕ × ℕ) (M N : List (ℕ × ℕ)), (∀ c ∈ N, b.1 + b.2 ≤ c.1) → 1 ≤ b.2 →
        ((a :: M).map Prod.fst).toFinset = ((b :: N).map Prod.fst).toFinset → b.1 ≤ a.1 := by
      intro a b M N hN hb he
      have : a.1 ∈ ((b :: N).map Prod.fst).toFinset := he ▸ by simp
      rw [List.mem_toFinset, List.mem_map] at this
      obtain ⟨c, hc, hca⟩ := this
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hca.le
      · have := hN c hc
        omega
    have last : ∀ (a b : ℕ × ℕ) (M N : List (ℕ × ℕ)), (∀ c ∈ N, b.1 + b.2 ≤ c.1) → 1 ≤ b.2 → (∀ c ∈ N, 1 ≤ c.2) →
        ((a :: M).map fun s => s.1 + s.2 - 1).toFinset = ((b :: N).map fun s => s.1 + s.2 - 1).toFinset →
        b.1 + b.2 - 1 ≤ a.1 + a.2 - 1 := by
      intro a b M N hN hb hN1 he
      have : a.1 + a.2 - 1 ∈ ((b :: N).map fun s => s.1 + s.2 - 1).toFinset := he ▸ by simp
      rw [List.mem_toFinset, List.mem_map] at this
      obtain ⟨c, hc, hca⟩ := this
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hca.le
      · have := hN c hc
        have := hN1 c hc
        omega
    have h1L : ∀ c ∈ L, 1 ≤ c.2 := fun c hc => h1 c (List.mem_cons_of_mem _ hc)
    have h1L' : ∀ c ∈ L', 1 ≤ c.2 := fun c hc => h1' c (List.mem_cons_of_mem _ hc)
    have e1 : s.1 = t.1 := le_antisymm (first t s L' L hp.1 hs hf.symm) (first s t L L' hp'.1 ht hf)
    have e2 : s.1 + s.2 - 1 = t.1 + t.2 - 1 :=
      le_antisymm (last t s L' L hp.1 hs h1L hl.symm) (last s t L L' hp'.1 ht h1L' hl)
    have est : s = t := Prod.ext e1 (by omega)
    subst est
    have tail : ∀ (M : List (ℕ × ℕ)), (∀ c ∈ M, s.1 + s.2 ≤ c.1) → (∀ c ∈ M, 1 ≤ c.2) →
        (M.map Prod.fst).toFinset = (((s :: M).map Prod.fst).toFinset).erase s.1 ∧
          (M.map fun s => s.1 + s.2 - 1).toFinset =
            (((s :: M).map fun s => s.1 + s.2 - 1).toFinset).erase (s.1 + s.2 - 1) := by
      intro M hM hM1
      constructor
      · rw [List.map_cons, List.toFinset_cons, Finset.erase_insert]
        rw [List.mem_toFinset, List.mem_map]
        rintro ⟨c, hc, he⟩
        have := hM c hc
        omega
      · rw [List.map_cons, List.toFinset_cons, Finset.erase_insert]
        rw [List.mem_toFinset, List.mem_map]
        rintro ⟨c, hc, he⟩
        have := hM c hc
        have := hM1 c hc
        omega
    have := eq_of_ends L L' hp.2 h1L hp'.2 h1L'
      (by rw [(tail L hp.1 h1L).1, (tail L' hp'.1 h1L').1, hf])
      (by rw [(tail L hp.1 h1L).2, (tail L' hp'.1 h1L').2, hl])
    rw [this]

/-- There are at most `4^k` lists. -/
theorem lists_card {h₀ k : ℕ} (h1 : 1 ≤ h₀) : (lists h₀ k).Finite ∧ (lists h₀ k).ncard ≤ 4 ^ k := by
  set f : List (ℕ × ℕ) → Finset ℕ × Finset ℕ :=
    fun L => ((L.map Prod.fst).toFinset, (L.map fun s => s.1 + s.2 - 1).toFinset) with hf
  set S := (Finset.range k).powerset ×ˢ (Finset.range k).powerset with hS
  have maps : ∀ L ∈ lists h₀ k, f L ∈ (S : Set (Finset ℕ × Finset ℕ)) := by
    intro L hL
    have h : ∀ s ∈ L, s.1 < k ∧ s.1 + s.2 - 1 < k := fun s hs => by
      have := hL.2 s hs
      omega
    simp only [hS, hf, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset]
    constructor <;> intro x hx <;> rw [List.mem_toFinset, List.mem_map] at hx <;> obtain ⟨s, hs, rfl⟩ := hx
    · exact Finset.mem_range.2 (h s hs).1
    · exact Finset.mem_range.2 (h s hs).2
  have inj : Set.InjOn f (lists h₀ k) := fun L hL L' hL' he =>
    eq_of_ends L L' hL.1 (fun s hs => h1.trans (hL.2 s hs).1) hL'.1 (fun s hs => h1.trans (hL'.2 s hs).1)
      (Prod.ext_iff.1 he).1 (Prod.ext_iff.1 he).2
  have fin : (lists h₀ k).Finite :=
    Set.Finite.of_finite_image (S.finite_toSet.subset (Set.image_subset_iff.2 maps)) inj
  refine ⟨fin, (Set.ncard_le_ncard_of_injOn f maps inj S.finite_toSet).trans (le_of_eq ?_)⟩
  rw [Set.ncard_coe_finset, hS, Finset.card_product, Finset.card_powerset, Finset.card_range, ← mul_pow]
  norm_num

/-- One step of the lattice changes the maximum norm by at most one. -/
theorem supNormZ_le_succ {x y : Fin d → ℤ} (h : (zd d).Adj x y) :
    Digraph.supNormZ x ≤ Digraph.supNormZ y + 1 := by
  rw [Digraph.supNormZ_le_iff]
  intro i
  have h1 : |x i - y i| ≤ 1 := by
    rw [← (zd_adj_iff d x y).1 h]
    exact Finset.single_le_sum (f := fun i => |x i - y i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : |y i| ≤ (Digraph.supNormZ y : ℤ) := Digraph.supNormZ_le_iff.1 le_rfl i
  have h3 := abs_sub_abs_le_abs_sub (x i) (y i)
  push_cast
  linarith

/-- A path that goes from far outside into the cube passes every level in between, before it arrives. -/
theorem exists_level (p : ℕ → Fin d → ℤ) (hp : ∀ t, (zd d).Adj (p t) (p (t + 1))) {t l : ℕ}
    (h0 : l < Digraph.supNormZ (p 0)) (ht : Digraph.supNormZ (p t) < l) :
    ∃ s < t, Digraph.supNormZ (p s) = l := by
  classical
  have hex : ∃ s, Digraph.supNormZ (p s) ≤ l := ⟨t, ht.le⟩
  have hs := Nat.find_spec hex
  have hst : Nat.find hex ≤ t := Nat.find_min' hex ht.le
  have hs0 : Nat.find hex ≠ 0 := fun h => by
    rw [h] at hs
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs0
  have hprev : ¬Digraph.supNormZ (p m) ≤ l := Nat.find_min hex (by omega)
  have hstep := supNormZ_le_succ (hp m)
  rw [hm] at hs hst
  have heq : Digraph.supNormZ (p (m + 1)) = l := le_antisymm hs (by omega)
  refine ⟨m + 1, lt_of_le_of_ne hst fun h => ?_, heq⟩
  rw [h] at heq
  omega

/-- Almost surely every particle settles. -/
theorem ae_settle (hd : 1 ≤ d) {O : Set (Fin d → ℤ)} (hO : O.Finite) (x : ℕ → Fin d → ℤ) :
    ∀ᵐ ω ∂walksLaw, ∀ i, Digraph.hitTime (releaseRun d O x ω i)ᶜ ((zd d).walkPath (x i) (ω i)) ≠ ⊤ := by
  rw [ae_all_iff]
  intro i
  have one : ∀ᵐ u ∂driverLaw, ∀ F : Finset (Fin d → ℤ),
      Digraph.hitTime (O ∪ ↑F)ᶜ ((zd d).walkPath (x i) u) ≠ ⊤ := by
    rw [ae_all_iff]
    intro F
    have hfin : (O ∪ ↑F).Finite := hO.union F.finite_toSet
    by_cases hx : x i ∈ O ∪ ↑F
    · filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd _ hfin (x i) (Or.inl hx)] with u hu
      rwa [← ExitDistribution.hitTime_bdry_eq_compl hd _ hx u]
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [Digraph.hitTime_of_mem _ _ (show (zd d).walkPath (x i) u 0 ∈ (O ∪ ↑F)ᶜ from hx)]
      exact ENat.zero_ne_top
  have lift : ∀ᵐ ω ∂walksLaw, ∀ F : Finset (Fin d → ℤ),
      Digraph.hitTime (O ∪ ↑F)ᶜ ((zd d).walkPath (x i) (ω i)) ≠ ⊤ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => driverLaw) i).quasiMeasurePreserving.ae one
  filter_upwards [lift] with ω hω
  rw [IDLA.releaseRun_eq_union]
  exact hω _

/-- Over shells that are ordered and disjoint, at most one factor differs from one. -/
theorem prod_half {k : ℕ} {y : Fin d → ℤ} :
    ∀ (L : List (ℕ × ℕ)), (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) → (∀ s ∈ L, s.1 + s.2 ≤ k) →
      open Classical in
      (L.map fun s => if y ∈ logShellAt d k s then (2⁻¹ : ℝ≥0∞) else 1).prod =
        if ∃ s ∈ L, y ∈ logShellAt d k s then 2⁻¹ else 1
  | [], _, _ => by simp
  | s :: L, hp, hk => by
    classical
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.prod_cons, prod_half L hp.2 fun t ht => hk t (List.mem_cons_of_mem _ ht)]
    by_cases hs : y ∈ logShellAt d k s
    · have no : ¬∃ t ∈ L, y ∈ logShellAt d k t := by
        rintro ⟨t, ht, hyt⟩
        obtain ⟨-, i, hi⟩ := hs
        have h1 := hyt.1 i
        have h2 := hp.1 t ht
        omega
      have yes : ∃ t ∈ s :: L, y ∈ logShellAt d k t := ⟨s, List.mem_cons_self, hs⟩
      rw [if_pos hs, if_neg no, if_pos yes, mul_one]
    · simp only [if_false, one_mul, List.exists_mem_cons_iff, hs, false_or]

/-- A power with the number of list entries satisfying `q` is the product of the corresponding factors. -/
theorem pow_countP {α : Type*} (q : α → Prop) [DecidablePred q] (c : ℝ≥0∞) :
    ∀ L : List α, c ^ (L.countP fun s => decide (q s)) = (L.map fun s => if q s then c else 1).prod
  | [] => by simp
  | s :: L => by
    rw [List.countP_cons, List.map_cons, List.prod_cons, pow_add, pow_countP q c L, mul_comm]
    by_cases h : q s <;> simp [h]

/-- The product over the particles of the products over the list may be taken in the other order. -/
theorem prod_list_comm {α : Type*} (N : ℕ) (f : ℕ → α → ℝ≥0∞) :
    ∀ L : List α, ∏ i ∈ Finset.range N, (L.map (f i)).prod = (L.map fun s => ∏ i ∈ Finset.range N, f i s).prod
  | [] => by simp
  | s :: L => by
    simp only [List.map_cons, List.prod_cons, Finset.prod_mul_distrib, prod_list_comm N f L]

/-- The sites of the cluster in the cube of radius `L` which were not occupied at the start are the settling sites
there. -/
theorem card_settled {O : Set (Fin d → ℤ)} {x : ℕ → Fin d → ℤ} {ω : ℕ → ℕ → ℝ} {N : ℕ}
    (hset : ∀ i, Digraph.hitTime (releaseRun d O x ω i)ᶜ ((zd d).walkPath (x i) (ω i)) ≠ ⊤)
    {C : Set (Fin d → ℤ)} (hC : Disjoint O C) [DecidablePred (· ∈ C)] :
    (releaseRun d O x ω N ∩ C).ncard =
      ((Finset.range N).filter fun i =>
        exitSite (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) ∈ C).card := by
  set y : ℕ → Fin d → ℤ := fun i => exitSite (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) with hy
  have run : ∀ n, releaseRun d O x ω n = O ∪ y '' Set.Iio n := by
    intro n
    induction n with
    | zero => simp [releaseRun]
    | succ n ih =>
      have e : Set.Iio (n + 1) = insert n (Set.Iio n) := by
        ext m
        simp only [Set.mem_Iio, Set.mem_insert_iff]
        omega
      rw [e, Set.image_insert_eq, Set.union_insert, ← ih]
      rfl
  have inj : Set.InjOn y (Set.Iio N) := by
    have key : ∀ i j, i < j → y i ≠ y j := fun i j hij he => by
      refine exitSite_notMem (hset j) ?_
      show y j ∈ releaseRun d O x ω j
      rw [← he, run j]
      exact Or.inr ⟨i, hij, rfl⟩
    intro i _ j _ he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (key i j h)
    · exact h
    · exact absurd he.symm (key j i h)
  have e : releaseRun d O x ω N ∩ C = y '' ↑((Finset.range N).filter fun i => y i ∈ C) := by
    rw [run N]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_Iio, Finset.coe_filter, Finset.mem_range,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨hz | ⟨i, hi, rfl⟩, hzC⟩
      · exact absurd hzC (Set.disjoint_left.1 hC hz)
      · exact ⟨i, ⟨hi, hzC⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hiC⟩, rfl⟩
      exact ⟨Or.inr ⟨i, hi, rfl⟩, hiC⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  refine inj.mono fun i hi => ?_
  exact Finset.mem_range.1 (Finset.mem_filter.1 hi).1

/-- On a configuration in which every particle settles, the product of the trials is at least `2` to the power of half
the sum of the numbers `W j` over the shells of the list. -/
theorem le_logProd (hd : 2 ≤ d) (link : LogLinkStatement) {k : ℕ} {a : ℝ} {O : Set (Fin d → ℤ)}
    (hO : Disjoint O ↑(zdCube d 0 (3 * k))) {x : ℕ → Fin d → ℤ} {N : ℕ} (hx : ∀ i < N, x i ∉ zdCube d 0 (3 * k))
    {ω : ℕ → ℕ → ℝ} (hset : ∀ i, Digraph.hitTime (releaseRun d O x ω i)ᶜ ((zd d).walkPath (x i) (ω i)) ≠ ⊤)
    (W : ℕ → ℕ) (hW : ∀ j, W j = (releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k - j))).ncard)
    {L : List (ℕ × ℕ)} (hp : L.Pairwise fun s t => s.1 + s.2 ≤ t.1)
    (hL : ∀ s ∈ L, 1 ≤ s.2 ∧ s.1 + s.2 ≤ k ∧ (W s.1 : ℝ) - W (s.1 + s.2) ≤ a * (s.2 : ℝ) ^ d ∧
      W s.1 ≤ 2 * W (s.1 + s.2)) :
    ∃ e : ℕ, (L.map fun s => W s.1).sum ≤ 2 * e ∧ (2 : ℝ≥0∞) ^ e ≤ logProd d k a O x L N ω := by
  classical
  set y : ℕ → Fin d → ℤ := fun i => exitSite (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) with hy
  set f : ℕ → ℕ × ℕ → ℝ≥0∞ := fun i s =>
    (if y i ∈ zdCube d 0 (3 * k - s.1 - s.2) then 4 else 1) * (if y i ∈ logShellAt d k s then 2⁻¹ else 1) with hf
  have mono : Monotone fun n => releaseRun d O x ω n :=
    monotone_nat_of_le_succ fun n => releaseRun_subset_succ O x ω n
  have dis : ∀ m ≤ 3 * k, Disjoint O ↑(zdCube d 0 m) := fun m hm => by
    refine hO.mono_right fun z hz => ?_
    rw [Finset.mem_coe, mem_zdCube] at hz ⊢
    exact fun i => (hz i).trans (by exact_mod_cast hm)
  have shell : ∀ s ∈ L, ∀ z : Fin d → ℤ, z ∈ logShellAt d k s ↔
      z ∈ zdCube d 0 (3 * k - s.1) ∧ z ∉ zdCube d 0 (3 * k - s.1 - s.2) := by
    intro s hs z
    have := (hL s hs).2.1
    have e1 : ((3 * k - s.1 : ℕ) : ℤ) = 3 * k - s.1 := by omega
    have e2 : ((3 * k - s.1 - s.2 : ℕ) : ℤ) = 3 * k - s.1 - s.2 := by omega
    simp only [logShellAt, logShell, Set.mem_setOf_eq, mem_zdCube, Pi.zero_apply, sub_zero, e1, e2, not_forall,
      not_le]
  -- the gates are open
  have gate : ∀ i < N, ∀ s ∈ L, ((releaseRun d O x ω i ∩ logShellAt d k s).ncard : ℝ) ≤ a * (s.2 : ℝ) ^ d := by
    intro i hi s hs
    obtain ⟨-, hsk, hsa, -⟩ := hL s hs
    set A := releaseRun d O x ω N with hA
    set Q := A ∩ ↑(zdCube d 0 (3 * k - s.1)) with hQ
    set R := A ∩ ↑(zdCube d 0 (3 * k - s.1 - s.2)) with hR
    have hRQ : R ⊆ Q := by
      refine Set.inter_subset_inter_right _ fun z hz => ?_
      rw [Finset.mem_coe, mem_zdCube] at hz ⊢
      exact fun j => (hz j).trans (by exact_mod_cast Nat.sub_le _ _)
    have hQfin : Q.Finite := (zdCube d 0 (3 * k - s.1)).finite_toSet.inter_of_right _
    have sub : releaseRun d O x ω i ∩ logShellAt d k s ⊆ Q \ R := by
      rintro z ⟨hz, hzs⟩
      obtain ⟨h1, h2⟩ := (shell s hs z).1 hzs
      exact ⟨⟨mono hi.le hz, h1⟩, fun h => h2 h.2⟩
    have h1 := Set.ncard_le_ncard sub hQfin.sdiff
    have h2 := Set.ncard_sdiff_add_ncard_of_subset hRQ hQfin
    have e1 : W s.1 = Q.ncard := hW s.1
    have e2 : W (s.1 + s.2) = R.ncard := by rw [hW, hR, Nat.sub_sub]
    have h3 : (releaseRun d O x ω i ∩ logShellAt d k s).ncard + W (s.1 + s.2) ≤ W s.1 := by omega
    have h4 : ((releaseRun d O x ω i ∩ logShellAt d k s).ncard : ℝ) + W (s.1 + s.2) ≤ W s.1 := by exact_mod_cast h3
    linarith
  -- each particle
  have each : ∀ i < N, (L.map (f i)).prod ≤
      logTrials d k (releaseRun d O x ω i) L ((zd d).walkPath (x i) (ω i)) := by
    intro i hi
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (hset i)
    have h0 : (zd d).walkPath (x i) (ω i) 0 ∉ zdCube d 0 (3 * k) := hx i hi
    have := link d k hd (releaseRun d O x ω i) L hp (fun s hs => ⟨(hL s hs).1, (hL s hs).2.1⟩)
      ((zd d).walkPath (x i) (ω i)) (ExitDistribution.walkPath_adj (by omega) (x i) (ω i)) h0 t ht.symm
    have ey : (zd d).walkPath (x i) (ω i) t = y i := by
      simp only [hy, exitSite, ← ht, ENat.toNat_coe]
    rw [ey, pow_countP (fun s : ℕ × ℕ => y i ∈ zdCube d 0 (3 * k - s.1 - s.2)),
      ← prod_half L hp fun s hs => (hL s hs).2.1, ← List.prod_map_mul] at this
    exact this
  -- each shell
  set e : ℕ × ℕ → ℕ := fun s => 3 * W (s.1 + s.2) - W s.1 with he
  have eshell : ∀ s ∈ L, (2 : ℝ≥0∞) ^ e s = ∏ i ∈ Finset.range N, f i s := by
    intro s hs
    obtain ⟨-, hsk, -, h2⟩ := hL s hs
    have inner : W (s.1 + s.2) =
        ((Finset.range N).filter fun i => y i ∈ zdCube d 0 (3 * k - s.1 - s.2)).card := by
      rw [hW, Nat.sub_sub]
      exact card_settled hset (dis _ (Nat.sub_le _ _))
    have outer : W s.1 = ((Finset.range N).filter fun i => y i ∈ zdCube d 0 (3 * k - s.1)).card :=
      (hW s.1).trans (card_settled hset (dis _ (Nat.sub_le _ _)))
    have split : ((Finset.range N).filter fun i => y i ∈ logShellAt d k s).card + W (s.1 + s.2) = W s.1 := by
      rw [inner, outer, ← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, shell s hs]
        constructor
        · rintro (⟨hi, h, -⟩ | ⟨hi, h⟩)
          · exact ⟨hi, h⟩
          · refine ⟨hi, ?_⟩
            rw [mem_zdCube] at h ⊢
            exact fun j => (h j).trans (by exact_mod_cast Nat.sub_le _ _)
        · rintro ⟨hi, h⟩
          by_cases h' : y i ∈ zdCube d 0 (3 * k - s.1 - s.2)
          · exact Or.inr ⟨hi, h'⟩
          · exact Or.inl ⟨hi, h, h'⟩
      · rw [Finset.disjoint_filter]
        exact fun i _ h => ((shell s hs _).1 h).2
    have hle : W (s.1 + s.2) ≤ W s.1 := by omega
    have hm : ((Finset.range N).filter fun i => y i ∈ logShellAt d k s).card = W s.1 - W (s.1 + s.2) := by omega
    rw [hf, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    simp only [Finset.prod_const_one, one_pow, mul_one]
    rw [← inner, Finset.prod_const, hm]
    have h4 : (4 : ℝ≥0∞) ^ W (s.1 + s.2) = 2 ^ e s * 2 ^ (W s.1 - W (s.1 + s.2)) := by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      simp only [he]
      omega
    rw [h4, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  refine ⟨(L.map e).sum, ?_, ?_⟩
  · have : ∀ M : List (ℕ × ℕ), (∀ s ∈ M, W s.1 ≤ 2 * e s) → (M.map fun s => W s.1).sum ≤ 2 * (M.map e).sum := by
      intro M
      induction M with
      | nil => simp
      | cons s M ih =>
        intro h
        have h1 := h s List.mem_cons_self
        have h2 := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
        simp only [List.map_cons, List.sum_cons]
        omega
    refine this L fun s hs => ?_
    have := (hL s hs).2.2.2
    simp only [he]
    omega
  · have pw : ∀ M : List (ℕ × ℕ), (2 : ℝ≥0∞) ^ (M.map e).sum = (M.map fun s => 2 ^ e s).prod := by
      intro M
      induction M with
      | nil => simp
      | cons s M ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, ih]
    have eq : (2 : ℝ≥0∞) ^ (L.map e).sum = ∏ i ∈ Finset.range N, (L.map (f i)).prod := by
      rw [prod_list_comm, pw, List.map_congr_left eshell]
    rw [eq, logProd]
    refine Finset.prod_le_prod' fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_pos (gate i hi)]
    exact each i hi

/-- The number of sites of the cluster in the cube of radius `2k` is at least `k` once a particle from outside the cube
of radius `3k` has visited the cube of radius `k`. -/
theorem le_card_of_visit (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) {O : Set (Fin d → ℤ)} (_hO : O.Finite)
    {x : ℕ → Fin d → ℤ} {N : ℕ} (hx : ∀ i < N, x i ∉ zdCube d 0 (3 * k)) {ω : ℕ → ℕ → ℝ}
    (hω : ω ∈ IDLA.Weak.visitsCube d 0 O x N k) :
    k ≤ (releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k - k))).ncard := by
  obtain ⟨j, hj, t, ht, hmem⟩ := hω
  set p := (zd d).walkPath (x j) (ω j) with hp
  have cube : ∀ (z : Fin d → ℤ) (m : ℕ), z ∈ zdCube d 0 m ↔ Digraph.supNormZ z ≤ m := fun z m => by
    simp only [mem_zdCube, Pi.zero_apply, sub_zero, Digraph.supNormZ_le_iff]
  have h0 : 3 * k < Digraph.supNormZ (p 0) := not_le.1 fun h => hx j hj ((cube _ _).2 h)
  have hpt : Digraph.supNormZ (p t) ≤ k := (cube _ _).1 hmem
  have level : ∀ l ∈ Finset.Ioc k (2 * k), ∃ s < t, Digraph.supNormZ (p s) = l := by
    intro l hl
    rw [Finset.mem_Ioc] at hl
    exact exists_level p (ExitDistribution.walkPath_adj hd (x j) (ω j)) (by omega) (by omega)
  choose! s hst hsl using level
  have hfin : (releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k - k))).Finite :=
    (zdCube d 0 (3 * k - k)).finite_toSet.inter_of_right _
  have mono : Monotone fun n => releaseRun d O x ω n :=
    monotone_nat_of_le_succ fun n => releaseRun_subset_succ O x ω n
  have h := Set.ncard_le_ncard_of_injOn (s := ↑(Finset.Ioc k (2 * k))) (fun l => p (s l)) (fun l hl => by
    rw [Finset.mem_coe] at hl
    refine ⟨mono hj.le (mem_of_lt_hitTime (lt_of_lt_of_le (by exact_mod_cast hst l hl) ht)), ?_⟩
    rw [Finset.mem_coe, cube, hsl l hl]
    rw [Finset.mem_Ioc] at hl
    omega) (fun l hl l' hl' he => by
    rw [Finset.mem_coe] at hl hl'
    rw [← hsl l hl, ← hsl l' hl']
    exact congrArg _ he) hfin
  rw [Set.ncard_coe_finset, Nat.card_Ioc] at h
  omega

/-- The factor `ℓ(k)` is between `1` and `4 √k`. -/
theorem logFactor_bounds (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ idlaLogFactor d k ∧ idlaLogFactor d k ≤ 4 * Real.sqrt k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ Real.sqrt k := by rwa [Real.one_le_sqrt]
  unfold idlaLogFactor
  split_ifs with h
  · have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpos : 0 < Real.exp 1 + k := by positivity
    constructor
    · rw [Real.le_log_iff_exp_le hpos]
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hpos)
      rw [Real.log_sqrt hpos.le] at h1
      have h2 : Real.sqrt (Real.exp 1 + k) ≤ 2 * Real.sqrt k := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      linarith
  · exact ⟨le_rfl, by linarith⟩

/-- The union bound over the lists, after Markov's inequality. -/
theorem measure_le_of_lists {h₀ k N : ℕ} {a t : ℝ} {O : Set (Fin d → ℤ)} {x : ℕ → Fin d → ℤ} (h1 : 1 ≤ h₀)
    (meas : LogMeasurableProdStatement)
    (mean : ∀ L ∈ lists h₀ k, ∫⁻ ω, logProd d k a O x L N ω ∂walksLaw ≤ 1) {E : Set (ℕ → ℕ → ℝ)}
    (hE : ∀ᵐ ω ∂walksLaw, ω ∈ E → ∃ L ∈ lists h₀ k, ENNReal.ofReal (Real.exp t) ≤ logProd d k a O x L N ω) :
    (walksLaw E).toReal ≤ 4 ^ k * Real.exp (-t) := by
  obtain ⟨fin, card⟩ := lists_card (k := k) h1
  have markov : ∀ L ∈ fin.toFinset,
      walksLaw {ω | ENNReal.ofReal (Real.exp t) ≤ logProd d k a O x L N ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro L hL
    rw [Set.Finite.mem_toFinset] at hL
    have h := (mul_meas_ge_le_lintegral (μ := walksLaw) (meas d k a O x L N) (ENNReal.ofReal (Real.exp t))).trans
      (mean L hL)
    rw [mul_comm] at h
    have h2 := ENNReal.le_inv_iff_mul_le.2 h
    rwa [← ENNReal.ofReal_inv_of_pos (Real.exp_pos t), ← Real.exp_neg] at h2
  have sub : walksLaw E ≤
      walksLaw (⋃ L ∈ fin.toFinset, {ω | ENNReal.ofReal (Real.exp t) ≤ logProd d k a O x L N ω}) := by
    refine measure_mono_ae ?_
    filter_upwards [hE] with ω hω h
    obtain ⟨L, hL, hle⟩ := hω h
    exact Set.mem_biUnion (fin.mem_toFinset.2 hL) hle
  have total : walksLaw E ≤ ENNReal.ofReal (4 ^ k * Real.exp (-t)) := by
    refine sub.trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum markov).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [← Set.ncard_eq_toFinset_card _ fin, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact_mod_cast card
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) total

end Tentacle

open Tentacle

/-- **No thin tentacles**, from the shell estimate, the choice of the shells, the measurability of the product of the
trials and the bound for its mean. -/
theorem logTentacle_of (shell : LogShellStatement) (greedy : LogGreedyStatement) (meas : LogMeasurableProdStatement)
    (trials : LogTrialsStatement) : LogTentacleStatement := by
  intro d hd
  obtain ⟨h₀, h1, hshell⟩ := shell d hd
  set a := unitBallVolume d / 4 ^ (d + 2) with ha
  have ha0 : 0 < a := div_pos (GreenContinuum.unitBallVolume_pos d) (by positivity)
  obtain ⟨b, c₁, hb, hc₁, k₀, gr⟩ := greedy d hd a ha0 h₀ h1
  set c := c₁ * Real.log 2 / 4 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc0 : 0 < c := by positivity
  set k₂ := max k₀ (⌈(32 / c₁) ^ 2⌉₊) with hk₂
  refine ⟨b, c, Real.exp (c * (k₂ : ℝ) ^ 2), hb, hc0, fun k hk O hO hdis x N hx => ?_⟩
  obtain ⟨hl1, hl4⟩ := logFactor_bounds d hk
  set l := idlaLogFactor d k with hl
  have hl0 : 0 < l := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rcases lt_or_ge k k₂ with hsmall | hlarge
  · refine (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)).trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h2 : (k : ℝ) ^ 2 ≤ (k₂ : ℝ) ^ 2 := pow_le_pow_left₀ hkpos.le (by exact_mod_cast hsmall.le) 2
    have h3 : c * (k : ℝ) ^ 2 / l ≤ c * (k₂ : ℝ) ^ 2 :=
      (div_le_self (by positivity) hl1).trans (mul_le_mul_of_nonneg_left h2 hc0.le)
    linarith
  set t := Real.log 2 * (c₁ * (k : ℝ) ^ 2 / l) / 2 with ht
  have main : (walksLaw {ω | ω ∈ IDLA.Weak.visitsCube d 0 O x N k ∧
      ((releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k))).ncard : ℝ) ≤ b * (k : ℝ) ^ d}).toReal
        ≤ 4 ^ k * Real.exp (-t) := by
    refine measure_le_of_lists (h₀ := h₀) (a := a) (O := O) (x := x) (N := N) h1 meas (fun L hL =>
      trials d hd h₀ hshell k L hL.2 O hO x N) ?_
    filter_upwards [ae_settle (by omega : 1 ≤ d) hO x] with ω hset hω
    obtain ⟨hvis, hcard⟩ := hω
    set W : ℕ → ℕ := fun j => (releaseRun d O x ω N ∩ ↑(zdCube d 0 (3 * k - j))).ncard with hW
    have anti : Antitone W := fun i j hij => by
      refine Set.ncard_le_ncard (Set.inter_subset_inter_right _ fun z hz => ?_)
        ((zdCube d 0 (3 * k - i)).finite_toSet.inter_of_right _)
      rw [Finset.mem_coe, mem_zdCube] at hz ⊢
      exact fun m => (hz m).trans (by exact_mod_cast Nat.sub_le_sub_left hij _)
    obtain ⟨L, hp, hL, hsum⟩ := gr k ((le_max_left _ _).trans hlarge) hk W anti hcard
      (le_card_of_visit (by omega) hk hO hx hvis)
    obtain ⟨e, he, hprod⟩ := le_logProd hd logLink_holds (a := a) hdis hx hset W (fun _ => rfl) hp fun s hs =>
      ⟨h1.trans (hL s hs).1, (hL s hs).2⟩
    refine ⟨L, ⟨hp, fun s hs => ⟨(hL s hs).1, (hL s hs).2.1⟩⟩, le_trans ?_ hprod⟩
    have cast : ∀ M : List (ℕ × ℕ), (((M.map fun s => W s.1).sum : ℕ) : ℝ) = (M.map fun s => (W s.1 : ℝ)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons s M ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    have h2 : (L.map fun s => (W s.1 : ℝ)).sum ≤ 2 * (e : ℝ) := by
      rw [← cast]
      exact_mod_cast he
    have h3 : t ≤ e * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left (hsum.trans h2) hlog2.le
      rw [ht]
      linarith
    have h4 : (2 : ℝ≥0∞) ^ e = ENNReal.ofReal (2 ^ e) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h4]
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 h3).trans (le_of_eq ?_))
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  refine main.trans ?_
  have big : (32 / c₁) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hlarge)
  have hsq : 32 / c₁ ≤ Real.sqrt k := Real.le_sqrt_of_sq_le big
  have h8 : 8 * l ≤ c₁ * k := by
    have h32 : 32 ≤ c₁ * Real.sqrt k := by
      rw [div_le_iff₀ hc₁] at hsq
      linarith
    have := mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg k)
    rw [mul_assoc, Real.mul_self_sqrt hkpos.le] at this
    linarith
  have hgap : (k : ℝ) * (2 * Real.log 2) ≤ c * (k : ℝ) ^ 2 / l := by
    rw [le_div_iff₀ hl0, hc]
    have := mul_le_mul_of_nonneg_left h8 (mul_nonneg hlog2.le hkpos.le)
    linarith
  have h4 : (4 : ℝ) ^ k = Real.exp ((k : ℝ) * (2 * Real.log 2)) := by
    rw [Real.exp_nat_mul, show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos]
    norm_num
  have htc : t = 2 * (c * (k : ℝ) ^ 2 / l) := by
    rw [ht, hc]
    ring
  have hC : 1 ≤ Real.exp (c * (k₂ : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  rw [h4, ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left (Real.exp_pos _).le hC)
  linarith

end LaplacianGrowth.IDLALog
