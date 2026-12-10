import LaplacianGrowth.Sandpile.GrowthCubic
import LaplacianGrowth.Sandpile.Explosive
import LaplacianGrowth.Sandpile.ExercisesBackgroundLattice

/-!
# Growing boxes by legal topplings: the background `(2d - 2) + 𝟙_Λ` is explosive (`x.exploding.sandpile.det.condition`)

`chapter-solutions.tex` (pin `65beea4`), lines 4419-4435, the second and third paragraphs of the solution. Two grains are
added at every site of the box `[-M, M]^d`, and each site of the box topples once (`initial_box`). Then the current
rectangular box is enlarged by one layer in one coordinate direction at a time, cycling through the `2d` directions
(`box_grow`, `cube_round`): every site of a new face has a neighbour in the current box; the face contains a site of `Λ`
(with `2d - 1` grains), which topples first, and the other sites of the face topple after their parents in a spanning
tree of the face rooted at that site; here the tree is the tree of geodesics: the sites are toppled in order of their
`ℓ¹` distance to the root, and the parent of a site is a neighbour one step closer to the root (`face_layers`). Each
site topples at most once, so a toppling is legal as soon as the site, with the grains received from its toppled
neighbours, holds `2d` grains (`legal_block`). Every site of `ℤ^d` topples in a finite legal sequence, so by
`l.parallel-dominates` (a) parallel toppling topples every site (`explosive_of_roots`).
-/

namespace LaplacianGrowth

namespace ExplosiveLattice

open Digraph

variable {d : ℕ}

/-- A site of `ℤ^d` (`d ≥ 1`) as a non-sink vertex. -/
def ns (hd : 1 ≤ d) (x : Fin d → ℤ) : (zd d).NonSink := ⟨x, zd_deg_ne_zero hd x⟩

theorem ns_val (hd : 1 ≤ d) (x : Fin d → ℤ) : (ns hd x).1 = x := rfl

theorem zdCnt_map_ns (hd : 1 ≤ d) (l : List (Fin d → ℤ)) (y : Fin d → ℤ) :
    zdCnt (l.map (ns hd)) y = l.count y := by
  unfold zdCnt
  rw [List.map_map]
  have : (Subtype.val ∘ ns hd) = id := rfl
  rw [this, List.map_id]

/-! ### Toppling each site at most once -/

/-- A site `v` that has not toppled yet, with `σ(v)` grains and at least `2d - σ(v)` toppled neighbours, can topple
legally (solution lines 4426-4428: each toppled neighbour has sent it one grain). -/
theorem legal_snoc (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (Fin d → ℤ))
    (hl : (zd d).IsLegal (zdSandpile σ) (l.map (ns hd))) (v : Fin d → ℤ) (hv : v ∉ l)
    (hneed : 2 * (d : ℤ) ≤ σ v + ((zdNbrs d v).filter (· ∈ l)).card) :
    (zd d).IsLegal (zdSandpile σ) ((l ++ [v]).map (ns hd)) := by
  classical
  rw [List.map_append, Digraph.isLegal_append]
  refine ⟨hl, ?_⟩
  simp only [List.map_cons, List.map_nil, Digraph.isLegal_cons, Digraph.isLegal_nil, and_true]
  unfold Digraph.IsUnstable
  rw [height_eq]
  simp only [ns_val]
  have hv0 : zdCnt (l.map (ns hd)) v = 0 := by rw [zdCnt_map_ns]; exact List.count_eq_zero.2 hv
  have hsum : ((((zdNbrs d v).filter (· ∈ l)).card : ℕ) : ℤ) ≤
      ∑ y ∈ zdNbrs d v, ((zdCnt (l.map (ns hd)) y : ℕ) : ℤ) := by
    calc ((((zdNbrs d v).filter (· ∈ l)).card : ℕ) : ℤ) = ∑ y ∈ (zdNbrs d v).filter (· ∈ l), (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ (zdNbrs d v).filter (· ∈ l), ((zdCnt (l.map (ns hd)) y : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [zdCnt_map_ns]
        have := List.count_pos_iff.2 (Finset.mem_filter.1 hy).2
        exact_mod_cast this
      _ ≤ ∑ y ∈ zdNbrs d v, ((zdCnt (l.map (ns hd)) y : ℕ) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [hv0, zd_deg]
  push_cast
  linarith

/-- Toppling a block `m` of new sites, each once, after the list `l`: legal if every site of `m` has enough toppled
neighbours in `l` (solution lines 4425-4428). -/
theorem legal_block (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) :
    ∀ (m l : List (Fin d → ℤ)), (zd d).IsLegal (zdSandpile σ) (l.map (ns hd)) → l.Nodup → m.Nodup →
      (∀ v ∈ m, v ∉ l) → (∀ v ∈ m, 2 * (d : ℤ) ≤ σ v + ((zdNbrs d v).filter (· ∈ l)).card) →
        (zd d).IsLegal (zdSandpile σ) ((l ++ m).map (ns hd)) ∧ (l ++ m).Nodup
  | [], l, hl, hnd, _, _, _ => by rw [List.append_nil]; exact ⟨hl, hnd⟩
  | v :: m, l, hl, hnd, hm, hdisj, hneed => by
    classical
    have hvl : v ∉ l := hdisj v (by simp)
    have h1 := legal_snoc hd σ l hl v hvl (hneed v (by simp))
    have hnd1 : (l ++ [v]).Nodup := List.nodup_append_comm.2 (List.nodup_cons.2 ⟨hvl, hnd⟩)
    obtain ⟨hvm, hm'⟩ := List.nodup_cons.1 hm
    have h2 := legal_block hd σ m (l ++ [v]) h1 hnd1 hm'
      (fun w hw => by
        rw [List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hdisj w (by simp [hw]) h
        · exact hvm (h ▸ hw))
      (fun w hw => by
        have := hneed w (by simp [hw])
        have hle : ((zdNbrs d w).filter (· ∈ l)).card ≤ ((zdNbrs d w).filter (· ∈ l ++ [v])).card := by
          refine Finset.card_le_card fun y hy => ?_
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, List.mem_append_left _ hy.2⟩
        have : (((zdNbrs d w).filter (· ∈ l)).card : ℤ) ≤ ((zdNbrs d w).filter (· ∈ l ++ [v])).card := by
          exact_mod_cast hle
        linarith)
    simpa [List.append_assoc] using h2

/-! ### Faces and their spanning trees -/

/-- The `ℓ¹` distance on `ℤ^d`, as a natural number. -/
def dist1 (x r : Fin d → ℤ) : ℕ := ∑ i, (x i - r i).natAbs

theorem dist1_eq_zero {x r : Fin d → ℤ} : dist1 x r = 0 ↔ x = r := by
  unfold dist1
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.1 (Int.natAbs_eq_zero.1 (h i (Finset.mem_univ i)))
  · rintro rfl i _
    simp

theorem dist1_update (v r : Fin d → ℤ) (i : Fin d) (t : ℤ) :
    dist1 (Function.update v i t) r + (v i - r i).natAbs = dist1 v r + (t - r i).natAbs := by
  unfold dist1
  rw [← Finset.add_sum_erase Finset.univ (fun k => (Function.update v i t k - r k).natAbs) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k => (v k - r k).natAbs) (Finset.mem_univ i)]
  have : ∑ k ∈ Finset.univ.erase i, (Function.update v i t k - r k).natAbs =
      ∑ k ∈ Finset.univ.erase i, (v k - r k).natAbs :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

/-- The parent of a site `v ≠ r` of a box in the tree of geodesics to `r`: a neighbour in the box one step closer to `r`,
obtained by moving one coordinate in which `v` and `r` differ one step towards `r`. -/
theorem exists_parent (p q v r : Fin d → ℤ) (hv : ∀ i, p i ≤ v i ∧ v i ≤ q i) (hr : ∀ i, p i ≤ r i ∧ r i ≤ q i)
    (hne : v ≠ r) :
    ∃ i t, v i ≠ r i ∧ (zd d).Adj v (Function.update v i t) ∧
      (∀ k, p k ≤ Function.update v i t k ∧ Function.update v i t k ≤ q k) ∧
      dist1 (Function.update v i t) r + 1 = dist1 v r := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ r i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℤ, |v i - t| = 1 ∧ (t - r i).natAbs + 1 = (v i - r i).natAbs ∧
      p i ≤ t ∧ t ≤ q i := by
    have := hv i
    have := hr i
    by_cases h : v i < r i
    · have h1 : ((v i + 1 - r i).natAbs : ℤ) = r i - v i - 1 := by
        rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]; ring
      have h2 : ((v i - r i).natAbs : ℤ) = r i - v i := by
        rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring
      refine ⟨v i + 1, ?_, by omega, by omega, by omega⟩
      rw [show v i - (v i + 1) = -1 by ring]; simp
    · have hne : r i < v i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hi)
      have h1 : ((v i - 1 - r i).natAbs : ℤ) = v i - 1 - r i := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      have h2 : ((v i - r i).natAbs : ℤ) = v i - r i := by
        rw [Int.natCast_natAbs, abs_of_pos (by omega)]
      refine ⟨v i - 1, ?_, by omega, by omega, by omega⟩
      rw [show v i - (v i - 1) = 1 by ring]; simp
  refine ⟨i, t, hi, adj_update v i t ht1, fun k => ?_, ?_⟩
  · by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact ⟨ht3.1, ht3.2⟩
    · rw [Function.update_of_ne hk]; exact hv k
  · have := dist1_update v r i t
    omega

/-- The box `[p, q]` as a finset. -/
noncomputable def boxF (p q : Fin d → ℤ) : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc (p i) (q i)

theorem mem_boxF {p q x : Fin d → ℤ} : x ∈ boxF p q ↔ ∀ i, p i ≤ x i ∧ x i ≤ q i := by
  simp [boxF, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Solution lines 4423-4428: the sites of a face `F = [p, q]` are toppled after the list `l`, layer by layer in the
`ℓ¹` distance to a root `r ∈ F`: the root holds `2d - 1` grains and has a toppled neighbour `inner r` in the current box;
every other site holds `2d - 2` grains and has two toppled neighbours, `inner v` in the current box and its parent in the
face, which toppled in the previous layer. After the layers `0, …, k` the toppled sites are `l` and the sites of `F` at
distance at most `k` from `r`. -/
theorem face_layers (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (Fin d → ℤ))
    (hl : (zd d).IsLegal (zdSandpile σ) (l.map (ns hd))) (hnd : l.Nodup) (p q r : Fin d → ℤ)
    (hr : ∀ i, p i ≤ r i ∧ r i ≤ q i) (hrσ : 2 * (d : ℤ) - 1 ≤ σ r)
    (hσ : ∀ x, (∀ i, p i ≤ x i ∧ x i ≤ q i) → 2 * (d : ℤ) - 2 ≤ σ x)
    (hdisj : ∀ x, (∀ i, p i ≤ x i ∧ x i ≤ q i) → x ∉ l) (inner : (Fin d → ℤ) → (Fin d → ℤ))
    (hinner : ∀ x, (∀ i, p i ≤ x i ∧ x i ≤ q i) →
      inner x ∈ l ∧ inner x ∈ zdNbrs d x ∧ ∀ y, (∀ i, p i ≤ y i ∧ y i ≤ q i) → inner x ≠ y) :
    ∀ k : ℕ, ∃ l' : List (Fin d → ℤ), (zd d).IsLegal (zdSandpile σ) (l'.map (ns hd)) ∧ l'.Nodup ∧
      ∀ x, x ∈ l' ↔ x ∈ l ∨ ((∀ i, p i ≤ x i ∧ x i ≤ q i) ∧ dist1 x r ≤ k) := by
  classical
  intro k
  induction k with
  | zero =>
    obtain ⟨h1, h2, -⟩ := hinner r hr
    obtain ⟨hleg, hnd'⟩ := legal_block hd σ [r] l hl hnd (List.nodup_singleton r)
      (fun v hv => by rw [List.mem_singleton] at hv; subst hv; exact hdisj _ hr)
      (fun v hv => by
        rw [List.mem_singleton] at hv
        subst hv
        have : 0 < ((zdNbrs d v).filter (· ∈ l)).card :=
          Finset.card_pos.2 ⟨inner v, Finset.mem_filter.2 ⟨h2, h1⟩⟩
        have : (1 : ℤ) ≤ ((zdNbrs d v).filter (· ∈ l)).card := by exact_mod_cast this
        linarith)
    refine ⟨l ++ [r], hleg, hnd', fun x => ?_⟩
    rw [List.mem_append, List.mem_singleton, Nat.le_zero, dist1_eq_zero]
    constructor
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨hr, rfl⟩
    · rintro (h | ⟨-, rfl⟩)
      · exact Or.inl h
      · exact Or.inr rfl
  | succ k ih =>
    obtain ⟨l', hleg, hnd', hmem⟩ := ih
    set m := ((boxF p q).filter (fun x => dist1 x r = k + 1)).toList with hm
    have hmmem : ∀ x, x ∈ m ↔ (∀ i, p i ≤ x i ∧ x i ≤ q i) ∧ dist1 x r = k + 1 := by
      intro x
      rw [hm, Finset.mem_toList, Finset.mem_filter, mem_boxF]
    obtain ⟨hleg2, hnd2⟩ := legal_block hd σ m l' hleg hnd' (Finset.nodup_toList _)
      (fun v hv hvl => by
        obtain ⟨hvF, hvk⟩ := (hmmem v).1 hv
        rcases (hmem v).1 hvl with h | ⟨-, h⟩
        · exact hdisj v hvF h
        · omega)
      (fun v hv => by
        obtain ⟨hvF, hvk⟩ := (hmmem v).1 hv
        have hvr : v ≠ r := fun h => by rw [h, (dist1_eq_zero).2 rfl] at hvk; omega
        obtain ⟨i, t, -, hadj, hpF, hpd⟩ := exists_parent p q v r hvF hr hvr
        obtain ⟨h1, h2, h3⟩ := hinner v hvF
        have hpl : Function.update v i t ∈ l' := (hmem _).2 (Or.inr ⟨hpF, by omega⟩)
        have hil : inner v ∈ l' := (hmem _).2 (Or.inl h1)
        have hne : inner v ≠ Function.update v i t := h3 _ hpF
        have hsub : ({inner v, Function.update v i t} : Finset (Fin d → ℤ)) ⊆ (zdNbrs d v).filter (· ∈ l') := by
          intro y hy
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.2 ⟨h2, hil⟩
          · exact Finset.mem_filter.2 ⟨mem_zdNbrs.2 hadj, hpl⟩
        have h2c := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at h2c
        have : (2 : ℤ) ≤ ((zdNbrs d v).filter (· ∈ l')).card := by exact_mod_cast h2c
        have := hσ v hvF
        linarith)
    refine ⟨l' ++ m, hleg2, hnd2, fun x => ?_⟩
    rw [List.mem_append, hmem, hmmem]
    constructor
    · rintro ((h | ⟨hF, hk⟩) | ⟨hF, hk⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hF, by omega⟩
      · exact Or.inr ⟨hF, by omega⟩
    · rintro (h | ⟨hF, hk⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_ge (dist1 x r) (k + 1) with h' | h'
        · exact Or.inl (Or.inr ⟨hF, by omega⟩)
        · exact Or.inr ⟨hF, by omega⟩

/-! ### Growing the box -/

/-- The current box `[lo, hi]` has been toppled, each site once, by a legal sequence. -/
def BoxToppled (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (lo hi : Fin d → ℤ) : Prop :=
  ∃ l : List (Fin d → ℤ), (zd d).IsLegal (zdSandpile σ) (l.map (ns hd)) ∧ l.Nodup ∧
    ∀ x, x ∈ l ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i

theorem BoxToppled.congr {hd : 1 ≤ d} {σ : (Fin d → ℤ) → ℤ} {lo hi lo' hi' : Fin d → ℤ}
    (h : BoxToppled hd σ lo hi) (hlo : ∀ i, lo' i = lo i) (hhi : ∀ i, hi' i = hi i) : BoxToppled hd σ lo' hi' := by
  have e1 : lo' = lo := funext hlo
  have e2 : hi' = hi := funext hhi
  subst e1 e2
  exact h

/-- Solution lines 4419-4420: two grains added at every site of the box `[-M, M]^d` make every toppling of its sites
legal: each site of the box topples once. -/
theorem initial_box (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (M : ℕ)
    (hbox : ∀ x, (∀ i, |x i| ≤ (M : ℤ)) → 2 * (d : ℤ) ≤ σ x) :
    BoxToppled hd σ (fun _ => -(M : ℤ)) (fun _ => (M : ℤ)) := by
  classical
  set m := (boxF (fun _ => -(M : ℤ)) (fun _ => (M : ℤ))).toList
  have hmem : ∀ x : Fin d → ℤ, x ∈ m ↔ ∀ i, -(M : ℤ) ≤ x i ∧ x i ≤ (M : ℤ) := fun x => by
    rw [Finset.mem_toList, mem_boxF]
  obtain ⟨hleg, hnd⟩ := legal_block hd σ m [] (by simp) List.nodup_nil (Finset.nodup_toList _)
    (fun v _ => by simp) (fun v hv => by
      have := hbox v fun i => abs_le.2 ((hmem v).1 hv i)
      have : (0 : ℤ) ≤ ((zdNbrs d v).filter (· ∈ ([] : List (Fin d → ℤ)))).card := by positivity
      linarith)
  exact ⟨m, by simpa using hleg, by simpa using hnd, hmem⟩

/-- Solution lines 4421-4430: enlarging the box `[lo, hi] ⊇ [-M, M]^d` by the layer `F` with `j`-th coordinate
`c ∈ {lo_j - 1, hi_j + 1}`. The face `F` lies in the hyperplane `{x_j = c}` and its other coordinate intervals contain
`[-M/2, M/2]`, so it contains a root `r` with `2d - 1` grains (`hroot`); every site of `F` has its neighbour with `j`-th
coordinate moved back into `[lo_j, hi_j]` in the box; `face_layers` topples `F`. -/
theorem box_grow (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (M : ℕ) (hσ2 : ∀ x, 2 * (d : ℤ) - 2 ≤ σ x)
    (hroot : ∀ (j : Fin d) (c : ℤ), ∃ r : Fin d → ℤ, r j = c ∧ (∀ k, k ≠ j → |r k| ≤ (M : ℤ)) ∧ 2 * (d : ℤ) - 1 ≤ σ r)
    (lo hi : Fin d → ℤ) (hlo : ∀ i, lo i ≤ -(M : ℤ)) (hhi : ∀ i, (M : ℤ) ≤ hi i) (h : BoxToppled hd σ lo hi)
    (j : Fin d) (c : ℤ) (hc : c = lo j - 1 ∨ c = hi j + 1) (lo' hi' : Fin d → ℤ)
    (hlo' : ∀ i, lo' i = Function.update lo j (min (lo j) c) i)
    (hhi' : ∀ i, hi' i = Function.update hi j (max (hi j) c) i) : BoxToppled hd σ lo' hi' := by
  classical
  obtain ⟨l, hleg, hnd, hmem⟩ := h
  have hlohi : ∀ i, lo i ≤ hi i := fun i => by have := hlo i; have := hhi i; omega
  obtain ⟨r, hrj, hrk, hrσ⟩ := hroot j c
  set p := Function.update lo j c
  set q := Function.update hi j c
  have hF : ∀ x : Fin d → ℤ, (∀ i, p i ≤ x i ∧ x i ≤ q i) → x j = c := fun x hx => by
    have := hx j; simp only [p, q, Function.update_self] at this; omega
  have hFo : ∀ x : Fin d → ℤ, (∀ i, p i ≤ x i ∧ x i ≤ q i) → ∀ i, i ≠ j → lo i ≤ x i ∧ x i ≤ hi i := fun x hx i hi => by
    have := hx i; simpa only [p, q, Function.update_of_ne hi] using this
  have hr : ∀ i, p i ≤ r i ∧ r i ≤ q i := by
    intro i
    by_cases hi : i = j
    · rw [hi]; constructor <;> simp [p, q, hrj]
    · simp only [p, q, Function.update_of_ne hi]
      have := abs_le.1 (hrk i hi)
      have := hlo i
      have := hhi i
      constructor <;> omega
  -- the inner coordinate: `c ∓ 1`, back in `[lo_j, hi_j]`
  set c' : ℤ := if c = hi j + 1 then hi j else lo j
  have hc'1 : |c - c'| = 1 := by
    simp only [c']
    split_ifs with h' <;> rw [abs_eq (by norm_num)] <;> omega
  have hc'r : lo j ≤ c' ∧ c' ≤ hi j := by
    simp only [c']; split_ifs <;> have := hlohi j <;> omega
  have hcc' : c ≠ c' := fun h => by rw [h, sub_self, abs_zero] at hc'1; exact absurd hc'1 (by norm_num)
  have hcout : ¬ (lo j ≤ c ∧ c ≤ hi j) := by omega
  obtain ⟨l', hleg', hnd', hmem'⟩ := face_layers hd σ l hleg hnd p q r hr hrσ (fun x _ => hσ2 x)
    (fun x hx hxl => hcout (by rw [← hF x hx]; exact (hmem x).1 hxl j))
    (fun x => Function.update x j c')
    (fun x hx => by
      refine ⟨(hmem _).2 fun i => ?_, mem_zdNbrs.2 (adj_update x j c' (by rw [hF x hx]; exact hc'1)),
        fun y hy he => hcc' ?_⟩
      · by_cases hi : i = j
        · rw [hi, Function.update_self]; exact hc'r
        · rw [Function.update_of_ne hi]; exact hFo x hx i hi
      · have := congrFun he j
        rw [Function.update_self, hF y hy] at this
        exact this.symm)
    ((boxF p q).sup fun x => dist1 x r)
  refine ⟨l', hleg', hnd', fun x => ?_⟩
  rw [hmem', hmem]
  have hiff := box_union lo hi j c (hlohi j) hc x
  have e : (∀ i, lo' i ≤ x i ∧ x i ≤ hi' i) ↔
      ∀ i, Function.update lo j (min (lo j) c) i ≤ x i ∧ x i ≤ Function.update hi j (max (hi j) c) i := by
    simp only [hlo', hhi']
  rw [e, ← hiff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h, Finset.le_sup (f := fun x => dist1 x r) (mem_boxF.2 h)⟩

/-- The box after the first `t` coordinates of a round have been enlarged on both sides, from the cube `[-(M+n), M+n]^d`
towards `[-(M+n+1), M+n+1]^d`. -/
def roundLo (M n t : ℕ) (i : Fin d) : ℤ := if i.val < t then -((M : ℤ) + n + 1) else -((M : ℤ) + n)

/-- See `roundLo`. -/
def roundHi (M n t : ℕ) (i : Fin d) : ℤ := if i.val < t then (M : ℤ) + n + 1 else (M : ℤ) + n

/-- Solution lines 4421-4423: one round of the cycle through the `2d` directions `𝐞_1, -𝐞_1, …, 𝐞_d, -𝐞_d` enlarges the
cube `[-(M+n), M+n]^d` to `[-(M+n+1), M+n+1]^d`. -/
theorem cube_round (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (M : ℕ) (hσ2 : ∀ x, 2 * (d : ℤ) - 2 ≤ σ x)
    (hroot : ∀ (j : Fin d) (c : ℤ), ∃ r : Fin d → ℤ, r j = c ∧ (∀ k, k ≠ j → |r k| ≤ (M : ℤ)) ∧ 2 * (d : ℤ) - 1 ≤ σ r)
    (n : ℕ) (h : BoxToppled hd σ (fun _ => -((M : ℤ) + n)) (fun _ => (M : ℤ) + n)) :
    ∀ t : ℕ, t ≤ d → BoxToppled hd σ (roundLo M n t) (roundHi M n t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact h.congr (fun i => by simp [roundLo]) (fun i => by simp [roundHi])
  | succ t ih =>
    intro ht
    have hB := ih (by omega)
    set j : Fin d := ⟨t, by omega⟩
    have hlo : ∀ t' i, roundLo (d := d) M n t' i ≤ -(M : ℤ) := fun t' i => by
      simp only [roundLo]; split_ifs <;> omega
    have hhi : ∀ t' i, (M : ℤ) ≤ roundHi (d := d) M n t' i := fun t' i => by
      simp only [roundHi]; split_ifs <;> omega
    have hjt : ¬ j.val < t := by simp [j]
    have hjt' : j.val < t + 1 := by simp [j]
    -- the direction `+𝐞_j`
    have hB1 := box_grow hd σ M hσ2 hroot _ _ (hlo t) (hhi t) hB j ((M : ℤ) + n + 1)
      (Or.inr (by rw [show roundHi (d := d) M n t j = (M : ℤ) + n from if_neg hjt]))
      (roundLo M n t) (roundHi M n (t + 1))
      (fun i => by
        by_cases hi : i = j
        · rw [hi, Function.update_self]; simp only [roundLo, if_neg hjt]; omega
        · rw [Function.update_of_ne hi])
      (fun i => by
        by_cases hi : i = j
        · rw [hi, Function.update_self]; simp only [roundHi, if_neg hjt, if_pos hjt']; omega
        · rw [Function.update_of_ne hi]
          have : i.val ≠ t := fun h => hi (Fin.ext h)
          simp only [roundHi]
          split_ifs <;> omega)
    -- the direction `-𝐞_j`
    exact box_grow hd σ M hσ2 hroot _ _ (hlo t) (hhi (t + 1)) hB1 j (-((M : ℤ) + n + 1))
      (Or.inl (by rw [show roundLo (d := d) M n t j = -((M : ℤ) + n) from if_neg hjt]; ring))
      (roundLo M n (t + 1)) (roundHi M n (t + 1))
      (fun i => by
        by_cases hi : i = j
        · rw [hi, Function.update_self]; simp only [roundLo, if_neg hjt, if_pos hjt']; omega
        · rw [Function.update_of_ne hi]
          have : i.val ≠ t := fun h => hi (Fin.ext h)
          simp only [roundLo]
          split_ifs <;> omega)
      (fun i => by
        by_cases hi : i = j
        · rw [hi, Function.update_self]; simp only [roundHi, if_pos hjt']; omega
        · rw [Function.update_of_ne hi])

/-- Solution lines 4421-4433: repeating the enlargement, every cube `[-(M+n), M+n]^d` is toppled by a legal sequence. -/
theorem cube_toppled (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (M : ℕ) (hσ2 : ∀ x, 2 * (d : ℤ) - 2 ≤ σ x)
    (hbox : ∀ x, (∀ i, |x i| ≤ (M : ℤ)) → 2 * (d : ℤ) ≤ σ x)
    (hroot : ∀ (j : Fin d) (c : ℤ), ∃ r : Fin d → ℤ, r j = c ∧ (∀ k, k ≠ j → |r k| ≤ (M : ℤ)) ∧ 2 * (d : ℤ) - 1 ≤ σ r) :
    ∀ n : ℕ, BoxToppled hd σ (fun _ => -((M : ℤ) + n)) (fun _ => (M : ℤ) + n) := by
  intro n
  induction n with
  | zero => exact (initial_box hd σ M hbox).congr (fun _ => by simp) (fun _ => by simp)
  | succ n ih =>
    exact (cube_round hd σ M hσ2 hroot n ih d le_rfl).congr
      (fun i => by simp only [roundLo, if_pos i.isLt, Nat.cast_add, Nat.cast_one]; ring)
      (fun i => by simp only [roundHi, if_pos i.isLt, Nat.cast_add, Nat.cast_one]; ring)

/-- Solution lines 4432-4435: every site of `ℤ^d` topples in a finite legal sequence, so by `l.parallel-dominates` (a)
(library `zd_dominates_a`) parallel toppling eventually topples every site. -/
theorem explosive_of_roots (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (M : ℕ) (hσ2 : ∀ x, 2 * (d : ℤ) - 2 ≤ σ x)
    (hbox : ∀ x, (∀ i, |x i| ≤ (M : ℤ)) → 2 * (d : ℤ) ≤ σ x)
    (hroot : ∀ (j : Fin d) (c : ℤ), ∃ r : Fin d → ℤ, r j = c ∧ (∀ k, k ≠ j → |r k| ≤ (M : ℤ)) ∧ 2 * (d : ℤ) - 1 ≤ σ r)
    (v : Fin d → ℤ) : ∃ t : ℕ, 0 < (zd d).parallelToppleOdometer σ t v := by
  set n : ℕ := ∑ i, (v i).natAbs
  obtain ⟨l, hleg, -, hmem⟩ := cube_toppled hd σ M hσ2 hbox hroot n
  have hv : v ∈ l := by
    rw [hmem]
    intro i
    have h1 : (v i).natAbs ≤ n := Finset.single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    have h2 : ((v i).natAbs : ℤ) ≤ n := by exact_mod_cast h1
    have h3 := Int.natCast_natAbs (v i)
    have h4 := abs_le.1 (show |v i| ≤ (M : ℤ) + n by rw [← h3]; omega)
    show -((M : ℤ) + n) ≤ v i ∧ v i ≤ (M : ℤ) + n
    constructor <;> omega
  obtain ⟨t, ht⟩ := zd_dominates_a hd σ (l.map (ns hd)) hleg
  refine ⟨t, ?_⟩
  have := ht v
  rw [zdCnt_map_ns] at this
  have hpos : 0 < l.count v := List.count_pos_iff.2 hv
  have : (1 : ℤ) ≤ (zd d).parallelToppleOdometer σ t v := by
    have : (1 : ℤ) ≤ (l.count v : ℤ) := by exact_mod_cast hpos
    linarith
  exact_mod_cast this

/-! ### The background `(2d - 2) + 𝟙_Λ` -/

/-- `x.exploding.sandpile.det.condition` (solution lines 4408-4435): with `M = |det(x_{ij})|` and two grains added on
`[-M, M]^d`, every site topples under parallel toppling. -/
theorem explosive_lattice (hd : 1 ≤ d) (x : Fin d → Fin d → ℤ) (hx : LinearIndependent ℤ x)
    (hgcd : ∀ j : Fin d, Finset.univ.gcd (fun i => x i j) = 1) :
    (zd d).IsExplosive (zdSandpile fun y =>
      2 * (d : ℤ) - 2 + Set.indicator (AddSubgroup.closure (Set.range x) : Set (Fin d → ℤ)) 1 y) := by
  classical
  set M : ℕ := (Matrix.of x).det.natAbs
  set η : (Fin d → ℤ) → ℤ := fun y =>
    2 * (d : ℤ) - 2 + Set.indicator (AddSubgroup.closure (Set.range x) : Set (Fin d → ℤ)) 1 y with hη
  set ξ : (Fin d → ℤ) → ℤ := fun y => if ∀ i, |y i| ≤ (M : ℤ) then 2 else 0 with hξ
  have hηge : ∀ y, 2 * (d : ℤ) - 2 ≤ η y := fun y => by
    simp only [hη]
    have : (0 : ℤ) ≤ Set.indicator (AddSubgroup.closure (Set.range x) : Set (Fin d → ℤ)) 1 y :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) y
    linarith
  have hξge : ∀ y, 0 ≤ ξ y := fun y => by simp only [hξ]; split_ifs <;> norm_num
  refine ⟨zdSandpile ξ, by intro v; exact hξge v.1, ?_, fun v => ?_⟩
  · refine ((Finset.finite_toSet (boxF (fun _ => -(M : ℤ)) (fun _ => (M : ℤ)))).preimage
      Subtype.val_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    simp only [Set.mem_preimage, Finset.mem_coe, mem_boxF]
    have : ∀ i, |v.1 i| ≤ (M : ℤ) := by
      by_contra h
      apply hv
      show ξ v.1 = 0
      simp only [hξ, if_neg h]
    exact fun i => abs_le.1 (this i)
  · have hh : (zd d).toHeights (zdSandpile η + zdSandpile ξ) = η + ξ := by
      funext y
      simp [Digraph.toHeights, zd_deg_ne_zero hd y, zdSandpile]
    rw [hh]
    refine explosive_of_roots hd (η + ξ) M (fun y => by have := hηge y; have := hξge y; simp only [Pi.add_apply]; linarith)
      (fun y hy => ?_) (fun j c => ?_) v
    · have h1 := hηge y
      have h2 : ξ y = 2 := by simp only [hξ, if_pos hy]
      simp only [Pi.add_apply, h2]
      linarith
    · obtain ⟨r, hrΛ, hrj, hrk⟩ := exists_mem_hyperplane x hx hgcd j c
      refine ⟨r, hrj, fun k hk => by have := hrk k hk; have := abs_nonneg (r k); omega, ?_⟩
      have h1 : η r = 2 * (d : ℤ) - 1 := by
        simp only [hη, Set.indicator_of_mem (show r ∈ (AddSubgroup.closure (Set.range x) : Set (Fin d → ℤ)) from hrΛ),
          Pi.one_apply]
        ring
      have := hξge r
      simp only [Pi.add_apply, h1]
      linarith

end ExplosiveLattice

end LaplacianGrowth
