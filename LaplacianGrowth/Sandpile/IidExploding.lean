import LaplacianGrowth.Sandpile.ParallelLemmas
import LaplacianGrowth.Sandpile.Explosive
import LaplacianGrowth.Sandpile.Bootstrap
import LaplacianGrowth.Sandpile.RobustCriteria
import LaplacianGrowth.Lattice.Properties
import Mathlib.Probability.ProductMeasure

/-!
# Random backgrounds on `ℤ^2` with values 2 and 3 are explosive (`l.lemma:iid-exploding-2d`)

`chapter-sandpile.tex`, lines 2028-2070. The book's proof, step by step.

* `F_n` (`FEvent`): every side of `[-n,n]^2` contains a non-corner site `x` with `η(x) = 3` (line 2042-2043).
* Deterministic claim `⋂_{n ≥ k} F_n ⊆ {η explosive}` (lines 2042-2059, `isExplosive_of_FEvent`; `η` takes values in `{2,3}`, the
  setting of the lemma): add `2·𝟙_{[-k,k]^2}` (`sigma`, line 2051), so that every site of `[-k,k]^2` has four grains and topples
  (`box_good`, base case, line 2051); once `[-n,n]^2` has toppled, every non-corner site of the next square has three grains, and
  on `F_{n+1}` each side has a site with four grains (`shell_step`, lines 2051-2053), from which legal topplings propagate in
  both directions along the side (`goodV_line`, `side_R/L/T/B`, `shell_sides`, lines 2053-2055), and each corner then receives
  one grain from each of its two side-neighbours and topples (`shell_corners`, lines 2055-2056). Iterating gives a legal list in
  which every site of `ℤ^2` topples, and `l.parallel-dominates` (a) (`zd_dominates_a`) gives explosiveness (lines 2056-2059).
  The sets of vertices toppled once each by a legal list are built one vertex at a time (`GoodSet`).
* The union bound (lines 2061-2069, `iid_ae_isExplosive`): `ℙ(⋂_{n≥k} F_n) ≥ 1 - ∑_{n≥k} ℙ(F_n^c)` with
  `ℙ(F_n^c) ≤ 4 (1-p)^{2n-1}` (`measure_notF`): each side has `2n-1` non-corner sites (`card_S1`), the values are independent
  (`Measure.infinitePi_pi`) and differ from `3` with probability `1-p`. The tail sums `4 (1-p)^{2k-1}/(1-(1-p)^2)` tend to `0`.
* `η` is `{2,3}`-valued almost surely under `threeTwoLaw` (`measure_notTwoThree`).
-/

namespace LaplacianGrowth

open Digraph

/-! ### Sets toppled exactly once -/

section General

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Some legal toppling sequence from `σ` topples each vertex of `A` exactly once and no other vertex. -/
def GoodSet (σ : G.Sandpile) (A : Finset G.NonSink) : Prop :=
  ∃ l : List G.NonSink, l.Nodup ∧ l.toFinset = A ∧ G.IsLegal σ l

theorem goodSet_empty (σ : G.Sandpile) : GoodSet G σ ∅ := ⟨[], List.nodup_nil, by simp, G.isLegal_nil σ⟩

theorem goodSet_insert (σ : G.Sandpile) (A : Finset G.NonSink) (hA : GoodSet G σ A) (x : G.NonSink)
    (h : x ∈ A ∨ (G.deg x : ℤ) ≤ σ x + ∑ y ∈ A, (G.adj y x : ℤ)) : GoodSet G σ (insert x A) := by
  by_cases hx : x ∈ A
  · rw [Finset.insert_eq_of_mem hx]
    exact hA
  · obtain ⟨l, hnd, hset, hleg⟩ := hA
    have hxl : x ∉ l := fun hm => hx (hset ▸ List.mem_toFinset.2 hm)
    refine ⟨l ++ [x], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton x, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun hab => hxl (hab ▸ ha)
    · rw [List.toFinset_append, hset]
      ext y
      simp
    · rw [G.isLegal_append]
      refine ⟨hleg, ?_⟩
      rw [G.isLegal_cons]
      refine ⟨?_, G.isLegal_nil _⟩
      have happ := G.toppleList_apply σ l A (fun y hy => by rw [← hset]; exact List.mem_toFinset.2 hy) x
      have hcx : l.count x = 0 := List.count_eq_zero.2 hxl
      have hsum : ∑ y ∈ A, (l.count y : ℤ) * G.adj y x = ∑ y ∈ A, (G.adj y x : ℤ) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have : l.count y = 1 := List.count_eq_one_of_mem hnd (by rw [← hset] at hy; exact List.mem_toFinset.1 hy)
        rw [this]
        simp
      rw [hsum, hcx] at happ
      show (G.deg x : ℤ) ≤ G.toppleList σ l x
      rcases h with h | h
      · exact absurd h hx
      · rw [happ]
        simpa using h

end General

/-! ### The lattice `ℤ^2` -/

/-- The point `(a, b)` of `ℤ^2`. -/
def pt (a b : ℤ) : Z2 := ![a, b]

@[simp] theorem pt_zero (a b : ℤ) : pt a b 0 = a := rfl
@[simp] theorem pt_one (a b : ℤ) : pt a b 1 = b := rfl

theorem pt_eta (x : Z2) : x = pt (x 0) (x 1) := by
  funext i
  fin_cases i <;> rfl

theorem pt_inj {a b c e : ℤ} : pt a b = pt c e ↔ a = c ∧ b = e := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The square `[-n, n]^2`. -/
noncomputable def box (n : ℕ) : Finset Z2 := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

theorem mem_box {n : ℕ} {x : Z2} : x ∈ box n ↔ (-(n : ℤ) ≤ x 0 ∧ x 0 ≤ n) ∧ (-(n : ℤ) ≤ x 1 ∧ x 1 ≤ n) := by
  simp [box, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc]

theorem adj_step (a b : Z2)
    (h : (a 0 = b 0 ∧ (a 1 = b 1 + 1 ∨ b 1 = a 1 + 1)) ∨ (a 1 = b 1 ∧ (a 0 = b 0 + 1 ∨ b 0 = a 0 + 1))) :
    (zd 2).adj a b = 1 := by
  refine zd_adj_eq_one ((zd_adj_iff 2 a b).2 ?_)
  rcases h with ⟨h0, h1 | h1⟩ | ⟨h0, h1 | h1⟩ <;> simp [Fin.sum_univ_two, h0, h1]

theorem adj_pt (a b c e : ℤ) (h : (a = c ∧ (b = e + 1 ∨ e = b + 1)) ∨ (b = e ∧ (a = c + 1 ∨ c = a + 1))) :
    (zd 2).adj (pt a b) (pt c e) = 1 := adj_step _ _ h

/-- The vertex of `zd 2` at the point `x`. -/
def liftV (x : Z2) : (zd 2).NonSink := ⟨x, by show 2 * 2 ≠ 0; omega⟩

theorem liftV_injective : Function.Injective liftV := fun _ _ h => congrArg Subtype.val h

/-- `A` is a set of points of `ℤ^2`, each toppled once by a legal list from the sandpile with heights `σ`. -/
def GoodV (σ : Z2 → ℤ) (A : Finset Z2) : Prop := GoodSet (zd 2) (zdSandpile σ) (A.image liftV)

theorem goodV_empty (σ : Z2 → ℤ) : GoodV σ ∅ := by
  simpa [GoodV] using goodSet_empty (zd 2) (zdSandpile σ)

theorem goodV_insert {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (x : Z2)
    (h : x ∈ A ∨ 4 ≤ σ x + ∑ y ∈ A, ((zd 2).adj y x : ℤ)) : GoodV σ (insert x A) := by
  unfold GoodV at *
  rw [Finset.image_insert]
  refine goodSet_insert (zd 2) _ _ hA (liftV x) ?_
  rcases h with h | h
  · exact Or.inl (Finset.mem_image_of_mem _ h)
  · right
    rw [Finset.sum_image (fun a _ b _ hab => liftV_injective hab)]
    have h4 : (((zd 2).deg (liftV x).1 : ℕ) : ℤ) = 4 := by
      show ((2 * 2 : ℕ) : ℤ) = 4
      norm_num
    show (((zd 2).deg (liftV x).1 : ℕ) : ℤ) ≤ σ x + _
    rw [h4]
    exact h

theorem goodV_of_forall {σ : Z2 → ℤ} (B : Finset Z2) (h : ∀ x ∈ B, 4 ≤ σ x) : GoodV σ B := by
  induction B using Finset.induction_on with
  | empty => exact goodV_empty σ
  | insert a B ha ih =>
    refine goodV_insert (ih fun x hx => h x (Finset.mem_insert_of_mem hx)) a (Or.inr ?_)
    have h1 := h a (Finset.mem_insert_self a B)
    have h2 : (0 : ℤ) ≤ ∑ y ∈ B, ((zd 2).adj y a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith

theorem sum_adj_ge_one {A : Finset Z2} {a x : Z2} (ha : a ∈ A) (h : (zd 2).adj a x = 1) :
    (1 : ℤ) ≤ ∑ y ∈ A, ((zd 2).adj y x : ℤ) := by
  have := Finset.single_le_sum (f := fun y => (((zd 2).adj y x : ℕ) : ℤ)) (fun y _ => by positivity) ha
  simpa [h] using this

theorem sum_adj_ge_two {A : Finset Z2} {a b x : Z2} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h1 : (zd 2).adj a x = 1) (h2 : (zd 2).adj b x = 1) : (2 : ℤ) ≤ ∑ y ∈ A, ((zd 2).adj y x : ℤ) := by
  have hsub : ({a, b} : Finset Z2) ⊆ A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun y => (((zd 2).adj y x : ℕ) : ℤ))
    (fun y _ _ => by positivity)
  rw [Finset.sum_pair hab, h1, h2] at this
  simpa using this

/-- The start of `goodV_line` (`chapter-sandpile.tex` lines 2052-2054 at `65beea4`, "each side has a site with four
grains. Starting from this site"): the site `ℓ c`, with `σ ≥ 3` and a neighbour `w` in `A`, can be added to `A`. -/
theorem goodV_line_start {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (ℓ : ℤ → Z2) (w : Z2) (c : ℤ) (hwA : w ∈ A)
    (hwadj : (zd 2).adj w (ℓ c) = 1) (hc3 : 3 ≤ σ (ℓ c)) : GoodV σ (A ∪ (Finset.Icc c c).image ℓ) := by
  have heq : A ∪ (Finset.Icc c c).image ℓ = insert (ℓ c) A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro (h | ⟨a, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inr h
      · have : a = c := le_antisymm h2 h1
        subst this
        exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨c, ⟨le_refl _, le_refl _⟩, rfl⟩
      · exact Or.inl h
  rw [heq]
  refine goodV_insert hA _ (Or.inr ?_)
  have := sum_adj_ge_one hwA hwadj
  linarith

/-- Growing a line from the site `c`: the sites `ℓ j`, `j ∈ [lo, hi]`, are added to `A`, first `ℓ c` (which has `σ ≥ 3` and
one neighbour `w c` in `A`), then outward in both directions (each further site has `σ ≥ 2`, a neighbour `w j` in `A`, and
the previous site of the line). -/
theorem goodV_line {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (ℓ w : ℤ → Z2) (lo hi c : ℤ)
    (hup : ∀ j, (zd 2).adj (ℓ j) (ℓ (j + 1)) = 1) (hdown : ∀ j, (zd 2).adj (ℓ (j + 1)) (ℓ j) = 1)
    (hw : ∀ j, lo ≤ j → j ≤ hi →
      w j ∈ A ∧ (zd 2).adj (w j) (ℓ j) = 1 ∧ w j ≠ ℓ (j - 1) ∧ w j ≠ ℓ (j + 1))
    (hσ : ∀ j, lo ≤ j → j ≤ hi → 2 ≤ σ (ℓ j)) (hc1 : lo ≤ c) (hc2 : c ≤ hi) (hc3 : 3 ≤ σ (ℓ c)) :
    GoodV σ (A ∪ (Finset.Icc lo hi).image ℓ) := by
  -- the site `c`
  have h0 : GoodV σ (A ∪ (Finset.Icc c c).image ℓ) :=
    goodV_line_start hA ℓ (w c) c (hw c hc1 hc2).1 (hw c hc1 hc2).2.1 hc3
  -- upward
  have hup' : ∀ t : ℕ, c + t ≤ hi → GoodV σ (A ∪ (Finset.Icc c (c + t)).image ℓ) := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have e : c + ((t + 1 : ℕ) : ℤ) = c + t + 1 := by push_cast; ring
      rw [e]
      have heq : A ∪ (Finset.Icc c (c + t + 1)).image ℓ = insert (ℓ (c + t + 1)) (A ∪ (Finset.Icc c (c + t)).image ℓ) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro (h | ⟨a, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases ha : a = c + t + 1
            · subst ha
              exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨a, ⟨h1, by omega⟩, rfl⟩)
        · rintro (rfl | h | ⟨a, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inr ⟨c + t + 1, ⟨by omega, le_refl _⟩, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨a, ⟨h1, by omega⟩, rfl⟩
      rw [heq]
      refine goodV_insert ih _ (Or.inr ?_)
      obtain ⟨hwA, hwadj, hwne, _⟩ := hw (c + t + 1) (by omega) (by omega)
      have hwne' : w (c + t + 1) ≠ ℓ (c + t) := by simpa using hwne
      have hmem1 : w (c + t + 1) ∈ A ∪ (Finset.Icc c (c + t)).image ℓ := Finset.mem_union_left _ hwA
      have hmem2 : ℓ (c + t) ∈ A ∪ (Finset.Icc c (c + t)).image ℓ :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨c + t, Finset.mem_Icc.2 ⟨by omega, le_refl _⟩, rfl⟩)
      have := sum_adj_ge_two hmem1 hmem2 hwne' hwadj (hup (c + t))
      have := hσ (c + t + 1) (by omega) (by omega)
      linarith
  have hU : GoodV σ (A ∪ (Finset.Icc c hi).image ℓ) := by
    have := hup' (hi - c).toNat (by omega)
    have e : c + ((hi - c).toNat : ℤ) = hi := by omega
    rwa [e] at this
  -- downward
  have hdown' : ∀ t : ℕ, lo + t ≤ c → GoodV σ (A ∪ (Finset.Icc (c - t) hi).image ℓ) := by
    intro t
    induction t with
    | zero => intro _; simpa using hU
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have e : c - ((t + 1 : ℕ) : ℤ) = c - t - 1 := by push_cast; ring
      rw [e]
      have heq : A ∪ (Finset.Icc (c - t - 1) hi).image ℓ = insert (ℓ (c - t - 1)) (A ∪ (Finset.Icc (c - t) hi).image ℓ) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro (h | ⟨a, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases ha : a = c - t - 1
            · subst ha
              exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨a, ⟨by omega, h2⟩, rfl⟩)
        · rintro (rfl | h | ⟨a, ⟨h1, h2⟩, rfl⟩)
          · exact Or.inr ⟨c - t - 1, ⟨le_refl _, by omega⟩, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨a, ⟨by omega, h2⟩, rfl⟩
      rw [heq]
      refine goodV_insert ih _ (Or.inr ?_)
      obtain ⟨hwA, hwadj, _, hwne⟩ := hw (c - t - 1) (by omega) (by omega)
      have hwne' : w (c - t - 1) ≠ ℓ (c - t) := by simpa using hwne
      have hmem1 : w (c - t - 1) ∈ A ∪ (Finset.Icc (c - t) hi).image ℓ := Finset.mem_union_left _ hwA
      have hmem2 : ℓ (c - t) ∈ A ∪ (Finset.Icc (c - t) hi).image ℓ :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨c - t, Finset.mem_Icc.2 ⟨le_refl _, by omega⟩, rfl⟩)
      have hd := hdown (c - t - 1)
      have hd' : (zd 2).adj (ℓ (c - t)) (ℓ (c - t - 1)) = 1 := by simpa using hd
      have := sum_adj_ge_two hmem1 hmem2 hwne' hwadj hd'
      have := hσ (c - t - 1) (by omega) (by omega)
      linarith
  have := hdown' (c - lo).toNat (by omega)
  have e : c - ((c - lo).toNat : ℤ) = lo := by omega
  rwa [e] at this

/-- The heights `η + 2·𝟙_{[-k,k]^2}`. -/
noncomputable def sigma (η : Z2 → ℤ) (k : ℕ) (x : Z2) : ℤ := η x + if x ∈ box k then 2 else 0

/-- The book's event `F_n` (line 2042-2043): every side of `[-n,n]^2` contains a non-corner site `x` with `η(x) = 3`. -/
def FEvent (η : Z2 → ℤ) (n : ℕ) : Prop :=
  (∃ y : ℤ, -(n : ℤ) < y ∧ y < n ∧ η (pt n y) = 3) ∧ (∃ y : ℤ, -(n : ℤ) < y ∧ y < n ∧ η (pt (-n) y) = 3) ∧
  (∃ y : ℤ, -(n : ℤ) < y ∧ y < n ∧ η (pt y n) = 3) ∧ (∃ y : ℤ, -(n : ℤ) < y ∧ y < n ∧ η (pt y (-n)) = 3)

/-- A vertical line `{X} × [lo, hi]`, with its inward neighbours `{X + s} × [lo, hi]` in `A`. -/
theorem goodV_vline {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (X s lo hi c : ℤ) (hs : s = 1 ∨ s = -1)
    (hwA : ∀ j, lo ≤ j → j ≤ hi → pt (X + s) j ∈ A) (hσ : ∀ j, lo ≤ j → j ≤ hi → 2 ≤ σ (pt X j))
    (hc1 : lo ≤ c) (hc2 : c ≤ hi) (hc3 : 3 ≤ σ (pt X c)) :
    GoodV σ (A ∪ (Finset.Icc lo hi).image (fun j => pt X j)) :=
  goodV_line hA (fun j => pt X j) (fun j => pt (X + s) j) lo hi c
    (fun j => adj_pt X j X (j + 1) (by omega))
    (fun j => adj_pt X (j + 1) X j (by omega))
    (fun j h1 h2 => ⟨hwA j h1 h2, adj_pt (X + s) j X j (by omega),
      fun h => by
        have h' : pt (X + s) j = pt X (j - 1) := h
        rw [pt_inj] at h'
        omega,
      fun h => by
        have h' : pt (X + s) j = pt X (j + 1) := h
        rw [pt_inj] at h'
        omega⟩)
    hσ hc1 hc2 hc3

/-- A horizontal line `[lo, hi] × {Y}`, with its inward neighbours `[lo, hi] × {Y + s}` in `A`. -/
theorem goodV_hline {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (Y s lo hi c : ℤ) (hs : s = 1 ∨ s = -1)
    (hwA : ∀ j, lo ≤ j → j ≤ hi → pt j (Y + s) ∈ A) (hσ : ∀ j, lo ≤ j → j ≤ hi → 2 ≤ σ (pt j Y))
    (hc1 : lo ≤ c) (hc2 : c ≤ hi) (hc3 : 3 ≤ σ (pt c Y)) :
    GoodV σ (A ∪ (Finset.Icc lo hi).image (fun j => pt j Y)) :=
  goodV_line hA (fun j => pt j Y) (fun j => pt j (Y + s)) lo hi c
    (fun j => adj_pt j Y (j + 1) Y (by omega))
    (fun j => adj_pt (j + 1) Y j Y (by omega))
    (fun j h1 h2 => ⟨hwA j h1 h2, adj_pt j (Y + s) j Y (by omega),
      fun h => by
        have h' : pt j (Y + s) = pt (j - 1) Y := h
        rw [pt_inj] at h'
        omega,
      fun h => by
        have h' : pt j (Y + s) = pt (j + 1) Y := h
        rw [pt_inj] at h'
        omega⟩)
    hσ hc1 hc2 hc3

/-- Adding a vertex with two distinct neighbours in `A` and at least two grains. -/
theorem goodV_corner {σ : Z2 → ℤ} {A : Finset Z2} (hA : GoodV σ A) (x a b : Z2) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (h1 : (zd 2).adj a x = 1) (h2 : (zd 2).adj b x = 1) (hσ : 2 ≤ σ x) :
    GoodV σ (insert x A) := by
  refine goodV_insert hA x (Or.inr ?_)
  have := sum_adj_ge_two ha hb hab h1 h2
  linarith

noncomputable def sideR (n : ℕ) : Finset Z2 := (Finset.Icc (-(n : ℤ)) n).image fun j => pt ((n : ℤ) + 1) j
noncomputable def sideL (n : ℕ) : Finset Z2 := (Finset.Icc (-(n : ℤ)) n).image fun j => pt (-((n : ℤ) + 1)) j
noncomputable def sideT (n : ℕ) : Finset Z2 := (Finset.Icc (-(n : ℤ)) n).image fun j => pt j ((n : ℤ) + 1)
noncomputable def sideB (n : ℕ) : Finset Z2 := (Finset.Icc (-(n : ℤ)) n).image fun j => pt j (-((n : ℤ) + 1))

/-- The square `[-n-1, n+1]^2` is the square `[-n,n]^2`, its four sides and its four corners. -/
theorem shell_eq (n : ℕ) :
    insert (pt (-((n : ℤ) + 1)) (-((n : ℤ) + 1))) (insert (pt (-((n : ℤ) + 1)) ((n : ℤ) + 1))
      (insert (pt ((n : ℤ) + 1) (-((n : ℤ) + 1))) (insert (pt ((n : ℤ) + 1) ((n : ℤ) + 1))
        ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n)))) = box (n + 1) := by
  ext x
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = pt a b := ⟨x 0, x 1, pt_eta x⟩
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_union, sideR, sideL, sideT, sideB, Finset.mem_image, Finset.mem_Icc,
      pt_inj, mem_box, pt_zero, pt_one] at h
    rw [mem_box]
    simp only [pt_zero, pt_one]
    rcases h with h | h | h | h | ((((h | ⟨j, hj, hjx⟩) | ⟨j, hj, hjx⟩) | ⟨j, hj, hjx⟩) | ⟨j, hj, hjx⟩) <;> omega
  · intro h
    rw [mem_box] at h
    simp only [pt_zero, pt_one] at h
    push_cast at h
    by_cases hbox : pt a b ∈ box n
    · simp [Finset.mem_union, hbox]
    · rw [mem_box] at hbox
      simp only [pt_zero, pt_one] at hbox
      have hc : (a = (n : ℤ) + 1 ∧ -(n : ℤ) ≤ b ∧ b ≤ n) ∨ (a = -((n : ℤ) + 1) ∧ -(n : ℤ) ≤ b ∧ b ≤ n) ∨
          (b = (n : ℤ) + 1 ∧ -(n : ℤ) ≤ a ∧ a ≤ n) ∨ (b = -((n : ℤ) + 1) ∧ -(n : ℤ) ≤ a ∧ a ≤ n) ∨
          (a = (n : ℤ) + 1 ∧ b = (n : ℤ) + 1) ∨ (a = (n : ℤ) + 1 ∧ b = -((n : ℤ) + 1)) ∨
          (a = -((n : ℤ) + 1) ∧ b = (n : ℤ) + 1) ∨ (a = -((n : ℤ) + 1) ∧ b = -((n : ℤ) + 1)) := by omega
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm : pt a b ∈ sideR n := Finset.mem_image.2 ⟨b, Finset.mem_Icc.2 ⟨h2, h3⟩, by rw [h1]⟩
        simp [Finset.mem_union, hm]
      · have hm : pt a b ∈ sideL n := Finset.mem_image.2 ⟨b, Finset.mem_Icc.2 ⟨h2, h3⟩, by rw [h1]⟩
        simp [Finset.mem_union, hm]
      · have hm : pt a b ∈ sideT n := Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨h2, h3⟩, by rw [h1]⟩
        simp [Finset.mem_union, hm]
      · have hm : pt a b ∈ sideB n := Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨h2, h3⟩, by rw [h1]⟩
        simp [Finset.mem_union, hm]
      · subst h1 h2; simp
      · subst h1 h2; simp
      · subst h1 h2; simp
      · subst h1 h2; simp

theorem box_mem_aux (n : ℕ) (a b : ℤ) (h1 : -(n : ℤ) ≤ a) (h2 : a ≤ n) (h3 : -(n : ℤ) ≤ b) (h4 : b ≤ n) :
    pt a b ∈ box n := mem_box.2 (by simp only [pt_zero, pt_one]; omega)

theorem side_R {σ : Z2 → ℤ} (n : ℕ) (hG : GoodV σ (box n)) (cR : ℤ) (hR : -(n : ℤ) ≤ cR ∧ cR ≤ n)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (h3R : 3 ≤ σ (pt ((n : ℤ) + 1) cR)) : GoodV σ (box n ∪ sideR n) :=
  goodV_vline hG ((n : ℤ) + 1) (-1) (-(n : ℤ)) n cR (Or.inr rfl)
    (fun j h1 h2 => box_mem_aux n _ _ (by omega) (by omega) h1 h2)
    (fun j _ _ => hσ2 _ (Or.inl rfl)) hR.1 hR.2 h3R

theorem side_L {σ : Z2 → ℤ} (n : ℕ) {A : Finset Z2} (hG : GoodV σ A) (hA : box n ⊆ A) (cL : ℤ)
    (hL : -(n : ℤ) ≤ cL ∧ cL ≤ n)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (h3L : 3 ≤ σ (pt (-((n : ℤ) + 1)) cL)) : GoodV σ (A ∪ sideL n) :=
  goodV_vline hG (-((n : ℤ) + 1)) 1 (-(n : ℤ)) n cL (Or.inl rfl)
    (fun j h1 h2 => hA (box_mem_aux n _ _ (by omega) (by omega) h1 h2))
    (fun j _ _ => hσ2 _ (Or.inr (Or.inl rfl))) hL.1 hL.2 h3L

theorem side_T {σ : Z2 → ℤ} (n : ℕ) {A : Finset Z2} (hG : GoodV σ A) (hA : box n ⊆ A) (cT : ℤ)
    (hT : -(n : ℤ) ≤ cT ∧ cT ≤ n)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (h3T : 3 ≤ σ (pt cT ((n : ℤ) + 1))) : GoodV σ (A ∪ sideT n) :=
  goodV_hline hG ((n : ℤ) + 1) (-1) (-(n : ℤ)) n cT (Or.inr rfl)
    (fun j h1 h2 => hA (box_mem_aux n _ _ h1 h2 (by omega) (by omega)))
    (fun j _ _ => hσ2 _ (Or.inr (Or.inr (Or.inl rfl)))) hT.1 hT.2 h3T

theorem side_B {σ : Z2 → ℤ} (n : ℕ) {A : Finset Z2} (hG : GoodV σ A) (hA : box n ⊆ A) (cB : ℤ)
    (hB : -(n : ℤ) ≤ cB ∧ cB ≤ n)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (h3B : 3 ≤ σ (pt cB (-((n : ℤ) + 1)))) : GoodV σ (A ∪ sideB n) :=
  goodV_hline hG (-((n : ℤ) + 1)) 1 (-(n : ℤ)) n cB (Or.inl rfl)
    (fun j h1 h2 => hA (box_mem_aux n _ _ h1 h2 (by omega) (by omega)))
    (fun j _ _ => hσ2 _ (Or.inr (Or.inr (Or.inr rfl)))) hB.1 hB.2 h3B

/-- The four sides are added to the square. -/
theorem shell_sides {σ : Z2 → ℤ} (n : ℕ) (hG : GoodV σ (box n)) (cR cL cT cB : ℤ)
    (hR : -(n : ℤ) ≤ cR ∧ cR ≤ n) (hL : -(n : ℤ) ≤ cL ∧ cL ≤ n) (hT : -(n : ℤ) ≤ cT ∧ cT ≤ n)
    (hB : -(n : ℤ) ≤ cB ∧ cB ≤ n)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (h3R : 3 ≤ σ (pt ((n : ℤ) + 1) cR)) (h3L : 3 ≤ σ (pt (-((n : ℤ) + 1)) cL))
    (h3T : 3 ≤ σ (pt cT ((n : ℤ) + 1))) (h3B : 3 ≤ σ (pt cB (-((n : ℤ) + 1)))) :
    GoodV σ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n) := by
  have g1 := side_R n hG cR hR hσ2 h3R
  have g2 := side_L n g1 Finset.subset_union_left cL hL hσ2 h3L
  have g3 := side_T n g2 (Finset.subset_union_left.trans Finset.subset_union_left) cT hT hσ2 h3T
  exact side_B n g3 (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    cB hB hσ2 h3B

/-- The four corners are added after the four sides. -/
theorem shell_corners {σ : Z2 → ℤ} (n : ℕ)
    (hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) → 2 ≤ σ x)
    (g4 : GoodV σ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n)) : GoodV σ (box (n + 1)) := by
  have mR : ∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ n →
      pt ((n : ℤ) + 1) j ∈ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n) := fun j h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩))))
  have mL : ∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ n →
      pt (-((n : ℤ) + 1)) j ∈ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n) := fun j h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)))
  have mT : ∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ n →
      pt j ((n : ℤ) + 1) ∈ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n) := fun j h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩))
  have mB : ∀ j : ℤ, -(n : ℤ) ≤ j → j ≤ n →
      pt j (-((n : ℤ) + 1)) ∈ ((((box n ∪ sideR n) ∪ sideL n) ∪ sideT n) ∪ sideB n) := fun j h1 h2 =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)
  have ne : ∀ a b c e : ℤ, a ≠ c ∨ b ≠ e → pt a b ≠ pt c e := fun a b c e h h' => by
    rw [pt_inj] at h'
    omega
  have c1 := goodV_corner g4 (pt ((n : ℤ) + 1) ((n : ℤ) + 1)) _ _ (mR n (by omega) (le_refl _))
    (mT n (by omega) (le_refl _)) (ne _ _ _ _ (Or.inl (by omega)))
    (adj_pt _ _ _ _ (by omega)) (adj_pt _ _ _ _ (by omega)) (hσ2 _ (Or.inl rfl))
  have c2 := goodV_corner c1 (pt ((n : ℤ) + 1) (-((n : ℤ) + 1))) _ _
    (Finset.mem_insert_of_mem (mR (-(n : ℤ)) (le_refl _) (by omega)))
    (Finset.mem_insert_of_mem (mB n (by omega) (le_refl _))) (ne _ _ _ _ (Or.inl (by omega)))
    (adj_pt _ _ _ _ (by omega)) (adj_pt _ _ _ _ (by omega)) (hσ2 _ (Or.inl rfl))
  have c3 := goodV_corner c2 (pt (-((n : ℤ) + 1)) ((n : ℤ) + 1)) _ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mL n (by omega) (le_refl _))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mT (-(n : ℤ)) (le_refl _) (by omega))))
    (ne _ _ _ _ (Or.inl (by omega)))
    (adj_pt _ _ _ _ (by omega)) (adj_pt _ _ _ _ (by omega)) (hσ2 _ (Or.inr (Or.inl rfl)))
  have c4 := goodV_corner c3 (pt (-((n : ℤ) + 1)) (-((n : ℤ) + 1))) _ _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mL (-(n : ℤ)) (le_refl _) (by omega)))))
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mB (-(n : ℤ)) (le_refl _) (by omega)))))
    (ne _ _ _ _ (Or.inl (by omega)))
    (adj_pt _ _ _ _ (by omega)) (adj_pt _ _ _ _ (by omega)) (hσ2 _ (Or.inr (Or.inl rfl)))
  rw [shell_eq] at c4
  exact c4

theorem shell_step (η : Z2 → ℤ) (h2 : ∀ x, 2 ≤ η x) (k n : ℕ) (hkn : k ≤ n) (hF : FEvent η (n + 1))
    (hG : GoodV (sigma η k) (box n)) : GoodV (sigma η k) (box (n + 1)) := by
  have hkN : (k : ℤ) ≤ n := by exact_mod_cast hkn
  have hσ2 : ∀ x : Z2, (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) →
      2 ≤ sigma η k x := by
    intro x hx
    unfold sigma
    rw [if_neg (by rw [mem_box]; omega)]
    have := h2 x
    omega
  have hσ3 : ∀ x : Z2, 3 ≤ η x → (n : ℤ) + 1 = x 0 ∨ x 0 = -((n : ℤ) + 1) ∨ (n : ℤ) + 1 = x 1 ∨ x 1 = -((n : ℤ) + 1) →
      3 ≤ sigma η k x := by
    intro x h3 hx
    unfold sigma
    rw [if_neg (by rw [mem_box]; omega)]
    omega
  obtain ⟨⟨cR, hR1, hR2, hR3⟩, ⟨cL, hL1, hL2, hL3⟩, ⟨cT, hT1, hT2, hT3⟩, ⟨cB, hB1, hB2, hB3⟩⟩ := hF
  push_cast at hR1 hR2 hL1 hL2 hT1 hT2 hB1 hB2 hR3 hL3 hT3 hB3
  exact shell_corners n hσ2 (shell_sides n hG cR cL cT cB ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hσ2 (hσ3 _ hR3.ge (Or.inl rfl)) (hσ3 _ hL3.ge (Or.inr (Or.inl rfl)))
    (hσ3 _ hT3.ge (Or.inr (Or.inr (Or.inl rfl)))) (hσ3 _ hB3.ge (Or.inr (Or.inr (Or.inr rfl)))))

theorem box_good (η : Z2 → ℤ) (h2 : ∀ x, 2 ≤ η x) (k : ℕ) (hF : ∀ n, k ≤ n → FEvent η n) :
    ∀ n, k ≤ n → GoodV (sigma η k) (box n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine goodV_of_forall _ fun x hx => ?_
    unfold sigma
    rw [if_pos hx]
    have := h2 x
    omega
  | succ n hn ih => exact shell_step η h2 k n hn (hF (n + 1) (by omega)) ih

/-- Deterministic part of `l.lemma:iid-exploding-2d`: for `η` with values in `{2,3}`,
`⋂_{n ≥ k} F_n ⊆ {η is explosive}` (book lines 2042-2059). -/
theorem isExplosive_of_FEvent (η : Z2 → ℤ) (h23 : ∀ x, η x = 2 ∨ η x = 3) (k : ℕ)
    (hF : ∀ n, k ≤ n → FEvent η n) : (zd 2).IsExplosive (zdSandpile η) := by
  have h2 : ∀ x, 2 ≤ η x := fun x => by rcases h23 x with h | h <;> omega
  have hall : ∀ v : Z2, (zd 2).deg v ≠ 0 := fun v => by show 2 * 2 ≠ 0; omega
  refine ⟨fun v => if v.1 ∈ box k then 2 else 0, ?_, ?_, ?_⟩
  · intro v
    simp only [Pi.zero_apply]
    split_ifs <;> norm_num
  · refine ((box k : Set Z2).toFinite.preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    simp only [Set.mem_preimage, Finset.mem_coe]
    by_contra h
    exact hv (by simp [h])
  · intro v
    have hts : (zd 2).toHeights (zdSandpile η + fun v => if v.1 ∈ box k then 2 else 0) = sigma η k := by
      funext x
      simp [toHeights, hall x, zdSandpile, sigma]
    rw [hts]
    obtain ⟨l, _, hset, hleg⟩ := box_good η h2 k hF (max k (max (v 0).natAbs (v 1).natAbs)) (le_max_left _ _)
    have hv : v ∈ box (max k (max (v 0).natAbs (v 1).natAbs)) := by
      rw [mem_box]
      omega
    have hmem : liftV v ∈ l := by
      rw [← List.mem_toFinset, hset]
      exact Finset.mem_image_of_mem _ hv
    obtain ⟨t, ht⟩ := zd_dominates_a (d := 2) (by norm_num) (sigma η k) l hleg
    refine ⟨t, ?_⟩
    have h1 := ht v
    have h2 : 0 < zdCnt l v := List.count_pos_iff.2 (List.mem_map.2 ⟨liftV v, hmem, rfl⟩)
    omega

/-! ### Probability -/

section Prob

open MeasureTheory

theorem threeTwoLaw_isProb {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (threeTwoLaw p) := by
  refine ⟨?_⟩
  simp only [threeTwoLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (by linarith)]
  simp

theorem law_ne3 (p : ℝ) : threeTwoLaw p ({3}ᶜ : Set ℤ) = ENNReal.ofReal (1 - p) := by
  simp [threeTwoLaw, Measure.dirac_apply' _ (measurableSet_singleton (3 : ℤ)).compl]

theorem law_notTwoThree (p : ℝ) : threeTwoLaw p ({2, 3} : Set ℤ)ᶜ = 0 := by
  have hm : MeasurableSet (({2, 3} : Set ℤ)ᶜ) := (Set.toFinite _).measurableSet.compl
  simp [threeTwoLaw, Measure.dirac_apply' _ hm]

theorem measure_pi_compl {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : Set ℤ) (ht : MeasurableSet t) (S : Finset Z2) :
    Measure.infinitePi (fun _ : Z2 => threeTwoLaw p) (Set.pi (S : Set Z2) fun _ => t) =
      threeTwoLaw p t ^ S.card := by
  haveI := threeTwoLaw_isProb hp hp1
  rw [Measure.infinitePi_pi _ (fun _ _ => ht), Finset.prod_const]

noncomputable def S1 (n : ℕ) : Finset Z2 := (Finset.Ioo (-(n : ℤ)) n).image fun y => pt n y
noncomputable def S2 (n : ℕ) : Finset Z2 := (Finset.Ioo (-(n : ℤ)) n).image fun y => pt (-(n : ℤ)) y
noncomputable def S3 (n : ℕ) : Finset Z2 := (Finset.Ioo (-(n : ℤ)) n).image fun y => pt y n
noncomputable def S4 (n : ℕ) : Finset Z2 := (Finset.Ioo (-(n : ℤ)) n).image fun y => pt y (-(n : ℤ))

/-- Each side of `[-n,n]^2` has `2n-1` non-corner sites. -/
theorem card_Ioo_eq (n : ℕ) (hn : 1 ≤ n) : (Finset.Ioo (-(n : ℤ)) n).card = 2 * n - 1 := by
  rw [Int.card_Ioo]
  omega

theorem card_S1 (n : ℕ) (hn : 1 ≤ n) : (S1 n).card = 2 * n - 1 := by
  unfold S1
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (fun z => z 1) h)]
  exact card_Ioo_eq n hn

theorem card_S2 (n : ℕ) (hn : 1 ≤ n) : (S2 n).card = 2 * n - 1 := by
  unfold S2
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (fun z => z 1) h)]
  exact card_Ioo_eq n hn

theorem card_S3 (n : ℕ) (hn : 1 ≤ n) : (S3 n).card = 2 * n - 1 := by
  unfold S3
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (fun z => z 0) h)]
  exact card_Ioo_eq n hn

theorem card_S4 (n : ℕ) (hn : 1 ≤ n) : (S4 n).card = 2 * n - 1 := by
  unfold S4
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg (fun z => z 0) h)]
  exact card_Ioo_eq n hn

theorem notF_subset (n : ℕ) :
    {ω : Z2 → ℤ | ¬ FEvent ω n} ⊆ (((Set.pi (S1 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) ∪ (Set.pi (S2 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ))) ∪
      (Set.pi (S3 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ))) ∪ (Set.pi (S4 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) := by
  intro ω hω
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
  apply hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    apply h1
    intro i hi
    simp only [S1, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo] at hi
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hi
    by_contra hge
    exact h ⟨y, hy1, hy2, by simpa using hge⟩
  · by_contra h
    apply h2
    intro i hi
    simp only [S2, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo] at hi
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hi
    by_contra hge
    exact h ⟨y, hy1, hy2, by simpa using hge⟩
  · by_contra h
    apply h3
    intro i hi
    simp only [S3, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo] at hi
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hi
    by_contra hge
    exact h ⟨y, hy1, hy2, by simpa using hge⟩
  · by_contra h
    apply h4
    intro i hi
    simp only [S4, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Ioo] at hi
    obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hi
    by_contra hge
    exact h ⟨y, hy1, hy2, by simpa using hge⟩

/-- `ℙ(F_n^c) ≤ 4 (1-p)^{2n-1}` (book line 2068): the union bound over the four sides, each of which has `2n-1` non-corner
sites, independently different from `3` with probability `1-p`. -/
theorem measure_notF {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    Measure.infinitePi (fun _ : Z2 => threeTwoLaw p) {ω | ¬ FEvent ω n} ≤ 4 * ENNReal.ofReal (1 - p) ^ (2 * n - 1) := by
  set μ := Measure.infinitePi (fun _ : Z2 => threeTwoLaw p)
  have hb : ∀ S : Finset Z2, S.card = 2 * n - 1 →
      μ (Set.pi (S : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) = ENNReal.ofReal (1 - p) ^ (2 * n - 1) := by
    intro S hS
    rw [measure_pi_compl hp hp1 _ (measurableSet_singleton (3 : ℤ)).compl, law_ne3, hS]
  calc μ {ω | ¬ FEvent ω n} ≤ μ ((((Set.pi (S1 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) ∪ (Set.pi (S2 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ))) ∪
      (Set.pi (S3 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ))) ∪ (Set.pi (S4 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ))) :=
        measure_mono (notF_subset n)
    _ ≤ μ (Set.pi (S1 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) + μ (Set.pi (S2 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) +
        μ (Set.pi (S3 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) + μ (Set.pi (S4 n : Set Z2) fun _ => ({3}ᶜ : Set ℤ)) := by
      refine (measure_union_le _ _).trans ?_
      gcongr
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    _ = 4 * ENNReal.ofReal (1 - p) ^ (2 * n - 1) := by
      rw [hb _ (card_S1 n hn), hb _ (card_S2 n hn), hb _ (card_S3 n hn), hb _ (card_S4 n hn)]
      ring

/-- Almost surely `η` takes values in `{2, 3}` (the setting of the lemma). -/
theorem measure_notTwoThree {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure.infinitePi (fun _ : Z2 => threeTwoLaw p) {ω | ∃ x, ω x ∉ ({2, 3} : Set ℤ)} = 0 := by
  have : {ω : Z2 → ℤ | ∃ x, ω x ∉ ({2, 3} : Set ℤ)} =
      ⋃ x : Z2, Set.pi (({x} : Finset Z2) : Set Z2) fun _ => ({2, 3} : Set ℤ)ᶜ := by
    ext ω
    simp
  rw [this]
  refine measure_iUnion_null fun x => ?_
  rw [measure_pi_compl hp hp1 _ (Set.toFinite _).measurableSet.compl, law_notTwoThree]
  simp

/-- `l.lemma:iid-exploding-2d` (book lines 2028-2070). -/
theorem iid_ae_isExplosive {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ η ∂(Measure.infinitePi fun _ : Fin 2 → ℤ => threeTwoLaw p), (zd 2).IsExplosive (zdSandpile η) := by
  set μ := Measure.infinitePi (fun _ : Z2 => threeTwoLaw p) with hμ
  set q : ENNReal := ENNReal.ofReal (1 - p) with hqdef
  have hq : q < 1 := by
    rw [hqdef, ENNReal.ofReal_lt_one]
    linarith
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ bot_le hq (by norm_num)
  -- the union bound, for every `k ≥ 1`
  have hbad : ∀ k : ℕ, 1 ≤ k →
      μ {η | ¬ (zd 2).IsExplosive (zdSandpile η)} ≤ ∑' m : ℕ, 4 * q ^ (2 * (m + k) - 1) := by
    intro k hk
    have hsub : {η : Z2 → ℤ | ¬ (zd 2).IsExplosive (zdSandpile η)} ⊆
        {η | ∃ x, η x ∉ ({2, 3} : Set ℤ)} ∪ ⋃ m : ℕ, {η | ¬ FEvent η (m + k)} := by
      intro η hη
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
      exact hη (isExplosive_of_FEvent η (fun x => by simpa using hnot.1 x) k fun n hn => by
        have := hnot.2 (n - k)
        rwa [Nat.sub_add_cancel hn] at this)
    calc μ {η | ¬ (zd 2).IsExplosive (zdSandpile η)}
        ≤ μ ({η | ∃ x, η x ∉ ({2, 3} : Set ℤ)} ∪ ⋃ m : ℕ, {η | ¬ FEvent η (m + k)}) := measure_mono hsub
      _ ≤ μ {η | ∃ x, η x ∉ ({2, 3} : Set ℤ)} + μ (⋃ m : ℕ, {η | ¬ FEvent η (m + k)}) := measure_union_le _ _
      _ ≤ 0 + ∑' m : ℕ, μ {η | ¬ FEvent η (m + k)} := by
        rw [measure_notTwoThree hp0.le hp1]
        gcongr
        exact measure_iUnion_le _
      _ ≤ ∑' m : ℕ, 4 * q ^ (2 * (m + k) - 1) := by
        rw [zero_add]
        exact ENNReal.tsum_le_tsum fun m => measure_notF hp0.le hp1 (m + k) (by omega)
  -- the tail sum is `4 q^{2k-1} / (1 - q^2)`, which tends to `0`
  have htail : ∀ k : ℕ, 1 ≤ k →
      ∑' m : ℕ, 4 * q ^ (2 * (m + k) - 1) = (4 * (1 - q ^ 2)⁻¹) * q ^ (2 * k - 1) := by
    intro k hk
    have e : ∀ m : ℕ, 4 * q ^ (2 * (m + k) - 1) = (4 * q ^ (2 * k - 1)) * (q ^ 2) ^ m := by
      intro m
      have : 2 * (m + k) - 1 = 2 * m + (2 * k - 1) := by omega
      rw [this, pow_add, pow_mul]
      ring
    simp_rw [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    ring
  have hC : (4 * (1 - q ^ 2)⁻¹ : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq2).ne')
  have hlim : Filter.Tendsto (fun k : ℕ => (4 * (1 - q ^ 2)⁻¹ : ENNReal) * q ^ (2 * k - 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => q ^ (2 * k - 1)) Filter.atTop (nhds 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp
        (Filter.tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun k hk => by omega⟩)
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hC)
  have h0 : μ {η | ¬ (zd 2).IsExplosive (zdSandpile η)} ≤ 0 :=
    ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun k hk => by rw [← htail k hk]; exact hbad k hk⟩)
  exact MeasureTheory.ae_iff.2 (nonpos_iff_eq_zero.1 h0)

end Prob

end LaplacianGrowth
