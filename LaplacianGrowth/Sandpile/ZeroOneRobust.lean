import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Sandpile.Accessible
import LaplacianGrowth.Lattice.Properties

/-!
# Zero-one sandpiles on `ℤ` with unbounded zeros are robust

`chapter-sandpile.tex`, `E.zero-one-robust` (line 1284). A sandpile on `ℤ` with values `0` and `1` whose zeros are unbounded
in both directions is robust. Work with integer-indexed heights `f : ℤ → ℤ` and the sandpile `lift f` on `zd 1`. One extra
grain at `v` is stabilized by the legal sweeps `v, v+1, …, y-1` of the book, each moving the extra grain and the nearest
zero on its right one step to the left. Further grains are added one at a time; legality and the final sandpile are
unchanged by adding the grains at the start (`isLegal_add`).
-/

namespace LaplacianGrowth

open Digraph

/-! ### Heights indexed by `ℤ` -/

/-- The site `k` of `ℤ` as a vertex of `zd 1`. -/
def zpt (k : ℤ) : (zd 1).NonSink := ⟨fun _ => k, by show 2 * 1 ≠ 0; omega⟩

/-- The sandpile on `zd 1` with `f k` grains at the site `k`. -/
def zlift (f : ℤ → ℤ) : (zd 1).Sandpile := fun w => f (w.1 0)

theorem zpt_apply (k : ℤ) : (zpt k).1 0 = k := rfl

theorem zpt_inj {a b : ℤ} (h : zpt a = zpt b) : a = b := by
  have := congrArg (fun w : (zd 1).NonSink => w.1 0) h
  exact this

theorem zpt_surj (w : (zd 1).NonSink) : w = zpt (w.1 0) := by
  apply Subtype.ext
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  rfl

theorem zlift_apply (f : ℤ → ℤ) (k : ℤ) : zlift f (zpt k) = f k := rfl

theorem zlift_eq (σ : (zd 1).Sandpile) : zlift (fun k => σ (zpt k)) = σ := by
  funext w
  show σ (zpt (w.1 0)) = σ w
  rw [← zpt_surj w]

theorem zlift_add (f g : ℤ → ℤ) : zlift (f + g) = zlift f + zlift g := rfl

theorem zdeg_eq (w : (zd 1).NonSink) : ((zd 1).deg w : ℤ) = 2 := rfl

/-- The number of edges from `zpt a` to `zpt b` in `zd 1`. -/
theorem zadj_zpt (a b : ℤ) :
    ((zd 1).adj (zpt a) (zpt b) : ℤ) = (if b = a + 1 then 1 else 0) + (if b = a - 1 then 1 else 0) := by
  rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple 1)]
  have h : (zd 1).Adj (zpt a) (zpt b) ↔ (b = a + 1 ∨ b = a - 1) := by
    rw [zd_adj_iff]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zpt_apply]
    rw [abs_eq (by norm_num)]
    omega
  by_cases hA : (zd 1).Adj (zpt a) (zpt b)
  · rw [if_pos hA]
    have := h.1 hA
    push_cast
    split_ifs <;> omega
  · rw [if_neg hA]
    have : ¬ (b = a + 1 ∨ b = a - 1) := fun h' => hA (h.2 h')
    push_cast
    split_ifs <;> omega

/-- The height change `zδ a`: one grain at the site `a`. -/
def zδ (a : ℤ) : ℤ → ℤ := fun b => if b = a then 1 else 0

/-- The heights after toppling the site `a`. -/
def zT (a : ℤ) (f : ℤ → ℤ) : ℤ → ℤ := fun b =>
  f b + (if b = a + 1 then 1 else 0) + (if b = a - 1 then 1 else 0) - if b = a then 2 else 0

theorem zpt_eq_iff {a b : ℤ} : zpt a = zpt b ↔ a = b := ⟨zpt_inj, fun h => h ▸ rfl⟩

theorem topple_zlift (f : ℤ → ℤ) (a : ℤ) : (zd 1).topple (zlift f) (zpt a) = zlift (zT a f) := by
  funext w
  rw [zpt_surj w]
  generalize w.1 0 = b
  rw [topple_apply, zlift_apply, zadj_zpt, zdeg_eq]
  simp only [zT, zpt_eq_iff, zlift_apply]
  split_ifs <;> omega

/-! ### The sweep -/

/-- The sites `v, v+1, …, v+k-1`, as a toppling sequence. -/
def sw : ℤ → ℕ → List (zd 1).NonSink
  | _, 0 => []
  | v, k + 1 => zpt v :: sw (v + 1) k

/-- A sweep from the site `v` over `k` sites of height `1` (the book: topple `v, v+1, …, y-1` with `y = v + k` the nearest
zero): it is legal, and moves the extra grain from `v` to `v-1` and the zero from `v+k` to `v+k-1`. -/
theorem sweep (k : ℕ) : ∀ (v : ℤ) (f : ℤ → ℤ), (∀ i : ℕ, i < k → f (v + i) = 1) →
    (zd 1).IsLegal (zlift (f + zδ v)) (sw v k) ∧
      (zd 1).toppleList (zlift (f + zδ v)) (sw v k) =
        zlift (f + zδ (v - 1) + zδ (v + k) - zδ (v + k - 1)) := by
  induction k with
  | zero =>
    intro v f _
    refine ⟨trivial, ?_⟩
    simp only [sw, toppleList_nil, Nat.cast_zero, add_zero]
    congr 1
    funext b
    simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega
  | succ k ih =>
    intro v f hf
    have h0 : f v = 1 := by simpa using hf 0 (by omega)
    have hT : zT v (f + zδ v) = (f + zδ (v - 1) - zδ v) + zδ (v + 1) := by
      funext b
      simp only [zT, Pi.add_apply, Pi.sub_apply, zδ]
      split_ifs <;> omega
    have hf' : ∀ i : ℕ, i < k → (f + zδ (v - 1) - zδ v) (v + 1 + i) = 1 := by
      intro i hi
      have := hf (i + 1) (by omega)
      rw [show v + ((i + 1 : ℕ) : ℤ) = v + 1 + i by push_cast; ring] at this
      simp only [Pi.add_apply, Pi.sub_apply, zδ]
      split_ifs <;> omega
    obtain ⟨hl, hr⟩ := ih (v + 1) (f + zδ (v - 1) - zδ v) hf'
    refine ⟨?_, ?_⟩
    · rw [sw, isLegal_cons, topple_zlift, hT]
      refine ⟨?_, hl⟩
      show ((zd 1).deg (zpt v) : ℤ) ≤ (f + zδ v) v
      rw [zdeg_eq]
      simp only [Pi.add_apply, zδ]
      split_ifs <;> omega
    · rw [sw, toppleList_cons, topple_zlift, hT, hr]
      congr 1
      funext b
      simp only [Pi.add_apply, Pi.sub_apply, zδ]
      push_cast
      split_ifs <;> omega

/-! ### Moving the extra grain to the left -/

/-- Heights `0` or `1` only. -/
def Zero01 (f : ℤ → ℤ) : Prop := ∀ k, f k = 0 ∨ f k = 1

/-- Heights `0` or `1` only, and zeros unbounded in both directions. -/
def ZGood (f : ℤ → ℤ) : Prop :=
  Zero01 f ∧ (∀ N, ∃ k, N ≤ k ∧ f k = 0) ∧ (∀ N, ∃ k, k ≤ N ∧ f k = 0)

theorem stable_zlift {g : ℤ → ℤ} (hg : Zero01 g) : (zd 1).IsStable (zlift g) := by
  intro w
  have := hg (w.1 0)
  show g (w.1 0) < ((zd 1).deg w : ℤ)
  rw [zdeg_eq]
  omega

/-- `chapter-sandpile.tex` (65beea4) line 1294: "If `σ(v)=0`, then the result is stable": the extra grain lands on a
zero, nothing to topple. -/
theorem stop_grain (f : ℤ → ℤ) (v x y : ℤ) (hf : Zero01 f) (hxv : x ≤ v) (hvy : v ≤ y) (h0 : f v = 0) :
    ∃ l, (zd 1).IsLegal (zlift (f + zδ v)) l ∧ ∃ g, Zero01 g ∧ (∀ w, w < x ∨ y < w → g w = f w) ∧
      (zd 1).toppleList (zlift (f + zδ v)) l = zlift g := by
  refine ⟨[], trivial, f + zδ v, ?_, ?_, rfl⟩
  · intro k
    have := hf k
    simp only [Pi.add_apply, zδ]
    by_cases hk : k = v
    · subst hk; simp [h0]
    · simp [hk, this]
  · intro w hw
    have : w ≠ v := by omega
    simp [zδ, this]

/-- `chapter-sandpile.tex` (65beea4) lines 1295-1312: the repeated sweeps. Let `x < v < y` with `f x = 0` and `f = 1`
strictly between `x` and `y`, and add one grain at `v`. Topple `v, v+1, …, y-1` (`sweep`): the sandpile is
`f + δ_{v-1} + δ_y - δ_{y-1}`, the extra grain has moved to `v-1` and the zero on its right from `y` to `y-1`. While the
extra grain is to the right of `x`, repeat with both endpoints decreased by one. After `v-x-1` repetitions (here `n`, with
`v = x + n + 1`) the extra grain reaches the zero at `x`, and the sandpile is `f + δ_x + δ_y - δ_{x+y-v}`. Induction on
the number `n` of repetitions; every sweep is legal. -/
theorem sweeps (n : ℕ) : ∀ (f : ℤ → ℤ) (x v y : ℤ), x + n + 1 = v → v < y → f x = 0 →
    (∀ w, x < w → w < y → f w = 1) →
    ∃ l, (zd 1).IsLegal (zlift (f + zδ v)) l ∧
      (zd 1).toppleList (zlift (f + zδ v)) l = zlift (f + zδ x + zδ y - zδ (x + y - v)) := by
  induction n with
  | zero =>
    intro f x v y hxv hvy hx hmid
    -- the first sweep `v, …, y-1`: the extra grain moves to `v - 1 = x`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, y = v + k := ⟨(y - v).toNat, by omega⟩
    obtain ⟨hl, hr⟩ := sweep k v f (fun i hi => hmid _ (by push_cast at hxv; omega) (by omega))
    refine ⟨sw v k, hl, ?_⟩
    rw [hr]
    congr 1
    funext b
    simp only [Pi.add_apply, Pi.sub_apply, zδ]
    push_cast at hxv
    split_ifs <;> omega
  | succ m ih =>
    intro f x v y hxv hvy hx hmid
    -- one sweep `v, …, y-1`: `f + δ_{v-1} + δ_y - δ_{y-1}`, then the repetition from `v - 1` with zero at `y - 1`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, y = v + k := ⟨(y - v).toNat, by omega⟩
    obtain ⟨hl, hr⟩ := sweep k v f (fun i hi => hmid _ (by push_cast at hxv; omega) (by omega))
    have hrw : f + zδ (v - 1) + zδ (v + k) - zδ (v + k - 1) = (f + zδ y - zδ (y - 1)) + zδ (v - 1) := by
      rw [← hk]
      funext b
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hx' : (f + zδ y - zδ (y - 1)) x = 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, zδ]
      push_cast at hxv
      split_ifs <;> omega
    have hmid' : ∀ w, x < w → w < y - 1 → (f + zδ y - zδ (y - 1)) w = 1 := by
      intro w h1 h2
      have hw := hmid w h1 (by omega)
      simp only [Pi.add_apply, Pi.sub_apply, zδ]
      split_ifs <;> omega
    obtain ⟨l', hl', hres⟩ :=
      ih (f + zδ y - zδ (y - 1)) x (v - 1) (y - 1) (by push_cast at hxv; omega) (by omega) hx' hmid'
    refine ⟨sw v k ++ l', ?_, ?_⟩
    · rw [isLegal_append]
      exact ⟨hl, by rw [hr, hrw]; exact hl'⟩
    · rw [toppleList_append, hr, hrw, hres]
      congr 1
      funext b
      simp only [Pi.add_apply, Pi.sub_apply, zδ]
      split_ifs <;> omega

/-- `chapter-sandpile.tex` (65beea4) lines 1312-1313: the sandpile `f + δ_x + δ_y - δ_{x+y-v}` takes only the values `0`
and `1` (`f x = f y = 0`, and `x < x + y - v < y` where `f = 1`), so it is stable (`stable_zlift`). -/
theorem zero01_sweeps (f : ℤ → ℤ) (x v y : ℤ) (hf : Zero01 f) (hxv : x < v) (hvy : v < y) (hx : f x = 0)
    (hy : f y = 0) (hmid : ∀ w, x < w → w < y → f w = 1) : Zero01 (f + zδ x + zδ y - zδ (x + y - v)) := by
  intro b
  have hm := hmid (x + y - v) (by omega) (by omega)
  rcases eq_or_ne b x with rfl | hbx
  · simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega
  rcases eq_or_ne b y with rfl | hby
  · simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega
  rcases eq_or_ne b (x + y - v) with rfl | hbz
  · simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega
  have hb := hf b
  simp only [Pi.add_apply, Pi.sub_apply, zδ]
  split_ifs <;> omega

/-- `chapter-sandpile.tex` (65beea4) lines 1313-1314: the sandpile `f + δ_x + δ_y - δ_{x+y-v}` differs from `f` only on
`[x, y]`. -/
theorem sweeps_eq_outside (f : ℤ → ℤ) (x v y : ℤ) (hxv : x < v) (hvy : v < y) :
    ∀ w, w < x ∨ y < w → (f + zδ x + zδ y - zδ (x + y - v)) w = f w := by
  intro w hw
  simp only [Pi.add_apply, Pi.sub_apply, zδ]
  split_ifs <;> omega

/-- `chapter-sandpile.tex` (65beea4) lines 1294-1315: one extra grain at `v` on a good sandpile stabilizes by a legal
sequence to a good sandpile. If `f v = 0` the result is stable (`stop_grain`, line 1294). Otherwise let `x < v < y` be the
nearest zeros of `f` on the two sides of `v`, so that `f = 1` strictly between them; the repeated sweeps (`sweeps`, with
`v - x - 1` repetitions) end at `f + δ_x + δ_y - δ_{x+y-v}`, which takes only the values `0` and `1`
(`zero01_sweeps`) and differs from `f` only on `[x, y]` (`sweeps_eq_outside`); in particular its zeros are still
unbounded in both directions (lines 1314-1315). -/
theorem one_grain (f : ℤ → ℤ) (hf : ZGood f) (v : ℤ) :
    ∃ l, (zd 1).IsLegal (zlift (f + zδ v)) l ∧ ∃ g, ZGood g ∧ (zd 1).toppleList (zlift (f + zδ v)) l = zlift g := by
  obtain ⟨hf01, hR, hL⟩ := hf
  -- lines 1314-1315: a `0/1` sandpile equal to `f` outside a bounded interval has zeros unbounded in both directions
  have hgood : ∀ g : ℤ → ℤ, Zero01 g → ∀ x y : ℤ, (∀ w, w < x ∨ y < w → g w = f w) → ZGood g := by
    intro g hg x y hgf
    refine ⟨hg, fun N => ?_, fun N => ?_⟩
    · obtain ⟨k, hk, hk0⟩ := hR (max N (y + 1))
      exact ⟨k, le_trans (le_max_left _ _) hk, by
        rw [hgf k (Or.inr (by have := le_max_right N (y + 1); omega))]; exact hk0⟩
    · obtain ⟨k, hk, hk0⟩ := hL (min N (x - 1))
      exact ⟨k, le_trans hk (min_le_left _ _), by
        rw [hgf k (Or.inl (by have := min_le_right N (x - 1); omega))]; exact hk0⟩
  by_cases hv : f v = 0
  · -- line 1294: if `σ(v) = 0`, the result is stable
    obtain ⟨l, hl, g, hg, hgf, hres⟩ := stop_grain f v v v hf01 le_rfl le_rfl hv
    exact ⟨l, hl, g, hgood g hg v v hgf, hres⟩
  have hv1 : f v = 1 := (hf01 v).resolve_left hv
  classical
  -- lines 1295-1296: the nearest zero `y` on the right of `v`
  have hexR : ∃ n : ℕ, f (v + n) = 0 := by
    obtain ⟨k, hk, hk0⟩ := hR v
    exact ⟨(k - v).toNat, by rw [show v + ((k - v).toNat : ℤ) = k by omega]; exact hk0⟩
  obtain ⟨n0, hn0, hminR⟩ : ∃ n0 : ℕ, f (v + n0) = 0 ∧ ∀ m < n0, ¬ f (v + m) = 0 :=
    ⟨Nat.find hexR, Nat.find_spec hexR, fun m hm => Nat.find_min hexR hm⟩
  -- the nearest zero `x` on the left of `v`
  have hexL : ∃ n : ℕ, f (v - n) = 0 := by
    obtain ⟨k, hk, hk0⟩ := hL v
    exact ⟨(v - k).toNat, by rw [show v - ((v - k).toNat : ℤ) = k by omega]; exact hk0⟩
  obtain ⟨m0, hm0, hminL⟩ : ∃ m0 : ℕ, f (v - m0) = 0 ∧ ∀ m < m0, ¬ f (v - m) = 0 :=
    ⟨Nat.find hexL, Nat.find_spec hexL, fun m hm => Nat.find_min hexL hm⟩
  have hn0pos : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with h | h
    · rw [h] at hn0
      simp only [Nat.cast_zero, add_zero] at hn0
      exact absurd hn0 hv
    · exact h
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h] at hm0
      simp only [Nat.cast_zero, sub_zero] at hm0
      exact absurd hm0 hv
    · exact h
  -- `f = 1` strictly between `x = v - m0` and `y = v + n0`
  have hmid : ∀ w, v - m0 < w → w < v + n0 → f w = 1 := by
    intro w h1 h2
    rcases lt_trichotomy w v with hw | hw | hw
    · have := hminL (v - w).toNat (by omega)
      rw [show v - ((v - w).toNat : ℤ) = w by omega] at this
      exact (hf01 w).resolve_left this
    · rw [hw]
      exact hv1
    · have := hminR (w - v).toNat (by omega)
      rw [show v + ((w - v).toNat : ℤ) = w by omega] at this
      exact (hf01 w).resolve_left this
  obtain ⟨l, hl, hres⟩ := sweeps (m0 - 1) f (v - m0) v (v + n0) (by omega) (by omega) hm0 hmid
  exact ⟨l, hl, _, hgood _ (zero01_sweeps f (v - m0) v (v + n0) hf01 (by omega) (by omega) hm0 hn0 hmid)
    (v - m0) (v + n0) (sweeps_eq_outside f (v - m0) v (v + n0) (by omega) (by omega)), hres⟩

/-! ### Adding finitely many grains -/

theorem add_grains (n : ℕ) : ∀ (g : ℤ → ℤ) (s : Finset ℤ), (∀ k, 0 ≤ g k) → (∀ k, g k ≠ 0 → k ∈ s) →
    ∑ k ∈ s, (g k).toNat = n → ∀ f, ZGood f →
    ∃ l, (zd 1).IsLegal (zlift (f + g)) l ∧ (zd 1).IsStable ((zd 1).toppleList (zlift (f + g)) l) := by
  induction n with
  | zero =>
    intro g s hg hs hsum f hf
    have hg0 : g = 0 := by
      funext k
      show g k = 0
      by_contra hk
      have h1 := Finset.sum_eq_zero_iff.1 hsum k (hs k hk)
      have := hg k
      omega
    subst hg0
    refine ⟨[], trivial, ?_⟩
    rw [toppleList_nil, add_zero]
    exact stable_zlift hf.1
  | succ n ih =>
    intro g s hg hs hsum f hf
    have hex : ∃ v ∈ s, 0 < g v := by
      by_contra hcon
      have : ∑ k ∈ s, (g k).toNat = 0 :=
        Finset.sum_eq_zero fun k hk => by
          by_contra h
          exact hcon ⟨k, hk, by omega⟩
      omega
    obtain ⟨v, hvs, hgv⟩ := hex
    obtain ⟨l₁, hl₁, f', hf', hres⟩ := one_grain f hf v
    obtain ⟨g', hg'def⟩ : ∃ g' : ℤ → ℤ, g' = g - zδ v := ⟨_, rfl⟩
    have hgk : ∀ k, g' k = g k - if k = v then 1 else 0 := by intro k; rw [hg'def]; rfl
    have hg' : ∀ k, 0 ≤ g' k := by
      intro k
      rw [hgk]
      have := hg k
      split_ifs with h
      · subst h; omega
      · omega
    have hs' : ∀ k, g' k ≠ 0 → k ∈ s := by
      intro k hk
      apply hs
      intro h
      apply hk
      rw [hgk]
      split_ifs with h'
      · subst h'; omega
      · omega
    have hsum' : ∑ k ∈ s, (g' k).toNat = n := by
      have h1 := Finset.add_sum_erase s (fun k => (g k).toNat) hvs
      have h2 := Finset.add_sum_erase s (fun k => (g' k).toNat) hvs
      have h3 : ∑ k ∈ s.erase v, (g' k).toNat = ∑ k ∈ s.erase v, (g k).toNat :=
        Finset.sum_congr rfl fun k hk => by
          have : k ≠ v := Finset.ne_of_mem_erase hk
          rw [hgk, if_neg this]; simp
      have h4 : g' v = g v - 1 := by rw [hgk, if_pos rfl]
      omega
    obtain ⟨l₂, hl₂, hst⟩ := ih g' s hg' hs' hsum' f' hf'
    have hsplit : f + g = (f + zδ v) + g' := by
      funext k
      simp only [Pi.add_apply]
      rw [hgk]
      simp only [zδ]
      ring
    have hβ : 0 ≤ zlift g' := fun w => hg' _
    have e1 : (zd 1).toppleList (zlift (f + zδ v) + zlift g') l₁ = zlift (f' + g') := by
      rw [toppleList_add, hres, zlift_add]
    refine ⟨l₁ ++ l₂, ?_, ?_⟩
    · rw [hsplit, zlift_add, isLegal_append, e1]
      exact ⟨isLegal_add_of_nonneg _ _ _ hβ _ hl₁, hl₂⟩
    · rw [hsplit, zlift_add, toppleList_append, e1]
      exact hst

/-! ### Periodic sandpiles -/

/-- `chapter-sandpile.tex` (65beea4) line 1291: a periodic `0/1` height function with a zero has zeros unbounded in both
directions. FILL (the book states it): iterate the period from one zero in both directions. -/
theorem zgood_of_periodic (f : ℤ → ℤ) (p : ℕ) (hp : 0 < p) (hper : ∀ k, f (k + p) = f k) (h01 : Zero01 f)
    (hz : ∃ k, f k = 0) : ZGood f := by
  obtain ⟨k0, hk0⟩ := hz
  have hup : ∀ N : ℕ, f (k0 + ((p * N : ℕ) : ℤ)) = 0 := by
    intro N
    induction N with
    | zero => simpa using hk0
    | succ N ih =>
      rw [show k0 + ((p * (N + 1) : ℕ) : ℤ) = k0 + ((p * N : ℕ) : ℤ) + p by push_cast; ring, hper, ih]
  have hdown : ∀ N : ℕ, f (k0 - ((p * N : ℕ) : ℤ)) = 0 := by
    intro N
    induction N with
    | zero => simpa using hk0
    | succ N ih =>
      have := hper (k0 - ((p * (N + 1) : ℕ) : ℤ))
      rw [show k0 - ((p * (N + 1) : ℕ) : ℤ) + p = k0 - ((p * N : ℕ) : ℤ) by push_cast; ring] at this
      rw [← this]
      exact ih
  have key : ∀ N' : ℕ, N' ≤ p * N' := fun N' => Nat.le_mul_of_pos_left N' hp
  refine ⟨h01, ?_, ?_⟩
  · intro N
    refine ⟨k0 + ((p * (N - k0).toNat : ℕ) : ℤ), ?_, hup _⟩
    have := key (N - k0).toNat
    generalize p * (N - k0).toNat = m at this ⊢
    omega
  · intro N
    refine ⟨k0 - ((p * (k0 - N).toNat : ℕ) : ℤ), ?_, hdown _⟩
    have := key (k0 - N).toNat
    generalize p * (k0 - N).toNat = m at this ⊢
    omega

/-- `E.zero-one-robust` (`chapter-sandpile.tex` line 1284): a periodic `0/1` sandpile on `ℤ` that is not identically `1` is
robust. -/
theorem zd_one_periodic_robust (σ : (zd 1).Sandpile)
    (hper : ∃ p : ℕ, 0 < p ∧ ∀ x : (zd 1).NonSink, σ ⟨x.1 + fun _ => (p : ℤ), x.2⟩ = σ x)
    (h01 : ∀ x, σ x = 0 ∨ σ x = 1) (hn : ¬ ∀ x, σ x = 1) : (zd 1).IsRobust σ := by
  obtain ⟨p, hp, hper⟩ := hper
  obtain ⟨x, hx⟩ := not_forall.1 hn
  have hx0 : σ x = 0 := (h01 x).resolve_right hx
  have hgood : ZGood (fun k => σ (zpt k)) := by
    refine zgood_of_periodic _ p hp (fun k => hper (zpt k)) (fun k => h01 _) ⟨x.1 0, ?_⟩
    show σ (zpt (x.1 0)) = 0
    rw [← zpt_surj x]
    exact hx0
  intro ξ hξ hfin
  have e : σ + ξ = zlift ((fun k => σ (zpt k)) + fun k => ξ (zpt k)) := by
    rw [zlift_add, zlift_eq, zlift_eq]
  rw [e]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∀ k, ξ (zpt k) ≠ 0 → k ∈ s := by
    have : {k : ℤ | ξ (zpt k) ≠ 0}.Finite :=
      Set.Finite.preimage (f := zpt) (fun a _ b _ h => zpt_inj h) hfin
    exact ⟨this.toFinset, fun k hk => this.mem_toFinset.2 hk⟩
  obtain ⟨l, hl, hst⟩ := add_grains _ (fun k => ξ (zpt k)) s (fun k => hξ (zpt k)) hs rfl _ hgood
  exact ⟨l, hl, hst⟩

end LaplacianGrowth
