import LaplacianGrowth.Sandpile.HigherdLayers

/-!
# The growing cubes of `p.higherd-exploding` and the deterministic criterion

`chapter-sandpile.tex` at 65beea4, lines 2326-2375. `J_N = [-⌊(N-1)/2⌋, ⌊N/2⌋]` has `N` points, and `J_{N+1}` adds one point above (`N`
odd) or below (`N` even). The box `boxF N i` of `ℤ^{n+1}` has sides `J_{N+1}` in the first `i` coordinates and `J_N` in the
others; `boxF N (i+1)` is `boxF N i` plus a layer, and `boxF N (n+1) = boxF (N+1) 0`. If all these layers (`N ≥ K`) are
internally spanned by the sites with `η = 2n+1`, then, with `d = n+1` extra grains on `boxF K 0`, every `boxF N i` can be
toppled once site by site, and `η` is explosive.
-/

namespace LaplacianGrowth

open Digraph

section Boxes

variable {n : ℕ}

/-- Lower end of the box `boxF N i` in coordinate `j`. -/
def loF (N i : ℕ) (j : Fin (n + 1)) : ℤ := -(((if (j : ℕ) < i then N else N - 1) / 2 : ℕ) : ℤ)

/-- Upper end of the box `boxF N i` in coordinate `j`. -/
def hiF (N i : ℕ) (j : Fin (n + 1)) : ℤ := (((if (j : ℕ) < i then N + 1 else N) / 2 : ℕ) : ℤ)

/-- The coordinate of the layer added to `boxF N i` in the direction `i`. -/
def cF (N : ℕ) (i : Fin (n + 1)) : ℤ := if N % 2 = 1 then hiF N i i + 1 else loF N i i - 1

/-- The side lengths of the layer added to `boxF N i`, as a box of `ℤ^n`. -/
def mF (N : ℕ) (i : Fin (n + 1)) : Fin n → ℕ := fun t => N + if ((i.succAbove t : Fin (n + 1)) : ℕ) < i then 1 else 0

theorem mF_cases (N : ℕ) (i : Fin (n + 1)) (t : Fin n) : mF N i t = N ∨ mF N i t = N + 1 := by
  unfold mF
  split_ifs <;> simp

theorem loF_le_hiF (N i : ℕ) (j : Fin (n + 1)) : loF N i j ≤ hiF N i j := by
  unfold loF hiF
  split_ifs <;> omega

theorem mF_eq (N : ℕ) (hN : 1 ≤ N) (i : Fin (n + 1)) (t : Fin n) :
    ((mF N i t : ℕ) : ℤ) = hiF N i (i.succAbove t) - loF N i (i.succAbove t) + 1 := by
  unfold mF loF hiF
  split_ifs <;> omega

theorem loF_mono (K N i : ℕ) (hKN : K ≤ N) (hK : 1 ≤ K) (j : Fin (n + 1)) : loF N i j ≤ loF K 0 j := by
  unfold loF
  split_ifs <;> omega

theorem hiF_mono (K N i : ℕ) (hKN : K ≤ N) (j : Fin (n + 1)) : hiF K 0 j ≤ hiF N i j := by
  unfold hiF
  split_ifs <;> omega

theorem step_odd (N : ℕ) (hN : N % 2 = 1) (i : Fin (n + 1)) :
    loF (n := n) N ((i : ℕ) + 1) = loF N i ∧ hiF (n := n) N ((i : ℕ) + 1) = Function.update (hiF N i) i (hiF N i i + 1) := by
  constructor
  · funext j
    unfold loF
    by_cases hj : (j : ℕ) < i
    · have : (j : ℕ) < i + 1 := by omega
      simp [hj, this]
    · by_cases hj2 : (j : ℕ) = i
      · simp [hj2]
        omega
      · have : ¬ (j : ℕ) < i + 1 := by omega
        simp [hj, this]
  · funext j
    by_cases hj : j = i
    · subst hj
      simp [hiF]
      omega
    · rw [Function.update_of_ne hj]
      have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      unfold hiF
      by_cases h1 : (j : ℕ) < i
      · have : (j : ℕ) < i + 1 := by omega
        simp [h1, this]
      · have : ¬ (j : ℕ) < i + 1 := by omega
        simp [h1, this]

theorem step_even (N : ℕ) (hN : N % 2 = 0) (hN1 : 1 ≤ N) (i : Fin (n + 1)) :
    hiF (n := n) N ((i : ℕ) + 1) = hiF N i ∧ loF (n := n) N ((i : ℕ) + 1) = Function.update (loF N i) i (loF N i i - 1) := by
  constructor
  · funext j
    unfold hiF
    by_cases hj : (j : ℕ) < i
    · have : (j : ℕ) < i + 1 := by omega
      simp [hj, this]
    · by_cases hj2 : (j : ℕ) = i
      · simp [hj2]
        omega
      · have : ¬ (j : ℕ) < i + 1 := by omega
        simp [hj, this]
  · funext j
    by_cases hj : j = i
    · subst hj
      simp [loF]
      omega
    · rw [Function.update_of_ne hj]
      have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      unfold loF
      by_cases h1 : (j : ℕ) < i
      · have : (j : ℕ) < i + 1 := by omega
        simp [h1, this]
      · have : ¬ (j : ℕ) < i + 1 := by omega
        simp [h1, this]

theorem wrap (N : ℕ) (hN : 1 ≤ N) : loF (n := n) N (n + 1) = loF (N + 1) 0 ∧ hiF (n := n) N (n + 1) = hiF (N + 1) 0 := by
  constructor
  · funext j
    have : (j : ℕ) < n + 1 := j.2
    unfold loF
    simp only [this, if_true, not_lt_zero, if_false]
    omega
  · funext j
    have : (j : ℕ) < n + 1 := j.2
    unfold hiF
    simp only [this, if_true, not_lt_zero, if_false]

/-- A box together with a layer is a box. -/
theorem bx_union_layer {lo hi : Fin (n + 1) → ℤ} {i : Fin (n + 1)} {c : ℤ} (hab : lo i ≤ hi i)
    (hc : c = lo i - 1 ∨ c = hi i + 1) :
    bx lo hi ∪ bx (Function.update lo i c) (Function.update hi i c) =
      bx (Function.update lo i (min (lo i) c)) (Function.update hi i (max (hi i) c)) := by
  ext x
  rw [Finset.mem_union, mem_bx, mem_bx, mem_bx]
  exact box_union lo hi i c hab hc x

/-- The heights after adding `n + 1` grains on the cube `boxF K 0`. -/
noncomputable def sigF (η : (Fin (n + 1) → ℤ) → ℤ) (K : ℕ) (x : Fin (n + 1) → ℤ) : ℤ :=
  η x + if x ∈ bx (loF K 0) (hiF K 0) then (n : ℤ) + 1 else 0

theorem layer_outside (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) (i : Fin (n + 1)) (x : Fin (n + 1) → ℤ)
    (hx : x ∈ bx (Function.update (loF N (i : ℕ)) i (cF N i)) (Function.update (hiF N (i : ℕ)) i (cF N i))) :
    x ∉ bx (loF K 0) (hiF K 0) := by
  intro hxK
  have h1 := (mem_bx.1 hx) i
  simp only [Function.update_self] at h1
  have h2 := (mem_bx.1 hxK) i
  have h3 := loF_mono K N i hKN hK i
  have h4 := hiF_mono K N i hKN i
  unfold cF at h1
  split_ifs at h1 <;> omega

theorem sigF_layer (η : (Fin (n + 1) → ℤ) → ℤ) (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) (i : Fin (n + 1))
    (x : Fin (n + 1) → ℤ)
    (hx : x ∈ bx (Function.update (loF N (i : ℕ)) i (cF N i)) (Function.update (hiF N (i : ℕ)) i (cF N i))) :
    sigF η K x = η x := by
  unfold sigF
  rw [if_neg (layer_outside K N hK hKN i x hx)]
  simp

/-- The boxes `boxF N k`, `N ≥ K`, can be toppled once each (`chapter-sandpile.tex` lines 2333-2354, 2367-2374). -/
theorem boxes_good (η : (Fin (n + 1) → ℤ) → ℤ) (hlow : ∀ x, (n : ℤ) + 1 ≤ η x) (K : ℕ) (hK : 1 ≤ K)
    (hspan : ∀ N, K ≤ N → ∀ i : Fin (n + 1),
      IsInternallySpanned n (bpBox (mF N i)) {y | 2 * (n : ℤ) + 1 ≤ η (psi i (cF N i) (loF N (i : ℕ)) y)}) :
    ∀ N, K ≤ N → ∀ k, k ≤ n + 1 → GoodP (sigF η K) (bx (loF N k) (hiF N k)) := by
  have step : ∀ N, K ≤ N → ∀ k (hk : k < n + 1), GoodP (sigF η K) (bx (loF N k) (hiF N k)) →
      GoodP (sigF η K) (bx (loF N (k + 1)) (hiF N (k + 1))) := by
    intro N hKN k hk hG
    obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    have hN1 : 1 ≤ N := le_trans hK hKN
    have hL := sigF_layer η K N hK hKN i
    have hmeq := fun t => mF_eq N hN1 i t
    by_cases hN : N % 2 = 1
    · obtain ⟨h1, h2⟩ := step_odd N hN i
      have hc : cF N i = hiF N (i : ℕ) i + 1 := by simp [cF, hN]
      have := layer_good (σ := sigF η K) (η := η) (fun j => loF_le_hiF N i j) (i := i) (c := cF N i) (Or.inr hc)
        hmeq hL (fun x _ => hlow x) (hspan N hKN i) hG
      rw [bx_union_layer (loF_le_hiF N i i) (Or.inr hc), hc] at this
      rw [h1, h2]
      have hmin : min (loF N (i : ℕ) i) (hiF N (i : ℕ) i + 1) = loF N i i := by
        have := loF_le_hiF (n := n) N i i
        omega
      have hmax : max (hiF N (i : ℕ) i) (hiF N (i : ℕ) i + 1) = hiF N i i + 1 := by omega
      rw [hmin, hmax, Function.update_eq_self] at this
      exact this
    · have hN0 : N % 2 = 0 := by omega
      obtain ⟨h1, h2⟩ := step_even N hN0 hN1 i
      have hc : cF N i = loF N (i : ℕ) i - 1 := by simp [cF, hN]
      have := layer_good (σ := sigF η K) (η := η) (fun j => loF_le_hiF N i j) (i := i) (c := cF N i) (Or.inl hc)
        hmeq hL (fun x _ => hlow x) (hspan N hKN i) hG
      rw [bx_union_layer (loF_le_hiF N i i) (Or.inl hc), hc] at this
      rw [h1, h2]
      have hmin : min (loF N (i : ℕ) i) (loF N (i : ℕ) i - 1) = loF N i i - 1 := by omega
      have hmax : max (hiF N (i : ℕ) i) (loF N (i : ℕ) i - 1) = hiF N i i := by
        have := loF_le_hiF (n := n) N i i
        omega
      rw [hmin, hmax, Function.update_eq_self] at this
      exact this
  have inner : ∀ N, K ≤ N → GoodP (sigF η K) (bx (loF N 0) (hiF N 0)) →
      ∀ k, k ≤ n + 1 → GoodP (sigF η K) (bx (loF N k) (hiF N k)) := by
    intro N hKN h0 k
    induction k with
    | zero => intro _; exact h0
    | succ k ih => intro hk; exact step N hKN k (by omega) (ih (by omega))
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine inner K le_rfl ?_
    refine goodP_of_forall _ fun x hx => ?_
    have : sigF η K x = η x + ((n : ℤ) + 1) := by simp [sigF, hx]
    have := hlow x
    linarith
  | succ N hKN ih =>
    have := inner N hKN (ih 0 (by omega)) (n + 1) le_rfl
    intro k hk
    have hN1 : 1 ≤ N := le_trans hK hKN
    obtain ⟨w1, w2⟩ := wrap (n := n) N hN1
    rw [w1, w2] at this
    exact inner (N + 1) (by omega) this k hk

/-- Deterministic criterion: if `n + 1 ≤ η` and, from some `K` on, all layers are internally spanned by the sites with
`η ≥ 2n + 1`, then `η` is explosive on `ℤ^{n+1}`. -/
theorem isExplosive_of_layers (η : (Fin (n + 1) → ℤ) → ℤ) (hlow : ∀ x, (n : ℤ) + 1 ≤ η x) (K : ℕ) (hK : 1 ≤ K)
    (hspan : ∀ N, K ≤ N → ∀ i : Fin (n + 1),
      IsInternallySpanned n (bpBox (mF N i)) {y | 2 * (n : ℤ) + 1 ≤ η (psi i (cF N i) (loF N (i : ℕ)) y)}) :
    (zd (n + 1)).IsExplosive (zdSandpile η) := by
  have hall : ∀ v : Fin (n + 1) → ℤ, (zd (n + 1)).deg v ≠ 0 := fun v => by show 2 * (n + 1) ≠ 0; omega
  refine ⟨fun v => if v.1 ∈ bx (loF K 0) (hiF K 0) then (n : ℤ) + 1 else 0, ?_, ?_, ?_⟩
  · intro v
    simp only [Pi.zero_apply]
    split_ifs <;> positivity
  · refine ((bx (n := n) (loF K 0) (hiF K 0) : Set (Fin (n + 1) → ℤ)).toFinite.preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    rw [Function.mem_support] at hv
    simp only [Set.mem_preimage, Finset.mem_coe]
    by_contra h
    exact hv (by simp [h])
  · intro v
    have hts : (zd (n + 1)).toHeights (zdSandpile η + fun v => if v.1 ∈ bx (loF K 0) (hiF K 0) then (n : ℤ) + 1 else 0) =
        sigF η K := by
      funext x
      simp [toHeights, hall x, zdSandpile, sigF]
    rw [hts]
    obtain ⟨N, hKN, hvN⟩ : ∃ N, K ≤ N ∧ v ∈ bx (loF N 0) (hiF N 0) := by
      refine ⟨K + 2 * ∑ j, (v j).natAbs + 2, by omega, ?_⟩
      rw [mem_bx]
      intro j
      have hb : (v j).natAbs ≤ ∑ j, (v j).natAbs :=
        Finset.single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      unfold loF hiF
      simp only [not_lt_zero, if_false]
      constructor <;> omega
    obtain ⟨l, -, hset, hleg⟩ := boxes_good η hlow K hK hspan N hKN 0 (Nat.zero_le _)
    have hmem : liftP v ∈ l := by
      rw [← List.mem_toFinset, hset]
      exact Finset.mem_image_of_mem _ hvN
    obtain ⟨t, ht⟩ := zd_dominates_a (d := n + 1) (by omega) (sigF η K) l hleg
    refine ⟨t, ?_⟩
    have h1 := ht v
    have h2 : 0 < zdCnt l v := List.count_pos_iff.2 (List.mem_map.2 ⟨liftP v, hmem, rfl⟩)
    omega

end Boxes

end LaplacianGrowth
