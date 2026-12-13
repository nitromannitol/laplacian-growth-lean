import LaplacianGrowth.Sandpile.IidExploding
import LaplacianGrowth.Sandpile.GrowthCubic
import LaplacianGrowth.Sandpile.Bootstrap

/-!
# Layers of a growing box on `ℤ^{n+1}` (`p.higherd-exploding`, first step)

`chapter-sandpile.tex` at 65beea4, lines 2333-2354 (the layers 2333-2342, the step adding one layer 2344-2354).
A box `A = ∏ [lo j, hi j]` of sites each toppled once is enlarged by a layer `L`
(one coordinate fixed one step beyond the box). Every site of `L` has a neighbour in `A`. If `L`, identified with a box
of `ℤ^n` by deleting the fixed coordinate (`Fin.succAbove`), is internally spanned under bootstrap percolation of
threshold `n` from the infected set `{ω}`, then the sites of `A ∪ L` can be toppled once each: a site with a neighbour in `A`
and `n` infected neighbours in `L` has `n + 1` neighbours already toppled.
-/

namespace LaplacianGrowth

open Digraph

section Layers

variable {n : ℕ}

/-- The vertex of `zd (n+1)` at the point `x`. -/
def liftP (x : Fin (n + 1) → ℤ) : (zd (n + 1)).NonSink := ⟨x, by show 2 * (n + 1) ≠ 0; omega⟩

theorem liftP_injective : Function.Injective (liftP (n := n)) := fun _ _ h => congrArg Subtype.val h

/-- The points `A` of `ℤ^{n+1}` are each toppled once by some legal list from the heights `σ`. -/
def GoodP (σ : (Fin (n + 1) → ℤ) → ℤ) (A : Finset (Fin (n + 1) → ℤ)) : Prop :=
  GoodSet (zd (n + 1)) (zdSandpile σ) (A.image liftP)

theorem goodP_empty (σ : (Fin (n + 1) → ℤ) → ℤ) : GoodP σ ∅ := by
  simpa [GoodP] using goodSet_empty (zd (n + 1)) (zdSandpile σ)

theorem goodP_insert {σ : (Fin (n + 1) → ℤ) → ℤ} {A : Finset (Fin (n + 1) → ℤ)} (hA : GoodP σ A) (x : Fin (n + 1) → ℤ)
    (h : x ∈ A ∨ 2 * ((n : ℤ) + 1) ≤ σ x + ∑ y ∈ A, ((zd (n + 1)).adj y x : ℤ)) : GoodP σ (insert x A) := by
  unfold GoodP at *
  rw [Finset.image_insert]
  refine goodSet_insert (zd (n + 1)) _ _ hA (liftP x) ?_
  rcases h with h | h
  · exact Or.inl (Finset.mem_image_of_mem _ h)
  · right
    rw [Finset.sum_image (fun a _ b _ hab => liftP_injective hab)]
    have h4 : (((zd (n + 1)).deg (liftP x).1 : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) := by
      show ((2 * (n + 1) : ℕ) : ℤ) = _
      push_cast
      ring
    show (((zd (n + 1)).deg (liftP x).1 : ℕ) : ℤ) ≤ σ x + _
    rw [h4]
    exact h

theorem goodP_of_forall {σ : (Fin (n + 1) → ℤ) → ℤ} (B : Finset (Fin (n + 1) → ℤ))
    (h : ∀ x ∈ B, 2 * ((n : ℤ) + 1) ≤ σ x) : GoodP σ B := by
  induction B using Finset.induction_on with
  | empty => exact goodP_empty σ
  | insert a B ha ih =>
    refine goodP_insert (ih fun x hx => h x (Finset.mem_insert_of_mem hx)) a (Or.inr ?_)
    have h1 := h a (Finset.mem_insert_self a B)
    have h2 : (0 : ℤ) ≤ ∑ y ∈ B, ((zd (n + 1)).adj y a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith

theorem sum_adj_ge {A T : Finset (Fin (n + 1) → ℤ)} (hT : T ⊆ A) (x : Fin (n + 1) → ℤ)
    (h : ∀ y ∈ T, (zd (n + 1)).adj y x = 1) : (T.card : ℤ) ≤ ∑ y ∈ A, ((zd (n + 1)).adj y x : ℤ) := by
  have := Finset.sum_le_sum_of_subset_of_nonneg hT (f := fun y => (((zd (n + 1)).adj y x : ℕ) : ℤ))
    (fun y _ _ => by positivity)
  rw [Finset.sum_congr rfl (fun y hy => by rw [h y hy])] at this
  simpa using this

/-! ### Boxes and layers -/

/-- The box `∏ [lo j, hi j]` of `ℤ^{n+1}`. -/
noncomputable def bx (lo hi : Fin (n + 1) → ℤ) : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)

theorem mem_bx {lo hi : Fin (n + 1) → ℤ} {x : Fin (n + 1) → ℤ} : x ∈ bx lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
  simp [bx, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Identification of a point of `ℤ^n` with a point of the layer `{x i = c}`: the remaining coordinates are shifted so that
`1` corresponds to `lo`. -/
def psi (i : Fin (n + 1)) (c : ℤ) (lo : Fin (n + 1) → ℤ) (y : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.insertNth i c (fun t => lo (i.succAbove t) + y t - 1)

@[simp] theorem psi_same (i : Fin (n + 1)) (c : ℤ) (lo : Fin (n + 1) → ℤ) (y : Fin n → ℤ) : psi i c lo y i = c := by
  simp [psi]

@[simp] theorem psi_succAbove (i : Fin (n + 1)) (c : ℤ) (lo : Fin (n + 1) → ℤ) (y : Fin n → ℤ) (t : Fin n) :
    psi i c lo y (i.succAbove t) = lo (i.succAbove t) + y t - 1 := by
  simp [psi]

theorem psi_injective (i : Fin (n + 1)) (c : ℤ) (lo : Fin (n + 1) → ℤ) : Function.Injective (psi i c lo) := by
  intro y y' h
  funext t
  have := congrFun h (i.succAbove t)
  simp only [psi_succAbove] at this
  omega

theorem mem_layer {lo hi : Fin (n + 1) → ℤ} {i : Fin (n + 1)} {c : ℤ} {x : Fin (n + 1) → ℤ} :
    x ∈ bx (Function.update lo i c) (Function.update hi i c) ↔
      x i = c ∧ ∀ t, lo (i.succAbove t) ≤ x (i.succAbove t) ∧ x (i.succAbove t) ≤ hi (i.succAbove t) := by
  rw [mem_bx, Fin.forall_iff_succAbove i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne i _)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    exact ⟨le_antisymm h2 h1, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨⟨h1.ge, h1.le⟩, h⟩

theorem psi_mem_layer {lo hi : Fin (n + 1) → ℤ} {i : Fin (n + 1)} {c : ℤ} {m : Fin n → ℕ}
    (hm : ∀ t, (m t : ℤ) = hi (i.succAbove t) - lo (i.succAbove t) + 1) {y : Fin n → ℤ} (hy : y ∈ bpBox m) :
    psi i c lo y ∈ bx (Function.update lo i c) (Function.update hi i c) := by
  rw [mem_layer]
  refine ⟨psi_same _ _ _ _, fun t => ?_⟩
  have := hy t
  have := hm t
  simp only [psi_succAbove]
  constructor <;> omega

theorem layer_eq_psi {lo hi : Fin (n + 1) → ℤ} {i : Fin (n + 1)} {c : ℤ} {m : Fin n → ℕ}
    (hm : ∀ t, (m t : ℤ) = hi (i.succAbove t) - lo (i.succAbove t) + 1)
    {x : Fin (n + 1) → ℤ} (hx : x ∈ bx (Function.update lo i c) (Function.update hi i c)) :
    ∃ y ∈ bpBox m, psi i c lo y = x := by
  rw [mem_layer] at hx
  refine ⟨fun t => x (i.succAbove t) - lo (i.succAbove t) + 1, fun t => ?_, ?_⟩
  · have := hx.2 t
    have := hm t
    dsimp only
    constructor <;> omega
  · funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨t, rfl⟩
    · simp [hx.1]
    · simp only [psi_succAbove]
      ring

theorem adj_psi {lo : Fin (n + 1) → ℤ} {i : Fin (n + 1)} {c : ℤ} {y y' : Fin n → ℤ} (h : (zd n).Adj y y') :
    (zd (n + 1)).Adj (psi i c lo y) (psi i c lo y') := by
  rw [zd_adj_iff] at h ⊢
  rw [Fin.sum_univ_succAbove _ i]
  simp only [psi_same, psi_succAbove, sub_self, abs_zero, zero_add]
  rw [← h]
  exact Finset.sum_congr rfl fun t _ => by congr 1; ring

/-- Every site of the layer has a neighbour in the box. -/
theorem layer_nbr {lo hi : Fin (n + 1) → ℤ} (hle : ∀ j, lo j ≤ hi j) {i : Fin (n + 1)} {c : ℤ}
    (hc : c = lo i - 1 ∨ c = hi i + 1) {x : Fin (n + 1) → ℤ}
    (hx : x ∈ bx (Function.update lo i c) (Function.update hi i c)) :
    ∃ z ∈ bx lo hi, (zd (n + 1)).Adj z x ∧ z i ≠ c := by
  have hx' := mem_bx.1 hx
  obtain ⟨t0, ht0, ht0', ht0c⟩ : ∃ t0, |x i - t0| = 1 ∧ (lo i ≤ t0 ∧ t0 ≤ hi i) ∧ t0 ≠ c := by
    have hxi : x i = c := by
      have := hx' i
      simp only [Function.update_self] at this
      omega
    rcases hc with hc | hc
    · refine ⟨lo i, ?_, ⟨le_refl _, hle i⟩, by omega⟩
      rw [hxi, hc]
      simp
    · refine ⟨hi i, ?_, ⟨hle i, le_refl _⟩, by omega⟩
      rw [hxi, hc]
      simp
  refine ⟨Function.update x i t0, ?_, ?_, ?_⟩
  · rw [mem_bx]
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact ht0'
    · rw [Function.update_of_ne hj]
      have := hx' j
      simp only [Function.update_of_ne hj] at this
      exact this
  · exact (zd_isSymmetric _ _ _).1 (adj_update x i t0 ht0)
  · rw [Function.update_self]
    exact ht0c

theorem bootstrapInfected_mem {B A : Set (Fin n → ℤ)} {y : Fin n → ℤ} (h : BootstrapInfected n B A y) : y ∈ B := by
  cases h with
  | init hB _ => exact hB
  | step _ hB _ _ _ => exact hB

/-- Abstract form of the layer step: `ψ` identifies the set `B` of `ℤ^n` with the layer `L`, every site of `L` has a
neighbour in `A` outside `L`, sites of `L` carry at least `n + 1` grains, and infected ones at least `2n + 1`. -/
theorem layer_good_abs {σ : (Fin (n + 1) → ℤ) → ℤ} {A L : Finset (Fin (n + 1) → ℤ)}
    {ψ : (Fin n → ℤ) → (Fin (n + 1) → ℤ)} (hψinj : Function.Injective ψ)
    (hψadj : ∀ y y', (zd n).Adj y y' → (zd (n + 1)).Adj (ψ y) (ψ y')) (B : Set (Fin n → ℤ))
    (hBL : ∀ y ∈ B, ψ y ∈ L) (hLB : ∀ x ∈ L, ∃ y ∈ B, ψ y = x)
    (hnbr : ∀ x ∈ L, ∃ z ∈ A, (zd (n + 1)).Adj z x ∧ z ∉ L) (hσ : ∀ x ∈ L, (n : ℤ) + 1 ≤ σ x)
    (hspan : IsInternallySpanned n B {y | 2 * (n : ℤ) + 1 ≤ σ (ψ y)}) (hA : GoodP σ A) : GoodP σ (A ∪ L) := by
  have key : ∀ y, BootstrapInfected n B {y | 2 * (n : ℤ) + 1 ≤ σ (ψ y)} y → ∀ G, GoodP σ G → A ⊆ G →
      G ⊆ A ∪ L → ∃ G', GoodP σ G' ∧ A ⊆ G' ∧ insert (ψ y) G ⊆ G' ∧ G' ⊆ A ∪ L := by
    intro y hy
    induction hy with
    | init hB hinf =>
      rename_i y
      intro G hG hAG hGL
      obtain ⟨z, hzA, hzadj, -⟩ := hnbr _ (hBL y hB)
      refine ⟨insert (ψ y) G, ?_, fun a ha => Finset.mem_insert_of_mem (hAG ha), subset_rfl, ?_⟩
      · refine goodP_insert hG (ψ y) (Or.inr ?_)
        have h1 := sum_adj_ge (A := G) (T := {z}) (by simpa using hAG hzA) (ψ y)
          (by simpa using zd_adj_eq_one hzadj)
        have h2 : 2 * (n : ℤ) + 1 ≤ σ (ψ y) := hinf
        simp only [Finset.card_singleton, Nat.cast_one] at h1
        linarith
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact Finset.mem_union_right _ (hBL y hB)
        · exact hGL ha
    | step S hB hcard hSadj hSinf ih =>
      rename_i y
      intro G hG hAG hGL
      have chain : ∀ S' : Finset (Fin n → ℤ), S' ⊆ S → ∀ G, GoodP σ G → A ⊆ G → G ⊆ A ∪ L →
          ∃ G', GoodP σ G' ∧ A ⊆ G' ∧ G ∪ S'.image ψ ⊆ G' ∧ G' ⊆ A ∪ L := by
        intro S' 
        induction S' using Finset.induction_on with
        | empty =>
          intro _ G hG hAG hGL
          exact ⟨G, hG, hAG, by simp, hGL⟩
        | insert a S' ha ih' =>
          intro hsub G hG hAG hGL
          obtain ⟨G1, hG1, hAG1, hs1, hL1⟩ := ih' (fun x hx => hsub (Finset.mem_insert_of_mem hx)) G hG hAG hGL
          obtain ⟨G2, hG2, hAG2, hs2, hL2⟩ := ih a (hsub (Finset.mem_insert_self a S')) G1 hG1 hAG1 hL1
          refine ⟨G2, hG2, hAG2, ?_, hL2⟩
          intro x hx
          rw [Finset.mem_union, Finset.image_insert] at hx
          rcases hx with hx | hx
          · exact hs2 (Finset.mem_insert_of_mem (hs1 (Finset.mem_union_left _ hx)))
          · rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hs2 (Finset.mem_insert_self _ _)
            · exact hs2 (Finset.mem_insert_of_mem (hs1 (Finset.mem_union_right _ hx)))
      obtain ⟨G', hG', hAG', hsG', hLG'⟩ := chain S subset_rfl G hG hAG hGL
      obtain ⟨z, hzA, hzadj, hzL⟩ := hnbr _ (hBL y hB)
      have hzS : z ∉ S.image ψ := by
        intro hz
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
        exact hzL (hBL s (bootstrapInfected_mem (hSinf s hs)))
      refine ⟨insert (ψ y) G', ?_, fun a ha => Finset.mem_insert_of_mem (hAG' ha),
        fun a ha => ?_, ?_⟩
      · refine goodP_insert hG' (ψ y) (Or.inr ?_)
        have hT : insert z (S.image ψ) ⊆ G' := by
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact hAG' hzA
          · exact hsG' (Finset.mem_union_right _ ha)
        have h1 := sum_adj_ge (A := G') (T := insert z (S.image ψ)) hT (ψ y) (by
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact zd_adj_eq_one hzadj
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
            exact zd_adj_eq_one ((zd_isSymmetric _ _ _).1 (hψadj y s (hSadj s hs))))
        rw [Finset.card_insert_of_notMem hzS, Finset.card_image_of_injective _ hψinj] at h1
        have h2 := hσ (ψ y) (hBL y hB)
        have h3 : (n : ℤ) ≤ S.card := by exact_mod_cast hcard
        push_cast at h1
        linarith
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsG' (Finset.mem_union_left _ ha))
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact Finset.mem_union_right _ (hBL y hB)
        · exact hLG' ha
  have fin : ∀ F : Finset (Fin (n + 1) → ℤ), F ⊆ L → ∃ G, GoodP σ G ∧ A ∪ F ⊆ G ∧ G ⊆ A ∪ L := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨A, hA, by simp, Finset.subset_union_left⟩
    | insert a F ha ih =>
      intro hsub
      obtain ⟨G, hG, hAF, hGL⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      obtain ⟨y, hyB, rfl⟩ := hLB a (hsub (Finset.mem_insert_self a F))
      obtain ⟨G', hG', -, hs, hL'⟩ := key y (hspan y hyB) G hG (fun x hx => hAF (Finset.mem_union_left _ hx)) hGL
      refine ⟨G', hG', fun x hx => ?_, hL'⟩
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hs (Finset.mem_insert_of_mem (hAF (Finset.mem_union_left _ hx)))
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hs (Finset.mem_insert_self _ _)
        · exact hs (Finset.mem_insert_of_mem (hAF (Finset.mem_union_right _ hx)))
  obtain ⟨G, hG, hAL, hGL⟩ := fin L subset_rfl
  rw [Finset.Subset.antisymm hGL hAL] at hG
  exact hG

theorem bootstrapInfected_congr {B A A' : Set (Fin n → ℤ)} (h : ∀ y ∈ B, y ∈ A ↔ y ∈ A') {y : Fin n → ℤ}
    (hy : BootstrapInfected n B A y) : BootstrapInfected n B A' y := by
  induction hy with
  | init hB hA => exact BootstrapInfected.init hB ((h _ hB).1 hA)
  | step S hB hcard hS _ ih => exact BootstrapInfected.step S hB hcard hS ih

/-- Adding a layer to a box of `ℤ^{n+1}` whose sites are toppled once each (`chapter-sandpile.tex` lines 2333-2354: the
layers 2333-2342, the step adding one layer 2344-2354). The heights of the layer are `η ≥ n + 1`, and the infected sites
of the layer (`η ≥ 2n + 1`) span it. -/
theorem layer_good {σ η : (Fin (n + 1) → ℤ) → ℤ} {lo hi : Fin (n + 1) → ℤ} (hle : ∀ j, lo j ≤ hi j)
    {i : Fin (n + 1)} {c : ℤ} (hc : c = lo i - 1 ∨ c = hi i + 1) {m : Fin n → ℕ}
    (hm : ∀ t, (m t : ℤ) = hi (i.succAbove t) - lo (i.succAbove t) + 1)
    (hση : ∀ x ∈ bx (Function.update lo i c) (Function.update hi i c), σ x = η x)
    (hη : ∀ x ∈ bx (Function.update lo i c) (Function.update hi i c), (n : ℤ) + 1 ≤ η x)
    (hspan : IsInternallySpanned n (bpBox m) {y | 2 * (n : ℤ) + 1 ≤ η (psi i c lo y)})
    (hA : GoodP σ (bx lo hi)) :
    GoodP σ (bx lo hi ∪ bx (Function.update lo i c) (Function.update hi i c)) := by
  refine layer_good_abs (psi_injective i c lo) (fun y y' h => adj_psi h) (bpBox m)
    (fun y hy => psi_mem_layer hm hy) (fun x hx => layer_eq_psi hm hx) (fun x hx => ?_)
    (fun x hx => by rw [hση x hx]; exact hη x hx) (fun y hy => ?_) hA
  · obtain ⟨z, hz, hzadj, hzi⟩ := layer_nbr hle hc hx
    refine ⟨z, hz, hzadj, fun hzL => hzi ?_⟩
    exact (mem_layer.1 hzL).1
  · refine bootstrapInfected_congr (fun y hy => ?_) (hspan y hy)
    have := hση _ (psi_mem_layer hm hy)
    simp only [Set.mem_setOf_eq, this]

end Layers

end LaplacianGrowth
