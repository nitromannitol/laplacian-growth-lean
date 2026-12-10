import LaplacianGrowth.Sandpile.Bootstrap
import LaplacianGrowth.Lattice.Properties

/-!
# Deterministic facts on bootstrap percolation (`l.lemma:large-deviation-bp`)

`chapter-sandpile.tex`, lines 2183-2300. Monotonicity of `BootstrapInfected`, transport along injective adjacency preserving
maps (layers of dimension one lower, reflections), growth of an infected cube by one layer, and the chain of layers that grows
a corner cube to the whole box.
-/

namespace LaplacianGrowth

section BI

variable {d : ℕ}

theorem BI_mono_A {B A A' : Set (Fin d → ℤ)} (h : ∀ y ∈ B, y ∈ A → y ∈ A') {x : Fin d → ℤ}
    (hx : BootstrapInfected d B A x) : BootstrapInfected d B A' x := by
  induction hx with
  | init hB hA => exact .init hB (h _ hB hA)
  | step S hB hc hS _ ih => exact .step S hB hc hS ih

theorem BI_mono_B {B B' A : Set (Fin d → ℤ)} (h : B ⊆ B') {x : Fin d → ℤ}
    (hx : BootstrapInfected d B A x) : BootstrapInfected d B' A x := by
  induction hx with
  | init hB hA => exact .init (h hB) hA
  | step S hB hc hS _ ih => exact .step S (h hB) hc hS ih

/-- Transport of infection along an injective adjacency preserving map `φ : ℤ^e → ℤ^d`, with `d - e` extra infected
neighbours supplied at every site. -/
theorem BI_transport {e : ℕ} (φ : (Fin e → ℤ) → (Fin d → ℤ)) (hinj : Function.Injective φ)
    (hadj : ∀ y y', (zd e).Adj y y' → (zd d).Adj (φ y) (φ y'))
    {B' : Set (Fin e → ℤ)} {B A : Set (Fin d → ℤ)} (hB : ∀ y ∈ B', φ y ∈ B)
    (hQ : ∀ y ∈ B', ∃ Q : Finset (Fin d → ℤ), d ≤ e + Q.card ∧ (∀ q ∈ Q, (zd d).Adj (φ y) q) ∧
      (∀ q ∈ Q, BootstrapInfected d B A q) ∧ (∀ q ∈ Q, ∀ y', φ y' ≠ q))
    {y : Fin e → ℤ} (h : BootstrapInfected e B' (φ ⁻¹' A) y) : BootstrapInfected d B A (φ y) := by
  induction h with
  | init hy hyA => exact .init (hB _ hy) hyA
  | step S hy hc hS hinf ih =>
    rename_i y
    obtain ⟨Q, hQc, hQadj, hQinf, hQnot⟩ := hQ y hy
    classical
    have hdisj : Disjoint (S.image φ) Q := by
      rw [Finset.disjoint_left]
      intro q hq hqQ
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.1 hq
      exact hQnot _ hqQ y' rfl
    refine .step (S.image φ ∪ Q) (hB _ hy) ?_ ?_ ?_
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
      omega
    · intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hq
        exact hadj y y' (hS y' hy')
      · exact hQadj q hq
    · intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hq
        exact ih y' hy'
      · exact hQinf q hq

theorem mem_bpBox {s : Fin d → ℕ} {x : Fin d → ℤ} : x ∈ bpBox s ↔ ∀ j, 1 ≤ x j ∧ x j ≤ (s j : ℤ) := Iff.rfl

end BI

/-! ### Reflections -/

section Refl

variable {d : ℕ}

/-- The reflection of `ℤ^d` in the coordinates `r`, mapping the box `bpBox m` to itself. -/
def refl (m : Fin d → ℕ) (r : Fin d → Bool) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun j => if r j then (m j : ℤ) + 1 - x j else x j

theorem refl_refl (m : Fin d → ℕ) (r : Fin d → Bool) (x : Fin d → ℤ) : refl m r (refl m r x) = x := by
  funext j
  unfold refl
  by_cases h : r j <;> simp [h]

theorem refl_injective (m : Fin d → ℕ) (r : Fin d → Bool) : Function.Injective (refl m r) :=
  Function.LeftInverse.injective (refl_refl m r)

theorem refl_mem {m s : Fin d → ℕ} (hs : ∀ j, s j ≤ m j) (r : Fin d → Bool) {x : Fin d → ℤ} (hx : x ∈ bpBox s) :
    refl m r x ∈ bpBox m := by
  intro j
  have h1 := hx j
  have h2 : (s j : ℤ) ≤ m j := by exact_mod_cast hs j
  unfold refl
  by_cases h : r j <;> simp only [h, if_true, Bool.false_eq_true, if_false] <;> omega

theorem refl_adj (m : Fin d → ℕ) (r : Fin d → Bool) {x y : Fin d → ℤ} (h : (zd d).Adj x y) :
    (zd d).Adj (refl m r x) (refl m r y) := by
  rw [zd_adj_iff] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold refl
  by_cases hj : r j
  · simp only [hj, if_true]
    rw [show (m j : ℤ) + 1 - x j - ((m j : ℤ) + 1 - y j) = -(x j - y j) by ring, abs_neg]
  · simp [hj]

/-- Spanning of a box for the reflected configuration gives spanning for the original configuration. -/
theorem sp_refl (m : Fin d → ℕ) (r : Fin d → Bool) (ω : (Fin d → ℤ) → Bool)
    (h : IsInternallySpanned d (bpBox m) {x | ω (refl m r x) = true}) :
    IsInternallySpanned d (bpBox m) {x | ω x = true} := by
  intro x hx
  have := BI_transport (e := d) (refl m r) (refl_injective m r) (fun y y' hy => refl_adj m r hy)
    (B' := bpBox m) (B := bpBox m) (A := {x | ω x = true}) (fun y hy => refl_mem (fun _ => le_rfl) r hy)
    (fun y _ => ⟨∅, by simp, by simp, by simp, by simp⟩) (h (refl m r x) (refl_mem (fun _ => le_rfl) r hx))
  rwa [refl_refl] at this

end Refl

/-! ### Layers -/

section Layers

variable {e : ℕ}

/-- The point of `ℤ^{e+1}` with coordinate `t` in position `i` and the other coordinates `y`. -/
def ins (i : Fin (e + 1)) (t : ℤ) (y : Fin e → ℤ) : Fin (e + 1) → ℤ := Fin.insertNth i t y

theorem ins_same (i : Fin (e + 1)) (t : ℤ) (y : Fin e → ℤ) : ins i t y i = t := Fin.insertNth_apply_same (α := fun _ => ℤ) i t y

theorem ins_succAbove (i : Fin (e + 1)) (t : ℤ) (y : Fin e → ℤ) (j : Fin e) : ins i t y (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℤ) i t y j

theorem ins_injective (i : Fin (e + 1)) (t : ℤ) : Function.Injective (ins i t) := by
  intro y y' h
  funext j
  have := congrFun h (i.succAbove j)
  rwa [ins_succAbove, ins_succAbove] at this

theorem ins_ne (i : Fin (e + 1)) {t t' : ℤ} (h : t ≠ t') (y y' : Fin e → ℤ) : ins i t y ≠ ins i t' y' := by
  intro hh
  have := congrFun hh i
  rw [ins_same, ins_same] at this
  exact h this

theorem ins_eta (i : Fin (e + 1)) (x : Fin (e + 1) → ℤ) : x = ins i (x i) (fun j => x (i.succAbove j)) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j', rfl⟩
  · rw [ins_same]
  · rw [ins_succAbove]

theorem adj_ins (i : Fin (e + 1)) (t : ℤ) {y y' : Fin e → ℤ} (h : (zd e).Adj y y') :
    (zd (e + 1)).Adj (ins i t y) (ins i t y') := by
  rw [zd_adj_iff] at h ⊢
  rw [Fin.sum_univ_succAbove _ i]
  simp only [ins_same, ins_succAbove, sub_self, abs_zero, zero_add]
  exact h

theorem adj_ins_inner (i : Fin (e + 1)) (t : ℤ) (y : Fin e → ℤ) :
    (zd (e + 1)).Adj (ins i (t + 1) y) (ins i t y) := by
  rw [zd_adj_iff, Fin.sum_univ_succAbove _ i]
  simp [ins_same, ins_succAbove]

theorem ins_mem {m : Fin (e + 1) → ℕ} {i : Fin (e + 1)} {t : ℤ} {y : Fin e → ℤ} :
    ins i t y ∈ bpBox m ↔ (1 ≤ t ∧ t ≤ (m i : ℤ)) ∧ y ∈ bpBox (fun j => m (i.succAbove j)) := by
  rw [mem_bpBox, Fin.forall_iff_succAbove i]
  simp only [ins_same, ins_succAbove]
  rfl

/-- Growth of an infected corner cube by one layer in the coordinate `i`. -/
theorem grow (m s : Fin (e + 1) → ℕ) (i : Fin (e + 1)) (hs1 : ∀ j, 1 ≤ s j) (hsm : ∀ j, s j ≤ m j)
    (hi : s i < m i) (A : Set (Fin (e + 1) → ℤ))
    (hG : ∀ x ∈ bpBox s, BootstrapInfected (e + 1) (bpBox m) A x)
    (hL : IsInternallySpanned e (bpBox fun j => s (i.succAbove j)) {y | ins i ((s i : ℤ) + 1) y ∈ A}) :
    ∀ x ∈ bpBox (Function.update s i (s i + 1)), BootstrapInfected (e + 1) (bpBox m) A x := by
  intro x hx
  by_cases hxi : x i ≤ (s i : ℤ)
  · refine hG x fun j => ?_
    have h := hx j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self] at h
      exact ⟨h.1, hxi⟩
    · simpa [Function.update_of_ne hj] using h
  · have hxi' : x i = (s i : ℤ) + 1 := by
      have h := (hx i).2
      simp only [Function.update_self] at h
      push_cast at h
      omega
    set y : Fin e → ℤ := fun j => x (i.succAbove j) with hy
    have hxy : x = ins i ((s i : ℤ) + 1) y := by
      rw [← hxi']
      exact ins_eta i x
    have hyB : y ∈ bpBox fun j => s (i.succAbove j) := by
      intro j
      have h := hx (i.succAbove j)
      rw [Function.update_of_ne (Fin.succAbove_ne i j)] at h
      exact h
    rw [hxy]
    refine BI_transport (e := e) (ins i ((s i : ℤ) + 1)) (ins_injective i _) (fun y y' h => adj_ins i _ h)
      (B' := bpBox fun j => s (i.succAbove j)) (B := bpBox m) (A := A) ?_ ?_ (hL y hyB)
    · intro y hy
      rw [ins_mem]
      refine ⟨⟨by omega, ?_⟩, fun j => ?_⟩
      · exact_mod_cast hi
      · have h := hy j
        have h2 : (s (i.succAbove j) : ℤ) ≤ m (i.succAbove j) := by exact_mod_cast hsm _
        exact ⟨h.1, le_trans h.2 h2⟩
    · intro y hy
      refine ⟨{ins i (s i : ℤ) y}, by simp, ?_, ?_, ?_⟩
      · intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        exact adj_ins_inner i _ y
      · intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        refine hG _ ?_
        rw [ins_mem]
        exact ⟨⟨by exact_mod_cast hs1 i, le_rfl⟩, hy⟩
      · intro q hq y'
        rw [Finset.mem_singleton] at hq
        subst hq
        exact fun h => ins_ne i (by omega) y' y h

/-- The layer of the corner cube of sides `s` in the coordinate `i`: the infection state of the sites `x_i = s_i + 1`. -/
def specLayer (s : Fin (e + 1) → ℕ) (i : Fin (e + 1)) (ω : (Fin (e + 1) → ℤ) → Bool) : Prop :=
  IsInternallySpanned e (bpBox fun j => s (i.succAbove j)) {y | ω (ins i ((s i : ℤ) + 1) y) = true}

/-- The sides after extending the first `t` coordinates of the cube of side `k` to `k + 1`. -/
def skN (k t : ℕ) : Fin (e + 1) → ℕ := fun j => if j.val < t then k + 1 else k

/-- The sides after extending the first `t` coordinates from `n` to `m j`. -/
def seN (n : ℕ) (m : Fin (e + 1) → ℕ) (t : ℕ) : Fin (e + 1) → ℕ := fun j => if j.val < t then m j else n

/-- One row of the chain (part of `chain`): if the cube of side `k ≥ 1` is infected inside `bpBox m` (all sides of
`m` at least `k + 1`) and its layers `specLayer (skN k t) t` are internally spanned, extending the coordinates one at a
time infects the cube of side `k + 1`. -/
theorem chain_row (m : Fin (e + 1) → ℕ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : ∀ j, k + 1 ≤ m j)
    (ω : (Fin (e + 1) → ℤ) → Bool) (hlayk : ∀ i : Fin (e + 1), specLayer (skN k i.val) i ω) :
    (∀ x ∈ bpBox (fun _ => k), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x) →
      ∀ x ∈ bpBox (fun _ => k + 1), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x := by
  intro hG0
  have key : ∀ t, t ≤ e + 1 → ∀ x ∈ bpBox (skN k t),
      BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x := by
    intro t
    induction t with
    | zero =>
      intro _
      have : skN (e := e) k 0 = fun _ => k := by
        funext j
        simp [skN]
      rw [this]
      exact hG0
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin (e + 1), i.val = t := ⟨⟨t, by omega⟩, rfl⟩
      have hupd : Function.update (skN (e := e) k t) i (skN k t i + 1) = skN k (t + 1) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [skN, hi]
        · have hv : j.val ≠ t := fun h => hj (Fin.ext (h.trans hi.symm))
          simp only [Function.update_of_ne hj, skN]
          split_ifs <;> omega
      have := grow m (skN k t) i (fun j => by unfold skN; split_ifs <;> omega)
        (fun j => by have := hkm j; unfold skN; split_ifs <;> omega)
        (by have hsk : skN (e := e) k t i = k := by simp [skN, hi]
            have := hkm i
            omega) {x | ω x = true} ih
        (by have hl := hlayk i
            rw [hi] at hl
            exact hl)
      rw [hupd] at this
      exact this
  have hfull : skN (e := e) k (e + 1) = fun _ => k + 1 := by
    funext j
    simp only [skN]
    rw [if_pos j.isLt]
  have := key (e + 1) le_rfl
  rwa [hfull] at this

/-- The chain of layers growing the corner cube of side `m0` to the box `bpBox m`. -/
theorem chain (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hm0 : 1 ≤ m0) (hmn : m0 ≤ n) (hm : ∀ j, m j = n ∨ m j = n + 1)
    (ω : (Fin (e + 1) → ℤ) → Bool)
    (hcube : ∀ x ∈ bpBox (fun _ => m0), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x)
    (hlay : ∀ k, m0 ≤ k → k < n → ∀ i : Fin (e + 1), specLayer (skN k i.val) i ω)
    (hext : ∀ i : Fin (e + 1), m i = n + 1 → specLayer (seN n m i.val) i ω) :
    IsInternallySpanned (e + 1) (bpBox m) {x | ω x = true} := by
  have hmj : ∀ j, n ≤ m j := fun j => by rcases hm j with h | h <;> omega
  -- one row of layers
  have row : ∀ k, m0 ≤ k → k < n → (∀ x ∈ bpBox (fun _ => k), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x) →
      ∀ x ∈ bpBox (fun _ => k + 1), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x :=
    fun k hk1 hk2 => chain_row m k (by omega) (fun j => by have := hmj j; omega) ω (hlay k hk1 hk2)
  have hrows : ∀ k, m0 ≤ k → k ≤ n →
      ∀ x ∈ bpBox (fun _ => k), BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact hcube
    | succ k hk ih =>
      intro hkn
      exact row k hk (by omega) (ih (by omega))
  have hext' : ∀ t, t ≤ e + 1 → ∀ x ∈ bpBox (seN n m t),
      BootstrapInfected (e + 1) (bpBox m) {x | ω x = true} x := by
    intro t
    induction t with
    | zero =>
      intro _
      have : seN (e := e) n m 0 = fun _ => n := by
        funext j
        simp [seN]
      rw [this]
      exact hrows n hmn le_rfl
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i : Fin (e + 1), i.val = t := ⟨⟨t, by omega⟩, rfl⟩
      by_cases hmi : m i = n + 1
      · have hupd : Function.update (seN (e := e) n m t) i (seN n m t i + 1) = seN n m (t + 1) := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [seN, hi, hmi]
          · have hv : j.val ≠ t := fun h => hj (Fin.ext (h.trans hi.symm))
            simp only [Function.update_of_ne hj, seN]
            split_ifs <;> omega
        have := grow m (seN n m t) i (fun j => by have := hmj j; unfold seN; split_ifs <;> omega)
          (fun j => by have := hmj j; unfold seN; split_ifs <;> omega)
          (by have hsk : seN (e := e) n m t i = n := by simp [seN, hi]
              omega) {x | ω x = true} ih
          (by have hl := hext i hmi
              rw [hi] at hl
              exact hl)
        rw [hupd] at this
        exact this
      · have hmi' : m i = n := by rcases hm i with h | h <;> omega
        have heq : seN (e := e) n m (t + 1) = seN n m t := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [seN, hi, hmi']
          · have hv : j.val ≠ t := fun h => hj (Fin.ext (h.trans hi.symm))
            simp only [seN]
            split_ifs <;> omega
        rw [heq]
        exact ih
  have hfin : seN (e := e) n m (e + 1) = m := by
    funext j
    simp only [seN]
    rw [if_pos j.isLt]
  intro x hx
  have := hext' (e + 1) le_rfl
  rw [hfin] at this
  exact this x hx

end Layers

end LaplacianGrowth
