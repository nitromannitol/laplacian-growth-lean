import LaplacianGrowth.Sandpile.Explosive
import LaplacianGrowth.Sandpile.Toppling
import LaplacianGrowth.Rotor.Recurrence

/-!
# Toppling infinitely often on Eulerian digraphs (`l.lemma:toppling-inf-often-criteria`)

`chapter-sandpile.tex`, lines 2131-2161. (a) If `σ` stabilizes then some vertex never topples: the first vertex to stop
toppling receives, after its last toppling, one grain along each in-edge, so it is unstable at the end. (b) If under the
parallel toppling procedure every vertex topples eventually, then all topple infinitely often: a vertex whose last
toppling time is minimal among the vertices that topple finitely often is again unstable at a later time.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### In-edges and the in-degree identity -/

/-- The edges of `G` ending at `v`. -/
abbrev InEdges (v : V) := {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v}

theorem eq_of_reaches_of_deg_eq_zero {v u : V} (hs : G.deg v = 0) (h : G.Reaches v u) : u = v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    obtain ⟨i, _⟩ := hbc
    have := i.2
    omega

/-- A locally finite Eulerian digraph has finitely many in-edges at each vertex (a vertex without out-edges can only
occur if it is the only vertex). -/
theorem finite_inEdges (hE : G.IsEulerianLF) (v : V) : Finite (InEdges G v) := by
  by_cases h : G.deg v = 0
  · haveI : IsEmpty (InEdges G v) := ⟨fun p => by
      obtain ⟨⟨u, i⟩, hu⟩ := p
      have := eq_of_reaches_of_deg_eq_zero G h (hE.1 v u)
      subst this
      have := i.2
      omega⟩
    infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [hE.2 v]; exact h)

theorem finite_support_adj {v : V} (hfin : Finite (InEdges G v)) :
    (Function.support fun w => G.adj w v).Finite := by
  have : (Function.support fun w => G.adj w v) ⊆ Set.range (fun p : InEdges G v => p.1.1) := by
    intro w hw
    have hne : G.adj w v ≠ 0 := hw
    unfold adj at hne
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨⟨w, i⟩, hi⟩, rfl⟩
  exact (Set.finite_range _).subset this

theorem finsum_adj_eq_card {v : V} (hfin : Finite (InEdges G v)) :
    ∑ᶠ w, G.adj w v = Nat.card (InEdges G v) := by
  haveI := Fintype.ofFinite (InEdges G v)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_image (fun p : InEdges G v => p.1.1) Finset.univ]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun p : InEdges G v => p.1.1) _ ?_]
  · refine Finset.sum_congr rfl fun w _ => ?_
    unfold adj
    refine (Finset.card_bij (fun i hi => (⟨⟨w, i⟩, (Finset.mem_filter.1 hi).2⟩ : InEdges G v)) ?_ ?_ ?_)
    · intro i hi
      simp
    · intro i _ j _ hij
      have := congrArg Subtype.val hij
      simpa using this
    · intro p hp
      obtain ⟨⟨u, i⟩, hu⟩ := p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      subst hp
      exact ⟨i, by simpa using hu, rfl⟩
  · intro w hw
    have hne : G.adj w v ≠ 0 := hw
    unfold adj at hne
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨⟨⟨w, i⟩, hi⟩, rfl⟩

/-- For `G` Eulerian, the in-degree `∑_w a_{wv}` is `deg v`. -/
theorem finsum_adj_eq_deg (hE : G.IsEulerianLF) (v : V) : ∑ᶠ w, G.adj w v = G.deg v := by
  rw [finsum_adj_eq_card G (finite_inEdges G hE v), hE.2 v]

theorem exists_finset_adj (hE : G.IsEulerianLF) (x : V) : ∃ F : Finset V, ∀ w, G.adj w x ≠ 0 → w ∈ F :=
  ⟨(finite_support_adj G (finite_inEdges G hE x)).toFinset, fun w hw => by simpa using hw⟩

theorem finsum_mul_adj_eq_sum {x : V} (F : Finset V) (hF : ∀ w, G.adj w x ≠ 0 → w ∈ F) (f : V → ℤ) :
    ∑ᶠ w, f w * (G.adj w x : ℤ) = ∑ w ∈ F, f w * (G.adj w x : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro w hw
  have : G.adj w x ≠ 0 := fun h => hw (by simp [h])
  exact hF w this

theorem sum_adj_finset_eq_deg (hE : G.IsEulerianLF) {x : V} (F : Finset V) (hF : ∀ w, G.adj w x ≠ 0 → w ∈ F) :
    ∑ w ∈ F, (G.adj w x : ℤ) = G.deg x := by
  have h := finsum_adj_eq_deg G hE x
  have h2 : ∑ᶠ w, ((G.adj w x : ℕ) : ℤ) * 1 = ∑ w ∈ F, ((G.adj w x : ℕ) : ℤ) * 1 := by
    have := finsum_mul_adj_eq_sum G F hF (fun _ => 1)
    simpa using this
  simp only [mul_one] at h2
  have h3 : ∑ᶠ w, ((G.adj w x : ℕ) : ℤ) = ((∑ᶠ w, G.adj w x : ℕ) : ℤ) := by
    rw [finsum_eq_sum_of_support_subset (s := F) _ ?_, finsum_eq_sum_of_support_subset (s := F) _ ?_]
    · push_cast; rfl
    · intro w hw
      exact hF w hw
    · intro w hw
      exact hF w (by simpa using hw)
  rw [← h2, h3, h]

/-! ### Part (a) -/

theorem exists_last_split {α : Type*} : ∀ l : List α, l ≠ [] →
    ∃ l₁ w l₂, l = l₁ ++ w :: l₂ ∧ w ∉ l₂ ∧ ∀ x ∈ l, x ≠ w → x ∈ l₂ := by
  classical
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    by_cases ha : a ∈ t
    · obtain ⟨t₁, w, t₂, ht, hw, hx⟩ := ih (List.ne_nil_of_mem ha)
      refine ⟨a :: t₁, w, t₂, by simp [ht], hw, ?_⟩
      intro x hxm hxw
      rcases List.mem_cons.1 hxm with rfl | hxt
      · exact hx _ ha hxw
      · exact hx x hxt hxw
    · refine ⟨[], a, t, rfl, ha, ?_⟩
      intro x hxm hxa
      rcases List.mem_cons.1 hxm with rfl | hxt
      · exact absurd rfl hxa
      · exact hxt

/-- `l.lemma:toppling-inf-often-criteria` (a). -/
theorem exists_vertex_never_topples [Nonempty V] (hE : G.IsEulerianLF) (σ : G.Sandpile) (l : List G.NonSink)
    (hl : G.IsLegal σ l) (hst : G.IsStable (G.toppleList σ l)) :
    ∃ v : V, ∀ hv : G.deg v ≠ 0, G.odometer l ⟨v, hv⟩ = 0 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ v, G.deg v ≠ 0 := fun v => (hcon v).1
  have hmem : ∀ x : G.NonSink, x ∈ l := by
    intro x
    obtain ⟨hv, hne⟩ := hcon x.1
    have h1 : l.count x ≠ 0 := hne
    exact List.count_pos_iff.1 (Nat.pos_of_ne_zero h1)
  have hfinV : Finite V := by
    have hsub : (Set.univ : Set V) ⊆ ((l.toFinset.image Subtype.val : Finset V) : Set V) := fun u _ => by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
      exact ⟨⟨u, hall u⟩, hmem ⟨u, hall u⟩, rfl⟩
    exact Set.finite_univ_iff.1 ((Finset.finite_toSet _).subset hsub)
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Fintype G.NonSink := Fintype.ofFinite _
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hlne : l ≠ [] := List.ne_nil_of_mem (hmem ⟨v₀, hall v₀⟩)
  obtain ⟨l₁, w, l₂, hsplit, hw₂, hall₂⟩ := exists_last_split l hlne
  subst hsplit
  rw [isLegal_append] at hl
  obtain ⟨-, hl'⟩ := hl
  rw [isLegal_cons] at hl'
  obtain ⟨hunst, -⟩ := hl'
  rw [toppleList_append, toppleList_cons] at hst
  have hfinal := toppleList_apply G (G.topple (G.toppleList σ l₁) w) l₂ Finset.univ
    (fun _ _ => Finset.mem_univ _) w
  rw [topple_apply] at hfinal
  have hcw : l₂.count w = 0 := List.count_eq_zero.2 hw₂
  have hdeg : (G.deg w : ℤ) = ∑ x : G.NonSink, (G.adj x w : ℤ) := by
    have h1 := finsum_adj_eq_deg G hE w.1
    have h2 : ((∑ᶠ u, G.adj u w.1 : ℕ) : ℤ) = ∑ u : V, (G.adj u w.1 : ℤ) := by
      rw [finsum_eq_sum_of_fintype]; push_cast; rfl
    rw [h1] at h2
    rw [h2]
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ (fun x => rfl)).symm
  have hsplitsum : ∑ x : G.NonSink, (G.adj x w : ℤ) =
      (G.adj w w : ℤ) + ∑ x ∈ Finset.univ.erase w, (G.adj x w : ℤ) :=
    (Finset.add_sum_erase Finset.univ (fun x : G.NonSink => (G.adj x w : ℤ)) (Finset.mem_univ w)).symm
  have hsplitsum2 : ∑ x : G.NonSink, (l₂.count x : ℤ) * G.adj x w =
      (l₂.count w : ℤ) * G.adj w w + ∑ x ∈ Finset.univ.erase w, (l₂.count x : ℤ) * G.adj x w :=
    (Finset.add_sum_erase Finset.univ (fun x : G.NonSink => (l₂.count x : ℤ) * G.adj x w)
      (Finset.mem_univ w)).symm
  have hge : ∑ x ∈ Finset.univ.erase w, (G.adj x w : ℤ) ≤
      ∑ x ∈ Finset.univ.erase w, (l₂.count x : ℤ) * G.adj x w := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hxw : x ≠ w := Finset.ne_of_mem_erase hx
    have h1 : 1 ≤ l₂.count x := List.count_pos_iff.2 (hall₂ x (hmem x) hxw)
    have h2 : (1 : ℤ) ≤ l₂.count x := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ G.adj x w := by positivity
    nlinarith
  have hw1 := hst w
  have hun : (G.deg w : ℤ) ≤ G.toppleList σ l₁ w := hunst
  simp only [hcw, if_true, Nat.cast_zero, zero_mul, sub_zero] at hfinal hsplitsum2
  have h0 : (0 : ℤ) ≤ ∑ x ∈ Finset.univ.erase w, (l₂.count x : ℤ) * G.adj x w :=
    Finset.sum_nonneg fun x _ => by positivity
  linarith

/-! ### Part (b) -/

omit [DecidableEq V] in
theorem unstableInd_eq_zero_or_one (σ : V → ℤ) (v : V) : G.unstableInd σ v = 0 ∨ G.unstableInd σ v = 1 := by
  unfold unstableInd
  split_ifs <;> simp

omit [DecidableEq V] in
theorem unstableInd_eq_one_iff (σ : V → ℤ) (v : V) :
    G.unstableInd σ v = 1 ↔ (0 < G.deg v ∧ (G.deg v : ℤ) ≤ σ v) := by
  unfold unstableInd
  split_ifs with h <;> simp [h]

/-- Whether `v` topples in round `s` of the parallel toppling procedure started from `σ₀`. -/
noncomputable def pInd (σ₀ : V → ℤ) (s : ℕ) (v : V) : ℕ := G.unstableInd (G.parallelSandpile σ₀ s) v

theorem odometer_succ (σ₀ : V → ℤ) (t : ℕ) (v : V) :
    G.parallelToppleOdometer σ₀ (t + 1) v = G.parallelToppleOdometer σ₀ t v + G.pInd σ₀ t v := rfl

theorem odometer_zero (σ₀ : V → ℤ) (v : V) : G.parallelToppleOdometer σ₀ 0 v = 0 := rfl

theorem odometer_mono (σ₀ : V → ℤ) (v : V) {s t : ℕ} (h : s ≤ t) :
    G.parallelToppleOdometer σ₀ s v ≤ G.parallelToppleOdometer σ₀ t v := by
  have : Monotone fun n => G.parallelToppleOdometer σ₀ n v :=
    monotone_nat_of_le_succ fun n => by rw [odometer_succ]; omega
  exact this h

/-- The heights of the parallel toppling process are `σ_t = σ₀ + u_t Δ` (here at one vertex `x`, where the sum over
the in-neighbours is a finite sum over `F`). -/
theorem parallelSandpile_eq (σ₀ : V → ℤ) (x : V) (F : Finset V) (hF : ∀ w, G.adj w x ≠ 0 → w ∈ F) (t : ℕ) :
    G.parallelSandpile σ₀ t x = σ₀ x + ∑ w ∈ F, (G.parallelToppleOdometer σ₀ t w : ℤ) * G.adj w x
      - (G.parallelToppleOdometer σ₀ t x : ℤ) * G.deg x := by
  induction t with
  | zero => simp [parallelSandpile, parallelToppleOdometer, parallelToppling]
  | succ t ih =>
    have e1 : G.parallelSandpile σ₀ (t + 1) x = G.parallelSandpile σ₀ t x
        + ∑ᶠ w, (G.pInd σ₀ t w : ℤ) * G.adj w x - (G.pInd σ₀ t x : ℤ) * G.deg x := rfl
    rw [e1, finsum_mul_adj_eq_sum G F hF (fun w => (G.pInd σ₀ t w : ℤ)), ih]
    simp only [odometer_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

theorem exists_pInd_of_odometer_pos (σ₀ : V → ℤ) (v : V) :
    ∀ t, 0 < G.parallelToppleOdometer σ₀ t v → ∃ s, G.pInd σ₀ s v = 1 := by
  intro t
  induction t with
  | zero => intro h; rw [odometer_zero] at h; omega
  | succ t ih =>
    intro h
    rw [odometer_succ] at h
    rcases unstableInd_eq_zero_or_one G (G.parallelSandpile σ₀ t) v with h0 | h1
    · exact ih (by have : G.pInd σ₀ t v = 0 := h0; omega)
    · exact ⟨t, h1⟩

/-- A vertex whose odometer stays bounded topples in only finitely many rounds. -/
theorem exists_forall_pInd_eq_zero (σ₀ : V → ℤ) (v : V) (k : ℕ)
    (hk : ∀ t, G.parallelToppleOdometer σ₀ t v ≤ k) : ∃ r, ∀ s ≥ r, G.pInd σ₀ s v = 0 := by
  by_contra h
  push Not at h
  have key : ∀ j : ℕ, ∃ t, j ≤ G.parallelToppleOdometer σ₀ t v := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs, hne⟩ := h t
      have h1 : G.pInd σ₀ s v = 1 := by
        rcases unstableInd_eq_zero_or_one G (G.parallelSandpile σ₀ s) v with h0 | h1
        · exact absurd h0 hne
        · exact h1
      have := odometer_mono G σ₀ v hs
      have h2 := odometer_succ G σ₀ s v
      exact ⟨s + 1, by omega⟩
  obtain ⟨t, ht⟩ := key (k + 1)
  have := hk t
  omega

/-- `l.lemma:toppling-inf-often-criteria` (b). -/
theorem forall_exists_odometer_gt (hE : G.IsEulerianLF) (σ₀ : V → ℤ)
    (hall : ∀ v, ∃ t, 0 < G.parallelToppleOdometer σ₀ t v) :
    ∀ v k, ∃ t, k < G.parallelToppleOdometer σ₀ t v := by
  classical
  intro v k
  by_contra hcon
  push Not at hcon
  have hex : ∃ r, ∃ w, ∀ s ≥ r, G.pInd σ₀ s w = 0 := by
    obtain ⟨r, hr⟩ := exists_forall_pInd_eq_zero G σ₀ v k hcon
    exact ⟨r, v, hr⟩
  obtain ⟨w₀, hw₀⟩ := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hw₀
    obtain ⟨t, ht⟩ := hall w₀
    obtain ⟨s, hs⟩ := exists_pInd_of_odometer_pos G σ₀ w₀ t ht
    have := hw₀ s (Nat.zero_le _)
    omega
  obtain ⟨t, htm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmin := Nat.find_min hex (show t < Nat.find hex by omega)
  push Not at hmin
  rw [htm] at hw₀
  -- every vertex topples at some round `≥ t`
  have hcov : ∀ w, ∃ s ≥ t, G.pInd σ₀ s w ≠ 0 := fun w => hmin w
  -- `w₀` topples exactly at round `t` among the rounds `≥ t`
  have hw₀t : G.pInd σ₀ t w₀ = 1 := by
    obtain ⟨s, hs, hne⟩ := hcov w₀
    have hst : s = t := by
      by_contra hne'
      exact hne (hw₀ s (by omega))
    subst hst
    rcases unstableInd_eq_zero_or_one G (G.parallelSandpile σ₀ s) w₀ with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hunst_t := (unstableInd_eq_one_iff G _ w₀).1 hw₀t
  obtain ⟨F, hF⟩ := exists_finset_adj G hE w₀
  choose s hs using hcov
  let S : ℕ := t + 1 + F.sup fun w => s w + 1
  have hS1 : t + 1 ≤ S := Nat.le_add_right _ _
  have hS2 : ∀ w ∈ F, s w + 1 ≤ S := fun w hw =>
    le_trans (Finset.le_sup (f := fun w => s w + 1) hw) (Nat.le_add_left _ _)
  have hone : ∀ w ∈ F, G.parallelToppleOdometer σ₀ t w + 1 ≤ G.parallelToppleOdometer σ₀ S w := by
    intro w hw
    have h1 : G.pInd σ₀ (s w) w = 1 := by
      rcases unstableInd_eq_zero_or_one G (G.parallelSandpile σ₀ (s w)) w with h0 | h1
      · exact absurd h0 (hs w).2
      · exact h1
    have h2 := odometer_succ G σ₀ (s w) w
    have h3 := odometer_mono G σ₀ w (hs w).1
    have h4 := odometer_mono G σ₀ w (hS2 w hw)
    omega
  have hconst : ∀ n, G.parallelToppleOdometer σ₀ (t + 1 + n) w₀ = G.parallelToppleOdometer σ₀ (t + 1) w₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, odometer_succ, ih]
      have : G.pInd σ₀ (t + 1 + n) w₀ = 0 := hw₀ _ (by omega)
      omega
  have hSw₀ : G.parallelToppleOdometer σ₀ S w₀ = G.parallelToppleOdometer σ₀ t w₀ + 1 := by
    have h1 : S = t + 1 + F.sup fun w => s w + 1 := rfl
    rw [h1, hconst, odometer_succ, hw₀t]
  have eS := parallelSandpile_eq G σ₀ w₀ F hF S
  have et := parallelSandpile_eq G σ₀ w₀ F hF t
  have hdeg := sum_adj_finset_eq_deg G hE F hF
  have hsum : ∑ w ∈ F, (G.adj w w₀ : ℤ) ≤
      ∑ w ∈ F, ((G.parallelToppleOdometer σ₀ S w : ℤ) - G.parallelToppleOdometer σ₀ t w) * G.adj w w₀ := by
    refine Finset.sum_le_sum fun w hw => ?_
    have h1 : (1 : ℤ) ≤ (G.parallelToppleOdometer σ₀ S w : ℤ) - G.parallelToppleOdometer σ₀ t w := by
      have := hone w hw
      omega
    have h2 : (0 : ℤ) ≤ G.adj w w₀ := by positivity
    nlinarith
  have hsub : ∑ w ∈ F, ((G.parallelToppleOdometer σ₀ S w : ℤ) - G.parallelToppleOdometer σ₀ t w) * G.adj w w₀
      = ∑ w ∈ F, (G.parallelToppleOdometer σ₀ S w : ℤ) * G.adj w w₀
        - ∑ w ∈ F, (G.parallelToppleOdometer σ₀ t w : ℤ) * G.adj w w₀ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hSt : (G.deg w₀ : ℤ) ≤ G.parallelSandpile σ₀ S w₀ := by
    rw [eS]
    rw [et] at hunst_t
    have hSw : (G.parallelToppleOdometer σ₀ S w₀ : ℤ) = G.parallelToppleOdometer σ₀ t w₀ + 1 := by
      rw [hSw₀]; push_cast; ring
    rw [hSw]
    have := hunst_t.2
    nlinarith
  have hind : G.pInd σ₀ S w₀ = 1 := (unstableInd_eq_one_iff G _ w₀).2 ⟨hunst_t.1, hSt⟩
  have := hw₀ S hS1
  omega

end LaplacianGrowth.Digraph
