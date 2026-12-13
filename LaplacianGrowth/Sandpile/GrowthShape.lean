import LaplacianGrowth.Sandpile.GrowthEdges

/-!
# The shape of the toppled set on `ℤ^d`: symmetry, monotonicity, diamond and cube

The first step of `p.compact-growth-sandpile` (`chapter-sandpile.tex`, lines 1609-1765) and the proof of
`p.cubic-limitshape-redig`. For a legal stabilizing sequence `l` from a sandpile `σ` that is invariant under
permutations and sign changes of the coordinates and decreasing in the directions `𝐞_k` and `𝐞_i - 𝐞_j`, the count
`c = zdCnt l` of topplings has the same symmetries and monotonicity (`l.symmetry_lemma`,
`l.lemma:monotonicity_lemma`, `l.parallel-dominates` (b)). From these alone: a diamond lies in `{c > 0}`, and, when sites
outside `{c > 0}` have at most one grain of odometer next to them, `{c > 0}` is a cube.
-/

namespace LaplacianGrowth

section GrowthShape

variable {d : ℕ}

/-- The symmetry and monotonicity package of a toppling count `c` on `ℤ^d`. -/
structure ZdShape (c : (Fin d → ℤ) → ℕ) : Prop where
  flip : ∀ (i : Fin d) (x : Fin d → ℤ), c (zdFlip i x) = c x
  swap : ∀ (i j : Fin d) (x : Fin d → ℤ), c (zdSwap i j x) = c x
  mono1 : ∀ (k : Fin d) (z : Fin d → ℤ), 0 ≤ z k → c (z + (Pi.single k (1 : ℤ) : Fin d → ℤ)) ≤ c z
  mono2 : ∀ (i j : Fin d) (z : Fin d → ℤ), i ≠ j → z j ≤ z i →
    c (z + ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ))) ≤ c z

/-- Symmetry and monotonicity of the final odometer of a legal stabilizing sequence from an invariant, decreasing
sandpile (`chapter-sandpile.tex` at 65beea4, lines 1641-1659). -/
theorem zd_shape_of_legal (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ)
    (hflip : ∀ i, σ ∘ zdFlip i = σ) (hswap : ∀ i j, σ ∘ zdSwap i j = σ)
    (hdec1 : ∀ (k : Fin d) (x : Fin d → ℤ), 0 ≤ x k → σ (x + (Pi.single k (1 : ℤ) : Fin d → ℤ)) ≤ σ x)
    (hdec2 : ∀ (i j : Fin d) (x : Fin d → ℤ), i ≠ j → x j ≤ x i →
      σ (x + ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ))) ≤ σ x)
    (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) : ZdShape (zdCnt l) := by
  obtain ⟨t, ht⟩ := zd_dominates_b' hd σ (fun v => (zd d).odometer l v) ⟨l, hl, hst, fun v => rfl⟩
  have hc : ∀ y, (zd d).parallelToppleOdometer σ t y = zdCnt l y := by
    intro y
    exact (ht ⟨y, zd_deg_ne_zero hd y⟩).trans (zdCnt_eq_count l ⟨y, zd_deg_ne_zero hd y⟩).symm
  have hsymm : ∀ (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)), (zd d).IsAutomorphism φ → σ ∘ φ = σ →
      ∀ x, zdCnt l (φ x) = zdCnt l x := by
    intro φ hφ h x
    rw [← hc, ← hc]
    exact congrFun (zd_parallel_symm hd φ hφ σ h t).2 x
  refine ⟨fun i x => hsymm _ (zdFlip_aut i) (hflip i) x, fun i j x => hsymm _ (zdSwap_aut i j) (hswap i j) x,
    ?_, ?_⟩
  · intro k z hz
    have hrefl : σ ∘ zdReflection ((Pi.single k (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) = σ := by
      have : zdReflection ((Pi.single k (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) = zdFlip k := by
        funext x
        rw [zdReflection_single]
        rfl
      rw [this]
      exact hflip k
    have hdec : IsDecreasingOn σ (zdHalfSpace ((Pi.single k (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ)) ((Pi.single k (1 : ℤ) : Fin d → ℤ)) := by
      intro x hx _
      exact hdec1 k x (by simpa [zdHalfSpace, dotProduct_single] using hx)
    have hmono := (zd_monotonicity hd ((Pi.single k (1 : ℤ) : Fin d → ℤ)) (Or.inl ⟨k, rfl⟩) σ hrefl hdec t).2
    have h1 : z ∈ zdHalfSpace ((Pi.single k (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) := by simpa [zdHalfSpace, dotProduct_single] using hz
    have h2 : z + (Pi.single k (1 : ℤ) : Fin d → ℤ) ∈ zdHalfSpace ((Pi.single k (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) := by
      simp only [zdHalfSpace, Set.mem_setOf_eq, dotProduct_single, Pi.add_apply, Pi.single_eq_same]
      omega
    have := hmono z h1 h2
    simpa only [hc] using this
  · intro i j z hij hz
    have hrefl : σ ∘ zdReflection ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) = σ := by
      have : zdReflection ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) = zdSwap i j := by
        funext x
        rw [zdReflection_sub hij]
        rfl
      rw [this]
      exact hswap i j
    have hdot : ∀ x : Fin d → ℤ, x ⬝ᵥ ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) = x i - x j := by
      intro x
      simp [dotProduct_sub, dotProduct_single]
    have hdec : IsDecreasingOn σ (zdHalfSpace ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ))
        ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ)) := by
      intro x hx _
      simp only [zdHalfSpace, Set.mem_setOf_eq, hdot] at hx
      exact hdec2 i j x hij (by omega)
    have hmono := (zd_monotonicity hd ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ)) (Or.inr ⟨i, j, hij, rfl⟩) σ hrefl hdec t).2
    have h1 : z ∈ zdHalfSpace ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) := by
      simp only [zdHalfSpace, Set.mem_setOf_eq, hdot]
      omega
    have h2 : z + ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ)) ∈ zdHalfSpace ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ) : Fin d → ℤ) := by
      simp only [zdHalfSpace, Set.mem_setOf_eq, hdot]
      simp [hij, hij.symm]
      omega
    have := hmono z h1 h2
    simpa only [hc] using this

namespace ZdShape

variable {c : (Fin d → ℤ) → ℕ}

/-- `c z = c |z|`: sign changes of the coordinates. -/
theorem abs (h : ZdShape c) (z : Fin d → ℤ) : c z = c (fun i => |z i|) := by
  have key : ∀ S : Finset (Fin d), c (fun i => if i ∈ S then |z i| else z i) = c z := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [← ih]
      by_cases hz : 0 ≤ z a
      · congr 1
        funext k
        by_cases hk : k = a
        · subst hk
          simp [ha, abs_of_nonneg hz]
        · simp [hk]
      · have : (fun i => if i ∈ insert a S then |z i| else z i) =
            zdFlip a (fun i => if i ∈ S then |z i| else z i) := by
          funext k
          by_cases hk : k = a
          · subst hk
            have hz' : z k < 0 := not_le.1 hz
            show _ = if k = k then -(if k ∈ S then |z k| else z k) else _
            simp [ha, abs_of_neg hz']
          · show _ = if k = a then _ else _
            simp [hk]
        rw [this, h.flip]
  have := key Finset.univ
  simpa using this.symm

/-- Raising a nonnegative coordinate by `k` does not increase `c`. -/
theorem step (h : ZdShape c) (i : Fin d) (z : Fin d → ℤ) (hz : 0 ≤ z i) (k : ℕ) :
    c (z + (k : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ)) ≤ c z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : z + ((k + 1 : ℕ) : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ) = (z + (k : ℤ) • (Pi.single i (1 : ℤ) : Fin d → ℤ)) + (Pi.single i (1 : ℤ) : Fin d → ℤ) := by
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
    rw [h1]
    refine le_trans (h.mono1 i _ ?_) ih
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    omega

/-- `c` is antitone on the nonnegative orthant. -/
theorem anti (h : ZdShape c) (a a' : Fin d → ℤ) (h0 : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ a' i) : c a' ≤ c a := by
  have key : ∀ S : Finset (Fin d), c (fun i => if i ∈ S then a' i else a i) ≤ c a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      refine le_trans ?_ ih
      have h1 : (fun i => if i ∈ insert j S then a' i else a i) =
          (fun i => if i ∈ S then a' i else a i) + (((a' j - a j).toNat : ℕ) : ℤ) • (Pi.single j (1 : ℤ) : Fin d → ℤ) := by
        funext k
        by_cases hk : k = j
        · subst hk
          have := hle k
          simp [hj, Int.toNat_of_nonneg (sub_nonneg.2 this)]
        · simp [hk]
      rw [h1]
      refine h.step j _ ?_ _
      simp [hj, h0 j]
  have := key Finset.univ
  simpa using this

/-- `c` at the multiples of a basis vector does not depend on the basis vector. -/
theorem single_eq (h : ZdShape c) (i i0 : Fin d) (K : ℤ) : c (Pi.single i K) = c (Pi.single i0 K) := by
  have : zdSwap i i0 (Pi.single i0 K) = Pi.single i K := by
    funext k
    show (Pi.single i0 K : Fin d → ℤ) (Equiv.swap i i0 k) = (Pi.single i K : Fin d → ℤ) k
    by_cases hk : k = i
    · subst hk
      simp
    · by_cases hk0 : k = i0
      · subst hk0
        simp [Equiv.swap_apply_right, hk]
      · simp [Equiv.swap_apply_of_ne_of_ne hk hk0, hk, hk0]
  rw [← this, h.swap]

theorem sum_add_single_sub (a : Fin d → ℤ) (i j : Fin d) :
    ∑ k, (a + ((Pi.single i (1 : ℤ) : Fin d → ℤ) - (Pi.single j (1 : ℤ) : Fin d → ℤ))) k = ∑ k, a k := by
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- `c` is invariant under every permutation of the coordinates (`l.symmetry_lemma`: products of the transpositions
`zdSwap`). -/
theorem perm (h : ZdShape c) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ) : c (fun k => x (σ k)) = c x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul f a b _ ih =>
    have h1 : (fun k => x ((Equiv.swap a b * f) k)) = fun k => (zdSwap a b x) (f k) := rfl
    rw [h1, ih (zdSwap a b x), h.swap]

/-- The moves of the book (`chapter-sandpile.tex`, lines 1667-1677): if `c (K 𝐞_{i₀}) > 0` and `y'` is nonnegative with
`y'_{i₀}` maximal and `|y'|₁ = K`, then `c y' > 0`.  One unit at a time is moved from the coordinate `i₀` to a coordinate
`k ≠ i₀` (`mono2`, applicable because `z_{i₀} ≥ y'_{i₀} ≥ y'_k ≥ z_k`). -/
theorem move (h : ZdShape c) (K : ℕ) (i0 : Fin d) (hK : 0 < c (Pi.single i0 (K : ℤ)))
    (y : Fin d → ℤ) (h0 : ∀ i, 0 ≤ y i) (hmax : ∀ i, y i ≤ y i0) (hs : ∑ i, y i = K) : 0 < c y := by
  classical
  have hy0 : ∑ k ∈ Finset.univ.erase i0, y k = K - y i0 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hs]
  have claim : ∀ s : ℕ, ∀ z : Fin d → ℤ, (∀ k, k ≠ i0 → 0 ≤ z k ∧ z k ≤ y k) → z i0 + s = K → ∑ k, z k = K →
      c (Pi.single i0 (K : ℤ)) ≤ c z := by
    intro s
    induction s with
    | zero =>
      intro z hz hzs hsum
      have h1 : ∑ k ∈ Finset.univ.erase i0, z k = 0 := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hsum]
        push_cast at hzs
        omega
      have hzero : ∀ j, j ≠ i0 → z j = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => (hz k (Finset.mem_erase.1 hk).1).1)).1 h1 j
          (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      have : z = Pi.single i0 (K : ℤ) := by
        funext j
        by_cases hj : j = i0
        · subst hj; simp; push_cast at hzs; omega
        · simp [hj, hzero j hj]
      rw [this]
    | succ s ih =>
      intro z hz hzs hsum
      have hsE : ∑ k ∈ Finset.univ.erase i0, z k = (s + 1 : ℕ) := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i0), hsum]
        push_cast at hzs ⊢
        omega
      obtain ⟨k, hki, hk1⟩ : ∃ k, k ≠ i0 ∧ 1 ≤ z k := by
        by_contra hcon
        push Not at hcon
        have : ∑ k ∈ Finset.univ.erase i0, z k ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          have := hcon k (Finset.mem_erase.1 hk).1
          omega
        push_cast at hsE
        omega
      have hle : ∑ k ∈ Finset.univ.erase i0, z k ≤ ∑ k ∈ Finset.univ.erase i0, y k :=
        Finset.sum_le_sum fun k hk => (hz k (Finset.mem_erase.1 hk).1).2
      have hzi : y i0 ≤ z i0 := by
        push_cast at hsE hzs
        omega
      have hkz : z k ≤ z i0 := ((hz k hki).2.trans (hmax k)).trans hzi
      have hmono := h.mono2 i0 k z (Ne.symm hki) hkz
      have ha' : ∀ j, (z + ((Pi.single i0 (1 : ℤ) : Fin d → ℤ) - (Pi.single k (1 : ℤ) : Fin d → ℤ))) j =
          z j + (if j = i0 then 1 else 0) - (if j = k then 1 else 0) := by
        intro j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        ring
      refine le_trans (ih _ ?_ ?_ ?_) hmono
      · intro j hj
        rw [ha' j]
        have := hz j hj
        by_cases hjk : j = k
        · subst hjk; simp [hj]; omega
        · simp [hj, hjk]; exact this
      · rw [ha' i0]
        simp [hki.symm]
        push_cast at hzs
        omega
      · rw [sum_add_single_sub, hsum]
  have hyi : y i0 ≤ K := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i0)
  have := claim (K - y i0).toNat y (fun k hk => ⟨h0 k, le_rfl⟩) (by omega) hs
  omega

/-- The diamond `{|y|_1 ≤ K}` lies in `{c > 0}` once `c (K 𝐞) > 0` (`chapter-sandpile.tex`, lines 1660-1677): by `abs` and
`perm` assume `y_1 ≥ … ≥ y_d ≥ 0`; `y' = y + (K - |y|₁) 𝐞_1` satisfies `c y' ≤ c y` (`anti`) and `c y' > 0` (`move`). -/
theorem diamond (h : ZdShape c) (K : ℕ) (i0 : Fin d) (hK : 0 < c (Pi.single i0 (K : ℤ))) :
    ∀ y : Fin d → ℤ, ∑ i, |y i| ≤ K → 0 < c y := by
  intro y hy
  let j0 : Fin d := ⟨0, Fin.pos i0⟩
  have hKj : 0 < c (Pi.single j0 (K : ℤ)) := by rw [h.single_eq j0 i0]; exact hK
  -- `y_1 ≥ … ≥ y_d ≥ 0`
  obtain ⟨b, hb⟩ : ∃ b : Fin d → ℤ, b = fun i => -|y i| := ⟨_, rfl⟩
  let σ : Equiv.Perm (Fin d) := Tuple.sort b
  have hmon : Monotone (b ∘ σ) := Tuple.monotone_sort b
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℤ, u = fun k => |y (σ k)| := ⟨_, rfl⟩
  have hu0 : ∀ i, 0 ≤ u i := fun i => by rw [hu]; exact abs_nonneg _
  have hanti : ∀ i, u i ≤ u j0 := by
    intro i
    have := hmon (show j0 ≤ i from Fin.le_def.2 (Nat.zero_le _))
    simp only [Function.comp, hb, hu] at this ⊢
    linarith
  have hcu : c y = c u := by
    rw [h.abs y, hu]
    exact (h.perm σ (fun i => |y i|)).symm
  have hsu : ∑ i, u i ≤ K := by
    rw [hu]
    simp only
    rw [Equiv.sum_comp σ (fun k => |y k|)]
    exact hy
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = K - ∑ i, u i := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by omega
  obtain ⟨a, ha⟩ : ∃ a : Fin d → ℤ, a = u + Pi.single j0 r := ⟨_, rfl⟩
  have hsingle : ∀ i, 0 ≤ (Pi.single j0 r : Fin d → ℤ) i := by
    intro i
    by_cases hi : i = j0
    · subst hi; simpa using hr0
    · simp [hi]
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    simp only [ha, Pi.add_apply]
    have := hu0 i
    have := hsingle i
    omega
  have hamax : ∀ i, a i ≤ a j0 := by
    intro i
    simp only [ha, Pi.add_apply]
    have := hanti i
    have := hsingle i
    by_cases hi : i = j0
    · subst hi; omega
    · simp [hi]
      have := hsingle j0
      simp at this
      omega
  have hsa : ∑ i, a i = K := by
    simp only [ha, Pi.add_apply, Finset.sum_add_distrib]
    simp [hr]
  have h1 := h.move K j0 hKj a ha0 hamax hsa
  have h2 : c a ≤ c u := h.anti u a hu0 (by
    intro i
    simp only [ha, Pi.add_apply]
    have := hsingle i
    omega)
  omega

end ZdShape

end GrowthShape

end LaplacianGrowth
