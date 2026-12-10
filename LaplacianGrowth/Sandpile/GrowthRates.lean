import LaplacianGrowth.Sandpile.GrowthShape
import LaplacianGrowth.Sandpile.GrowthBackground
import LaplacianGrowth.Sandpile.GrowthInfinite
import LaplacianGrowth.Sandpile.GrowthConnected
import LaplacianGrowth.Sandpile.Stabilization
import LaplacianGrowth.Sandpile.ToppleBy

/-!
# Growth rates of the sandpile on `ℤ^d`: `p.compact-growth-sandpile`

Library proof of `p.compact-growth-sandpile` (`chapter-sandpile.tex`, book `65beea4`, statement lines 1609-1634, proof
lines 1635-1765), following the book's three steps: (1) the case `η ≡ 0` (shape of the toppled set from symmetry and
monotonicity, then the two growth bounds), (2) the comparison `u + w` with `w = min_i g(x_i)` for the odometer `g` of
`(b+1) 1_{[-M,M]}` on `ℤ` (`Sandpile/GrowthBackground.lean`), and (3) the lower bound by monotonicity. The
stabilizations of `n δ_0` on `ℤ^d` and of the one-dimensional sandpile are `l.lemma:stabilize-on-infinite-graph`
(`Sandpile/GrowthInfinite.lean`).
-/

namespace LaplacianGrowth

section GrowthRates

variable {d : ℕ}

/-! ### The source and the final heights -/

theorem zdFlip_zero (i : Fin d) : zdFlip i (0 : Fin d → ℤ) = 0 := by
  funext k
  show (if k = i then -(0 : Fin d → ℤ) k else (0 : Fin d → ℤ) k) = (0 : Fin d → ℤ) k
  split_ifs <;> simp

theorem zdSwap_zero (i j : Fin d) : zdSwap i j (0 : Fin d → ℤ) = 0 := rfl

theorem zd_src_comp (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (h0 : φ 0 = 0) (b : ℤ) (n : ℕ) :
    (fun x : Fin d → ℤ => b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x) ∘ φ =
      fun x => b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x := by
  funext x
  have hiff : φ x = 0 ↔ x = 0 := ⟨fun h => φ.injective (h.trans h0.symm), fun h => by rw [h, h0]⟩
  simp only [Function.comp]
  by_cases hx : x = 0
  · subst hx
    simp [h0]
  · have : φ x ≠ 0 := fun h => hx (hiff.1 h)
    simp [hx, this]

/-- `b + n δ_0` has the symmetries and monotonicity needed for the shape lemma. -/
theorem zd_src_shape (hd : 1 ≤ d) (b : ℤ) (n : ℕ) (σ : (Fin d → ℤ) → ℤ)
    (hσ : ∀ x, σ x = b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x)
    (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) : ZdShape (zdCnt l) := by
  have hσ' : σ = fun x => b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x := funext hσ
  subst hσ'
  have hnn : ∀ x, 0 ≤ (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x := by
    intro x
    simp only [Pi.single_apply]
    split_ifs <;> simp
  refine zd_shape_of_legal hd _ (fun i => zd_src_comp _ (zdFlip_zero i) b n)
    (fun i j => zd_src_comp _ (zdSwap_zero i j) b n) ?_ ?_ l hl hst
  · intro k x hx
    have hne : x + Pi.single k 1 ≠ 0 := by
      intro h
      have := congrFun h k
      simp at this
      omega
    have e : (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) (x + Pi.single k 1) = 0 := by
      rw [Pi.single_apply, if_neg hne]
    have := hnn x
    show b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) (x + Pi.single k 1) ≤ b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x
    rw [e]
    linarith
  · intro i j x hij hxx
    have hne : x + (Pi.single i 1 - Pi.single j 1) ≠ 0 := by
      intro h
      have hi := congrFun h i
      have hj := congrFun h j
      simp [hij, hij.symm] at hi hj
      omega
    have e : (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) (x + (Pi.single i 1 - Pi.single j 1)) = 0 := by
      rw [Pi.single_apply, if_neg hne]
    have := hnn x
    show b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) (x + (Pi.single i 1 - Pi.single j 1)) ≤
      b + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x
    rw [e]
    linarith

/-- The origin topples when it starts with at least `2d` grains. -/
theorem zd_origin_toppled (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (h : 2 * (d : ℤ) ≤ σ 0)
    (l : List (zd d).NonSink) (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) :
    0 < zdCnt l 0 := by
  by_contra hc
  have hc0 : zdCnt l 0 = 0 := by omega
  have h1 := zd_stable_apply hd σ l hst 0
  rw [zd_laplacianZ_nbrs, hc0] at h1
  have h2 : 0 ≤ ∑ y ∈ zdNbrs d 0, (zdCnt l y : ℤ) := Finset.sum_nonneg fun y _ => by positivity
  simp only [Nat.cast_zero, mul_zero, sub_zero] at h1
  omega

/-- The Laplacian of the toppling count vanishes at distance `2` from its support. -/
theorem zd_laplacianZ_far (c : (Fin d → ℤ) → ℕ) (K : ℕ) (hc : ∀ y, 0 < c y → ∀ i, |y i| ≤ K)
    (x : Fin d → ℤ) (j : Fin d) (hx : (K : ℤ) + 2 ≤ |x j|) :
    (zd d).laplacianZ (fun y => (c y : ℤ)) x = 0 := by
  rw [zd_laplacianZ_nbrs]
  have h0 : c x = 0 := by
    by_contra h
    have := hc x (Nat.pos_of_ne_zero h) j
    linarith
  have h1 : ∀ z ∈ zdNbrs d x, c z = 0 := by
    intro z hz
    by_contra h
    have hz' := hc z (Nat.pos_of_ne_zero h) j
    have hadj := ExternalDLA.HighDimCapacity.abs_coord_sub_le_one_of_adj (mem_zdNbrs.1 hz) j
    have := abs_sub_abs_le_abs_sub (x j) (z j)
    linarith
  rw [Finset.sum_eq_zero (fun z hz => by simp [h1 z hz]), h0]
  simp

/-! ### The extent of the toppled set -/

/-- A finite legal sequence topples only finitely many sites: they lie in a cube. -/
theorem zd_exists_support_bound (l : List (zd d).NonSink) :
    ∃ K : ℕ, ∀ y, 0 < zdCnt l y → ∀ i, |y i| ≤ K := by
  classical
  refine ⟨((l.map Subtype.val).toFinset).sup (fun y => Finset.univ.sup fun i => (y i).natAbs), ?_⟩
  intro y hy i
  have hmem : y ∈ (l.map Subtype.val).toFinset := List.mem_toFinset.2 (List.count_pos_iff.1 hy)
  have h1 : (y i).natAbs ≤ Finset.univ.sup fun i => (y i).natAbs :=
    Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun y : Fin d → ℤ => Finset.univ.sup fun i => (y i).natAbs) hmem
  have h3 : ((y i).natAbs : ℤ) ≤ ((((l.map Subtype.val).toFinset).sup
      (fun y => Finset.univ.sup fun i => (y i).natAbs) : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
  rwa [Int.natCast_natAbs] at h3

/-- With the shape, the largest norm of a toppled site `K` is attained along a coordinate axis. -/
theorem ZdShape.exists_K {l : List (zd d).NonSink} (h : ZdShape (zdCnt l)) (h0 : 0 < zdCnt l 0) (hd : 1 ≤ d) :
    ∃ (K : ℕ) (i0 : Fin d), 0 < zdCnt l (Pi.single i0 (K : ℤ)) ∧ ∀ y, 0 < zdCnt l y → ∀ i, |y i| ≤ K := by
  classical
  let T : Finset (Fin d → ℤ) := (l.map Subtype.val).toFinset.filter fun y => 0 < zdCnt l y
  have h0T : (0 : Fin d → ℤ) ∈ T :=
    Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.count_pos_iff.1 h0), h0⟩
  let f : (Fin d → ℤ) → ℕ := fun y => Finset.univ.sup fun i => (y i).natAbs
  obtain ⟨x, hxT, hx⟩ := Finset.exists_max_image T f ⟨0, h0T⟩
  have hxc : 0 < zdCnt l x := (Finset.mem_filter.1 hxT).2
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun i => (x i).natAbs
  refine ⟨f x, j, ?_, ?_⟩
  · have hjK : ((f x : ℕ) : ℤ) = |x j| := by
      show ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℤ) = _
      rw [hj]
      exact Int.natCast_natAbs _
    have h1 := h.anti (Pi.single j ((f x : ℕ) : ℤ)) (fun i => |x i|)
      (by
        intro i
        by_cases hi : i = j
        · subst hi
          rw [Pi.single_eq_same]
          positivity
        · rw [Pi.single_eq_of_ne hi])
      (by
        intro i
        by_cases hi : i = j
        · subst hi
          rw [Pi.single_eq_same]
          exact hjK.le
        · rw [Pi.single_eq_of_ne hi]
          exact abs_nonneg _)
    rw [← h.abs x] at h1
    omega
  · intro y hy i
    have hyT : y ∈ T := Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.count_pos_iff.1 hy), hy⟩
    have h1 : (y i).natAbs ≤ f y := Finset.le_sup (f := fun i => (y i).natAbs) (Finset.mem_univ i)
    have h2 : (y i).natAbs ≤ f x := h1.trans (hx y hyT)
    have h3 : ((y i).natAbs : ℤ) ≤ ((f x : ℕ) : ℤ) := by exact_mod_cast h2
    rwa [Int.natCast_natAbs] at h3

/-! ### The case `η ≡ 0` -/

theorem zd_card_cube (K : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-((K : ℤ) + 1)) ((K : ℤ) + 1)).card = (2 * K + 3) ^ d := by
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The first step of `p.compact-growth-sandpile`: for `n ≥ 2d`, a legal stabilizing sequence for `n δ_0` has toppled set
between the diamond and the cube of radius `K`, and `K` is of order `n^{1/d}`. -/
theorem zd_delta_growth (hd : 1 ≤ d) (n : ℕ) (hn : 2 * d ≤ n) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile (Pi.single 0 (n : ℤ))) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l)) :
    ∃ K : ℕ, (∀ y, 0 < zdCnt l y → ∀ i, |y i| ≤ (K : ℤ)) ∧ (∀ y : Fin d → ℤ, ∑ i, |y i| ≤ (K : ℤ) → 0 < zdCnt l y) ∧
      n ≤ (2 * d - 1) * (2 * K + 3) ^ d ∧ (K / d + 1) ^ d ≤ n + 1 := by
  classical
  set σ : (Fin d → ℤ) → ℤ := Pi.single 0 (n : ℤ) with hσdef
  have hσ' : ∀ x, σ x = 0 + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x := fun x => by simp [hσdef]
  have hshape := zd_src_shape hd 0 n σ hσ' l hl hst
  have hσ0 : σ 0 = n := by simp [hσdef]
  have h0 : 0 < zdCnt l 0 := zd_origin_toppled hd σ (by rw [hσ0]; exact_mod_cast hn) l hst
  obtain ⟨K, i0, hK, hsupp⟩ := hshape.exists_K h0 hd
  refine ⟨K, hsupp, hshape.diamond K i0 hK, ?_, ?_⟩
  · -- every grain ends in the cube of radius `K + 1`
    let Zc : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-((K : ℤ) + 1)) ((K : ℤ) + 1)
    have hmem : ∀ y : Fin d → ℤ, (∀ i, |y i| ≤ (K : ℤ) + 1) → y ∈ Zc := by
      intro y hy
      rw [Fintype.mem_piFinset]
      intro i
      have := abs_le.1 (hy i)
      rw [Finset.mem_Icc]
      constructor <;> linarith [this.1, this.2]
    have hmass : ∑ x ∈ Zc, (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x = 0 := by
      apply zd_sum_laplacianZ
      intro y hy
      have hy' : 0 < zdCnt l y := by
        have : zdCnt l y ≠ 0 := by
          intro h
          apply hy
          simp [h]
        omega
      refine ⟨hmem y fun i => ?_, fun z hz => hmem z fun i => ?_⟩
      · have := hsupp y hy' i
        linarith
      · have := hsupp y hy' i
        have h2 := ExternalDLA.HighDimCapacity.abs_coord_sub_le_one_of_adj hz i
        have h3 := abs_sub_abs_le_abs_sub (z i) (y i)
        rw [abs_sub_comm] at h3
        linarith
    have h0Zc : (0 : Fin d → ℤ) ∈ Zc := hmem 0 fun i => by simp only [Pi.zero_apply, abs_zero]; positivity
    have hsumσ : ∑ x ∈ Zc, σ x = n := by
      rw [hσdef, Finset.sum_pi_single']
      simp [h0Zc]
    have hle : ∑ x ∈ Zc, (σ x + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x) ≤
        ∑ x ∈ Zc, (2 * (d : ℤ) - 1) :=
      Finset.sum_le_sum fun x _ => by
        have := zd_stable_apply hd σ l hst x
        omega
    rw [Finset.sum_add_distrib, hmass, add_zero, hsumσ, Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : ((Zc.card : ℕ) : ℤ) = (2 * (K : ℤ) + 3) ^ d := by
      have := zd_card_cube (d := d) K
      exact_mod_cast this
    rw [hcard] at hle
    have e : (((2 * d - 1 : ℕ)) : ℤ) = 2 * (d : ℤ) - 1 := by omega
    have : ((n : ℕ) : ℤ) ≤ (((2 * d - 1) * (2 * K + 3) ^ d : ℕ) : ℤ) := by
      push_cast [e]
      linarith
    exact_mod_cast this
  · -- the cube `{0, …, K / d}^d` lies in the toppled set
    have hQ : ∀ q : Fin d → ℤ, (∀ i, 0 ≤ q i ∧ q i ≤ ((K / d : ℕ) : ℤ)) → 0 < zdCnt l q := by
      intro q hq
      apply hshape.diamond K i0 hK q
      have h1 : ∑ i, |q i| ≤ ∑ _i : Fin d, ((K / d : ℕ) : ℤ) :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_of_nonneg (hq i).1]
          exact (hq i).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : d * (K / d) ≤ K := Nat.mul_div_le K d
      have h3 : ((d : ℤ) * ((K / d : ℕ) : ℤ)) ≤ K := by exact_mod_cast h2
      linarith
    exact zd_cube_le hd n l hl (K / d) hQ

/-! ### Comparison with the one-dimensional correction -/

/-- The second step of `p.compact-growth-sandpile` (`chapter-sandpile.tex`, lines 1701-1761) and its comparison: if the
odometer of a legal stabilizing sequence for `n δ_0` lives in the cube of radius `K`, then, for `0 ≤ b ≤ 2d - 2`,
`η + n δ_0` stabilizes for every `η ≤ b`, and every legal stabilizing sequence topples only in the cube of radius
`(2b + 3) K + 3b + 4`. -/
theorem zd_compare (hd : 1 ≤ d) (b : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ 2 * (d : ℤ) - 2) (n K : ℕ)
    (l0 : List (zd d).NonSink)
    (hst0 : (zd d).IsStable ((zd d).toppleList (zdSandpile (Pi.single 0 (n : ℤ))) l0))
    (hsupp : ∀ y, 0 < zdCnt l0 y → ∀ i, |y i| ≤ K)
    (η : (Fin d → ℤ) → ℤ) (hη : ∀ x, η x ≤ b) :
    (zd d).Stabilizes (zdSandpile (η + Pi.single 0 (n : ℤ))) ∧
      ∀ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l →
        (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) l) →
          ∀ v : (zd d).NonSink, 0 < (zd d).odometer l v → ∀ i : Fin d, |v.1 i| ≤ (2 * b + 3) * K + 3 * b + 4 := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = (K : ℤ) + 1 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by omega
  obtain ⟨g, hg⟩ := zd_background b M hb0 hM
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = M + (b + 1) * (2 * M + 1) := ⟨_, rfl⟩
  have hRK : R = (2 * b + 3) * K + 3 * b + 4 := by rw [hR, hMdef]; ring
  let w : (zd d).NonSink → ℕ := fun v => (bgW g hne v.1).toNat
  have hwfin : (Function.support w).Finite := by
    let Rc : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-R) R
    refine ((Finset.finite_toSet Rc).preimage Subtype.val_injective.injOn).subset ?_
    intro v hv
    have hpos : 0 < bgW g hne v.1 := by
      have : w v ≠ 0 := hv
      simp only [w] at this
      omega
    show v.1 ∈ (Rc : Set (Fin d → ℤ))
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have := abs_le.1 (bgW_le_of_pos hg hne hpos i)
    rw [Finset.mem_Icc]
    rw [← hR] at this
    exact this
  obtain ⟨lw, hlw⟩ := (zd d).exists_list_count w hwfin
  have hcntxs : ∀ y, (zdCnt (l0 ++ lw) y : ℤ) = (zdCnt l0 y : ℤ) + bgW g hne y := by
    intro y
    have h1 : zdCnt lw y = (bgW g hne y).toNat := by
      have := hlw ⟨y, zd_deg_ne_zero hd y⟩
      rw [← zdCnt_eq_count] at this
      exact this
    rw [zdCnt_append, Nat.cast_add, h1, Int.toNat_of_nonneg (bgW_nonneg hg hne y)]
  have hlap : ∀ x, (zd d).laplacianZ (fun y => (zdCnt (l0 ++ lw) y : ℤ)) x =
      (zd d).laplacianZ (fun y => (zdCnt l0 y : ℤ)) x + (zd d).laplacianZ (bgW g hne) x := by
    intro x
    have : (fun y => (zdCnt (l0 ++ lw) y : ℤ)) = fun y => (zdCnt l0 y : ℤ) + bgW g hne y := funext hcntxs
    rw [this, Digraph.laplacianZ_add]
  have key : ∀ x, (η + Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x +
      (zd d).laplacianZ (fun y => (zdCnt (l0 ++ lw) y : ℤ)) x < 2 * d := by
    intro x
    have hst0x := zd_stable_apply hd (Pi.single 0 (n : ℤ)) l0 hst0 x
    rw [hlap x]
    by_cases hall : ∀ i, |x i| ≤ M
    · have h1 := bgW_laplacian_le_neg hg hne x hall
      have h2 := hη x
      show η x + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x +
        ((zd d).laplacianZ (fun y => (zdCnt l0 y : ℤ)) x + (zd d).laplacianZ (bgW g hne) x) < 2 * d
      linarith
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hfar := zd_laplacianZ_far (zdCnt l0) K hsupp x j (by omega)
      have hx0 : x ≠ 0 := by
        intro h
        rw [h] at hj
        simp at hj
        omega
      have hnδ : (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x = 0 := by rw [Pi.single_apply, if_neg hx0]
      have h1 := bgW_laplacian_le_one hb0 hg hne x
      have h2 := hη x
      show η x + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x +
        ((zd d).laplacianZ (fun y => (zdCnt l0 y : ℤ)) x + (zd d).laplacianZ (bgW g hne) x) < 2 * d
      rw [hnδ, hfar]
      linarith
  have hstabxs : (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) (l0 ++ lw)) := by
    intro v
    rw [zd_toppleList_apply]
    have h2 : (((zd d).deg v.1 : ℕ) : ℤ) = 2 * d := by
      rw [zd_deg]
      push_cast
      ring
    rw [h2]
    exact key v.1
  refine ⟨(zd d).stabilizes_of_isStable_toppleList _ (l0 ++ lw) hstabxs, ?_⟩
  intro l hl hst v hv i
  have hle := (zd d).count_le_of_isStable_of_isLegal _ (l0 ++ lw) l hstabxs hl v
  rw [List.count_append, hlw v] at hle
  have hv' : 0 < l.count v := hv
  have hcases : 0 < l0.count v ∨ 0 < w v := by omega
  rcases hcases with h1 | h1
  · have h2 : 0 < zdCnt l0 v.1 := by rw [zdCnt_eq_count]; exact h1
    have := hsupp v.1 h2 i
    nlinarith [mul_nonneg hb0 (Int.natCast_nonneg K)]
  · have hpos : 0 < bgW g hne v.1 := by
      have : (bgW g hne v.1).toNat ≠ 0 := Nat.pos_iff_ne_zero.1 h1
      omega
    have := bgW_le_of_pos hg hne hpos i
    rw [← hR, hRK] at this
    exact this

/-! ### Real-analysis bounds -/

theorem real_upper (hd : 1 ≤ d) (K n : ℕ) (hn : 1 ≤ n) (h : (K / d + 1) ^ d ≤ n + 1) :
    (K : ℝ) ≤ 2 * d * (n : ℝ) ^ ((1 : ℝ) / d) := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have h1 : (((K / d + 1 : ℕ) : ℝ)) ^ d ≤ 2 * n := by
    have : (K / d + 1) ^ d ≤ 2 * n := by omega
    exact_mod_cast this
  have hX : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) := by positivity
  have h2 : ((K / d + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / d) := by
    calc ((K / d + 1 : ℕ) : ℝ) = ((((K / d + 1 : ℕ) : ℝ)) ^ d) ^ ((1 : ℝ) / d) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (d : ℝ) * (1 / d) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (2 * (n : ℝ)) ^ ((1 : ℝ) / d) = (2 : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ ((1 : ℝ) / d) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h4 : (2 : ℝ) ^ ((1 : ℝ) / d) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / d) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hdR]; exact_mod_cast hd)
      _ = 2 := Real.rpow_one 2
  have h5 : (K : ℝ) < d * ((K / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ K hd0
  have h6 : ((K / d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / d) := by
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h4 hX)
  calc (K : ℝ) ≤ d * ((K / d + 1 : ℕ) : ℝ) := h5.le
    _ ≤ d * (2 * (n : ℝ) ^ ((1 : ℝ) / d)) := mul_le_mul_of_nonneg_left h6 hdR.le
    _ = 2 * d * (n : ℝ) ^ ((1 : ℝ) / d) := by ring

/-- The constant `c = c(d)` of `p.compact-growth-sandpile` (book `65beea4` lines 1610-1611, where it is not given a
value), chosen here as `c(d) = 1/(10d)` (FILL: the value, from lines 1681-1684, see `real_lower`). -/
noncomputable def compactGrowthC (d : ℕ) : ℝ := 1 / (10 * (d : ℝ))

/-- The constant `C = C(d, b)` of `p.compact-growth-sandpile` (book `65beea4` lines 1610-1611, where it is not given a
value), chosen here as `C(d, b) = (2b + 3)(2d) + 3b + 4` (FILL: the value, from the comparison `zd_compare` and
`real_upper`). -/
noncomputable def compactGrowthCC (d : ℕ) (b : ℤ) : ℝ := (2 * (b : ℝ) + 3) * (2 * d) + 3 * b + 4

/-- `p.compact-growth-sandpile`, book `65beea4` lines 1681-1684: "every vertex ends with at most `2d-1` grains, so
`n ≤ (2d-1)(2K+3)^d`. This gives `K ≥ c(d)n^{1/d}` for all sufficiently large `n`", with `c(d) = 1/(10d)`. For
`n > (2d-1)3^d` the bound `n ≤ (2d-1)(2K+3)^d` forces `K ≥ 1`, so `(2d-1)(2K+3) ≤ 2d · 5K` (FILL: the threshold and the
constant). -/
theorem real_lower (hd : 1 ≤ d) (K n : ℕ) (hn : (2 * d - 1) * 3 ^ d < n) (h : n ≤ (2 * d - 1) * (2 * K + 3) ^ d) :
    compactGrowthC d * (n : ℝ) ^ ((1 : ℝ) / d) ≤ K := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hK1 : 1 ≤ K := by
    by_contra hK
    have hK0 : K = 0 := by omega
    rw [hK0, mul_zero, zero_add] at h
    exact absurd hn (not_lt.2 h)
  have h1 : n ≤ ((2 * d - 1) * (2 * K + 3)) ^ d := by
    calc n ≤ (2 * d - 1) * (2 * K + 3) ^ d := h
      _ ≤ (2 * d - 1) ^ d * (2 * K + 3) ^ d := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = ((2 * d - 1) * (2 * K + 3)) ^ d := (mul_pow _ _ _).symm
  have h2 : (n : ℝ) ≤ (((2 * d - 1) * (2 * K + 3) : ℕ) : ℝ) ^ d := by exact_mod_cast h1
  have h3 : (n : ℝ) ^ ((1 : ℝ) / d) ≤ (((2 * d - 1) * (2 * K + 3) : ℕ) : ℝ) := by
    calc (n : ℝ) ^ ((1 : ℝ) / d) ≤ ((((2 * d - 1) * (2 * K + 3) : ℕ) : ℝ) ^ d) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (d : ℝ) * (1 / d) = 1 := by field_simp
          rw [this, Real.rpow_one]
  have h4 : (((2 * d - 1) * (2 * K + 3) : ℕ) : ℝ) ≤ 10 * d * K := by
    have e : (((2 * d - 1 : ℕ)) : ℝ) = 2 * d - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [Nat.cast_mul, e]
    push_cast
    have hK : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith [mul_nonneg hdR.le (by linarith : (0 : ℝ) ≤ K - 1)]
  calc compactGrowthC d * (n : ℝ) ^ ((1 : ℝ) / d) ≤ compactGrowthC d * (10 * d * K) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (by unfold compactGrowthC; positivity)
    _ = K := by unfold compactGrowthC; field_simp

end GrowthRates

namespace Digraph

/-- Legal sequences stay legal when grains are added. -/
theorem isLegal_mono {V : Type*} [DecidableEq V] (G : Digraph V) (l : List G.NonSink) :
    ∀ (σ τ : G.Sandpile), σ ≤ τ → G.IsLegal σ l → G.IsLegal τ l := by
  induction l with
  | nil => intro _ _ _ _; trivial
  | cons v l ih =>
    intro σ τ h hl
    obtain ⟨hv, hl'⟩ := (G.isLegal_cons σ v l).1 hl
    have hv' : (G.deg v.1 : ℤ) ≤ σ v := hv
    refine (G.isLegal_cons τ v l).2 ⟨le_trans hv' (Pi.le_def.1 h v), ih _ _ ?_ hl'⟩
    rw [Pi.le_def]
    intro w
    simp only [Digraph.topple_apply]
    linarith [Pi.le_def.1 h w]

end Digraph

section GrowthRates2

variable {d : ℕ}

/-- `p.compact-growth-sandpile` (`chapter-sandpile.tex`, book `65beea4`, statement lines 1609-1634). -/
theorem zd_growth_rates (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℤ, 0 ≤ b → b ≤ 2 * (d : ℤ) - 2 → ∃ C : ℝ,
      ∀ η : (Fin d → ℤ) → ℤ, (∀ x, η x ≤ b) →
        (∀ n : ℕ, (zd d).Stabilizes (zdSandpile (η + Pi.single 0 (n : ℤ)))) ∧
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : List (zd d).NonSink,
          (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l →
          (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) l) →
            ∀ v : (zd d).NonSink, 0 < (zd d).odometer l v →
              ∀ i : Fin d, ((|v.1 i| : ℤ) : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / d)) ∧
        ((∀ x, 0 ≤ η x) →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : List (zd d).NonSink,
            (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l →
            (zd d).IsStable ((zd d).toppleList (zdSandpile (η + Pi.single 0 (n : ℤ))) l) →
              ∀ v : (zd d).NonSink, ((∑ i, |v.1 i| : ℤ) : ℝ) < c * (n : ℝ) ^ ((1 : ℝ) / d) →
                0 < (zd d).odometer l v) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hstab : ∀ n : ℕ, (zd d).Stabilizes (zdSandpile (Pi.single 0 (n : ℤ))) := fun n => zd_stabilize_delta hd n
  refine ⟨compactGrowthC d, by unfold compactGrowthC; positivity, fun b hb0 hb =>
    ⟨compactGrowthCC d b, fun η hη => ⟨?_, ?_, ?_⟩⟩⟩
  · intro n
    obtain ⟨l0, _, hst0⟩ := hstab n
    obtain ⟨K, hK⟩ := zd_exists_support_bound l0
    exact (zd_compare hd b hb0 hb n K l0 hst0 hK η hη).1
  · refine ⟨2 * d, fun n hn l hl hst v hv i => ?_⟩
    unfold compactGrowthCC
    obtain ⟨l0, hl0, hst0⟩ := hstab n
    obtain ⟨K, hsupp, _, _, hKup⟩ := zd_delta_growth hd n hn l0 hl0 hst0
    have hcomp := (zd_compare hd b hb0 hb n K l0 hst0 hsupp η hη).2 l hl hst v hv i
    have hn1 : 1 ≤ n := by omega
    have hK := real_upper hd K n hn1 hKup
    have hnr : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / d) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    have hcR : ((|v.1 i| : ℤ) : ℝ) ≤ (2 * (b : ℝ) + 3) * K + 3 * b + 4 := by exact_mod_cast hcomp
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb0
    have h1 := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 2 * b + 3)
    have h2 := mul_le_mul_of_nonneg_left hnr (by linarith : (0 : ℝ) ≤ 3 * b + 4)
    nlinarith
  · intro hη0
    -- lines 1681-1684: `K ≥ c n^{1/d}` for `n > (2d-1)3^d`; lines 1763-1764: `|v|₁ < c n^{1/d} ≤ K` and
    -- `eq:sandpile-l1-inclusion`
    refine ⟨max (2 * d) ((2 * d - 1) * 3 ^ d + 1), fun n hn l hl hst v hv => ?_⟩
    obtain ⟨l0, hl0, hst0⟩ := hstab n
    obtain ⟨K, _, hdiam, hlow, _⟩ := zd_delta_growth hd n (le_of_max_le_left hn) l0 hl0 hst0
    have hr := real_lower hd K n (le_of_max_le_right hn) hlow
    have hle : ∑ i, |v.1 i| ≤ K := by
      have h1 : ((∑ i, |v.1 i| : ℤ) : ℝ) < K := lt_of_lt_of_le hv hr
      have h2 : (∑ i, |v.1 i| : ℤ) < K := by exact_mod_cast h1
      exact h2.le
    have h0 := hdiam v.1 hle
    have hleg0 : (zd d).IsLegal (zdSandpile (η + Pi.single 0 (n : ℤ))) l0 := by
      refine Digraph.isLegal_mono (zd d) l0 _ _ ?_ hl0
      intro w
      have := hη0 w.1
      show (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) w.1 ≤ η w.1 + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) w.1
      linarith
    have h3 := (zd d).count_le_of_isStable_of_isLegal _ l l0 hst hleg0 v
    have h4 : zdCnt l0 v.1 = l0.count v := zdCnt_eq_count l0 v
    show 0 < l.count v
    omega

end GrowthRates2

end LaplacianGrowth
