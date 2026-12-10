import LaplacianGrowth.Sandpile.GrowthInfinite

/-!
# The one-dimensional correction and its minimum over the coordinates

Second step of `p.compact-growth-sandpile` (`chapter-sandpile.tex`, lines 1701-1761). On `ℤ` the sandpile
`(b+1) 1_{[-M,M]}` stabilizes and no grain leaves `[-R, R]`, `R = M + (b+1)(2M+1)`
(`l.lemma:stabilize-on-infinite-graph`, here `zd_stabilize` for `d = 1`). Its odometer `g` is a nonnegative function
vanishing outside `[-R, R]` with `g(j+1) + g(j-1) - 2 g(j) ≤ 1 - (b+1) 1_{|j| ≤ M}` (stability of the final sandpile).
`bgW g` is `w(x) = min_i g(x_i)`; `Δw ≤ 1` everywhere and `Δw ≤ -b` on the cube `{|x|_∞ ≤ M}`
(`eq:ptwisemonotonicity-of-laplacian`).
-/

namespace LaplacianGrowth

section Background

/-- The properties of the odometer `g` of `(b+1) 1_{[-M,M]}` on `ℤ` that are used in the second step. -/
structure BgSpec (b M : ℤ) (g : ℤ → ℤ) : Prop where
  nonneg : ∀ j, 0 ≤ g j
  vanish : ∀ j, M + (b + 1) * (2 * M + 1) < |j| → g j = 0
  second : ∀ j, g (j + 1) + g (j - 1) - 2 * g j ≤ 1 - (b + 1) * (if |j| ≤ M then 1 else 0)

theorem zd_laplacianZ_one (f : (Fin 1 → ℤ) → ℤ) (j : ℤ) :
    (zd 1).laplacianZ f (fun _ => j) = f (fun _ => j + 1) + f (fun _ => j - 1) - 2 * f (fun _ => j) := by
  rw [zd_laplacianZ_nbrs, ← zd_sum_head_nbrs f, zd_sum_head, Fin.sum_univ_one]
  have h1 : ((fun _ : Fin 1 => j) + Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) = fun _ => j + 1 := by
    funext k
    fin_cases k
    simp
  have h2 : ((fun _ : Fin 1 => j) - Pi.single 0 (1 : ℤ) : Fin 1 → ℤ) = fun _ => j - 1 := by
    funext k
    fin_cases k
    simp
  rw [h1, h2]
  push_cast
  ring

/-- The one-dimensional step of the proof of `p.compact-growth-sandpile`. -/
theorem zd_background (b M : ℤ) (hb : 0 ≤ b) (hM : 1 ≤ M) : ∃ g : ℤ → ℤ, BgSpec b M g := by
  classical
  let σ₁ : (Fin 1 → ℤ) → ℤ := fun x => if |x 0| ≤ M then b + 1 else 0
  let S : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
  have hmem : ∀ x : Fin 1 → ℤ, x ∈ S ↔ |x 0| ≤ M := by
    intro x
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
    constructor
    · intro h
      exact h 0
    · intro h k
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
      exact h
  have hS : ∀ x, x ∉ S → σ₁ x = 0 := by
    intro x hx
    have : ¬ |x 0| ≤ M := fun h => hx ((hmem x).2 h)
    simp [σ₁, this]
  have h0 : ∀ x, 0 ≤ σ₁ x := by
    intro x
    simp only [σ₁]
    split_ifs <;> omega
  have hcard : S.card = (2 * M + 1).toNat := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    omega
  have hN : ∑ x ∈ S, σ₁ x = (b + 1) * (2 * M + 1) := by
    rw [Finset.sum_congr rfl (fun x hx => by simp [σ₁, (hmem x).1 hx] : ∀ x ∈ S, σ₁ x = b + 1)]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]
    ring
  obtain ⟨hstab, hno⟩ := zd_stabilize (le_refl 1) σ₁ h0 S hS _ hN
  obtain ⟨l, hl, hst⟩ := hstab
  refine ⟨fun j => (zdCnt l (fun _ => j) : ℤ), ⟨fun j => by positivity, fun j hj => ?_, fun j => ?_⟩⟩
  · have := hno l hl (fun _ => j) (by
      intro y hy hyne
      have hy' := (hmem y).1 hy
      have h1 : |j| - |y 0| ≤ |y 0 - j| := by
        have := abs_sub_abs_le_abs_sub j (y 0)
        rwa [abs_sub_comm] at this
      rw [Fin.sum_univ_one]
      show (b + 1) * (2 * M + 1) < |y 0 - j|
      omega)
    simpa using this
  · have h1 := zd_stable_apply (le_refl 1) σ₁ l hst (fun _ => j)
    rw [zd_laplacianZ_one] at h1
    have h2 : σ₁ (fun _ => j) = if |j| ≤ M then b + 1 else 0 := rfl
    rw [h2] at h1
    by_cases hj : |j| ≤ M
    · rw [if_pos hj] at h1 ⊢
      push_cast at h1 ⊢
      omega
    · rw [if_neg hj] at h1 ⊢
      push_cast at h1 ⊢
      omega

end Background

section Min

variable {d : ℕ} {b M : ℤ} {g : ℤ → ℤ}

/-- `w(x) = min_i g(x_i)`. -/
def bgW (g : ℤ → ℤ) (hne : (Finset.univ : Finset (Fin d)).Nonempty) (x : Fin d → ℤ) : ℤ :=
  Finset.univ.inf' hne fun i => g (x i)

theorem bgW_le (hne : (Finset.univ : Finset (Fin d)).Nonempty) (x : Fin d → ℤ) (i : Fin d) :
    bgW g hne x ≤ g (x i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem bgW_nonneg (hg : BgSpec b M g) (hne : (Finset.univ : Finset (Fin d)).Nonempty) (x : Fin d → ℤ) :
    0 ≤ bgW g hne x :=
  (Finset.le_inf'_iff hne _).2 fun i _ => hg.nonneg (x i)

/-- `w` vanishes outside the cube `{|x|_∞ ≤ R}`. -/
theorem bgW_le_of_pos (hg : BgSpec b M g) (hne : (Finset.univ : Finset (Fin d)).Nonempty) {x : Fin d → ℤ}
    (h : 0 < bgW g hne x) (i : Fin d) : |x i| ≤ M + (b + 1) * (2 * M + 1) := by
  by_contra hc
  have h1 := hg.vanish (x i) (not_le.1 hc)
  have h2 := bgW_le (g := g) hne x i
  omega

/-- The pointwise inequality `Δ min ≤ Δ` at an index where the minimum is attained
(`eq:ptwisemonotonicity-of-laplacian`): `Δ w (x) ≤ g(x_i + 1) + g(x_i - 1) - 2 g(x_i)`. -/
theorem bgW_laplacian_le (hne : (Finset.univ : Finset (Fin d)).Nonempty) (x : Fin d → ℤ) :
    ∃ i : Fin d, (zd d).laplacianZ (bgW g hne) x ≤ g (x i + 1) + g (x i - 1) - 2 * g (x i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne fun i => g (x i)
  refine ⟨i, ?_⟩
  have hwi : bgW g hne x = g (x i) := hi
  rw [zd_laplacianZ_nbrs, hwi]
  have h1 : ∑ y ∈ zdNbrs d x, bgW g hne y ≤ ∑ y ∈ zdNbrs d x, g (y i) :=
    Finset.sum_le_sum fun y _ => bgW_le hne y i
  have h2 : ∑ y ∈ zdNbrs d x, g (y i) = ∑ j : Fin d, (g ((x + (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) +
      g ((x - (Pi.single j (1 : ℤ) : Fin d → ℤ)) i)) := by
    rw [← zd_sum_head_nbrs (fun y => g (y i)) x]
    exact zd_sum_head (fun y => g (y i)) x
  have h3 : ∑ j : Fin d, (g ((x + (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) + g ((x - (Pi.single j (1 : ℤ) : Fin d → ℤ)) i)) =
      ∑ j : Fin d, (2 * g (x i) + if j = i then (g (x i + 1) + g (x i - 1) - 2 * g (x i)) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp
      try ring
    · simp [Ne.symm hj, hj]
      try ring
  rw [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq'] at h2
  simp only [Finset.mem_univ, if_true, nsmul_eq_mul] at h2
  nlinarith

theorem bgW_laplacian_le_one (hb : 0 ≤ b) (hg : BgSpec b M g) (hne : (Finset.univ : Finset (Fin d)).Nonempty)
    (x : Fin d → ℤ) : (zd d).laplacianZ (bgW g hne) x ≤ 1 := by
  obtain ⟨i, hi⟩ := bgW_laplacian_le (g := g) hne x
  have := hg.second (x i)
  have h0 : 0 ≤ (b + 1) * (if |x i| ≤ M then 1 else 0) := by
    split_ifs <;> nlinarith
  linarith

theorem bgW_laplacian_le_neg (hg : BgSpec b M g) (hne : (Finset.univ : Finset (Fin d)).Nonempty)
    (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ M) : (zd d).laplacianZ (bgW g hne) x ≤ -b := by
  obtain ⟨i, hi⟩ := bgW_laplacian_le (g := g) hne x
  have := hg.second (x i)
  rw [if_pos (hx i)] at this
  linarith

end Min

end LaplacianGrowth
