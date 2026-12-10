import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Potential.FiniteMaximum

/-!
# Quadrature inequalities (`t.divsandquadrature`)

`chapter-divisible-sandpile.tex`, lines 52-123.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)


omit [DecidableEq V] in
/-- Helper: a nonnegative function vanishing at `x` has nonnegative Laplacian at `x` (book line 103: `Δh ≥ 0` off `A`). -/
theorem quad_laplacian_nonneg_of_zero (h : V → ℝ) (hnn : ∀ y, 0 ≤ h y) (x : V) (hx : h x = 0) :
    0 ≤ G.laplacian h x := by
  unfold laplacian
  refine Finset.sum_nonneg fun i _ => ?_
  have := hnn (G.head x i)
  linarith

omit [DecidableEq V] in
/-- Helper: the Laplacian of a finitely supported `u` is finitely supported. The neighbours of `supp u` are finite
(out-degrees are finite, and by symmetry the in-neighbours of `s` are the heads of `s`). -/
theorem quad_support_laplacian (hsym : G.IsSymmetric) (u : V → ℝ) (hu : (Function.support u).Finite) :
    (Function.support (G.laplacian u)).Finite := by
  refine (hu.union (hu.biUnion fun s _ => Set.finite_range (G.head s))).subset fun x hx => ?_
  by_contra hxT
  have hux : u x = 0 := by
    by_contra h0
    exact hxT (Set.mem_union_left _ (Function.mem_support.2 h0))
  have hnb : ∀ i, u (G.head x i) = 0 := by
    intro i
    by_contra h0
    obtain ⟨j, hj⟩ := (hsym x (G.head x i)).1 ⟨i, rfl⟩
    exact hxT (Set.mem_union_right _ (Set.mem_biUnion (Function.mem_support.2 h0) ⟨j, hj⟩))
  exact Function.mem_support.1 hx (by simp [laplacian, hux, hnb])

/-- Existence (book lines 69-84): `σ_∞ ≤ 1`, `σ_∞ - σ = Δu_∞` has finite support, and
`⟨σ_∞ - σ, h⟩ = ⟨u_∞, Δh⟩ ≤ 0` when `Δh ≤ 0` on `{σ_∞ = 1}`. -/
theorem divFinal_quadrature (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V) (hv : IsThorough v) :
    G.divFinal σ v ≤ 1 ∧ (Function.support (G.divFinal σ v - σ)).Finite ∧
      ∀ h : V → ℝ, (∀ x, G.divFinal σ v x = 1 → G.laplacian h x ≤ 0) →
        ∑ᶠ x, (G.divFinal σ v x - σ x) * h x ≤ 0 := by
  have hdeg : ∀ x, 1 ≤ G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  obtain ⟨hstab, hfinS⟩ := divStabilizes_of_finite_support G hs hsym hc σ hσ
  -- `u_∞` has finite support (book line 70)
  have hfinU : (Function.support (fun y => (G.divOdometerLim σ v y).toReal)).Finite := by
    refine (hfinS v hv).subset fun x hx => ?_
    have hne : (G.divOdometerLim σ v x).toReal ≠ 0 := Function.mem_support.1 hx
    show 0 < G.divOdometerLim σ v x
    exact pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
  obtain ⟨-, hmem, -⟩ := divOdometerLim_isLeast G hs hdeg σ hstab v hv
  obtain ⟨-, hup⟩ := hmem
  have hfin_eq : ∀ x, G.divFinal σ v x - σ x = G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) x := by
    intro x
    simp [divFinal]
  have hsupp : (Function.support (G.divFinal σ v - σ)).Finite := by
    have hfun : G.divFinal σ v - σ = G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) :=
      funext hfin_eq
    rw [hfun]
    exact quad_support_laplacian G hsym _ hfinU
  refine ⟨hup, hsupp, fun h hh => ?_⟩
  have hsum : ∑ᶠ x, (G.divFinal σ v x - σ x) * h x
      = ∑ᶠ x, G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) x * h x :=
    finsum_congr fun x => by rw [hfin_eq x]
  -- each term `u_∞(x) Δh(x) ≤ 0`: if `u_∞(x) > 0` then `σ_∞(x) = 1` (book line 79-80)
  have hterm : ∀ x, (G.divOdometerLim σ v x).toReal * G.laplacian h x ≤ 0 := by
    intro x
    by_cases hpos : 0 < G.divOdometerLim σ v x
    · exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (hh x (divFinal_eq_one_of_pos G hs hdeg σ hstab v hv x hpos))
    · have h0 : G.divOdometerLim σ v x = 0 := le_antisymm (not_lt.1 hpos) zero_le
      simp [h0]
  rw [hsum, finsum_laplacian_mul_eq G hs hsym _ h hfinU]
  exact finsum_induction (fun a => a ≤ 0) le_rfl (fun _ _ ha hb => add_nonpos ha hb) hterm

omit [DecidableEq V] in
/-- Uniqueness, book lines 88-89: since `σ` and `η - σ` have finite support, so does `η`, and `A = {η = 1} ∪ {z}` is
finite. -/
theorem quad_finite_A (σ : V → ℝ) (hσ : (Function.support σ).Finite) (η : V → ℝ)
    (hηs : (Function.support (η - σ)).Finite) (z : V) : ({x | η x = 1} ∪ {z} : Set V).Finite := by
  -- `η` has finite support, since `η = (η - σ) + σ`
  have hηfin : (Function.support η).Finite := by
    refine (hηs.union hσ).subset fun x hx => ?_
    have hηx : η x ≠ 0 := Function.mem_support.1 hx
    by_contra hno
    have h1 : η x - σ x = 0 := by
      by_contra h1
      exact hno (Set.mem_union_left _ (Function.mem_support.2 h1))
    have h2 : σ x = 0 := by
      by_contra h2
      exact hno (Set.mem_union_right _ (Function.mem_support.2 h2))
    exact hηx (by linarith)
  refine Set.Finite.union (hηfin.subset fun x hx => ?_) (Set.finite_singleton z)
  have hx' : η x = 1 := hx
  exact Function.mem_support.2 (by rw [hx']; exact one_ne_zero)

/-- Uniqueness, book lines 110-119: from `⟨η - σ, h⟩ ≤ 0 ≤ ⟨ξ - σ, h⟩`, and since `h ≥ 0` vanishes outside `A`, `η = 1 ≥ ξ` on
`A ∖ {z}` and `(η(z) - ξ(z)) h(z) > 0`, we get `0 ≥ ⟨η - ξ, h⟩ ≥ (η(z) - ξ(z)) h(z) > 0`, a contradiction. -/
theorem quad_pairing_contra (σ η ξ h : V → ℝ) (hξ1 : ξ ≤ 1)
    (hηs : (Function.support (η - σ)).Finite) (hξs : (Function.support (ξ - σ)).Finite)
    {A : Set V} (hAfin : A.Finite) {z : V} (hmemA : ∀ x, x ∈ A ↔ (η x = 1 ∨ x = z)) (hzA : z ∈ A)
    (hnn' : ∀ y, 0 ≤ h y) (hout : ∀ x, x ∉ A → h x = 0) (hpos : 0 < h z) (hz : ξ z < η z)
    (Q1 : ∑ᶠ x, (η x - σ x) * h x ≤ 0) (Q2 : ∑ᶠ x, (ξ x - σ x) * (-h x) ≤ 0) : False := by
  -- a common finite index set `F` for all the sums
  obtain ⟨F, hF⟩ : ∃ F : Finset V, ∀ x, (η x - σ x ≠ 0 ∨ ξ x - σ x ≠ 0 ∨ x ∈ A) → x ∈ F :=
    ⟨hηs.toFinset ∪ hξs.toFinset ∪ hAfin.toFinset, fun x hx => by
      rcases hx with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hηs.mem_toFinset.2 (Function.mem_support.2 h1)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (hξs.mem_toFinset.2 (Function.mem_support.2 h2)))
      · exact Finset.mem_union_right _ (hAfin.mem_toFinset.2 h3)⟩
  have hsup1 : ∑ᶠ x, (η x - σ x) * h x = ∑ x ∈ F, (η x - σ x) * h x := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    rw [Finset.mem_coe]
    refine hF x (Or.inl fun h0 => ?_)
    have hx' : (η x - σ x) * h x ≠ 0 := Function.mem_support.1 hx
    exact hx' (by rw [h0, zero_mul])
  have hsup2 : ∑ᶠ x, (ξ x - σ x) * (-h x) = ∑ x ∈ F, (ξ x - σ x) * (-h x) := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    rw [Finset.mem_coe]
    refine hF x (Or.inr (Or.inl fun h0 => ?_))
    have hx' : (ξ x - σ x) * (-h x) ≠ 0 := Function.mem_support.1 hx
    exact hx' (by rw [h0, zero_mul])
  have hQ1 : ∑ x ∈ F, (η x - σ x) * h x ≤ 0 := by
    rw [← hsup1]
    exact Q1
  have hQ2 : ∑ x ∈ F, (ξ x - σ x) * (-h x) ≤ 0 := by
    rw [← hsup2]
    exact Q2
  -- `⟨η - ξ, h⟩ = ⟨η - σ, h⟩ + ⟨ξ - σ, -h⟩ ≤ 0`
  have hsplit : ∑ x ∈ F, (η x - ξ x) * h x
      = ∑ x ∈ F, (η x - σ x) * h x + ∑ x ∈ F, (ξ x - σ x) * (-h x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- each term `(η x - ξ x) h x ≥ 0`: off `A`, `h = 0`; on `A ∖ {z}`, `η = 1 ≥ ξ`; at `z`, `η z > ξ z`
  have hnonneg : ∀ x, 0 ≤ (η x - ξ x) * h x := by
    intro x
    by_cases hxA : x ∈ A
    · rcases (hmemA x).1 hxA with hx1 | hxz
      · have hξx : ξ x ≤ 1 := hξ1 x
        exact mul_nonneg (by linarith) (hnn' x)
      · rw [hxz]
        exact mul_nonneg (by linarith) (hnn' z)
    · simp [hout x hxA]
  have hzF : z ∈ F := hF z (Or.inr (Or.inr hzA))
  have hlow : (η z - ξ z) * h z ≤ ∑ x ∈ F, (η x - ξ x) * h x :=
    Finset.single_le_sum (fun x _ => hnonneg x) hzF
  have hpos' : 0 < (η z - ξ z) * h z := mul_pos (by linarith) hpos
  linarith

/-- Core of uniqueness (book lines 86-123), for one ordered pair: no `z` has `ξ z < η z`. Assembly in the printed order: `A` is
finite (`quad_finite_A`, lines 88-89), the Dirichlet problem (lines 91-103), superharmonicity of `h` and `-h` (lines 105-107),
the two quadrature inequalities (lines 107-111) and the contradiction (`quad_pairing_contra`, lines 112-119). -/
theorem quad_no_gap (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (η ξ : V → ℝ) (hη1 : η ≤ 1) (hξ1 : ξ ≤ 1)
    (hηs : (Function.support (η - σ)).Finite) (hξs : (Function.support (ξ - σ)).Finite)
    (hηq : ∀ h : V → ℝ, (∀ x, η x = 1 → G.laplacian h x ≤ 0) → ∑ᶠ x, (η x - σ x) * h x ≤ 0)
    (hξq : ∀ h : V → ℝ, (∀ x, ξ x = 1 → G.laplacian h x ≤ 0) → ∑ᶠ x, (ξ x - σ x) * h x ≤ 0)
    (z : V) (hz : ξ z < η z) : False := by
  have hηz : η z ≤ 1 := hη1 z
  -- `A = {η = 1} ∪ {z}` is finite, nonempty, and proper (book lines 88-89)
  obtain ⟨A, hAdef⟩ : ∃ A : Set V, A = {x | η x = 1} ∪ {z} := ⟨_, rfl⟩
  have hmemA : ∀ x, x ∈ A ↔ (η x = 1 ∨ x = z) := by
    intro x
    simp only [hAdef, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hAfin : A.Finite := hAdef ▸ quad_finite_A σ hσ η hηs z
  have hAne : A ≠ Set.univ := by
    intro hAu
    exact Set.infinite_univ (α := V) (by rw [← hAu]; exact hAfin)
  have hzA : z ∈ A := (hmemA z).2 (Or.inr rfl)
  -- the finite Dirichlet problem `Δh = -δ_z` on `A`, `h = 0` off `A`
  obtain ⟨h, hdir, hout, hnn, hpos⟩ := exists_dirichlet_neg_single G hs hsym hc A hAfin hAne z hzA
  have hnn' : ∀ y, 0 ≤ h y := fun y => hnn y
  -- `Δh ≤ 0` on `{η = 1} ⊆ A`
  have hLe : ∀ x, η x = 1 → G.laplacian h x ≤ 0 := by
    intro x hx
    have hxA : x ∈ A := (hmemA x).2 (Or.inl hx)
    rw [hdir x hxA]
    have : (0 : ℝ) ≤ if x = z then 1 else 0 := by split_ifs <;> norm_num
    linarith
  -- `Δh ≥ 0` off `z`
  have hGe : ∀ x, x ≠ z → 0 ≤ G.laplacian h x := by
    intro x hxz
    by_cases hxA : x ∈ A
    · simp [hdir x hxA, hxz]
    · exact quad_laplacian_nonneg_of_zero G h hnn' x (hout x hxA)
  -- `-h` is superharmonic on `{ξ = 1}`, since `z ∉ {ξ = 1}`
  have hξLe : ∀ x, ξ x = 1 → G.laplacian (fun y => -h y) x ≤ 0 := by
    intro x hx
    have hxz : x ≠ z := by
      rintro rfl
      linarith
    rw [fmax_lap_neg]
    linarith [hGe x hxz]
  have Q1 : ∑ᶠ x, (η x - σ x) * h x ≤ 0 := hηq h hLe
  have Q2 : ∑ᶠ x, (ξ x - σ x) * (-h x) ≤ 0 := hξq (fun y => -h y) hξLe
  exact quad_pairing_contra σ η ξ h hξ1 hηs hξs hAfin hmemA hzA hnn' hout hpos hz Q1 Q2

/-- Uniqueness (book lines 86-123). -/
theorem eq_of_quadrature (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (η ξ : V → ℝ) (hη1 : η ≤ 1) (hξ1 : ξ ≤ 1)
    (hηs : (Function.support (η - σ)).Finite) (hξs : (Function.support (ξ - σ)).Finite)
    (hηq : ∀ h : V → ℝ, (∀ x, η x = 1 → G.laplacian h x ≤ 0) → ∑ᶠ x, (η x - σ x) * h x ≤ 0)
    (hξq : ∀ h : V → ℝ, (∀ x, ξ x = 1 → G.laplacian h x ≤ 0) → ∑ᶠ x, (ξ x - σ x) * h x ≤ 0) : η = ξ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact quad_no_gap G hs hsym hc σ hσ ξ η hξ1 hη1 hξs hηs hξq hηq z hlt
  · exact quad_no_gap G hs hsym hc σ hσ η ξ hη1 hξ1 hηs hξs hηq hξq z hgt

end LaplacianGrowth.Digraph
