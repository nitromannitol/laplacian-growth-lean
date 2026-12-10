import LaplacianGrowth.Potential.PotentialKernel

/-!
# `t.greenasymp`, stage S: the symmetries of the lattice

`chapter-discrete-potential-theory.tex` (pin `65beea4`), lines 2155-2158 and 2301-2302: "after permuting and reflecting the coordinates, the last coordinate
of `x` is `m = max_j |x_j|`", "by the symmetries of the lattice, we may write `x = (u, m)` with `m = max_j |x_j| ≥ |x|/√d`; in particular `m ≥ 1` if `x ≠ 0`".

FILL (the book states this without proof): the Green function `𝒢` (`d ≥ 3`) and the potential kernel `a` are invariant under every symmetry
`y ↦ (ε_l y_{π(l)})_l` (a permutation `π` of the coordinates and signs `ε_l = ±1`). The invariance is proved for the transition probabilities
`P_y{X_k = x}` of simple random walk by induction on `k` with the first-step decomposition (`walkProb_succ`): the sum over the `2d` neighbours of a
site is unchanged by the symmetry (`IsLatticeSymm.sum_nbr`). It gives `𝒢_n(σx) = 𝒢_n(x)` and so the invariance of `𝒢` and of `a`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.GreenAsymptotics

open LaplacianGrowth

/-- `P_y{X_k = x}` for simple random walk on `ℤ^d`. -/
noncomputable def walkProb (d k : ℕ) (y x : Fin d → ℤ) : ℝ :=
  (driverLaw {ω : ℕ → ℝ | (zd d).walkPath y ω k = x}).toReal

theorem measurableSet_walk_eq' (d : ℕ) (y x : Fin d → ℤ) (k : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath y ω k = x} :=
  (Digraph.measurable_walkPath_apply (zd d) y k) (measurableSet_singleton x)

theorem walkProb_zero (d : ℕ) (y x : Fin d → ℤ) : walkProb d 0 y x = if y = x then 1 else 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold walkProb
  by_cases h : y = x
  · have : {ω : ℕ → ℝ | (zd d).walkPath y ω 0 = x} = Set.univ := by
      ext ω; simpa [Digraph.walkPath] using h
    rw [this, measure_univ, if_pos h]
    simp
  · have : {ω : ℕ → ℝ | (zd d).walkPath y ω 0 = x} = ∅ := by
      ext ω; simpa [Digraph.walkPath] using h
    rw [this, if_neg h]
    simp

/-- First-step decomposition: `P_y{X_{k+1} = x} = (1/2d) ∑_{z ∼ y} P_z{X_k = x}`. -/
theorem walkProb_succ (d : ℕ) (hd : 0 < d) (k : ℕ) (y x : Fin d → ℤ) :
    walkProb d (k + 1) y x = (2 * (d : ℝ))⁻¹ *
      ∑ i : Fin d, (walkProb d k (y + Pi.single i 1) x + walkProb d k (y - Pi.single i 1) x) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hdeg : 0 < (zd d).deg y := by simp [zd]; omega
  have h1 := Digraph.driverLaw_walkPath_firstStep (zd d) y hdeg (fun p => p (k + 1) = x)
    (fun y' => measurableSet_walk_eq' d y' x k)
  have h2 : walkProb d (k + 1) y x =
      ((zd d).deg y : ℝ)⁻¹ * ∑ i : Fin ((zd d).deg y), walkProb d k ((zd d).head y i) x := by
    unfold walkProb
    have hd0 : ((zd d).deg y : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')
    rw [h1, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hd0 (measure_ne_top _ _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rfl
  rw [h2, DiagonalPotential.sum_head_apply d (fun w => walkProb d k w x) y]
  have : ((zd d).deg y : ℝ) = 2 * d := by simp [zd]
  rw [this]

/-! ### Symmetries of the lattice -/

/-- A symmetry of `ℤ^d` for the walk: an injective map fixing the origin that commutes with the sum over the `2d` neighbours. -/
structure IsLatticeSymm (d : ℕ) (σ : (Fin d → ℤ) → (Fin d → ℤ)) : Prop where
  injective : Function.Injective σ
  map_zero : σ 0 = 0
  sum_nbr : ∀ (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ),
    ∑ i : Fin d, (f (σ y + Pi.single i 1) + f (σ y - Pi.single i 1)) =
      ∑ i : Fin d, (f (σ (y + Pi.single i 1)) + f (σ (y - Pi.single i 1)))

/-- The transition probabilities are invariant under a symmetry. -/
theorem walkProb_symm (d : ℕ) (hd : 0 < d) {σ : (Fin d → ℤ) → (Fin d → ℤ)} (hσ : IsLatticeSymm d σ) (k : ℕ) :
    ∀ y x : Fin d → ℤ, walkProb d k (σ y) (σ x) = walkProb d k y x := by
  induction k with
  | zero =>
    intro y x
    rw [walkProb_zero, walkProb_zero]
    simp [hσ.injective.eq_iff]
  | succ k ih =>
    intro y x
    have h := hσ.sum_nbr (fun z => walkProb d k z (σ x)) y
    rw [walkProb_succ d hd, walkProb_succ d hd, h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [ih, ih]

theorem zdGreenN_symm (d : ℕ) (hd : 0 < d) {σ : (Fin d → ℤ) → (Fin d → ℤ)} (hσ : IsLatticeSymm d σ) (n : ℕ)
    (x : Fin d → ℤ) : zdGreenN d n (σ x) = zdGreenN d n x := by
  unfold zdGreenN
  have : ∀ k, (driverLaw {ω : ℕ → ℝ | (zd d).walkPath 0 ω k = σ x}).toReal =
      (driverLaw {ω : ℕ → ℝ | (zd d).walkPath 0 ω k = x}).toReal := fun k => by
    have h := walkProb_symm d hd hσ k 0 x
    rw [hσ.map_zero] at h
    exact h
  simp only [this]

theorem potentialKernel_symm (d : ℕ) (hd : 0 < d) {σ : (Fin d → ℤ) → (Fin d → ℤ)} (hσ : IsLatticeSymm d σ)
    (x : Fin d → ℤ) : potentialKernel d (σ x) = potentialKernel d x := by
  unfold potentialKernel
  simp only [zdGreenN_symm d hd hσ]

theorem zdGreen_symm (d : ℕ) (hd : 0 < d) {σ : (Fin d → ℤ) → (Fin d → ℤ)} (hσ : IsLatticeSymm d σ)
    (x : Fin d → ℤ) : zdGreen d (σ x) = zdGreen d x := by
  unfold zdGreen
  split_ifs
  · rw [potentialKernel_symm d hd hσ]
  · simp only [zdGreenN_symm d hd hσ]

/-! ### Permutations of the coordinates and sign changes -/

/-- The symmetry `y ↦ (ε_l y_{π(l)})_l`. -/
def symmFun {d : ℕ} (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (y : Fin d → ℤ) : Fin d → ℤ :=
  fun l => ε l * y (π l)

theorem symmFun_add_single {d : ℕ} (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (y : Fin d → ℤ) (l : Fin d) :
    symmFun π ε (y + Pi.single (π l) 1) = symmFun π ε y + Pi.single l (ε l) := by
  ext m
  by_cases h : m = l
  · subst h
    simp [symmFun]
    ring
  · simp [symmFun, h, π.injective.eq_iff]

theorem symmFun_sub_single {d : ℕ} (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (y : Fin d → ℤ) (l : Fin d) :
    symmFun π ε (y - Pi.single (π l) 1) = symmFun π ε y - Pi.single l (ε l) := by
  ext m
  by_cases h : m = l
  · subst h
    simp [symmFun]
    ring
  · simp [symmFun, h, π.injective.eq_iff]

theorem isLatticeSymm_symmFun {d : ℕ} (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    IsLatticeSymm d (symmFun π ε) where
  injective := by
    intro y y' h
    funext k
    have := congrFun h (π.symm k)
    simp only [symmFun, Equiv.apply_symm_apply] at this
    rcases hε (π.symm k) with h1 | h1 <;> rw [h1] at this <;> linarith
  map_zero := by
    funext l
    simp [symmFun]
  sum_nbr := by
    intro f y
    have h1 : ∑ i : Fin d, (f (symmFun π ε (y + Pi.single i 1)) + f (symmFun π ε (y - Pi.single i 1))) =
        ∑ l : Fin d, (f (symmFun π ε (y + Pi.single (π l) 1)) + f (symmFun π ε (y - Pi.single (π l) 1))) :=
      (Equiv.sum_comp π (fun i => f (symmFun π ε (y + Pi.single i 1)) + f (symmFun π ε (y - Pi.single i 1)))).symm
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [symmFun_add_single, symmFun_sub_single]
    rcases hε l with h | h
    · rw [h]
    · rw [h, Pi.single_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem zdNorm_symmFun {d : ℕ} (π : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (hε : ∀ l, ε l = 1 ∨ ε l = -1)
    (y : Fin d → ℤ) : zdNorm (symmFun π ε y) = zdNorm y := by
  unfold zdNorm
  congr 1
  have h1 : ∀ l, (((symmFun π ε y l : ℤ) : ℝ)) ^ 2 = ((y (π l) : ℤ) : ℝ) ^ 2 := by
    intro l
    simp only [symmFun]
    rcases hε l with h | h <;> rw [h] <;> push_cast <;> ring
  simp only [h1]
  exact Equiv.sum_comp π (fun k => ((y k : ℤ) : ℝ) ^ 2)

/-! ### The reduction of the book (2301-2302) -/

/-- Book 2301-2302 ("by the symmetries of the lattice, we may write `x = (u, m)` with `m = max_j |x_j|`"): for every `x ∈ ℤ^{e+1}` there is `x'` with
the same `𝒢` and the same `a`, the same norm, last coordinate `m = x'_e = max_j |x'_j| ≥ 0`, `|x| ≤ √(e+1) m`, and `m ≥ 1` if `x ≠ 0`. -/
theorem reduce (e : ℕ) (x : Fin (e + 1) → ℤ) : ∃ x' : Fin (e + 1) → ℤ,
    zdGreen (e + 1) x' = zdGreen (e + 1) x ∧ potentialKernel (e + 1) x' = potentialKernel (e + 1) x ∧
      zdNorm x' = zdNorm x ∧ (∀ l, |x' l| ≤ x' (Fin.last e)) ∧
      zdNorm x ≤ Real.sqrt (e + 1) * ((x' (Fin.last e) : ℤ) : ℝ) ∧ (x ≠ 0 → 1 ≤ x' (Fin.last e)) := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l : Fin (e + 1) => |x l|)
  set π : Equiv.Perm (Fin (e + 1)) := Equiv.swap j (Fin.last e) with hπ
  set ε : Fin (e + 1) → ℤ := fun l => if l = Fin.last e then (if 0 ≤ x j then 1 else -1) else 1 with hε
  have hε1 : ∀ l, ε l = 1 ∨ ε l = -1 := by
    intro l
    simp only [hε]
    split_ifs <;> simp
  have hsym := isLatticeSymm_symmFun π ε hε1
  have hlast : symmFun π ε x (Fin.last e) = |x j| := by
    simp only [symmFun, hε, hπ, Equiv.swap_apply_right, if_true]
    by_cases h : 0 ≤ x j
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hall : ∀ l, |symmFun π ε x l| ≤ symmFun π ε x (Fin.last e) := by
    intro l
    rw [hlast]
    simp only [symmFun, abs_mul]
    rcases hε1 l with h | h <;> rw [h] <;> simpa using hj (π l)
  have hnorm := zdNorm_symmFun π ε hε1 x
  have hm0 : 0 ≤ symmFun π ε x (Fin.last e) := by rw [hlast]; exact abs_nonneg _
  refine ⟨symmFun π ε x, zdGreen_symm (e + 1) (by omega) hsym x, potentialKernel_symm (e + 1) (by omega) hsym x,
    hnorm, hall, ?_, fun hx0 => ?_⟩
  · -- `|x| ≤ √(e+1) m`
    rw [← hnorm]
    unfold zdNorm
    have hmR : (0 : ℝ) ≤ ((symmFun π ε x (Fin.last e) : ℤ) : ℝ) := by exact_mod_cast hm0
    rw [← Real.sqrt_sq hmR, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (((symmFun π ε x i : ℤ)) : ℝ) ^ 2 ≤ ∑ _i : Fin (e + 1), ((symmFun π ε x (Fin.last e) : ℤ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have h := hall i
            have h' : |((symmFun π ε x i : ℤ) : ℝ)| ≤ ((symmFun π ε x (Fin.last e) : ℤ) : ℝ) := by exact_mod_cast h
            exact sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2
      _ = ((e : ℝ) + 1) * ((symmFun π ε x (Fin.last e) : ℤ) : ℝ) ^ 2 := by simp
  · -- `m ≥ 1` if `x ≠ 0`
    by_contra hlt
    have hm : symmFun π ε x (Fin.last e) = 0 := by omega
    have : ∀ l, symmFun π ε x l = 0 := fun l => abs_nonpos_iff.1 (by have := hall l; rw [hm] at this; exact this)
    apply hx0
    funext l
    have hl := this (π.symm l)
    simp only [symmFun, Equiv.apply_symm_apply] at hl
    rcases hε1 (π.symm l) with h | h <;> rw [h] at hl <;> simpa using hl

end LaplacianGrowth.GreenAsymptotics

/-! Moved from `Growth/ExternalDLA/HighDimAncestral.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExternalDLA.HighDimAncestral

noncomputable section

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
variable {d : ℕ}

/-- `𝒢` is even (line 706). -/
theorem zdGreen_neg (hd : 1 ≤ d) (x : Fin d → ℤ) : zdGreen d (-x) = zdGreen d x := by
  have h := GreenAsymptotics.zdGreen_symm d (by omega)
    (GreenAsymptotics.isLatticeSymm_symmFun (Equiv.refl (Fin d)) (fun _ => -1) fun _ => Or.inr rfl) x
  have hx : GreenAsymptotics.symmFun (Equiv.refl (Fin d)) (fun _ => -1) x = -x := by
    funext l
    simp [GreenAsymptotics.symmFun]
  rwa [hx] at h

end

end LaplacianGrowth.ExternalDLA.HighDimAncestral

/-! Moved from `Growth/ExternalDLA/HighDimHarmonicGreen.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExternalDLA.HighDimHarmonic

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal
variable {d : ℕ}

/-- `𝒢(x - y) = 𝒢(y - x)` (`𝒢` is even, line 706). -/
theorem zdGreen_sub_comm (hd : 1 ≤ d) (x y : Fin d → ℤ) : zdGreen d (x - y) = zdGreen d (y - x) := by
  rw [← neg_sub, ExternalDLA.HighDimAncestral.zdGreen_neg hd]

end

end LaplacianGrowth.ExternalDLA.HighDimHarmonic
