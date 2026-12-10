import LaplacianGrowth.Potential.BallExit

/-!
# Exit values on an infinite set (`chapter-discrete-potential-theory.tex`, book pin `65beea4`)

Library lemmas for part (a) of Exercise `x.infiniteexit` (line 2685). The solution in `chapter-solutions.tex`
(lines 1846-1859) treats only part (b); part (a) is proved here by the minimal argument (FILL throughout), the one
of `l.exitharmonic` (book lines 292-318, library `BallExit.exitharmonic`) with the finiteness of `A` replaced by the
hypothesis `P_x{τ_{∂A} < ∞} = 1`, and the boundedness of `h₀` replacing the finiteness of `∂A`:

* `zdExitExp_eq_walkExp`: on `Ā`, `h(z) = E_z[h₀(X_τ)]` is the expectation of the bounded exit value
  `BallExit.exitF ∂A h₀'` (`h₀' = h₀` on `∂A`, `0` elsewhere).
* `abs_zdExitExp_le`, `zdExitExp_of_mem_bdry`, `laplacian_zdExitExp`: `h` is bounded on `Ā`, equals `h₀` on `∂A`, and is
  discrete harmonic in `A` (the first-step identity `Digraph.walkExp_firstStep`, as in `BallExit.exitharmonic`).
* `walkExp_stopped`, `eq_zdExitExp_of_harmonic`: uniqueness. If `g` is bounded on `Ā`, equal to `h₀` on `∂A` and
  discrete harmonic in `A`, then `E_z g(X_{n ∧ τ}) = g(z)` for every `n` (first-step identity and induction on `n`), and
  letting `n → ∞` (dominated convergence; `τ < ∞` almost surely) gives `g(z) = E_z[h₀(X_τ)]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

variable {d : ℕ}

open scoped Classical in
/-- `h₀` on `∂A`, `0` elsewhere. -/
noncomputable def bdryVal (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  if y ∈ (zd d).outerBoundary A then h₀ y else 0

theorem abs_bdryVal_le (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) {M : ℝ}
    (hM : ∀ y ∈ (zd d).outerBoundary A, |h₀ y| ≤ M) (y : Fin d → ℤ) : |bdryVal A h₀ y| ≤ max M 0 := by
  unfold bdryVal
  split_ifs with hy
  · exact (hM y hy).trans (le_max_left _ _)
  · simp

/-- FILL: from a site of `Ā` from which the exit time is almost surely finite, `E_z[h₀(X_τ)]` is the expectation of the
bounded exit value. -/
theorem zdExitExp_eq_walkExp (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ)
    (hz : ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω) ≠ ⊤) :
    zdExitExp d A h₀ z = (zd d).walkExp z (exitF ((zd d).outerBoundary A) (bdryVal A h₀)) := by
  unfold zdExitExp Digraph.walkExp
  refine integral_congr_ae ?_
  filter_upwards [hz] with ω hω
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
  unfold exitF bdryVal
  rw [if_neg hω, if_pos (show (zd d).walkPath z ω (Digraph.hitTime ((zd d).outerBoundary A)
    ((zd d).walkPath z ω)).toNat ∈ (zd d).outerBoundary A by rw [hjeq]; simpa using hj)]

/-- FILL: on `∂A` the exit time is `0`. -/
theorem hitTime_ae_ne_top_of_mem_bdry (A : Set (Fin d → ℤ)) {y : Fin d → ℤ} (hy : y ∈ (zd d).outerBoundary A) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω) ≠ ⊤ :=
  ae_of_all _ fun ω => by
    rw [Digraph.hitTime_of_mem _ _ (show (zd d).walkPath y ω 0 ∈ _ from hy)]
    simp

/-- FILL: `h = h₀` on `∂A`. -/
theorem zdExitExp_of_mem_bdry' (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) {y : Fin d → ℤ}
    (hy : y ∈ (zd d).outerBoundary A) : zdExitExp d A h₀ y = h₀ y := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold zdExitExp
  have : ∀ ω, (zd d).walkPath y ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω)).toNat = y :=
    fun ω => by
      rw [Digraph.hitTime_of_mem ((zd d).outerBoundary A) _ (show (zd d).walkPath y ω 0 ∈ _ from hy)]
      rfl
  simp_rw [this]
  simp

/-- FILL: `h` is bounded on `Ā` by the bound of `h₀` on `∂A`. -/
theorem abs_zdExitExp_le' (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) {M : ℝ}
    (hM : ∀ y ∈ (zd d).outerBoundary A, |h₀ y| ≤ M) (z : Fin d → ℤ)
    (hz : ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω) ≠ ⊤) :
    |zdExitExp d A h₀ z| ≤ max M 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [zdExitExp_eq_walkExp A h₀ z hz]
  unfold Digraph.walkExp
  have h := norm_integral_le_of_norm_le_const (μ := driverLaw)
    (f := fun ω => exitF ((zd d).outerBoundary A) (bdryVal A h₀) ((zd d).walkPath z ω)) (C := max M 0)
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_exitF_le _ _ _ (abs_bdryVal_le A h₀ hM) (le_max_right _ _) _)
  simpa using h

/-- FILL (as `BallExit.exitharmonic`): `h` is discrete harmonic at every `x ∈ A`, by the first-step identity. -/
theorem laplacian_zdExitExp (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ) {M : ℝ}
    (hM : ∀ y ∈ (zd d).outerBoundary A, |h₀ y| ≤ M)
    (hfin : ∀ x ∈ A, ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) ≠ ⊤)
    {x : Fin d → ℤ} (hx : x ∈ A) : (zd d).laplacian (zdExitExp d A h₀) x = 0 := by
  have hFm := measurable_exitF ((zd d).outerBoundary A) (bdryVal A h₀)
  have key : ∀ z, z ∈ A ∨ z ∈ (zd d).outerBoundary A →
      zdExitExp d A h₀ z = (zd d).walkExp z (exitF ((zd d).outerBoundary A) (bdryVal A h₀)) := fun z hz =>
    zdExitExp_eq_walkExp A h₀ z (hz.elim (hfin z) (hitTime_ae_ne_top_of_mem_bdry A))
  have hxP : x ∉ (zd d).outerBoundary A := fun h' => h'.1 hx
  have hdeg : 0 < (zd d).deg x := by simp [zd]; omega
  have hfs := Digraph.walkExp_firstStep (zd d) x hdeg (exitF ((zd d).outerBoundary A) (bdryVal A h₀)) hFm (max M 0)
    (abs_exitF_le _ _ _ (abs_bdryVal_le A h₀ hM) (le_max_right _ _))
  have hnb : ∀ i : Fin ((zd d).deg x), (zd d).head x i ∈ A ∨ (zd d).head x i ∈ (zd d).outerBoundary A := fun i => by
    by_cases hi : (zd d).head x i ∈ A
    · exact Or.inl hi
    · exact Or.inr ⟨hi, x, hx, i, rfl⟩
  have hsub : ∀ i : Fin ((zd d).deg x),
      (zd d).walkExp ((zd d).head x i) (fun p => exitF ((zd d).outerBoundary A) (bdryVal A h₀) (seqCons x p)) =
        zdExitExp d A h₀ ((zd d).head x i) := fun i => by
    rw [key _ (hnb i)]
    congr 1
    funext p
    exact exitF_seqCons _ _ x hxP p
  simp only [hsub] at hfs
  rw [← key x (Or.inl hx)] at hfs
  unfold Digraph.laplacian
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : ((zd d).deg x : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
  rw [hfs, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  simp

/-! ### Uniqueness -/

open scoped Classical in
/-- `g` on `Ā`, `0` elsewhere. -/
noncomputable def closVal (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  if y ∈ A ∪ (zd d).outerBoundary A then g y else 0

/-- The stopped value `g(p_{n ∧ τ})` of a path (`τ` the hitting time of `∂A`), with `g` cut off outside `Ā`. -/
noncomputable def stopVal (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (n : ℕ) (p : ℕ → Fin d → ℤ) : ℝ :=
  closVal A g (p (min (n : ℕ∞) (Digraph.hitTime ((zd d).outerBoundary A) p)).toNat)

theorem measurable_stopVal (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (n : ℕ) : Measurable (stopVal A g n) := by
  have hΦ : Measurable fun q : ℕ∞ × (ℕ → Fin d → ℤ) => closVal A g (q.2 (min (n : ℕ∞) q.1).toNat) :=
    measurable_from_prod_countable_right fun t => by
      dsimp only
      exact (measurable_of_countable (closVal A g)).comp (measurable_pi_apply _)
  exact hΦ.comp ((Digraph.measurable_hitTime _).prodMk measurable_id)

theorem stopVal_seqCons (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) (n : ℕ) {z : Fin d → ℤ}
    (hz : z ∉ (zd d).outerBoundary A) (p : ℕ → Fin d → ℤ) : stopVal A g (n + 1) (seqCons z p) = stopVal A g n p := by
  unfold stopVal
  rw [Digraph.hitTime_seqCons_of_not_mem _ z p hz]
  rcases eq_or_ne (Digraph.hitTime ((zd d).outerBoundary A) p) ⊤ with h | h
  · rw [h]
    simp only [top_add, ENat.toNat_coe, min_top_right]
    rfl
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hm]
    have e : min (((n + 1 : ℕ) : ℕ∞)) ((m : ℕ∞) + 1) = ((min n m + 1 : ℕ) : ℕ∞) := by
      rw [show ((m : ℕ∞) + 1) = ((m + 1 : ℕ) : ℕ∞) from (ENat.coe_add m 1).symm, ← Nat.mono_cast.map_min,
        Nat.add_min_add_right]
    rw [e, ENat.toNat_coe, ← Nat.mono_cast.map_min, ENat.toNat_coe]
    rfl

/-- FILL (uniqueness in part (a)): if `g` is bounded on `Ā` and discrete harmonic in `A`, then `E_z g(X_{n ∧ τ}) = g(z)`
for every `z ∈ Ā` and every `n`, by the first-step identity and induction on `n`. -/
theorem walkExp_stopped (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (g : (Fin d → ℤ) → ℝ) {M : ℝ}
    (hM : ∀ y ∈ A ∪ (zd d).outerBoundary A, |g y| ≤ M) (hharm : ∀ x ∈ A, (zd d).laplacian g x = 0) (n : ℕ) :
    ∀ z ∈ A ∪ (zd d).outerBoundary A, (zd d).walkExp z (stopVal A g n) = g z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hbd : ∀ p, |stopVal A g n p| ≤ max M 0 := fun p => by
    unfold stopVal closVal
    split_ifs with h
    · exact (hM _ h).trans (le_max_left _ _)
    · simp
  induction n with
  | zero =>
    intro z hz
    unfold Digraph.walkExp stopVal
    have : ∀ ω, closVal A g ((zd d).walkPath z ω (min ((0 : ℕ) : ℕ∞)
        (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω))).toNat) = g z := fun ω => by
      simp [Digraph.walkPath, closVal, hz]
    simp_rw [this]
    simp
  | succ n ih =>
    intro z hz
    have ih' := ih (fun p => by
      unfold stopVal closVal
      split_ifs with h
      · exact (hM _ h).trans (le_max_left _ _)
      · simp)
    by_cases hzA : z ∈ A
    · have hxP : z ∉ (zd d).outerBoundary A := fun h' => h'.1 hzA
      have hdeg : 0 < (zd d).deg z := by simp [zd]; omega
      rw [Digraph.walkExp_firstStep (zd d) z hdeg _ (measurable_stopVal A g (n + 1)) (max M 0) hbd]
      simp only [stopVal_seqCons A g n hxP]
      have hnb : ∀ i : Fin ((zd d).deg z), (zd d).head z i ∈ A ∪ (zd d).outerBoundary A := fun i => by
        by_cases hi : (zd d).head z i ∈ A
        · exact Or.inl hi
        · exact Or.inr ⟨hi, z, hzA, i, rfl⟩
      simp only [fun i => ih' _ (hnb i)]
      have hl := hharm z hzA
      unfold Digraph.laplacian at hl
      rw [Finset.sum_sub_distrib] at hl
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
      have hd0 : ((zd d).deg z : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
      rw [sub_eq_zero.1 hl, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    · have hzP : z ∈ (zd d).outerBoundary A := hz.resolve_left hzA
      unfold Digraph.walkExp stopVal
      have : ∀ ω, closVal A g ((zd d).walkPath z ω (min (((n + 1 : ℕ)) : ℕ∞)
          (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω))).toNat) = g z := fun ω => by
        rw [Digraph.hitTime_of_mem _ _ (show (zd d).walkPath z ω 0 ∈ _ from hzP)]
        simp [Digraph.walkPath, closVal, hz]
      simp_rw [this]
      simp

/-- FILL (uniqueness in part (a)): a function `g` bounded on `Ā`, equal to `h₀` on `∂A` and discrete harmonic in `A`
is `E_z[h₀(X_τ)]` on `Ā`: let `n → ∞` in `walkExp_stopped` (dominated convergence, `τ < ∞` almost surely). -/
theorem eq_zdExitExp_of_harmonic (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (h₀ : (Fin d → ℤ) → ℝ)
    (hfin : ∀ x ∈ A, ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) ≠ ⊤)
    (g : (Fin d → ℤ) → ℝ) {M : ℝ} (hM : ∀ y ∈ A ∪ (zd d).outerBoundary A, |g y| ≤ M)
    (hbdry : ∀ y ∈ (zd d).outerBoundary A, g y = h₀ y) (hharm : ∀ x ∈ A, (zd d).laplacian g x = 0)
    {z : Fin d → ℤ} (hz : z ∈ A ∪ (zd d).outerBoundary A) : g z = zdExitExp d A h₀ z := by
  have hz' : ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω) ≠ ⊤ :=
    hz.elim (hfin z) (hitTime_ae_ne_top_of_mem_bdry A)
  rw [zdExitExp_eq_walkExp A h₀ z hz']
  have hconst : ∀ n : ℕ, (zd d).walkExp z (stopVal A g n) = g z := fun n => walkExp_stopped hd A g hM hharm n z hz
  have hlim : Tendsto (fun n : ℕ => (zd d).walkExp z (stopVal A g n)) atTop
      (𝓝 ((zd d).walkExp z (exitF ((zd d).outerBoundary A) (bdryVal A h₀)))) := by
    unfold Digraph.walkExp
    refine tendsto_integral_of_dominated_convergence (fun _ => max M 0)
      (fun n => ((measurable_stopVal A g n).comp (Digraph.measurable_walkPath (zd d) z)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs]
      unfold stopVal closVal
      split_ifs with h
      · exact (hM _ h).trans (le_max_left _ _)
      · simp
    · filter_upwards [hz'] with ω hω
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
      refine tendsto_atTop_of_eventually_const (i₀ := j) fun n hn => ?_
      unfold stopVal exitF
      have hmin : min (n : ℕ∞) (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω)) = j := by
        rw [hjeq]; exact min_eq_right (by exact_mod_cast hn)
      rw [hmin, if_neg hω, hjeq, ENat.toNat_coe]
      simp [closVal, bdryVal, hj, hbdry _ hj]
  simp only [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Part (a) of Exercise `x.infiniteexit`, assembled: `h = E_·[h₀(X_τ)]` is bounded on `Ā`, equals `h₀` on `∂A`, is
discrete harmonic in `A`, and is the only function with these three properties. -/
theorem infiniteexit_a (hd : 1 ≤ d) (A : Set (Fin d → ℤ))
    (hfin : ∀ x ∈ A, ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) ≠ ⊤)
    (h₀ : (Fin d → ℤ) → ℝ) (hb : ∃ M : ℝ, ∀ y ∈ (zd d).outerBoundary A, |h₀ y| ≤ M) :
    (∃ M : ℝ, ∀ y ∈ A ∪ (zd d).outerBoundary A, |zdExitExp d A h₀ y| ≤ M) ∧
      (∀ y ∈ (zd d).outerBoundary A, zdExitExp d A h₀ y = h₀ y) ∧
      (∀ x ∈ A, (zd d).laplacian (zdExitExp d A h₀) x = 0) ∧
      ∀ g : (Fin d → ℤ) → ℝ, (∃ M : ℝ, ∀ y ∈ A ∪ (zd d).outerBoundary A, |g y| ≤ M) →
        (∀ y ∈ (zd d).outerBoundary A, g y = h₀ y) → (∀ x ∈ A, (zd d).laplacian g x = 0) →
          ∀ y ∈ A ∪ (zd d).outerBoundary A, g y = zdExitExp d A h₀ y := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨⟨max M 0, fun y hy => abs_zdExitExp_le' A h₀ hM y
      (hy.elim (hfin y) (hitTime_ae_ne_top_of_mem_bdry A))⟩,
    fun y hy => zdExitExp_of_mem_bdry' A h₀ hy, fun x hx => laplacian_zdExitExp hd A h₀ hM hfin hx,
    fun g ⟨Mg, hMg⟩ hbdry hharm y hy => eq_zdExitExp_of_harmonic hd A h₀ hfin g hMg hbdry hharm hy⟩

end LaplacianGrowth.ExercisesExit
