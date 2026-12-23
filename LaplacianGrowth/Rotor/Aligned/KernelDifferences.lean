/-
Every product of `k` unit first differences of the planar potential kernel decays like `(1 + |x|)^(-k)`.

The kernel is harmonic away from the origin, and so are its differences away from a small disk. The library's
interior bound for the first difference of a harmonic function, applied on the disk of radius `|x|/2` around `x`,
gains one power of `|x|`. Induction on `k`; the case `k = 1` uses the value asymptotic.
-/
import LaplacianGrowth.Rotor.Aligned.KernelValue
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Potential.PotentialKernel
import LaplacianGrowth.Lattice.Properties

namespace AlignedRotor

open LaplacianGrowth

theorem unit_cases {e : Fin 2 → ℤ} (he : zdNorm e = 1) :
    ∃ (i : Fin 2) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ e = σ • Pi.single i 1 := by
  have h1 : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    rw [zdNorm, Real.sqrt_eq_one, Fin.sum_univ_two] at he
    exact_mod_cast he
  have h0 : -1 ≤ e 0 ∧ e 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (e 1)]
  have h2 : -1 ≤ e 1 ∧ e 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (e 0)]
  obtain ⟨a0, b0⟩ := h0
  obtain ⟨a1, b1⟩ := h2
  rcases (show e 0 = -1 ∨ e 0 = 0 ∨ e 0 = 1 by omega) with h | h | h <;>
    rcases (show e 1 = -1 ∨ e 1 = 0 ∨ e 1 = 1 by omega) with h' | h' | h' <;>
    rw [h, h'] at h1 <;> norm_num at h1
  · exact ⟨0, -1, Or.inr rfl, by funext j; fin_cases j <;> simp [h, h']⟩
  · exact ⟨1, -1, Or.inr rfl, by funext j; fin_cases j <;> simp [h, h']⟩
  · exact ⟨1, 1, Or.inl rfl, by funext j; fin_cases j <;> simp [h, h']⟩
  · exact ⟨0, 1, Or.inl rfl, by funext j; fin_cases j <;> simp [h, h']⟩

theorem laplacian_latticeDiff (e : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℝ) :
    (zd 2).laplacian (latticeDiff e f) = latticeDiff e ((zd 2).laplacian f) := by
  funext y
  simp only [latticeDiff, zd_laplacian_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : y + e + Pi.single i 1 = y + Pi.single i 1 + e := by abel
  have e2 : y + e - Pi.single i 1 = y - Pi.single i 1 + e := by abel
  rw [e1, e2]; ring

theorem laplacian_foldr_latticeDiff (l : List (Fin 2 → ℤ)) (f : (Fin 2 → ℤ) → ℝ) :
    (zd 2).laplacian (l.foldr latticeDiff f) = l.foldr latticeDiff ((zd 2).laplacian f) := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.foldr_cons, List.foldr_cons, laplacian_latticeDiff, ih]

/-- A function supported at the origin has differences supported within the number of differences. -/
theorem foldr_latticeDiff_eq_zero (g : (Fin 2 → ℤ) → ℝ) (hg : ∀ y, 0 < zdNorm y → g y = 0)
    (l : List (Fin 2 → ℤ)) (hl : ∀ e ∈ l, zdNorm e = 1) :
    ∀ y : Fin 2 → ℤ, (l.length : ℝ) < zdNorm y → l.foldr latticeDiff g y = 0 := by
  induction l with
  | nil => intro y hy; exact hg y (by simpa using hy)
  | cons e l ih =>
    intro y hy
    have ih := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have he : zdNorm e = 1 := hl e List.mem_cons_self
    have hy' : (l.length : ℝ) + 1 < zdNorm y := by simpa using hy
    have h1 : zdNorm y ≤ zdNorm (y + e) + zdNorm e := by
      simpa using PolynomialGrowth.zdNorm_sub_le' (y + e) e
    rw [List.foldr_cons]
    simp only [latticeDiff]
    rw [ih (y + e) (by linarith), ih y (by linarith), sub_zero]

/-- The crude bound of an iterated difference by the values nearby. -/
theorem abs_foldr_latticeDiff_le (f : (Fin 2 → ℤ) → ℝ) (M : ℝ) (l : List (Fin 2 → ℤ))
    (hl : ∀ e ∈ l, zdNorm e = 1) :
    ∀ x : Fin 2 → ℤ, (∀ y, zdNorm (y - x) ≤ l.length → |f y| ≤ M) →
      |l.foldr latticeDiff f x| ≤ 2 ^ l.length * M := by
  induction l with
  | nil =>
    intro x hx
    simpa using hx x (by simp [zdNorm])
  | cons e l ih =>
    intro x hx
    have ih := ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')
    have he : zdNorm e = 1 := hl e List.mem_cons_self
    have h1 := ih (x + e) fun y hy => hx y (by
      have := PolynomialGrowth.zdNorm_add_le' (y - (x + e)) e
      have e3 : y - (x + e) + e = y - x := by abel
      rw [e3] at this
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith)
    have h2 := ih x fun y hy => hx y (by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith)
    rw [List.foldr_cons, List.length_cons, pow_succ]
    refine (abs_sub _ _).trans ?_
    linarith

/-- The sites of the outer boundary of the disk of radius `|x|/2` around `x` have norm comparable to `|x|`. -/
theorem half_bdry_norm {x y : Fin 2 → ℤ} (hx : 4 ≤ zdNorm x)
    (hy : y ∈ (zd 2).outerBoundary (zdBallAt 2 x (zdNorm x / 2))) :
    zdNorm x / 4 ≤ zdNorm y ∧ zdNorm y ≤ 2 * zdNorm x := by
  obtain ⟨_, z, hz, k, hk⟩ := hy
  have h4 : zdNorm (z - x) < zdNorm x / 2 := hz
  have h5 : zdNorm (y - x) ≤ zdNorm (z - x) + 1 := by
    obtain ⟨j, hj | hj⟩ := BallExit.head_cases z k
    · rw [hj] at hk
      have := PolynomialGrowth.zdNorm_add_le' (z - x) (Pi.single j 1)
      have e1 : y - x = z - x + Pi.single j 1 := by rw [← hk]; abel
      rw [e1]; rwa [PolynomialGrowth.zdNorm_single] at this
    · rw [hj] at hk
      have := PolynomialGrowth.zdNorm_sub_le' (z - x) (Pi.single j 1)
      have e1 : y - x = z - x - Pi.single j 1 := by rw [← hk]; abel
      rw [e1]; rwa [PolynomialGrowth.zdNorm_single] at this
  have h6 : zdNorm y ≤ zdNorm (y - x) + zdNorm x := by
    simpa using PolynomialGrowth.zdNorm_add_le' (y - x) x
  have h7 : zdNorm x ≤ zdNorm y + zdNorm (y - x) := by
    have := PolynomialGrowth.zdNorm_sub_le' y (y - x)
    rwa [sub_sub_cancel] at this
  constructor <;> linarith

/-- The interior bound: a function harmonic in the disk of radius `|x|/2` around `x` and bounded by `B` on its
outer boundary has unit differences at `x` of size `32 B / |x|`. -/
theorem abs_latticeDiff_le_of_harmonic {f : (Fin 2 → ℤ) → ℝ} {x e : Fin 2 → ℤ} {B : ℝ} (hx : 0 < zdNorm x)
    (he : zdNorm e = 1) (hf : ∀ y ∈ zdBallAt 2 x (zdNorm x / 2), (zd 2).laplacian f y = 0) (hB : 0 ≤ B)
    (hb : ∀ y ∈ (zd 2).outerBoundary (zdBallAt 2 x (zdNorm x / 2)), |f y| ≤ B) :
    |latticeDiff e f x| ≤ 32 * B / zdNorm x := by
  obtain ⟨i, σ, hσ, rfl⟩ := unit_cases he
  have h1 := PolynomialGrowth.first_differences_aux le_rfl (half_pos hx) x f hf i σ hσ
  have h2 := PolynomialGrowth.osc_le_two_mul x (zdNorm x / 2) f hB hb
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

/-- The first differences of the kernel far from the origin. -/
theorem kernel_first_difference_far :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ e : Fin 2 → ℤ, zdNorm e = 1 → ∀ x : Fin 2 → ℤ, R ≤ zdNorm x →
      |latticeDiff e (potentialKernel 2) x| ≤ C / zdNorm x := by
  obtain ⟨κ, C₀, h₀⟩ := kernelAsymptotics_holds
  have hπ := Real.pi_pos
  set B : ℝ := 1 / (2 * Real.pi) * Real.log 4 + |C₀| with hBdef
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hB : 0 ≤ B := by positivity
  refine ⟨32 * B, 4, by positivity, fun e he x hx => ?_⟩
  have hxpos : 0 < zdNorm x := by linarith
  set c : ℝ := 1 / (2 * Real.pi) * Real.log (zdNorm x) + κ with hc
  have hdiff : latticeDiff e (potentialKernel 2) x = latticeDiff e (fun y => potentialKernel 2 y - c) x := by
    simp only [latticeDiff]; ring
  rw [hdiff]
  refine abs_latticeDiff_le_of_harmonic hxpos he (fun y hy => ?_) hB (fun y hy => ?_)
  · have hy0 : y ≠ 0 := by
      intro h
      have h1 : zdNorm (y - x) < zdNorm x / 2 := hy
      have h2 := PolynomialGrowth.zdNorm_sub_le' y (y - x)
      rw [sub_sub_cancel] at h2
      have h3 : zdNorm y = 0 := by rw [h]; simp [zdNorm]
      linarith
    have h1 := PotentialKernel.laplacian_potentialKernel y
    rw [if_neg hy0, zd_laplacian_apply] at h1
    rw [zd_laplacian_apply, ← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨hlo, hhi⟩ := half_bdry_norm hx hy
    have hypos : 0 < zdNorm y := by linarith
    have hy1 : 1 ≤ zdNorm y := by linarith
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [zdNorm] at hypos
    have hA := h₀ y hy0
    have herr : C₀ / zdNorm y ^ 2 ≤ |C₀| := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ zdNorm y ^ 2 := one_le_pow₀ hy1
      exact (le_abs_self C₀).trans (le_mul_of_one_le_right (abs_nonneg _) this)
    have hl : |Real.log (zdNorm y) - Real.log (zdNorm x)| ≤ Real.log 4 := by
      rw [← Real.log_div hypos.ne' hxpos.ne', abs_le, ← Real.log_inv]
      constructor
      · refine Real.log_le_log (by positivity) ?_
        rw [le_div_iff₀ hxpos]
        linarith
      · refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ hxpos]
        linarith
    have hm : |1 / (2 * Real.pi) * (Real.log (zdNorm y) - Real.log (zdNorm x))| ≤
        1 / (2 * Real.pi) * Real.log 4 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have hsplit : potentialKernel 2 y - c =
        (potentialKernel 2 y - (1 / (2 * Real.pi) * Real.log (zdNorm y) + κ)) +
          1 / (2 * Real.pi) * (Real.log (zdNorm y) - Real.log (zdNorm x)) := by rw [hc]; ring
    show |potentialKernel 2 y - c| ≤ B
    rw [hsplit, hBdef, add_comm (1 / (2 * Real.pi) * Real.log 4)]
    exact (abs_add_le _ _).trans (add_le_add (hA.trans herr) hm)

/-- All differences of the kernel far from the origin. -/
theorem kernel_differences_far (k : ℕ) (hk : 1 ≤ k) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ l : List (Fin 2 → ℤ), l.length = k → (∀ e ∈ l, zdNorm e = 1) →
      ∀ x : Fin 2 → ℤ, R ≤ zdNorm x → |l.foldr latticeDiff (potentialKernel 2) x| ≤ C / zdNorm x ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨C, R, hC, h⟩ := kernel_first_difference_far
    refine ⟨C, R, hC, fun l hl hu x hx => ?_⟩
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hl
    rw [pow_one]
    exact h e (hu e (by simp)) x hx
  | succ k hk ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    refine ⟨32 * (C * 4 ^ k), max (max 4 (4 * R)) (2 * k + 2), by positivity, fun l hl hu x hx => ?_⟩
    obtain ⟨e, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hl' : l'.length = k := by simpa using hl
    have hu' : ∀ e' ∈ l', zdNorm e' = 1 := fun e' he' => hu e' (List.mem_cons_of_mem _ he')
    have h4 : 4 ≤ zdNorm x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hR : 4 * R ≤ zdNorm x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hK : (2 * k + 2 : ℝ) ≤ zdNorm x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < zdNorm x := by linarith
    have hharm : ∀ y ∈ zdBallAt 2 x (zdNorm x / 2),
        (zd 2).laplacian (l'.foldr latticeDiff (potentialKernel 2)) y = 0 := by
      intro y hy
      have h1 : zdNorm (y - x) < zdNorm x / 2 := hy
      have h2 := PolynomialGrowth.zdNorm_sub_le' y (y - x)
      rw [sub_sub_cancel] at h2
      rw [laplacian_foldr_latticeDiff]
      refine foldr_latticeDiff_eq_zero _ (fun z hz => ?_) l' hu' y (by rw [hl']; linarith)
      rw [PotentialKernel.laplacian_potentialKernel, if_neg]
      rintro rfl
      simp [zdNorm] at hz
    have hbd : ∀ y ∈ (zd 2).outerBoundary (zdBallAt 2 x (zdNorm x / 2)),
        |l'.foldr latticeDiff (potentialKernel 2) y| ≤ C * 4 ^ k / zdNorm x ^ k := by
      intro y hy
      obtain ⟨hlo, _⟩ := half_bdry_norm h4 hy
      refine (h l' hl' hu' y (by linarith)).trans ?_
      have h3 : (zdNorm x / 4) ^ k ≤ zdNorm y ^ k := pow_le_pow_left₀ (by positivity) hlo k
      refine (div_le_div_of_nonneg_left hC (by positivity) h3).trans (le_of_eq ?_)
      rw [div_pow, div_div_eq_mul_div]
    rw [List.foldr_cons]
    refine (abs_latticeDiff_le_of_harmonic hxpos (hu e List.mem_cons_self) hharm (by positivity) hbd).trans
      (le_of_eq ?_)
    rw [pow_succ]
    field_simp

theorem kernelDifferences_holds : kernelDifferences := by
  intro k hk
  obtain ⟨C, R, hC, h⟩ := kernel_differences_far k hk
  set R' : ℝ := max R 1 with hR'
  have hR1 : 1 ≤ R' := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := BallGreens.exists_abs_le_ball (potentialKernel 2) (R' + k + 1)
  refine ⟨max (C * 2 ^ k) (2 ^ k * M * (1 + R') ^ k), fun l hl hu x => ?_⟩
  have hx0 : 0 ≤ zdNorm x := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  by_cases hx : R' ≤ zdNorm x
  · have hxpos : 0 < zdNorm x := by linarith
    have h1 := h l hl hu x ((le_max_left _ _).trans hx)
    have h2 : (1 + zdNorm x) ^ k ≤ 2 ^ k * zdNorm x ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) k
    refine le_trans ?_ (le_max_left _ _)
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    field_simp
  · replace hx := not_le.1 hx
    have h1 := abs_foldr_latticeDiff_le (potentialKernel 2) M l hu x fun y hy => hM y (by
      have := PolynomialGrowth.zdNorm_add_le' (y - x) x
      rw [sub_add_cancel] at this
      rw [hl] at hy
      linarith)
    rw [hl] at h1
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity) (by positivity)

end AlignedRotor

