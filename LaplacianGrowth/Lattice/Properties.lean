import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Potential.FiniteMaximum
import LaplacianGrowth.Rotor.LatticeRecurrence

/-!
# Basic properties of `ℤ^d`; the discrete minimum principle (`l.discreteMP`)
-/

namespace LaplacianGrowth

/-- Out-edge `k < d` of `zd d` at `x` points to `x + e_k`. -/
theorem zdAux_head_lt {d : ℕ} (x : Fin d → ℤ) (k : ℕ) (hk : k < 2 * d) (h : k < d) :
    (zd d).head x ⟨k, hk⟩ = x + Pi.single ⟨k, h⟩ 1 := by
  simp [zd, h]

/-- Out-edge `k ≥ d` of `zd d` at `x` points to `x - e_{k-d}`. -/
theorem zdAux_head_ge {d : ℕ} (x : Fin d → ℤ) (k : ℕ) (hk : k < 2 * d) (h : ¬ k < d) :
    (zd d).head x ⟨k, hk⟩ = x - Pi.single ⟨k - d, by omega⟩ 1 := by
  simp [zd, h]

/-- The out-edge with index `i` (the `+e_i` edge) points to `x + e_i`. -/
theorem zdAux_head_castAdd {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (zd d).head x ⟨i.val, by have := i.isLt; show i.val < 2 * d; omega⟩ = x + Pi.single i 1 := by
  simp [zd]

/-- The out-edge with index `d + i` (the `-e_i` edge) points to `x - e_i`. -/
theorem zdAux_head_natAdd {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (zd d).head x ⟨d + i.val, by have := i.isLt; show d + i.val < 2 * d; omega⟩ = x - Pi.single i 1 := by
  have h : ¬ (d + i.val < d) := by omega
  simp [zd, h]

/-- If `y` differs from `x` by `±1` in coordinate `i` only, then `∑ |x j - y j| = 1`. -/
theorem zdAux_sum_abs_of_coord {d : ℕ} (x y : Fin d → ℤ) (i : Fin d) (hi : |x i - y i| = 1)
    (hy : ∀ j, j ≠ i → y j = x j) : ∑ j, |x j - y j| = 1 := by
  rw [Finset.sum_eq_single i]
  · exact hi
  · intro j _ hj
    rw [hy j hj, sub_self, abs_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem zd_adj_iff (d : ℕ) (x y : Fin d → ℤ) : (zd d).Adj x y ↔ ∑ i, |x i - y i| = 1 := by
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hk' : k < 2 * d := hk
    by_cases h : k < d
    · rw [zdAux_head_lt x k hk' h]
      refine zdAux_sum_abs_of_coord x _ ⟨k, h⟩ ?_ ?_
      · simp
      · intro j hj
        simp [hj]
    · rw [zdAux_head_ge x k hk' h]
      refine zdAux_sum_abs_of_coord x _ ⟨k - d, by omega⟩ ?_ ?_
      · simp
      · intro j hj
        simp [hj]
  · intro hsum
    obtain ⟨j, hj, hl⟩ := (Digraph.sum_abs_eq_one_iff x y).1 hsum
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hj with h | h
    · have hy : y = x - Pi.single j 1 := by
        funext l
        by_cases hlj : l = j
        · subst hlj
          simp
          omega
        · simp [hlj, hl l hlj]
      exact ⟨⟨d + j.val, by have := j.isLt; show d + j.val < 2 * d; omega⟩,
        (zdAux_head_natAdd x j).trans hy.symm⟩
    · have hy : y = x + Pi.single j 1 := by
        funext l
        by_cases hlj : l = j
        · subst hlj
          simp
          omega
        · simp [hlj, hl l hlj]
      exact ⟨⟨j.val, by have := j.isLt; show j.val < 2 * d; omega⟩,
        (zdAux_head_castAdd x j).trans hy.symm⟩

/-- Equal single standard basis vectors have equal indices. -/
theorem zdAux_single_eq {d : ℕ} (a b : Fin d) (h : (Pi.single a (1 : ℤ) : Fin d → ℤ) = Pi.single b 1) : a = b := by
  by_contra hne
  have h2 := congrFun h a
  simp [hne] at h2

/-- `v + e_a` is never `v - e_b`. -/
theorem zdAux_plus_ne_minus {d : ℕ} (v : Fin d → ℤ) (a b : Fin d) :
    v + Pi.single a 1 ≠ v - Pi.single b 1 := by
  intro h
  have h2 := congrFun h a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at h2
  rw [Pi.single_apply] at h2
  split_ifs at h2 <;> omega

theorem zd_isSimple (d : ℕ) : (zd d).IsSimple := by
  refine ⟨fun v i => ?_, fun v => ?_⟩
  · obtain ⟨k, hk⟩ := i
    have hk' : k < 2 * d := hk
    by_cases h : k < d
    · rw [zdAux_head_lt v k hk' h]
      intro heq
      have h2 := congrFun heq ⟨k, h⟩
      simp only [Pi.add_apply, Pi.single_eq_same] at h2
      omega
    · rw [zdAux_head_ge v k hk' h]
      intro heq
      have h2 := congrFun heq ⟨k - d, by omega⟩
      simp only [Pi.sub_apply, Pi.single_eq_same] at h2
      omega
  · rintro ⟨k1, hk1⟩ ⟨k2, hk2⟩ heq
    have hk1' : k1 < 2 * d := hk1
    have hk2' : k2 < 2 * d := hk2
    by_cases h1 : k1 < d <;> by_cases h2 : k2 < d
    · rw [zdAux_head_lt v k1 hk1' h1, zdAux_head_lt v k2 hk2' h2] at heq
      have h3 := zdAux_single_eq _ _ (add_left_cancel heq)
      exact Fin.ext (show k1 = k2 from congrArg Fin.val h3)
    · rw [zdAux_head_lt v k1 hk1' h1, zdAux_head_ge v k2 hk2' h2] at heq
      exact absurd heq (zdAux_plus_ne_minus v _ _)
    · rw [zdAux_head_ge v k1 hk1' h1, zdAux_head_lt v k2 hk2' h2] at heq
      exact absurd heq.symm (zdAux_plus_ne_minus v _ _)
    · rw [zdAux_head_ge v k1 hk1' h1, zdAux_head_ge v k2 hk2' h2] at heq
      have h3 := zdAux_single_eq _ _ (sub_right_inj.1 heq)
      have h4 : k1 - d = k2 - d := congrArg Fin.val h3
      exact Fin.ext (show k1 = k2 by omega)

theorem zd_isSymmetric (d : ℕ) : (zd d).IsSymmetric := by
  intro v w
  exact ⟨Digraph.adj_comm_of (zd d) (zd_adj_iff d), Digraph.adj_comm_of (zd d) (zd_adj_iff d)⟩

theorem zd_isStronglyConnected (d : ℕ) : (zd d).IsStronglyConnected := by
  intro v w
  exact Digraph.reaches_of_sum (zd d) (zd_adj_iff d) (∑ i, (v i - w i).natAbs) v w rfl

theorem zd_infinite (d : ℕ) (hd : 1 ≤ d) : Infinite (Fin d → ℤ) := by
  refine Infinite.of_injective (fun n : ℤ => (Pi.single ⟨0, hd⟩ n : Fin d → ℤ)) ?_
  intro a b hab
  have h2 := congrFun hab ⟨0, hd⟩
  simpa using h2

/-- Splitting a sum over `Fin m`, `m = 2d`, into the `+e_i` and `-e_i` halves. -/
theorem zdAux_sum_two (d m : ℕ) (hm : m = 2 * d) (g : Fin m → ℝ) :
    ∑ k, g k = ∑ i : Fin d, (g ⟨i.val, by have := i.isLt; omega⟩ + g ⟨d + i.val, by have := i.isLt; omega⟩) := by
  subst hm
  have key : ∀ (n : ℕ) (hn : n = d + d) (g' : Fin n → ℝ), ∑ k, g' k =
      ∑ i : Fin d, (g' ⟨i.val, by have := i.isLt; omega⟩ + g' ⟨d + i.val, by have := i.isLt; omega⟩) := by
    rintro n rfl g'
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    rfl
  exact key (2 * d) (two_mul d) g

/-- The discrete Laplacian on `ℤ^d`: `Δf(x) = ∑_i (f(x + e_i) + f(x - e_i) - 2 f(x))`. -/
theorem zd_laplacian_apply (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian f x = ∑ i, (f (x + Pi.single i 1) + f (x - Pi.single i 1) - 2 * f x) := by
  unfold Digraph.laplacian
  refine (zdAux_sum_two d ((zd d).deg x) rfl (fun k => f ((zd d).head x k) - f x)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]
  ring

/-- `l.discreteMP` (book lines 97-106). The proof is the sentence at book lines 94-96: "Applying
Lemma~\ref{l.finite-graph-maximum} on the connected graph $\Z^d$ to the negative of a superharmonic function gives the
following". `Digraph.fmax_max_eq` (the printed form `max_{Ā} h = max_{∂A} h` of `l.finite-graph-maximum`) is applied on
`ℤ^d` (`zd_isStronglyConnected`) to `h = -f`; `Δ(-f) = -Δf ≥ 0` on `A`. FILL: `A ≠ ℤ^d`, a hypothesis of
`l.finite-graph-maximum`, holds because `A` is finite and `ℤ^d` is infinite (`zd_infinite`). -/
theorem zd_discreteMP (d : ℕ) (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (hne : A.Nonempty)
    (f : (Fin d → ℤ) → ℝ) (hf : ∀ x ∈ A, (zd d).laplacian f x ≤ 0) :
    ((zd d).outerBoundary A).Nonempty ∧ ∀ x ∈ A ∪ (zd d).outerBoundary A, ∃ y ∈ (zd d).outerBoundary A, f y ≤ f x := by
  -- FILL: `A` is a proper subset of `ℤ^d`
  have hinf : Infinite (Fin d → ℤ) := zd_infinite d hd
  have hprop : A ≠ Set.univ := by
    rintro rfl
    exact Set.infinite_univ hA
  -- the negative of a superharmonic function is subharmonic
  have hsub : ∀ x ∈ A, 0 ≤ (zd d).laplacian (fun v => -f v) x := by
    intro x hx
    rw [Digraph.fmax_lap_neg]
    linarith [hf x hx]
  -- `l.finite-graph-maximum` on the connected graph `ℤ^d`, applied to `-f`: `max_{Ā} (-f) = max_{∂A} (-f)`
  obtain ⟨x₀, -, hmax, y, hy, hyx₀⟩ := Digraph.fmax_max_eq (zd d) (zd_isSimple d) (zd_isSymmetric d)
    (zd_isStronglyConnected d) A hA hne hprop (fun v => -f v) hsub
  -- that is, `min_{Ā} f = min_{∂A} f`
  refine ⟨⟨y, hy⟩, fun x hx => ⟨y, hy, ?_⟩⟩
  have h1 : -f x ≤ -f x₀ := hmax x hx
  have h2 : -f y = -f x₀ := hyx₀
  linarith

end LaplacianGrowth

/-! Moved from `Potential/FirstDifferences.lean` (shared by several modules). -/

namespace LaplacianGrowth.PolynomialGrowth

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
variable {d : ℕ}

theorem adj_add_single (y : Fin d → ℤ) (j : Fin d) : (zd d).Adj y (y + Pi.single j 1) := by
  rw [zd_adj_iff]; simp [Pi.single_apply, apply_ite abs]

end

end LaplacianGrowth.PolynomialGrowth

/-! Moved from `Growth/DivisibleScaling/AbelianBallBoundsCube.lean` (shared by several modules). -/

namespace LaplacianGrowth.DivisibleScaling.AbelianBall

noncomputable section

open LaplacianGrowth Digraph
variable {d : ℕ}

/-- `x - e_i` is a neighbour of `x`. -/
theorem adj_sub_single (x : Fin d → ℤ) (i : Fin d) : (zd d).Adj x (x - Pi.single i 1) :=
  ⟨_, zdAux_head_natAdd x i⟩

end

end LaplacianGrowth.DivisibleScaling.AbelianBall
