import LaplacianGrowth.Potential.ExercisesEnergyDefs
import LaplacianGrowth.Lattice.Properties

/-!
# The Dirichlet energy on a finite set of `ℤ^d` (exercise `x.dirichlet-energy`)

Book: `chapter-discrete-potential-theory.tex` line 2601 (pin `65beea4`); solution: `chapter-solutions.tex`, lines
1672-1682. The steps of the solution:

* lines 1673-1679, "The cross term vanishes: since `v = 0` off `A`, summation by parts over the edges meeting `A` gives
  `∑_{x,y} (h(x) - h(y)) (v(x) - v(y)) = -∑_{x ∈ A} v(x) Δh(x) = 0`": `zdEnergy_add` (the energy of `h + v` is the
  energy of `h`, twice the cross term and the energy of `v`), `zdCross_eq` (summation by parts) and
  `zdEnergy_add_of_harmonic`;
* lines 1680-1681, "If `v` has energy zero, then it is constant along every edge meeting `A`, so a path from a site of
  `A` to `∂A` shows that `v = 0`": `eq_of_zdEnergy_eq_zero` and `eq_zero_of_zdEnergy_eq_zero`;
* the deduction asked by the exercise (book lines 2607-2608): `zdEnergy_least`.
-/

namespace LaplacianGrowth.ExercisesEnergy

open LaplacianGrowth Digraph

variable {d : ℕ}

/-- The cross term of the solution (line 1676): the sum of `(h(x) - h(y)) (v(x) - v(y))` over the edges `{x, y}` of
`ℤ^d` that meet `A`, indexed as in `zdEnergy`. -/
noncomputable def zdCross (d : ℕ) (A : Finset (Fin d → ℤ)) (h v : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1),
    (h (x + Pi.single i 1) - h x) * (v (x + Pi.single i 1) - v x)

/-- The energy is nonnegative (a sum of squares). -/
theorem zdEnergy_nonneg (A : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) : 0 ≤ zdEnergy d A u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The energy of `h + v` is the energy of `h`, plus twice the cross term, plus the energy of `v` (solution line 1673,
"the cross term": expanding the squares). -/
theorem zdEnergy_add (A : Finset (Fin d → ℤ)) (h v : (Fin d → ℤ) → ℝ) :
    zdEnergy d A (h + v) = zdEnergy d A h + 2 * zdCross d A h v + zdEnergy d A v := by
  unfold zdEnergy zdCross
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply]
  ring

/-- Summation by parts in one direction `i` (solution lines 1673-1678): since `v = 0` on `∂A`, the sum over the edges
`{x, x + e_i}` that meet `A` of `(h(x + e_i) - h(x)) (v(x + e_i) - v(x))` is
`-∑_{x ∈ A} v(x) (h(x + e_i) + h(x - e_i) - 2 h(x))`. -/
theorem zdCross_direction (A : Finset (Fin d → ℤ)) (h v : (Fin d → ℤ) → ℝ)
    (hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) (i : Fin d) :
    ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1),
        (h (x + Pi.single i 1) - h x) * (v (x + Pi.single i 1) - v x) =
      -∑ x ∈ A, v x * (h (x + Pi.single i 1) + h (x - Pi.single i 1) - 2 * h x) := by
  -- the terms with `v(x)`: only the lower endpoints in `A` contribute
  have hB : ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v x =
      ∑ x ∈ A, (h (x + Pi.single i 1) - h x) * v x := by
    symm
    refine Finset.sum_subset Finset.subset_union_left fun x hx hxA => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · exact absurd hx hxA
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [hv _ ((zd d).fmax_mem_outerBoundary (Finset.mem_coe.2 hy) (DivisibleScaling.AbelianBall.adj_sub_single y i) fun hmem =>
        hxA (Finset.mem_coe.1 hmem)), mul_zero]
  -- the terms with `v(x + e_i)`: only the upper endpoints in `A` contribute
  have hA1 : ∑ x ∈ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v (x + Pi.single i 1) =
      ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v (x + Pi.single i 1) := by
    refine Finset.sum_subset Finset.subset_union_right fun x hx hxI => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · have hxe : x + Pi.single i 1 ∉ A := fun hmem =>
        hxI (Finset.mem_image.2 ⟨x + Pi.single i 1, hmem, add_sub_cancel_right _ _⟩)
      rw [hv _ ((zd d).fmax_mem_outerBoundary (Finset.mem_coe.2 hx) (PolynomialGrowth.adj_add_single x i) fun hmem =>
        hxe (Finset.mem_coe.1 hmem)), mul_zero]
    · exact absurd hx hxI
  have hA2 : ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v (x + Pi.single i 1) =
      ∑ y ∈ A, (h y - h (y - Pi.single i 1)) * v y := by
    rw [← hA1, Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [sub_add_cancel]
  calc ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1),
        (h (x + Pi.single i 1) - h x) * (v (x + Pi.single i 1) - v x)
      = ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v (x + Pi.single i 1) -
          ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (h (x + Pi.single i 1) - h x) * v x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = -∑ x ∈ A, v x * (h (x + Pi.single i 1) + h (x - Pi.single i 1) - 2 * h x) := by
        rw [hA2, hB, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- Summation by parts over the edges meeting `A` (solution lines 1673-1678): if `v = 0` on `∂A`, the cross term is
`-∑_{x ∈ A} v(x) Δh(x)`. -/
theorem zdCross_eq (A : Finset (Fin d → ℤ)) (h v : (Fin d → ℤ) → ℝ)
    (hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) :
    zdCross d A h v = -∑ x ∈ A, v x * (zd d).laplacian h x := by
  unfold zdCross
  rw [Finset.sum_congr rfl fun i _ => zdCross_direction A h v hv i, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zd_laplacian_apply, Finset.mul_sum]

/-- First part of the exercise (solution lines 1673-1679): if `h` is discrete harmonic in `A` and `v` vanishes on
`∂A`, the cross term vanishes and the energy of `h + v` is that of `h` plus that of `v`. -/
theorem zdEnergy_add_of_harmonic (A : Finset (Fin d → ℤ)) (h v : (Fin d → ℤ) → ℝ)
    (hh : ∀ x ∈ A, (zd d).laplacian h x = 0)
    (hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) :
    zdEnergy d A (h + v) = zdEnergy d A h + zdEnergy d A v := by
  have hz : ∑ x ∈ A, v x * (zd d).laplacian h x = 0 := Finset.sum_eq_zero fun x hx => by rw [hh x hx, mul_zero]
  rw [zdEnergy_add, zdCross_eq A h v hv, hz]
  ring

/-- A function of energy zero is constant along every edge meeting `A` (solution line 1680). -/
theorem eq_of_zdEnergy_eq_zero (A : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → ℝ) (hE : zdEnergy d A v = 0)
    (i : Fin d) (x : Fin d → ℤ) (hx : x ∈ A ∨ x + Pi.single i 1 ∈ A) : v (x + Pi.single i 1) = v x := by
  unfold zdEnergy at hE
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ∑ x ∈ A ∪ A.image (fun y => y - Pi.single j 1), (v (x + Pi.single j 1) - v x) ^ 2 :=
    fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hE i (Finset.mem_univ i)
  have hxE : x ∈ A ∪ A.image (fun y => y - Pi.single i 1) := by
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hx, add_sub_cancel_right _ _⟩)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (v (x + Pi.single i 1) - v x)).1 h1 x hxE
  have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
  linarith

/-- A function of energy zero that vanishes on `∂A` vanishes on `A` (solution lines 1680-1681): from a site of `A` the
path in the first coordinate direction leaves the finite set `A`; its first site outside `A` is in `∂A`, and `v` is
constant along its edges, which meet `A`. Stated for the number `k` of steps after which the path is outside `A`. -/
theorem eq_zero_of_path (hd : 1 ≤ d) (A : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → ℝ)
    (hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) (hE : zdEnergy d A v = 0) (k : ℕ) :
    ∀ x ∈ A, x + k • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℤ) ∉ A → v x = 0 := by
  induction k with
  | zero =>
    intro x hx hk
    rw [zero_nsmul, add_zero] at hk
    exact absurd hx hk
  | succ k ih =>
    intro x hx hk
    have hstep := eq_of_zdEnergy_eq_zero A v hE ⟨0, hd⟩ x (Or.inl hx)
    rw [← hstep]
    by_cases hxe : x + Pi.single (⟨0, hd⟩ : Fin d) 1 ∈ A
    · refine ih _ hxe ?_
      have hsum : x + Pi.single (⟨0, hd⟩ : Fin d) 1 + k • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℤ) =
          x + (k + 1) • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℤ) := by
        rw [succ_nsmul]
        abel
      rw [hsum]
      exact hk
    · exact hv _ ((zd d).fmax_mem_outerBoundary (Finset.mem_coe.2 hx) (PolynomialGrowth.adj_add_single x _) fun hmem =>
        hxe (Finset.mem_coe.1 hmem))

/-- A function of energy zero that vanishes on `∂A` vanishes on `A` (solution lines 1680-1681). -/
theorem eq_zero_of_zdEnergy_eq_zero (hd : 1 ≤ d) (A : Finset (Fin d → ℤ)) (v : (Fin d → ℤ) → ℝ)
    (hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), v y = 0) (hE : zdEnergy d A v = 0) :
    ∀ x ∈ A, v x = 0 := by
  intro x hx
  -- the path `x, x + e_1, x + 2 e_1, …` leaves the finite set `A`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x + k • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℤ) ∉ A := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun k : ℕ => x + k • (Pi.single (⟨0, hd⟩ : Fin d) 1 : Fin d → ℤ) := by
      intro a b hab
      have h0 := congrFun hab ⟨0, hd⟩
      simpa using h0
    exact Set.infinite_of_injective_forall_mem hinj (s := (A : Set (Fin d → ℤ))) (fun k => Finset.mem_coe.2 (hcon k))
      A.finite_toSet
  exact eq_zero_of_path hd A v hv hE k x hx hk

/-- Second part of the exercise (book lines 2607-2608, with solution lines 1680-1681): if `h` is discrete harmonic in
`A`, then every `u` with the values of `h` on `∂A` has at least the energy of `h`, and if it has the energy of `h`
then `u = h` on `Ā`. Apply the first part to `v = u - h`. -/
theorem zdEnergy_least (hd : 1 ≤ d) (A : Finset (Fin d → ℤ)) (h u : (Fin d → ℤ) → ℝ)
    (hh : ∀ x ∈ A, (zd d).laplacian h x = 0)
    (hu : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), u y = h y) :
    zdEnergy d A h ≤ zdEnergy d A u ∧
      (zdEnergy d A u = zdEnergy d A h →
        ∀ x ∈ (A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ)), u x = h x) := by
  have hv : ∀ y ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), (u - h) y = 0 := fun y hy => by
    rw [Pi.sub_apply, hu y hy, sub_self]
  have hsum : zdEnergy d A u = zdEnergy d A h + zdEnergy d A (u - h) := by
    rw [← zdEnergy_add_of_harmonic A h (u - h) hh hv, add_sub_cancel]
  refine ⟨by rw [hsum]; linarith [zdEnergy_nonneg A (u - h)], fun heq x hx => ?_⟩
  rcases hx with hx | hx
  · have h0 := eq_zero_of_zdEnergy_eq_zero hd A (u - h) hv (by linarith) x (Finset.mem_coe.1 hx)
    rw [Pi.sub_apply] at h0
    linarith
  · exact hu x hx

end LaplacianGrowth.ExercisesEnergy
