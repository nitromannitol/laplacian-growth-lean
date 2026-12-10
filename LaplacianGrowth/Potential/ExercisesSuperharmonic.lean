import LaplacianGrowth.Potential.KilledGreen

/-!
# Exercises on discrete harmonic and superharmonic functions on `ℤ^d`

The steps of the solutions of the exercises `x.aboveharmonic`, `x.discrete-perron` and `x.min-superharmonic` of
`chapter-discrete-potential-theory.tex` (book pin `65beea4`; solutions in `chapter-solutions.tex`, lines 1616-1655).
The Laplacian is `Digraph.laplacian`, `Δf(x) = ∑_{y∼x} (f(y) - f(x))`, on the lattice `zd d`.
-/

namespace LaplacianGrowth.ExercisesSuperharmonic

open LaplacianGrowth Digraph

variable {d : ℕ}

/-- The comparison used twice in the solutions (`chapter-solutions.tex`, lines 1631-1636 and 1642-1650): if `h ≤ g` at
every vertex and `h(x) = g(x)`, then `Δh(x) = ∑_{y∼x} (h(y) - h(x)) ≤ ∑_{y∼x} (g(y) - g(x)) = Δg(x)`. -/
theorem laplacian_le_of_le {V : Type*} (G : Digraph V) (h g : V → ℝ) (hle : ∀ y, h y ≤ g y) {x : V}
    (hx : h x = g x) : G.laplacian h x ≤ G.laplacian g x := by
  unfold Digraph.laplacian
  refine Finset.sum_le_sum fun i _ => ?_
  have := hle (G.head x i)
  linarith

/-- `x.aboveharmonic` (`chapter-solutions.tex`, lines 1617-1625): `f = g - h` is superharmonic on `A` and nonnegative
on `∂A`, so by the discrete minimum principle (`zd_discreteMP`, `l.discreteMP`) `min_{Ā} f = min_{∂A} f ≥ 0`, hence
`g ≥ h` on `A`. (`A` is nonempty as soon as it has a point `x`.)
DIFFERENCE OF FORM (E-039): the book's "by the discrete minimum principle
(Lemma l.discreteMP) `min_{Ā} f = min_{∂A} f ≥ 0`" (solution lines 1619-1624) is used in the form of
`Statement.l_discreteMP` (`zd_discreteMP`): every value of `f` on `Ā` dominates a value of `f` on `∂A`; the library
states the minimum principle this way and has no `min_{Ā}` object, so the equality of minima has no literal
counterpart. -/
theorem aboveharmonic (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {h g : (Fin d → ℤ) → ℝ}
    (hh : ∀ x ∈ A, (zd d).laplacian h x = 0) (hg : ∀ x ∈ A, (zd d).laplacian g x ≤ 0)
    (hb : ∀ y ∈ (zd d).outerBoundary A, h y ≤ g y) : ∀ x ∈ A, h x ≤ g x := by
  intro x hx
  have hf : ∀ z ∈ A, (zd d).laplacian (fun w => g w - h w) z ≤ 0 := by
    intro z hz
    rw [KilledGreen.laplacian_sub_apply, hh z hz]
    linarith [hg z hz]
  obtain ⟨-, hmin⟩ := zd_discreteMP d hd A hA ⟨x, hx⟩ (fun w => g w - h w) hf
  obtain ⟨y, hy, hle⟩ := hmin x (Or.inl hx)
  have hle' : g y - h y ≤ g x - h x := hle
  have := hb y hy
  linarith

/-- `x.discrete-perron`, first step (`chapter-solutions.tex`, lines 1629-1631): if `g` is superharmonic and `h`
equals `g` outside the finite set `A` and is harmonic on `A`, then `h = g` on `∂A`, so `h ≤ g` on `A` by
`x.aboveharmonic`; with the equality outside `A`, `h ≤ g` everywhere. -/
theorem harmonic_extension_le (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {g h : (Fin d → ℤ) → ℝ}
    (hg : ∀ x ∈ A, (zd d).laplacian g x ≤ 0) (hout : ∀ x ∉ A, h x = g x)
    (hh : ∀ x ∈ A, (zd d).laplacian h x = 0) : ∀ y, h y ≤ g y := by
  intro y
  by_cases hy : y ∈ A
  · exact aboveharmonic hd hA hh hg (fun z hz => (hout z hz.1).le) y hy
  · exact (hout y hy).le

/-- `x.discrete-perron` (`chapter-solutions.tex`, lines 1628-1639): if `A` is empty then `h = g` and there is nothing to
prove; for `A` nonempty, `h ≤ g` everywhere (`harmonic_extension_le`); if
`x ∉ A`, every neighbour `y` of `x` has `h(y) ≤ g(y)` and `h(x) = g(x)`, so `Δh(x) ≤ Δg(x) ≤ 0`; thus `h` is harmonic
on `A` and superharmonic outside `A`, so superharmonic on `ℤ^d`. -/
theorem discrete_perron (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) {g h : (Fin d → ℤ) → ℝ}
    (hg : ∀ x, (zd d).laplacian g x ≤ 0) (hout : ∀ x ∉ A, h x = g x)
    (hh : ∀ x ∈ A, (zd d).laplacian h x = 0) : ∀ x, (zd d).laplacian h x ≤ 0 := by
  intro x
  rcases A.eq_empty_or_nonempty with hA0 | _
  · -- `A` is empty: `h = g`
    have hfun : h = g := funext fun y => hout y (by rw [hA0]; exact fun hy => hy)
    rw [hfun]
    exact hg x
  · -- `A` is nonempty
    by_cases hx : x ∈ A
    · exact (hh x hx).le
    · exact (laplacian_le_of_le (zd d) h g (harmonic_extension_le hd hA (fun z _ => hg z) hout hh)
        (hout x hx)).trans (hg x)

/-- The function of `x.discrete-perron` exists and is unique (the presupposition of the exercise, "the unique function
that equals `g` outside `A` and is discrete harmonic on `A`"; `chapter-discrete-potential-theory.tex`, lines 118-130,
the unique solution of the discrete Dirichlet problem with `F = 0` and `b = g`): existence by the random walk
construction announced at lines 128-130, `l.exitharmonic` (`BallExit.exitharmonic`, with boundary values `g`),
uniqueness by `x.aboveharmonic` in both directions. -/
theorem existsUnique_harmonic_extension (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} (hA : A.Finite) (g : (Fin d → ℤ) → ℝ) :
    ∃! h : (Fin d → ℤ) → ℝ, (∀ x ∉ A, h x = g x) ∧ ∀ x ∈ A, (zd d).laplacian h x = 0 := by
  classical
  obtain ⟨hbd, hharm⟩ := BallExit.exitharmonic d hd A hA g (zdExitExp d A g) (fun _ => rfl)
  have hout : ∀ x ∉ A, (fun x => if x ∈ A then zdExitExp d A g x else g x) x = g x := fun x hx => if_neg hx
  have hh : ∀ x ∈ A, (zd d).laplacian (fun x => if x ∈ A then zdExitExp d A g x else g x) x = 0 := by
    intro x hx
    rw [← hharm x hx]
    refine PoissonClocks.laplacian_congr_at (zd d) (if_pos hx) fun i => ?_
    by_cases hi : (zd d).head x i ∈ A
    · exact if_pos hi
    · exact (if_neg hi).trans (hbd _ ⟨hi, x, hx, i, rfl⟩).symm
  refine ⟨fun x => if x ∈ A then zdExitExp d A g x else g x, ⟨hout, hh⟩, ?_⟩
  rintro h' ⟨hout', hh'⟩
  funext y
  by_cases hy : y ∈ A
  · refine le_antisymm ?_ ?_
    · exact aboveharmonic hd hA hh' (fun z hz => (hh z hz).le)
        (fun z hz => ((hout' z hz.1).trans (hout z hz.1).symm).le) y hy
    · exact aboveharmonic hd hA hh (fun z hz => (hh' z hz).le)
        (fun z hz => ((hout z hz.1).trans (hout' z hz.1).symm).le) y hy
  · exact (hout' y hy).trans (hout y hy).symm

/-- `x.min-superharmonic`, the minimum (`chapter-solutions.tex`, lines 1642-1650): let `h = min(f, g)`. If
`h(x) = f(x)` then `Δh(x) = ∑_{y∼x} (h(y) - h(x)) ≤ ∑_{y∼x} (f(y) - f(x)) ≤ 0`, and likewise if `h(x) = g(x)`. -/
theorem min_superharmonic {V : Type*} (G : Digraph V) {f g : V → ℝ} (hf : ∀ x, G.laplacian f x ≤ 0)
    (hg : ∀ x, G.laplacian g x ≤ 0) : ∀ x, G.laplacian (fun y => min (f y) (g y)) x ≤ 0 := by
  intro x
  rcases min_choice (f x) (g x) with hx | hx
  · exact (laplacian_le_of_le G (fun y => min (f y) (g y)) f (fun y => min_le_left _ _) hx).trans (hf x)
  · exact (laplacian_le_of_le G (fun y => min (f y) (g y)) g (fun y => min_le_right _ _) hx).trans (hg x)

/-- `x.min-superharmonic`, the example (`chapter-solutions.tex`, lines 1652-1654): the coordinate `x_1` is discrete
harmonic. -/
theorem laplacian_coord (i₀ : Fin d) (x : Fin d → ℤ) : (zd d).laplacian (fun y => ((y i₀ : ℤ) : ℝ)) x = 0 := by
  rw [zd_laplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  ring

/-- `x.min-superharmonic`, the example (`chapter-solutions.tex`, lines 1652-1654): `-x_1` is discrete harmonic. -/
theorem laplacian_neg_coord (i₀ : Fin d) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => -((y i₀ : ℤ) : ℝ)) x = 0 := by
  rw [zd_laplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
  ring

/-- `x.min-superharmonic`, the example (`chapter-solutions.tex`, lines 1653-1654): `|x_1| = max(x_1, -x_1)` has
discrete Laplacian `2` at every site with `x_1 = 0`. -/
theorem laplacian_max_coord (i₀ : Fin d) {x : Fin d → ℤ} (hx : x i₀ = 0) :
    (zd d).laplacian (fun y => max ((y i₀ : ℤ) : ℝ) (-((y i₀ : ℤ) : ℝ))) x = 2 := by
  have key : ∀ i : Fin d,
      max (((x + Pi.single i 1 : Fin d → ℤ) i₀ : ℤ) : ℝ) (-(((x + Pi.single i 1 : Fin d → ℤ) i₀ : ℤ) : ℝ)) +
          max (((x - Pi.single i 1 : Fin d → ℤ) i₀ : ℤ) : ℝ) (-(((x - Pi.single i 1 : Fin d → ℤ) i₀ : ℤ) : ℝ)) -
          2 * max ((x i₀ : ℤ) : ℝ) (-((x i₀ : ℤ) : ℝ)) = if i = i₀ then 2 else 0 := by
    intro i
    rw [Pi.add_apply, Pi.sub_apply, hx, ← abs_eq_max_neg, ← abs_eq_max_neg, ← abs_eq_max_neg]
    by_cases h : i = i₀
    · subst h
      norm_num
    · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
      norm_num
  rw [zd_laplacian_apply]
  refine (Finset.sum_congr rfl fun i _ => key i).trans ?_
  simp


/-- `x.min-superharmonic` (solution lines 1641-1655; the statement of
`Book/Statements/DiscretePotentialExercisesSuperharmonic.lean`): the minimum is discrete superharmonic; for the maximum,
the example `x_1` and `-x_1` (both discrete harmonic), whose maximum `|x_1|` has discrete Laplacian `2` at the
origin. -/
theorem min_superharmonic_and_max_example :
    (∀ d : ℕ, 1 ≤ d → ∀ f g : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian f x ≤ 0) → (∀ x, (zd d).laplacian g x ≤ 0) →
      ∀ x, (zd d).laplacian (fun y => min (f y) (g y)) x ≤ 0) ∧
    ∀ d : ℕ, 1 ≤ d → ∃ f g : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian f x ≤ 0) ∧
      (∀ x, (zd d).laplacian g x ≤ 0) ∧ ∃ x, 0 < (zd d).laplacian (fun y => max (f y) (g y)) x :=
  ⟨fun d _ _ _ hf hg => min_superharmonic (zd d) hf hg,
    fun d hd => ⟨fun y => ((y ⟨0, hd⟩ : ℤ) : ℝ), fun y => -((y ⟨0, hd⟩ : ℤ) : ℝ),
      fun x => (laplacian_coord ⟨0, hd⟩ x).le,
      fun x => (laplacian_neg_coord ⟨0, hd⟩ x).le, 0, by
        rw [laplacian_max_coord ⟨0, hd⟩ (x := 0) rfl]
        exact two_pos⟩⟩

end LaplacianGrowth.ExercisesSuperharmonic
