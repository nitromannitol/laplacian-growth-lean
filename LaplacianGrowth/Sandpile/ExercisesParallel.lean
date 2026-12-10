import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# Exercise `x.monotonicity.hyperplane`: parallel toppling across the hyperplane `x · 𝐞_i = 1/2`

Book `chapter-sandpile.tex` at `65beea4`, lines 2544-2554; solution `chapter-solutions.tex` lines 4252-4272. Let `φ` be
the reflection of `ℤ^d` across the hyperplane `x · 𝐞_i = 1/2`. If `σ₀ ∘ φ = σ₀` and `σ₀` is decreasing in direction `𝐞_i`
on the half-space `{x_i ≥ 1}`, then so is every parallel toppling odometer `u_t`.

The solution's steps, in order:

1. `φ` is a graph automorphism of `ℤ^d`, so `u_t ∘ φ = u_t` by `l.symmetry_lemma` (`halfFlip_aut`, and the
   library result `zd_parallel_symm` of `l.symmetry_lemma`), lines 4253-4255.
2. Induction on `t`, the case `t = 0` being clear (`u_0 ≡ 0`), lines 4255-4256 (`halfspace_decreasing`).
3. For `x` with `x_i ≥ 1`, each neighbour `y` of `x` has `u_t(y) ≥ u_t(y + 𝐞_i)`: by the induction hypothesis when
   `y_i ≥ 1`, and when `y = x - 𝐞_i` (`x_i = 1`) because `φ(y) = y + 𝐞_i = x` (`halfspace_nbr`), lines 4258-4266.
4. Hence `∑_{y∼x} u_t(y) ≥ ∑_{y∼x+𝐞_i} u_t(y)`, and the closed recursion `parallel_toppling_recursion` is nondecreasing
   in `u_t(x)`, `σ₀(x)` and `∑_{y∼x} u_t(y)`, so `u_{t+1}(x) ≥ u_{t+1}(x + 𝐞_i)` (`halfspace_step`), lines 4266-4271.
-/

namespace LaplacianGrowth.ExercisesParallel

open LaplacianGrowth Digraph

/-- The reflection `φ` of `ℤ^d` across the hyperplane `x · 𝐞_i = 1/2`: `φ(x) = x + (1 - 2 x_i) 𝐞_i`, which changes the
`i`-th coordinate to `1 - x_i` (`chapter-sandpile.tex` line 2547), as an equivalence: `φ` is an involution. -/
def halfFlip {d : ℕ} (i : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
  Function.Involutive.toPerm (fun x => x + (1 - 2 * x i) • Pi.single i 1) (by
    intro x
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    · simp [hk])

theorem halfFlip_eq {d : ℕ} (i : Fin d) :
    (halfFlip i : (Fin d → ℤ) → (Fin d → ℤ)) = fun x => x + (1 - 2 * x i) • Pi.single i 1 := rfl

/-- `φ` changes the `i`-th coordinate to `1 - x_i` and fixes the others. -/
theorem halfFlip_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (k : Fin d) :
    halfFlip i x k = if k = i then 1 - x k else x k := by
  rw [halfFlip_eq]
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  · simp [hk]

/-- Sanity: on `ℤ²`, `φ` for `i = 0` sends `(3, 5)` to `(-2, 5)` and `(1, 5)` to `(0, 5)`. -/
example : halfFlip (0 : Fin 2) ![3, 5] = ![-2, 5] ∧ halfFlip (0 : Fin 2) ![1, 5] = ![0, 5] := by
  decide

/-- Step 1 (solution line 4253, "the reflection `φ` is a graph automorphism of `ℤ^d`"): `φ` preserves the `ℓ¹` distance,
hence adjacency in `ℤ^d`. -/
theorem halfFlip_aut {d : ℕ} (i : Fin d) : (zd d).IsAutomorphism (halfFlip i) := by
  refine zd_aut_of_sum_abs _ fun x y => Finset.sum_congr rfl fun k _ => ?_
  rw [halfFlip_apply, halfFlip_apply]
  by_cases hk : k = i
  · rw [if_pos hk, if_pos hk, show 1 - x k - (1 - y k) = -(x k - y k) by ring, abs_neg]
  · rw [if_neg hk, if_neg hk]

/-- The half-space `{x ∈ ℤ^d : x · 𝐞_i ≥ 1/2}` of the exercise is `{x : x_i ≥ 1}` (solution line 4258, "`x_i ≥ 1`"). -/
theorem halfSpace_eq {d : ℕ} (i : Fin d) :
    {x : Fin d → ℤ | (1 / 2 : ℝ) ≤ (x i : ℝ)} = {x | 1 ≤ x i} := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    by_contra hc
    have h0 : (x i : ℝ) ≤ 0 := by exact_mod_cast (show x i ≤ 0 by omega)
    linarith
  · intro h
    have h1 : (1 : ℝ) ≤ x i := by exact_mod_cast h
    linarith

/-- Step 3 (solution lines 4258-4266): for `x` with `x_i ≥ 1` and a neighbour `y` of `x`, `u_t(y) ≥ u_t(y + 𝐞_i)`. If
`y_i ≥ 1` this is the induction hypothesis; otherwise `y = x - 𝐞_i` with `x_i = 1` (so `y_i = 0`), and then
`φ(y) = y + 𝐞_i`, so `u_t(y) = u_t(y + 𝐞_i)` by the symmetry of step 1. Stated for any `f` with these two properties. -/
theorem halfspace_nbr {d : ℕ} (i : Fin d) (f : (Fin d → ℤ) → ℕ) (hsym : ∀ y, f (halfFlip i y) = f y)
    (ih : IsDecreasingOn f {x | 1 ≤ x i} (Pi.single i 1)) (x : Fin d → ℤ) (hx : 1 ≤ x i) (y : Fin d → ℤ)
    (hy : (∃ k, y = x + Pi.single k 1) ∨ ∃ k, y = x - Pi.single k 1) : f (y + Pi.single i 1) ≤ f y := by
  by_cases hyi : 1 ≤ y i
  · refine ih y hyi ?_
    change (1 : ℤ) ≤ (y + Pi.single i 1 : Fin d → ℤ) i
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  · have hyi0 : y i = 0 := by
      rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simp only [Pi.add_apply, Pi.single_apply] at hyi ⊢
        split_ifs at hyi ⊢ <;> omega
      · simp only [Pi.sub_apply, Pi.single_apply] at hyi ⊢
        split_ifs at hyi ⊢ <;> omega
    have hflip : halfFlip i y = y + Pi.single i 1 := by
      funext m
      rw [halfFlip_apply]
      by_cases hm : m = i
      · subst hm
        rw [if_pos rfl]
        simp only [Pi.add_apply, Pi.single_eq_same, hyi0, sub_zero, zero_add]
      · rw [if_neg hm]
        simp [hm]
    rw [← hflip, hsym]

/-- Step 4 (solution lines 4266-4271): the inductive step. With `u_t ∘ φ = u_t` and `u_t` decreasing in direction `𝐞_i`
on `{x_i ≥ 1}`, the neighbour sums compare (step 3, translation by `𝐞_i` maps the neighbours of `x` onto those of
`x + 𝐞_i`), and the closed recursion `zd_odometer_succ_closed` is nondecreasing in its three arguments
(`zdClosedStep_mono`), so `u_{t+1}(x) ≥ u_{t+1}(x + 𝐞_i)`. -/
theorem halfspace_step {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (σ₀ : (Fin d → ℤ) → ℤ)
    (hdec : IsDecreasingOn σ₀ {x | 1 ≤ x i} (Pi.single i 1)) (t : ℕ)
    (hsym : ∀ y, (zd d).parallelToppleOdometer σ₀ t (halfFlip i y) = (zd d).parallelToppleOdometer σ₀ t y)
    (ih : IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) {x | 1 ≤ x i} (Pi.single i 1))
    (x : Fin d → ℤ) (hx : x ∈ {x : Fin d → ℤ | 1 ≤ x i}) (hx' : x + Pi.single i 1 ∈ {x : Fin d → ℤ | 1 ≤ x i}) :
    (zd d).parallelToppleOdometer σ₀ (t + 1) (x + Pi.single i 1) ≤ (zd d).parallelToppleOdometer σ₀ (t + 1) x := by
  have hnb := halfspace_nbr i ((zd d).parallelToppleOdometer σ₀ t) hsym ih x hx
  have hS : ∀ z : Fin d → ℤ,
      ∑ k : Fin ((zd d).deg z), (((zd d).parallelToppleOdometer σ₀ t ((zd d).head z k) : ℕ) : ℤ) =
        ∑ k : Fin d, ((((zd d).parallelToppleOdometer σ₀ t (z + Pi.single k 1) : ℕ) : ℤ) +
          (((zd d).parallelToppleOdometer σ₀ t (z - Pi.single k 1) : ℕ) : ℤ)) := fun z =>
    zd_sum_head (fun y => (((zd d).parallelToppleOdometer σ₀ t y : ℕ) : ℤ)) z
  have key : (((zd d).parallelToppleOdometer σ₀ (t + 1) (x + Pi.single i 1) : ℕ) : ℤ) ≤
      (((zd d).parallelToppleOdometer σ₀ (t + 1) x : ℕ) : ℤ) := by
    rw [zd_odometer_succ_closed hd, zd_odometer_succ_closed hd]
    refine zdClosedStep_mono d hd (by exact_mod_cast ih x hx hx') (hdec x hx hx') ?_
    rw [hS, hS]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hnb (x + Pi.single k 1) (Or.inl ⟨k, rfl⟩)
    have h2 := hnb (x - Pi.single k 1) (Or.inr ⟨k, rfl⟩)
    have e1 : x + Pi.single i 1 + Pi.single k 1 = x + Pi.single k 1 + Pi.single i 1 := add_right_comm _ _ _
    have e2 : x + Pi.single i 1 - Pi.single k 1 = x - Pi.single k 1 + Pi.single i 1 := add_sub_right_comm _ _ _
    rw [e1, e2]
    exact add_le_add (by exact_mod_cast h1) (by exact_mod_cast h2)
  exact_mod_cast key

/-- `x.monotonicity.hyperplane` (solution lines 4252-4272): if `σ₀ ∘ φ = σ₀` and `σ₀` is decreasing in direction `𝐞_i`
on `{x_i ≥ 1}`, then so is `u_t` for every `t ≥ 0`. Step 1: `u_t ∘ φ = u_t` by `l.symmetry_lemma` (library
`zd_parallel_symm`, with `halfFlip_aut`); step 2: induction on `t`, `u_0 ≡ 0`; the inductive step is `halfspace_step`. -/
theorem halfspace_decreasing {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (σ₀ : (Fin d → ℤ) → ℤ)
    (hrefl : σ₀ ∘ halfFlip i = σ₀) (hdec : IsDecreasingOn σ₀ {x | 1 ≤ x i} (Pi.single i 1)) (t : ℕ) :
    IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) {x | 1 ≤ x i} (Pi.single i 1) := by
  have hsym : ∀ s y, (zd d).parallelToppleOdometer σ₀ s (halfFlip i y) = (zd d).parallelToppleOdometer σ₀ s y :=
    fun s y => congrFun (zd_parallel_symm hd (halfFlip i) (halfFlip_aut i) σ₀ hrefl s).2 y
  induction t with
  | zero => intro x _ _; exact le_refl _
  | succ t ih =>
    intro x hx hx'
    exact halfspace_step hd i σ₀ hdec t (hsym t) ih x hx hx'

end LaplacianGrowth.ExercisesParallel
