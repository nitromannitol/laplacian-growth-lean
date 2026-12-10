import LaplacianGrowth.Stack.Basic

/-!
# Summation by parts for stack moves (`p.HPgeneral`)

`chapter-rotor-router-single-source.tex`, Proposition `p.HPgeneral` (lines 123-139) and its proof (lines 141-154): if a
finite sequence of stack moves with fixed stacks `ρ` converts `σ₀` into `ξ` with odometer `v`, then for every
`f : ℤ^d → ℝ`,
`∑_x f(x)(ξ(x) - σ₀(x)) = (2d)⁻¹ ∑_{v(x)>0} v(x) Δf(x) + ∑_{v(x)>0} ∑_{y∼x} Disc_ρ(x, y, v(x)) (f(y) - f(x))`.

The proof is the book's weight bookkeeping (RR 142-153): a particle at `z` has weight `f(z)`; the `v(x)` moves at `x`
use the first `v(x)` arrows at `x` and send `arrowCount ρ x y (v x)` particles to each out-neighbour `y`, changing the
total weight by `∑_y arrowCount ρ x y (v x) (f(y) - f(x))`. On a general digraph this is `summationByParts` (the
arrow-count form); on `ℤ^d` the arrow count is `v(x)/(2d) + Disc_ρ(x, y, v(x))` and `∑_{y∼x} (f(y) - f(x)) = Δf(x)`, giving
`summationByParts_zd` (the book's form).

The sites `x` with `v(x) > 0` are those of the sequence `l` (`odometer_pos_iff`), so the book's sums over
`x : v(x) > 0` are sums over `l.toFinset`, or over any finite set `S` containing the sites of `l` (the terms with
`v(x) = 0` vanish). The left side is a sum over any finite set `T` containing `S` and the neighbours of the sites of `S`
(outside `T` the configuration does not change), or the finite sum `∑ᶠ` over all sites (`summationByParts_zd_finsum`).

No move is required to be legal, and the configurations are integer valued (`ℕ`-valued configurations, as in the book,
are a special case); the finiteness of the supports of `σ₀` and `ξ` is not needed: `ξ - σ₀` vanishes outside the sites
of `l` and their neighbours.
-/

namespace LaplacianGrowth.Stack

open Finset

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- The sites with positive odometer are the sites of the sequence. -/
theorem odometer_pos_iff (l : List V) (x : V) : 0 < odometer l x ↔ x ∈ l.toFinset := by
  simp [odometer, List.count_pos_iff]

/-- FILL (RR 143-144, "the `v(x)` moves at `x` use the first `v(x)` arrows at `x`"): the first `m` arrows at `x` point
to out-neighbours of `x`, so their numbers summed over the out-neighbours `y` give `m`. -/
theorem sum_arrowCount (ρ : Stacks G) (x : V) (m : ℕ) :
    ∑ y ∈ univ.image (G.head x), arrowCount ρ x y m = m := by
  unfold arrowCount
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun j => G.head x (ρ x j)) (s := range m)
    (fun j _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))), Finset.card_range]

theorem arrowCount_eq_zero_of_not_mem (ρ : Stacks G) {x y : V} (h : y ∉ univ.image (G.head x)) (m : ℕ) :
    arrowCount ρ x y m = 0 :=
  arrowCount_eq_zero_of_not_adj ρ (fun ⟨i, hi⟩ => h (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))) m

/-- FILL (the reindexing of RR 152, "summing over the sites"): a sum over a finite set `T` containing the
out-neighbours of `x`, weighted by the arrow counts at `x`, is the sum over the out-neighbours of `x`. -/
theorem sum_arrowCount_mul_of_subset (ρ : Stacks G) (x : V) (m : ℕ) (g : V → ℝ) (T : Finset V)
    (hT : ∀ i, G.head x i ∈ T) :
    ∑ y ∈ T, (arrowCount ρ x y m : ℝ) * g y = ∑ y ∈ univ.image (G.head x), (arrowCount ρ x y m : ℝ) * g y := by
  refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact hT i
  · simp [arrowCount_eq_zero_of_not_mem ρ hy]

/-- `p.HPgeneral` on a digraph, in the arrow-count form (the argument of RR 141-154 on a general digraph; the book
states only `ℤ^d`): if the moves of `l` with stacks `ρ` convert `σ₀` into `ξ`, with odometer `v = odometer l`, then
for every `f`,
`∑_{x ∈ T} f(x)(ξ(x) - σ₀(x)) = ∑_{x ∈ S} ∑_{y} arrowCount ρ x y (v x) (f(y) - f(x))`, the inner sum over the
out-neighbours `y` of `x`. Here `S` is any finite set containing the sites of `l` (the sites with `v(x) > 0`), and `T`
any finite set containing `S` and the out-neighbours of its sites. The right side is the book's change of the total
weight: the moves at `x` send `arrowCount ρ x y (v x)` particles from `x` to each out-neighbour `y` (RR 142-151). The
proof: `ξ - σ₀ = (arrows in) - (moves)` (`moveList_σ_eq_sum`), then regroup the double sum by the sending site (FILL,
the bookkeeping of finite sums), using that the moves at `x` use `v(x)` arrows in all (`sum_arrowCount`). -/
theorem summationByParts (ρ : Stacks G) (σ₀ ξ : V → ℤ) (l : List V)
    (hξ : (moveList ρ (StackState.init σ₀) l).σ = ξ) (f : V → ℝ) (S T : Finset V) (hS : ∀ x ∈ l, x ∈ S)
    (hT : ∀ x ∈ S, x ∈ T ∧ ∀ i, G.head x i ∈ T) :
    ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ)
      = ∑ x ∈ S, ∑ y ∈ univ.image (G.head x), (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x) := by
  -- the final minus the initial number of particles: arrows in minus moves (`moveList_σ_eq_sum`)
  have hdiff : ∀ x, ((ξ x - σ₀ x : ℤ) : ℝ)
      = -(odometer l x : ℝ) + ∑ y ∈ S, (arrowCount ρ y x (odometer l y) : ℝ) := by
    intro x
    have h := moveList_σ_eq_sum ρ σ₀ l S hS x
    rw [hξ] at h
    rw [h]
    push_cast
    ring
  -- the odometer vanishes off `S`
  have hv : ∀ x, x ∉ S → odometer l x = 0 := fun x hx =>
    List.count_eq_zero.2 fun hxl => hx (hS x hxl)
  have hST : S ⊆ T := fun x hx => (hT x hx).1
  have h1 : ∑ x ∈ T, f x * (odometer l x : ℝ) = ∑ x ∈ S, f x * (odometer l x : ℝ) :=
    (Finset.sum_subset hST fun x _ hx => by simp [hv x hx]).symm
  have h2 : ∑ x ∈ T, f x * ∑ y ∈ S, (arrowCount ρ y x (odometer l y) : ℝ)
      = ∑ y ∈ S, ∑ x ∈ univ.image (G.head y), (arrowCount ρ y x (odometer l y) : ℝ) * f x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← sum_arrowCount_mul_of_subset ρ y _ f T (hT y hy).2]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h3 : ∀ x, ∑ y ∈ univ.image (G.head x), (arrowCount ρ x y (odometer l x) : ℝ) = odometer l x := by
    intro x
    exact_mod_cast sum_arrowCount ρ x (odometer l x)
  have h4 : ∀ x, ∑ y ∈ univ.image (G.head x), (arrowCount ρ x y (odometer l x) : ℝ) * (f y - f x)
      = ∑ y ∈ univ.image (G.head x), (arrowCount ρ x y (odometer l x) : ℝ) * f y - f x * odometer l x := by
    intro x
    rw [← h3 x, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun x _ => by rw [hdiff x, mul_add, mul_neg], Finset.sum_add_distrib,
    Finset.sum_neg_distrib, h1, h2, Finset.sum_congr rfl fun x _ => h4 x, Finset.sum_sub_distrib]
  ring

/-- On `ℤ^d` the arrow count is `m/(2d)` plus the discrepancy, for a neighbour `y` of `x` (`eq:stack-discrepancy`, the
step "by the definition of the discrepancy" of RR 144-146). -/
theorem arrowCount_zd {d : ℕ} (ρ : Stacks (zd d)) {x y : Fin d → ℤ} (h : (zd d).Adj x y) (m : ℕ) :
    (arrowCount ρ x y m : ℝ) = (m : ℝ) / (2 * d) + stackDisc ρ x y m := by
  rw [stackDisc_zd ρ h]
  unfold arrowCount
  ring

/-- `p.HPgeneral` (RR 123-154), on `ℤ^d`, with the sums over finite sets: if the moves of `l` with stacks `ρ` convert
`σ₀` into `ξ`, with odometer `v = odometer l`, then for every `f : ℤ^d → ℝ`,
`∑_{x ∈ T} f(x)(ξ(x) - σ₀(x)) = (2d)⁻¹ ∑_{x ∈ S} v(x) Δf(x) + ∑_{x ∈ S} ∑_{y∼x} Disc_ρ(x, y, v(x)) (f(y) - f(x))`.
Here `S` is any finite set containing the sites of `l`, so containing the sites with `v(x) > 0` (`odometer_pos_iff`; the
terms with `v(x) = 0` vanish, so `S = l.toFinset` gives the book's sums over `x : v(x) > 0`), and `T` is any finite set
containing `S` and the neighbours of its sites (it contains the support of `ξ - σ₀`). The proof is the book's: the
arrow-count form `summationByParts` (RR 142-151), the arrow count `v(x)/(2d) + Disc_ρ(x, y, v(x))` (RR 144-146,
`arrowCount_zd`), and `∑_{y∼x} (f(y) - f(x)) = Δf(x)` (RR 152-153). -/
theorem summationByParts_zd {d : ℕ} (ρ : Stacks (zd d)) (σ₀ ξ : (Fin d → ℤ) → ℤ) (l : List (Fin d → ℤ))
    (hξ : (moveList ρ (StackState.init σ₀) l).σ = ξ) (f : (Fin d → ℤ) → ℝ) (S T : Finset (Fin d → ℤ))
    (hS : ∀ x ∈ l, x ∈ S) (hT : ∀ x ∈ S, x ∈ T ∧ ∀ y ∈ zdNbrs d x, y ∈ T) :
    ∑ x ∈ T, f x * ((ξ x - σ₀ x : ℤ) : ℝ)
      = (2 * d : ℝ)⁻¹ * ∑ x ∈ S, (odometer l x : ℝ) * (zd d).laplacian f x
        + ∑ x ∈ S, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
  rw [summationByParts ρ σ₀ ξ l hξ f S T hS fun x hx =>
    ⟨(hT x hx).1, fun i => (hT x hx).2 _ (mem_zdNbrs.2 ⟨i, rfl⟩)⟩]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hlap : (zd d).laplacian f x = ∑ y ∈ zdNbrs d x, (f y - f x) :=
    zd_sum_head_nbrs (fun y => f y - f x) x
  change ∑ y ∈ zdNbrs d x, _ = _
  rw [hlap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [arrowCount_zd ρ (mem_zdNbrs.1 hy)]
  ring

/-- `p.HPgeneral` (RR 123-139), on `ℤ^d`, with all sums as finite sums `∑ᶠ` over all sites: if the moves of `l` with
stacks `ρ` convert `σ₀` into `ξ`, with odometer `v = odometer l`, then for every `f : ℤ^d → ℝ`,
`∑ᶠ x, f(x)(ξ(x) - σ₀(x)) = (2d)⁻¹ ∑ᶠ x, v(x) Δf(x) + ∑ᶠ x, ∑_{y∼x} Disc_ρ(x, y, v(x)) (f(y) - f(x))`.
The terms of the right side with `v(x) = 0` vanish, so the sums on the right are the book's sums over `x : v(x) > 0`;
those of the left side vanish outside the sites of `l` and their neighbours. `summationByParts_zd` with
`S = l.toFinset` (FILL: the finite sums). -/
theorem summationByParts_zd_finsum {d : ℕ} (ρ : Stacks (zd d)) (σ₀ ξ : (Fin d → ℤ) → ℤ) (l : List (Fin d → ℤ))
    (hξ : (moveList ρ (StackState.init σ₀) l).σ = ξ) (f : (Fin d → ℤ) → ℝ) :
    ∑ᶠ x, f x * ((ξ x - σ₀ x : ℤ) : ℝ)
      = (2 * d : ℝ)⁻¹ * ∑ᶠ x, (odometer l x : ℝ) * (zd d).laplacian f x
        + ∑ᶠ x, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x) := by
  set S := l.toFinset
  set T := S ∪ S.biUnion (zdNbrs d)
  have hS : ∀ x ∈ l, x ∈ S := fun x hx => List.mem_toFinset.2 hx
  have hT : ∀ x ∈ S, x ∈ T ∧ ∀ y ∈ zdNbrs d x, y ∈ T := fun x hx =>
    ⟨Finset.mem_union_left _ hx, fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, hy⟩)⟩
  -- outside `T` the configuration does not change
  have hsupp : ∀ x, x ∉ T → ξ x - σ₀ x = 0 := by
    intro x hx
    have h := moveList_σ_eq_sum ρ σ₀ l S hS x
    rw [hξ] at h
    have hxS : x ∉ S := fun h' => hx (Finset.mem_union_left _ h')
    have hv : odometer l x = 0 := List.count_eq_zero.2 fun hxl => hxS (hS x hxl)
    have hA : ∀ y ∈ S, arrowCount ρ y x (odometer l y) = 0 := fun y hy =>
      arrowCount_eq_zero_of_not_adj ρ (fun hadj => hx (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨y, hy, mem_zdNbrs.2 hadj⟩))) _
    rw [h, hv, Finset.sum_eq_zero fun y hy => by rw [hA y hy]; rfl]
    simp
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun x hx => ?_,
    finsum_eq_sum_toFinset l _ fun x hx => by simp [hx],
    finsum_eq_sum_toFinset l _ fun x hx => by simp [hx],
    summationByParts_zd ρ σ₀ ξ l hξ f S T hS hT]
  rw [Function.mem_support] at hx
  by_contra hxT
  exact hx (by rw [hsupp x hxT]; simp)

/-- `p.HPgeneral` (RR 124, statement 125-138, proof 141-154): the library identity `summationByParts_zd_finsum` for
the integer configurations `σ₀` and `ξ`, whose sums on the right side run over all sites; the terms with `v(x) = 0`
vanish (`Δf(x)` is multiplied by `v(x) = 0`, and `Disc_ρ(x, y, 0) = 0`), so these are the book's sums over
`{x : v(x) > 0}`. The statement is the frozen statement `Statement.p_HPgeneral` unfolded. -/
theorem summationByParts_zd_finsum_pos :
    ∀ d : ℕ, 1 ≤ d → ∀ σ₀ ξ : (Fin d → ℤ) → ℕ, (Function.support σ₀).Finite → (Function.support ξ).Finite →
      ∀ (ρ : Stacks (zd d)) (l : List (Fin d → ℤ)) (v : (Fin d → ℤ) → ℕ),
        (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l).σ = (fun x => (ξ x : ℤ)) → odometer l = v →
        ∀ f : (Fin d → ℤ) → ℝ,
          ∑ᶠ x, f x * ((ξ x : ℝ) - σ₀ x) =
            1 / (2 * d) * ∑ᶠ x ∈ {x | 0 < v x}, (v x : ℝ) * (zd d).laplacian f x +
              ∑ᶠ x ∈ {x | 0 < v x}, ∑ y ∈ zdNbrs d x, stackDisc ρ x y (v x) * (f y - f x) := by
  intro d _ σ₀ ξ _ _ ρ l v hξ hv f
  subst hv
  have h := summationByParts_zd_finsum ρ (fun x => (σ₀ x : ℤ)) (fun x => (ξ x : ℤ)) l hξ f
  have e1 : ∀ x, f x * ((((ξ x : ℤ) - (σ₀ x : ℤ) : ℤ)) : ℝ) = f x * ((ξ x : ℝ) - σ₀ x) := fun x => by
    push_cast
    ring
  simp only [e1] at h
  -- the sums over `{x : v(x) > 0}` are the sums over all sites
  have key : ∀ g : (Fin d → ℤ) → ℝ, (∀ x, odometer l x = 0 → g x = 0) →
      ∑ᶠ x ∈ {x | 0 < odometer l x}, g x = ∑ᶠ x, g x := by
    intro g hg
    rw [finsum_mem_def]
    refine finsum_congr fun x => ?_
    by_cases hx : 0 < odometer l x
    · exact Set.indicator_of_mem (s := {x | 0 < odometer l x}) hx g
    · rw [Set.indicator_of_notMem (s := {x | 0 < odometer l x}) hx, hg x (by omega)]
  rw [h, one_div,
    key (fun x => (odometer l x : ℝ) * (zd d).laplacian f x) fun x hx => by simp [hx],
    key (fun x => ∑ y ∈ zdNbrs d x, stackDisc ρ x y (odometer l x) * (f y - f x)) fun x hx => by simp [hx]]

end LaplacianGrowth.Stack
