import LaplacianGrowth.Divisible.FiniteVolume
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Potential.FiniteMaximum
import LaplacianGrowth.Potential.ExercisesPeriodicFiniteGraph

/-!
# The Laplacian of a finite connected simple graph (exercise `x.laplacian.finitegraph`)

Book: `chapter-discrete-potential-theory.tex` line 2611 (pin `65beea4`); solution: `chapter-solutions.tex`, lines
1684-1708. The steps of the solution:

* (a), lines 1685-1687, "summing `Δf` over `V` cancels the two oriented contributions from each edge, so the image of
  `Δ` lies in the mean-zero functions": `ExercisesPeriodic.sum_laplacian_eq_zero` (shared with
  `x.periodic`, in `ExercisesPeriodicFiniteGraph.lean`);
* (a), lines 1687-1690, "the kernel consists of the constant functions (if `Δf = 0`, then every neighbor of a vertex
  where `f` is minimal has the same value, so by connectedness `f` is constant)": `eq_of_laplacian_eq_zero`,
  `finrank_ker_lapLin` (the Laplacian as a linear map is the library's `Digraph.fmax_lapLin`);
* (a), lines 1690-1691, "By rank-nullity the image has dimension `|V| - 1`, so it is the entire mean-zero subspace":
  `range_lapLin`, `range_laplacian`;
* (b), lines 1694-1707: for `v ≠ w`, `N(x) = E_x ∑_{k < τ_w} 1{X_k = v}`; "By first-step conditioning,
  `ΔN = -deg(v) δ_v` on `V ∖ {w}`, and since `∑_x ΔN(x) = 0` we have `ΔN(w) = deg(v)`, so `f = -N / deg(v)` satisfies
  `Δf = δ_v - δ_w`": `laplacian_neg_killedGreen`, in the printed order, with `N(x) = deg(v) 𝒢_{V ∖ {w}}(x, v)` for
  the killed Green function `𝒢` of the library (DIFFERENCE OF FORM (E-038), see there) and the first-step conditioning
  of the library's `FiniteVolume.green_step`; "If `v = w` take `f = 0`": `exists_laplacian_eq`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesEnergy

open LaplacianGrowth Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [DecidableEq V] in
/-- On a finite connected graph a function with `Δf = 0` is constant (solution lines 1687-1690, the argument of
`l.discreteMP`): every neighbor of a vertex where `f` is minimal has the same value, so by connectedness `f` is
constant. -/
theorem eq_of_laplacian_eq_zero (hc : G.IsStronglyConnected) (f : V → ℝ) (hf : ∀ x, G.laplacian f x = 0)
    (x y : V) : f x = f y := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ f ⟨x, Finset.mem_univ x⟩
  have hall : ∀ z, f z = f m := by
    intro z
    have hr : Relation.ReflTransGen G.Adj m z := hc m z
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨i, rfl⟩ := hbc
      have h0 : ∑ j : Fin (G.deg b), (f (G.head b j) - f b) = 0 := hf b
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.2 (by rw [ih]; exact hm _ (Finset.mem_univ _))).1 h0 i (Finset.mem_univ i)
      linarith
  exact (hall x).trans (hall y).symm

omit [DecidableEq V] [Fintype V] in
/-- The Laplacian of a constant function is zero. -/
theorem laplacian_const (c : ℝ) (x : V) : G.laplacian (fun _ => c) x = 0 := by
  unfold Digraph.laplacian
  simp

/-- The sum over the vertices as a linear functional on the functions on `V`. -/
noncomputable def sumLin (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ x, g x
  map_add' f g := by simp only [Pi.add_apply]; exact Finset.sum_add_distrib
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact (Finset.mul_sum _ _ _).symm

omit [DecidableEq V] in
/-- The kernel of the Laplacian of a finite connected graph with at least one vertex has dimension one: it consists of
the constant functions (solution lines 1687-1690). -/
theorem finrank_ker_lapLin [Nonempty V] (hc : G.IsStronglyConnected) :
    Module.finrank ℝ (LinearMap.ker (G.fmax_lapLin)) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hone : (fun _ : V => (1 : ℝ)) ∈ LinearMap.ker (G.fmax_lapLin) :=
    LinearMap.mem_ker.2 (funext fun x => laplacian_const G 1 x)
  refine finrank_eq_one_iff'.2 ⟨⟨fun _ => 1, hone⟩, fun h => ?_, fun w => ⟨w.1 x₀, ?_⟩⟩
  · simpa using congrFun (congrArg Subtype.val h) x₀
  · have hw : ∀ x, G.laplacian w.1 x = 0 := fun x => congrFun (LinearMap.mem_ker.1 w.2) x
    refine Subtype.ext (funext fun x => ?_)
    show w.1 x₀ * 1 = w.1 x
    rw [mul_one]
    exact eq_of_laplacian_eq_zero G hc w.1 hw x₀ x

omit [DecidableEq V] in
/-- The functions that sum to zero have codimension one: the sum is a functional onto `ℝ`. -/
theorem finrank_range_sumLin [Nonempty V] : Module.finrank ℝ (LinearMap.range (sumLin V)) = 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hsurj : Function.Surjective (sumLin V) := fun c =>
    ⟨Pi.single x₀ c, by show ∑ x, (Pi.single x₀ c : V → ℝ) x = c; rw [Finset.sum_pi_single']; simp⟩
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self]

omit [DecidableEq V] in
/-- By rank-nullity the image of the Laplacian of a finite connected simple graph has the dimension of the mean-zero
subspace, in which it lies, so it is the entire mean-zero subspace (solution lines 1690-1691). -/
theorem range_lapLin [Nonempty V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) :
    LinearMap.range (G.fmax_lapLin) = LinearMap.ker (sumLin V) := by
  have hle : LinearMap.range (G.fmax_lapLin) ≤ LinearMap.ker (sumLin V) := by
    rintro g ⟨f, rfl⟩
    exact LinearMap.mem_ker.2 (ExercisesPeriodic.sum_laplacian_eq_zero G hs hsym f)
  have h1 := LinearMap.finrank_range_add_finrank_ker (G.fmax_lapLin)
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumLin V)
  rw [finrank_ker_lapLin G hc] at h1
  rw [finrank_range_sumLin] at h2
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

omit [DecidableEq V] in
/-- Part (a) (solution lines 1685-1691): the image of the Laplacian of a finite connected simple graph is the set of
functions on `V` that sum to zero. -/
theorem range_laplacian (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) :
    Set.range G.laplacian = {g : V → ℝ | ∑ x, g x = 0} := by
  rcases isEmpty_or_nonempty V with hV | hV
  · ext g
    exact ⟨fun _ => by simp, fun _ => ⟨g, Subsingleton.elim _ _⟩⟩
  · ext g
    constructor
    · rintro ⟨f, rfl⟩
      exact ExercisesPeriodic.sum_laplacian_eq_zero G hs hsym f
    · intro hg
      have hmem : g ∈ LinearMap.ker (sumLin V) := LinearMap.mem_ker.2 hg
      rw [← range_lapLin G hs hsym hc] at hmem
      obtain ⟨f, hf⟩ := LinearMap.mem_range.1 hmem
      exact ⟨f, hf⟩


/-- Part (b) for `v ≠ w` (solution lines 1694-1707), in the printed order: `N(x) = E_x ∑_{k < τ_w} 1{X_k = v}` is
finite; by first-step conditioning (`FiniteVolume.green_step`) `ΔN = -deg(v) δ_v` on `V ∖ {w}`; since
`∑_x ΔN(x) = 0` (`ExercisesPeriodic.sum_laplacian_eq_zero`) we have `ΔN(w) = deg(v)`; so `f = -N / deg(v)` satisfies
`Δf = δ_v - δ_w`.
DIFFERENCE OF FORM (E-038): the book's `N(x) = E_x ∑_{k=0}^{τ_w - 1} 1{X_k = v}`
(solution lines 1695-1699) is written `deg(v) · 𝒢_{V ∖ {w}}(x, v)`, with the library's killed Green function, which
gives the expected number of visits as the sum over `k` of the probabilities `P_x{X_k = v, k < τ_w}` in `ℝ≥0∞`; the
library has no separate object for the expectation of the number of visits. -/
theorem laplacian_neg_killedGreen (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (v w : V)
    (hvw : v ≠ w) :
    (∀ x, G.killedGreen {w}ᶜ x v ≠ ⊤) ∧
      ∀ x, G.laplacian (fun y => -(G.killedGreen {w}ᶜ y v).toReal) x =
        (if x = v then 1 else 0) - (if x = w then 1 else 0) := by
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : Nontrivial V := ⟨⟨v, w, hvw⟩⟩
  have hA : ({w}ᶜ : Set V).Finite := Set.toFinite _
  have hAu : ({w}ᶜ : Set V) ≠ Set.univ := fun h => by
    have hw : w ∈ ({w}ᶜ : Set V) := h ▸ Set.mem_univ w
    exact hw rfl
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  have hdv : (G.deg v : ℝ) ≠ 0 := by
    have := hdeg v
    exact_mod_cast (by omega : G.deg v ≠ 0)
  refine ⟨fun x => ?_, ?_⟩
  · unfold Digraph.killedGreen
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) (FiniteVolume.tsum_killed_ne_top G hc hA hAu x v)
    have := hdeg v
    exact_mod_cast (by omega : G.deg v ≠ 0)
  -- `N(x) = E_x ∑_{k < τ_w} 1{X_k = v} = deg(v) 𝒢_{V ∖ {w}}(x, v)`
  obtain ⟨N, hN⟩ : ∃ N : V → ℝ, N = fun y => (G.deg v : ℝ) * (G.killedGreen {w}ᶜ y v).toReal := ⟨_, rfl⟩
  -- by first-step conditioning, `ΔN = -deg(v) δ_v` on `V ∖ {w}`
  have hoff : ∀ x, x ≠ w → G.laplacian N x = -(G.deg v : ℝ) * (if x = v then 1 else 0) := by
    intro x hxw
    have hstep := FiniteVolume.green_step G hc hA hAu (v := v) (show v ∈ ({w}ᶜ : Set V) from hvw)
      (y := x) (show x ∈ ({w}ᶜ : Set V) from hxw)
    rw [hN, ExercisesTransience.laplacian_const_mul, Digraph.laplacian_apply_eq G _ x, hstep]
    ring
  -- since `∑_x ΔN(x) = 0`, `ΔN(w) = deg(v)`
  have hw : G.laplacian N w = G.deg v := by
    have hsum := ExercisesPeriodic.sum_laplacian_eq_zero G hs hsym N
    have hrest : ∑ y ∈ Finset.univ.erase w, G.laplacian N y = -(G.deg v : ℝ) := by
      rw [Finset.sum_congr rfl fun y hy => hoff y (Finset.mem_erase.1 hy).1, ← Finset.mul_sum, Finset.sum_ite_eq',
        if_pos (Finset.mem_erase.2 ⟨hvw, Finset.mem_univ v⟩), mul_one]
    have hsplit := Finset.add_sum_erase Finset.univ (fun y => G.laplacian N y) (Finset.mem_univ w)
    linarith
  -- so `f = -N / deg(v)` satisfies `Δf = δ_v - δ_w`
  have hf : (fun y => -(G.killedGreen {w}ᶜ y v).toReal) = fun y => -(1 / (G.deg v : ℝ)) * N y := by
    funext y
    rw [hN, show -(1 / (G.deg v : ℝ)) * ((G.deg v : ℝ) * (G.killedGreen {w}ᶜ y v).toReal) =
      -(((G.deg v : ℝ)⁻¹ * G.deg v) * (G.killedGreen {w}ᶜ y v).toReal) by ring, inv_mul_cancel₀ hdv, one_mul]
  intro x
  rw [hf, ExercisesTransience.laplacian_const_mul]
  by_cases hxw : x = w
  · rw [hxw, hw, if_neg (Ne.symm hvw), if_pos rfl,
      show -(1 / (G.deg v : ℝ)) * G.deg v = -((G.deg v : ℝ)⁻¹ * G.deg v) by ring, inv_mul_cancel₀ hdv]
    ring
  · rw [hoff x hxw, if_neg hxw, sub_zero,
      show -(1 / (G.deg v : ℝ)) * (-(G.deg v : ℝ) * (if x = v then (1 : ℝ) else 0)) =
        ((G.deg v : ℝ)⁻¹ * G.deg v) * (if x = v then 1 else 0) by ring, inv_mul_cancel₀ hdv, one_mul]

/-- Part (b) (solution lines 1694-1707): given `v, w ∈ V` there is `f : V → ℝ` with `Δf = δ_v - δ_w`: if `v = w` take
`f = 0`, and if `v ≠ w` the function of `laplacian_neg_killedGreen`. -/
theorem exists_laplacian_eq (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (v w : V) :
    ∃ f : V → ℝ, ∀ x, G.laplacian f x = (if x = v then 1 else 0) - (if x = w then 1 else 0) := by
  by_cases hvw : v = w
  · subst hvw
    exact ⟨fun _ => 0, fun x => by rw [laplacian_const, sub_self]⟩
  · exact ⟨_, (laplacian_neg_killedGreen G hs hsym hc v w hvw).2⟩

end LaplacianGrowth.ExercisesEnergy
