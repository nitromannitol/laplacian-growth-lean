import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence

/-!
# The maximum principle on a finite set; the finite Dirichlet problem for `-δ_z`

`chapter-discrete-potential-theory.tex`, lines 73-82, proof 84-92 (`l.finite-graph-maximum`), and `chapter-divisible-sandpile.tex`,
lines 96-106 (the finite Dirichlet problem used in the proof of `t.divsandquadrature`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
lemma fmax_mem_outerBoundary {A : Set V} {x y : V} (hx : x ∈ A) (hxy : G.Adj x y) (hy : y ∉ A) :
    y ∈ G.outerBoundary A := by
  simp only [outerBoundary, Set.mem_setOf_eq]
  exact ⟨hy, x, hx, hxy⟩

omit [DecidableEq V] in
lemma fmax_not_mem_of_outer {A : Set V} {y : V} (hy : y ∈ G.outerBoundary A) : y ∉ A := by
  simp only [outerBoundary, Set.mem_setOf_eq] at hy
  exact hy.1

omit [DecidableEq V] in
/-- FILL (`chapter-discrete-potential-theory.tex` line 85, "The set $\bar A$ is finite"): `Ā = A ∪ ∂A` is finite, since
`A` is finite and every vertex of `∂A` is one of the finitely many out-neighbours of a vertex of `A`. -/
lemma fmax_closure_finite (A : Set V) (hA : A.Finite) : (A ∪ G.outerBoundary A).Finite := by
  refine hA.union ((hA.biUnion fun x _ => Set.finite_range (G.head x)).subset ?_)
  rintro y ⟨-, x, hx, i, rfl⟩
  exact Set.mem_biUnion hx (Set.mem_range_self i)

omit [DecidableEq V] in
/-- Book lines 86-88: "Otherwise no neighbor of $x_0$ has a larger value, and $\Delta h(x_0)\geq0$, so every neighbor
of $x_0$ has the same value as $x_0$." Here `b ∈ A` is a vertex where `h` attains its maximum over `Ā`; its neighbours
lie in `Ā` (in `A` or in `∂A`). -/
lemma fmax_neighbor_eq (A : Set V) (h : V → ℝ) {b : V} (hbA : b ∈ A) (hsub : 0 ≤ G.laplacian h b)
    (hmax : ∀ y ∈ A ∪ G.outerBoundary A, h y ≤ h b) (j : Fin (G.deg b)) : h (G.head b j) = h b := by
  -- no neighbour of `b` has a larger value
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin (G.deg b))), h (G.head b k) - h b ≤ 0 := by
    intro k _
    by_cases hk : G.head b k ∈ A
    · linarith [hmax _ (Or.inl hk)]
    · linarith [hmax _ (Or.inr (fmax_mem_outerBoundary G hbA ⟨k, rfl⟩ hk))]
  -- `Δh(b) ≥ 0`, so the sum of the nonpositive terms `h(y) - h(b)` is zero, so each term is zero
  have hs0 : ∑ k, (h (G.head b k) - h b) = 0 := le_antisymm (Finset.sum_nonpos hle) hsub
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hs0 j (Finset.mem_univ j)
  linarith

omit [DecidableEq V] in
/-- FILL (book lines 88-91, "Since $G$ is connected and $A\neq V$, there is a path $x_0,x_1,\ldots,x_m$ with
$x_0,\ldots,x_{m-1}\in A$ and $x_m\in\partial A$"): along a path from `x₀ ∈ A` to a vertex `v`, either every vertex
so far lies in `A`, or the path has already met `∂A` after a stretch in `A`. -/
lemma fmax_path_aux (A : Set V) (x₀ : V) (hx₀ : x₀ ∈ A) (v : V) (hv : Relation.ReflTransGen G.Adj x₀ v) :
    (∃ (m : ℕ) (x : ℕ → V), x 0 = x₀ ∧ (∀ i < m, G.Adj (x i) (x (i + 1))) ∧ (∀ i ≤ m, x i ∈ A) ∧ x m = v) ∨
      ∃ (m : ℕ) (x : ℕ → V), x 0 = x₀ ∧ (∀ i < m, G.Adj (x i) (x (i + 1))) ∧ (∀ i < m, x i ∈ A) ∧
        x m ∈ G.outerBoundary A := by
  induction hv with
  | refl => exact Or.inl ⟨0, fun _ => x₀, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => hx₀, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨m, x, h0, hadj, hA, hm⟩ | hdone
    · -- extend the path `x₀, …, x_m = b` by the vertex `c`
      set x' : ℕ → V := fun i => if i ≤ m then x i else c with hx'
      have h0' : x' 0 = x₀ := by simp [hx', h0]
      have hlast : x' (m + 1) = c := by simp [hx']
      have hadj' : ∀ i < m + 1, G.Adj (x' i) (x' (i + 1)) := by
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp hi
        rcases lt_or_eq_of_le hi' with hlt | rfl
        · have hx1 : x' (i + 1) = x (i + 1) := by simp [hx', Nat.succ_le_of_lt hlt]
          rw [hx1, show x' i = x i by simp [hx', hi']]
          exact hadj i hlt
        · rw [hlast, show x' i = x i by simp [hx'], hm]
          exact hbc
      have hpre : ∀ i < m + 1, x' i ∈ A := by
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp hi
        rw [show x' i = x i by simp [hx', hi']]
        exact hA i hi'
      by_cases hc : c ∈ A
      · refine Or.inl ⟨m + 1, x', h0', hadj', fun i hi => ?_, hlast⟩
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact hpre i hlt
        · rw [hlast]; exact hc
      · -- `c` is the first vertex outside `A`: it lies in `∂A`
        refine Or.inr ⟨m + 1, x', h0', hadj', hpre, ?_⟩
        rw [hlast]
        exact fmax_mem_outerBoundary G (hm ▸ hA m le_rfl) hbc hc
    · exact Or.inr hdone

omit [DecidableEq V] in
/-- FILL (book lines 88-91): "Since $G$ is connected and $A\neq V$, there is a path $x_0,x_1,\ldots,x_m$ with
$x_0,\ldots,x_{m-1}\in A$ and $x_m\in\partial A$." Take a path from `x₀` to a vertex outside `A`
(`fmax_path_aux`); its first vertex outside `A` lies in `∂A`. -/
lemma fmax_path (hc : G.IsStronglyConnected) (A : Set V) (hprop : A ≠ Set.univ) (x₀ : V) (hx₀ : x₀ ∈ A) :
    ∃ (m : ℕ) (x : ℕ → V), x 0 = x₀ ∧ (∀ i < m, G.Adj (x i) (x (i + 1))) ∧ (∀ i < m, x i ∈ A) ∧
      x m ∈ G.outerBoundary A := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ A := by
    by_contra hcon
    push Not at hcon
    exact hprop (Set.eq_univ_of_forall hcon)
  rcases fmax_path_aux G A x₀ hx₀ w (hc x₀ w) with ⟨m, x, -, -, hA, hm⟩ | hdone
  · exact absurd (hm ▸ hA m le_rfl) hw
  · exact hdone

omit [DecidableEq V] in
/-- FILL for the exercises (kept from the earlier proof of `l.discreteMP`; the printed proof now runs through
`fmax_along_path`): along a directed path from `x₀`, where `x₀` is a maximiser of `h` on `A` and `h < h x₀` on `∂A`, every vertex reached
lies in `A` and has the maximal value: a vertex `b` of `A` with `h b = h x₀ = max` has `Δh b ≥ 0`, so all of its
out-neighbours have value `≥ max` (the sum of `h y - max` over out-neighbours is `≥ 0`, and each term is `≤ 0`), so they are
maximal, and lie in `A` since `∂A` has values `< max`. -/
lemma fmax_closed (A : Set V) (h : V → ℝ) (hsub : ∀ x ∈ A, 0 ≤ G.laplacian h x) (x₀ : V) (hx₀ : x₀ ∈ A)
    (hmax : ∀ y ∈ A, h y ≤ h x₀) (hbd : ∀ y ∈ G.outerBoundary A, h y < h x₀) :
    ∀ v, Relation.ReflTransGen G.Adj x₀ v → v ∈ A ∧ h v = h x₀ := by
  intro v hv
  induction hv with
  | refl => exact ⟨hx₀, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hbA, hbM⟩ := ih
    obtain ⟨i, hi⟩ := hbc
    subst hi
    have hle : ∀ j, h (G.head b j) - h x₀ ≤ 0 := by
      intro j
      by_cases hj : G.head b j ∈ A
      · linarith [hmax _ hj]
      · linarith [hbd _ (fmax_mem_outerBoundary G hbA ⟨j, rfl⟩ hj)]
    have hsum : 0 ≤ ∑ j, (h (G.head b j) - h x₀) := by
      have := hsub b hbA
      simp only [laplacian] at this
      rw [hbM] at this
      exact this
    have hzero : ∀ j, h (G.head b j) - h x₀ = 0 := by
      have hs0 : ∑ j, (h (G.head b j) - h x₀) = 0 := le_antisymm (Finset.sum_nonpos fun j _ => hle j) hsum
      intro j
      by_contra hne
      have hlt : h (G.head b j) - h x₀ < 0 := lt_of_le_of_ne (hle j) hne
      have hlt_sum : ∑ k, (h (G.head b k) - h x₀) < ∑ _k : Fin (G.deg b), (0 : ℝ) :=
        Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ _, hlt⟩
      rw [Finset.sum_const_zero] at hlt_sum
      linarith
    have hmem : ∀ j, G.head b j ∈ A := by
      intro j
      by_contra hj
      have := hbd _ (fmax_mem_outerBoundary G hbA ⟨j, rfl⟩ hj)
      linarith [hzero j]
    exact ⟨hmem i, by linarith [hzero i]⟩

omit [DecidableEq V] in
/-- Book lines 91-92: "Repeating the argument along the path gives $h(x_m)=h(x_0)$." By induction along the path
`x₀, …, x_m`: each `x_i` with `i < m` lies in `A` and has the maximal value `h(x₀)`, so by the argument of book lines
86-88 (`fmax_neighbor_eq`) its neighbour `x_{i+1}` has the same value. -/
lemma fmax_along_path (A : Set V) (h : V → ℝ) (hsub : ∀ x ∈ A, 0 ≤ G.laplacian h x) (x₀ : V)
    (hmax : ∀ y ∈ A ∪ G.outerBoundary A, h y ≤ h x₀) (m : ℕ) (x : ℕ → V) (h0 : x 0 = x₀)
    (hadj : ∀ i < m, G.Adj (x i) (x (i + 1))) (hA : ∀ i < m, x i ∈ A) : ∀ i ≤ m, h (x i) = h x₀ := by
  intro i
  induction i with
  | zero => intro _; rw [h0]
  | succ i ih =>
    intro hi
    have hlt : i < m := Nat.lt_of_succ_le hi
    have hxi : h (x i) = h x₀ := ih hlt.le
    obtain ⟨j, hj⟩ := hadj i hlt
    rw [← hj, fmax_neighbor_eq G A h (hA i hlt) (hsub _ (hA i hlt)) (fun y hy => hxi ▸ hmax y hy) j, hxi]

omit [DecidableEq V] in
/-- `l.finite-graph-maximum` (book lines 73-82), in the printed form `max_{Ā} h = max_{∂A} h`: there are a vertex
`x₀ ∈ Ā` where `h` attains its maximum over `Ā`, and a vertex of `∂A` with the value `h(x₀)`. The proof (book lines
84-92) follows the printed sentences in order:
* line 85-86, "The set $\bar A$ is finite, so $h$ attains its maximum over $\bar A$ at some vertex $x_0$"
  (`fmax_closure_finite`, `Set.exists_max_image`);
* line 86, "If $x_0\in\partial A$, we are done";
* lines 86-88, "Otherwise ... every neighbor of $x_0$ has the same value as $x_0$" (`fmax_neighbor_eq`);
* lines 88-91, the path `x₀, …, x_m` with `x₀, …, x_{m-1} ∈ A` and `x_m ∈ ∂A` (`fmax_path`, FILL);
* lines 91-92, "Repeating the argument along the path gives $h(x_m)=h(x_0)$" (`fmax_along_path`). -/
theorem fmax_max_eq (_hs : G.IsSimple) (_hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (A : Set V)
    (hA : A.Finite) (hne : A.Nonempty) (hprop : A ≠ Set.univ) (h : V → ℝ) (hsub : ∀ x ∈ A, 0 ≤ G.laplacian h x) :
    ∃ x₀ ∈ A ∪ G.outerBoundary A, (∀ y ∈ A ∪ G.outerBoundary A, h y ≤ h x₀) ∧
      ∃ y ∈ G.outerBoundary A, h y = h x₀ := by
  -- the set `Ā` is finite, so `h` attains its maximum over `Ā` at some vertex `x₀`
  obtain ⟨x₀, hx₀, hmax⟩ :=
    Set.exists_max_image _ h (fmax_closure_finite G A hA) (hne.mono Set.subset_union_left)
  refine ⟨x₀, hx₀, hmax, ?_⟩
  -- if `x₀ ∈ ∂A`, we are done
  by_cases hb : x₀ ∈ G.outerBoundary A
  · exact ⟨x₀, hb, rfl⟩
  -- otherwise `x₀ ∈ A`; the path `x₀, …, x_m` and the argument repeated along it
  have hx₀A : x₀ ∈ A := hx₀.resolve_right hb
  obtain ⟨m, x, h0, hadj, hpA, hm⟩ := fmax_path G hc A hprop x₀ hx₀A
  exact ⟨x m, hm, fmax_along_path G A h hsub x₀ hmax m x h0 hadj hpA m le_rfl⟩

omit [DecidableEq V] in
/-- `l.finite-graph-maximum` (book lines 73-82, proof 84-92) in the form used by the library: every value of `h` on `A`
is at most a value of `h` on `∂A`. It is read off from the printed form `fmax_max_eq`: the vertex `x_m ∈ ∂A` has the
maximal value `h(x₀) = max_{Ā} h`. -/
theorem exists_mem_outerBoundary_le (_hs : G.IsSimple) (_hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (A : Set V)
    (hA : A.Finite) (hne : A.Nonempty) (hprop : A ≠ Set.univ) (h : V → ℝ) (hsub : ∀ x ∈ A, 0 ≤ G.laplacian h x)
    (x : V) (hx : x ∈ A) : ∃ y ∈ G.outerBoundary A, h x ≤ h y := by
  obtain ⟨x₀, -, hmax, y, hy, hyx₀⟩ := fmax_max_eq G _hs _hsym hc A hA hne hprop h hsub
  exact ⟨y, hy, (hmax x (Or.inl hx)).trans hyx₀.ge⟩

open Classical in
/-- Extension by zero of a function on `A` to all of `V`. -/
noncomputable def fmax_ext (A : Set V) (g : A → ℝ) (v : V) : ℝ := if hv : v ∈ A then g ⟨v, hv⟩ else 0

omit [DecidableEq V] in
lemma fmax_ext_of_mem {A : Set V} (g : A → ℝ) {x : V} (hx : x ∈ A) : fmax_ext A g x = g ⟨x, hx⟩ := by
  simp [fmax_ext, hx]

omit [DecidableEq V] in
lemma fmax_ext_of_not_mem {A : Set V} (g : A → ℝ) {x : V} (hx : x ∉ A) : fmax_ext A g x = 0 := by
  simp [fmax_ext, hx]

/-- The extension by zero, as a linear map. -/
noncomputable def fmax_extLin (A : Set V) : (A → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := fmax_ext A
  map_add' g₁ g₂ := by
    funext v
    by_cases hv : v ∈ A <;> simp [fmax_ext, hv]
  map_smul' c g := by
    funext v
    by_cases hv : v ∈ A <;> simp [fmax_ext, hv]

/-- The graph Laplacian, as a linear map on functions `V → ℝ`. -/
noncomputable def fmax_lapLin : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := G.laplacian f x
  map_add' f g := by
    funext x
    simp only [laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    funext x
    simp only [laplacian, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] in
lemma fmax_lap_neg (f : V → ℝ) (x : V) : G.laplacian (fun v => -f v) x = -G.laplacian f x := by
  simp only [laplacian]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The map `g ↦ (Δ (extension of g by 0))|_A` on functions on `A`. -/
noncomputable def fmax_T (A : Set V) : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Subtype.val : A → V)).comp ((fmax_lapLin G).comp (fmax_extLin A))

omit [DecidableEq V] in
lemma fmax_T_apply (A : Set V) (g : A → ℝ) (a : A) : fmax_T G A g a = G.laplacian (fmax_ext A g) a.1 := rfl

/-- The finite Dirichlet problem `Δh = -δ_z` on `A`, `h = 0` outside `A` (book divisible chapter lines 96-106): it has a
solution, which is `≥ 0` and positive at `z`. -/
theorem exists_dirichlet_neg_single (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (A : Set V)
    (hA : A.Finite) (hprop : A ≠ Set.univ) (z : V) (hz : z ∈ A) :
    ∃ h : V → ℝ, (∀ x ∈ A, G.laplacian h x = -(if x = z then 1 else 0)) ∧ (∀ x, x ∉ A → h x = 0) ∧ 0 ≤ h ∧ 0 < h z := by
  haveI : Finite A := hA.to_subtype
  have hne : A.Nonempty := ⟨z, hz⟩
  have hinj : Function.Injective (fmax_T G A) := by
    refine (injective_iff_map_eq_zero (fmax_T G A)).mpr ?_
    intro g hg
    have hzero : ∀ x (hx : x ∈ A), G.laplacian (fmax_ext A g) x = 0 := by
      intro x hx
      have := congrFun hg ⟨x, hx⟩
      rw [fmax_T_apply] at this
      exact this
    have hpos : ∀ x (hx : x ∈ A), g ⟨x, hx⟩ ≤ 0 := by
      intro x hx
      obtain ⟨y, hy, hle⟩ := exists_mem_outerBoundary_le G hs hsym hc A hA hne hprop (fmax_ext A g)
        (fun x' hx' => le_of_eq (hzero x' hx').symm) x hx
      rw [fmax_ext_of_mem g hx, fmax_ext_of_not_mem g (fmax_not_mem_of_outer G hy)] at hle
      exact hle
    have hneg : ∀ x (hx : x ∈ A), -g ⟨x, hx⟩ ≤ 0 := by
      intro x hx
      obtain ⟨y, hy, hle⟩ := exists_mem_outerBoundary_le G hs hsym hc A hA hne hprop (fun v => -fmax_ext A g v)
        (fun x' hx' => by rw [fmax_lap_neg G (fmax_ext A g), hzero x' hx']; simp) x hx
      rw [fmax_ext_of_mem g hx, fmax_ext_of_not_mem g (fmax_not_mem_of_outer G hy)] at hle
      linarith
    funext a
    obtain ⟨x, hx⟩ := a
    simp only [Pi.zero_apply]
    exact le_antisymm (hpos x hx) (by linarith [hneg x hx])
  have hsurj : Function.Surjective (fmax_T G A) := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨g, hg⟩ := hsurj (fun a => -(if (a : V) = z then 1 else 0))
  have hdir : ∀ x (hx : x ∈ A), G.laplacian (fmax_ext A g) x = -(if x = z then 1 else 0) := by
    intro x hx
    have := congrFun hg ⟨x, hx⟩
    rw [fmax_T_apply] at this
    exact this
  have hnonneg : ∀ v, 0 ≤ fmax_ext A g v := by
    intro v
    by_cases hv : v ∈ A
    · have hsub : ∀ x ∈ A, 0 ≤ G.laplacian (fun u => -fmax_ext A g u) x := by
        intro x hx
        rw [fmax_lap_neg G (fmax_ext A g), hdir x hx]
        split_ifs <;> norm_num
      obtain ⟨y, hy, hle⟩ := exists_mem_outerBoundary_le G hs hsym hc A hA hne hprop (fun u => -fmax_ext A g u) hsub v hv
      rw [fmax_ext_of_not_mem g (fmax_not_mem_of_outer G hy)] at hle
      linarith
    · rw [fmax_ext_of_not_mem g hv]
  refine ⟨fmax_ext A g, hdir, fun x hx => fmax_ext_of_not_mem g hx, hnonneg, ?_⟩
  by_contra hcon
  have hz0 : fmax_ext A g z = 0 := le_antisymm (not_lt.mp hcon) (hnonneg z)
  have h1 : ∑ i : Fin (G.deg z), (fmax_ext A g (G.head z i) - fmax_ext A g z) = -1 := by
    have := hdir z hz
    rw [if_pos rfl] at this
    exact this
  rw [hz0] at h1
  have h2 : 0 ≤ ∑ i : Fin (G.deg z), (fmax_ext A g (G.head z i) - 0) :=
    Finset.sum_nonneg fun i _ => by linarith [hnonneg (G.head z i)]
  linarith


universe u in
/-- `l.finite-graph-maximum` at book pin `65beea4` (the statement `l_finite_graph_maximum_v2` of
`Book/Statements/DiscretePotential.lean`): the outer boundary is nonempty (it contains a vertex at least as large as
any point of `A`), and on `∂A` itself `h x ≤ h x`. -/
theorem outerBoundary_nonempty_and_exists_le :
    ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
      ∀ A : Set V, A.Finite → A.Nonempty → A ≠ Set.univ → ∀ h : V → ℝ, (∀ x ∈ A, 0 ≤ G.laplacian h x) →
        (G.outerBoundary A).Nonempty ∧ ∀ x ∈ A ∪ G.outerBoundary A, ∃ y ∈ G.outerBoundary A, h x ≤ h y := by
  intro V _ G hs hsym hc A hA hne hprop h hsub
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := G.exists_mem_outerBoundary_le hs hsym hc A hA ⟨x₀, hx₀⟩ hprop h hsub x₀ hx₀
  refine ⟨⟨y₀, hy₀⟩, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact G.exists_mem_outerBoundary_le hs hsym hc A hA ⟨x₀, hx₀⟩ hprop h hsub x hx
  · exact ⟨x, hx, le_rfl⟩

end LaplacianGrowth.Digraph
