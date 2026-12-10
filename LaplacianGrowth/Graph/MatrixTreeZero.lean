import LaplacianGrowth.Rotor.Routing

/-!
# The matrix tree theorem when the root is not reachable from every vertex (case 1 of `p.mat`)

`chapter-rotor-basic.tex`, lines 602-610: if some vertex has no directed path to `v`, there are no oriented spanning trees
rooted at `v`, and the reduced Laplacian has determinant zero.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)


/-- If `a` cannot reach `v`, its out-edges all go to vertices other than `v`, and sum to `deg a` over `V ∖ {v}`. -/
theorem sum_adj_subtype {v a : V} (ha : ¬ G.Reaches a v) :
    ∑ b : {u : V // u ≠ v}, G.adj a b.1 = G.deg a := by
  have hv : G.adj a v = 0 := divSupp_adj_eq_zero G _ _ fun h => ha (Relation.ReflTransGen.single h)
  rw [← sum_adj_univ_eq_deg G a, Fintype.sum_eq_add_sum_subtype_ne (G.adj a) v, hv, zero_add]

/-- Block criterion for determinants: if no entry of `M` goes from `P` to its complement, and each row indexed by `P` sums
to zero, then `det M = 0`. The block on `P` is singular (its rows sum to zero), and `M` is block triangular. -/
theorem det_eq_zero_of_block {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (P : ι → Prop)
    [DecidablePred P] (hcol : ∀ a b, P a → ¬ P b → M a b = 0) (hrow : ∀ a, P a → ∑ b, M a b = 0)
    (a₀ : ι) (ha₀ : P a₀) : M.det = 0 := by
  -- a sum over `ι` of a function vanishing off `P` is the sum over `{b // P b}`
  have hsplit : ∀ f : ι → ℤ, (∀ b, ¬ P b → f b = 0) → ∑ b, f b = ∑ b : {b // P b}, f b.1 := by
    intro f hf
    have hB : ∑ b : {b // ¬ P b}, f b.1 = 0 := Finset.sum_eq_zero fun b _ => hf b.1 b.2
    rw [← Fintype.sum_subtype_add_sum_subtype P f, hB, add_zero]
  -- the block on `P` has the constant vector in its kernel, so it is singular
  have hdet : Matrix.det (fun a b : {b // P b} => M a.1 b.1) = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨(fun _ : {b // P b} => (1 : ℤ)), ?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨a₀, ha₀⟩
      simp at h0
    · funext k
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
      rw [← hsplit (M k.1) (fun b hb => hcol k.1 b k.2 hb)]
      exact hrow k.1 k.2
  -- hence the block has a nonzero left kernel vector `yK`
  obtain ⟨yK, hyK, hyKL⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  -- extend `yK` by zero outside `P`
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, ∀ a, y a = if h : P a then yK ⟨a, h⟩ else 0 :=
    ⟨fun a => if h : P a then yK ⟨a, h⟩ else 0, fun a => rfl⟩
  have hyne : y ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hyK
    intro h0
    apply hk
    have h5 := congrFun h0 k.1
    rw [hy, dif_pos k.2] at h5
    exact h5
  have hyL : Matrix.vecMul y M = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hb : P b
    · have h2 := congrFun hyKL ⟨b, hb⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h2
      have h3 : ∑ a, y a * M a b = ∑ k : {a // P a}, y k.1 * M k.1 b :=
        hsplit (fun a => y a * M a b) (fun a ha => by simp [hy, ha])
      have h4 : ∑ k : {a // P a}, y k.1 * M k.1 b = ∑ k : {a // P a}, yK k * M k.1 b :=
        Finset.sum_congr rfl fun k _ => by simp [hy, k.2]
      rw [h3]
      exact h4.trans h2
    · exact Finset.sum_eq_zero fun a _ => by
        by_cases ha : P a
        · simp [hy, ha, hcol a b ha hb]
        · simp [hy, ha]
  exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨y, hyne, hyL⟩

omit [Fintype V] in
theorem isEmpty_orientedSpanningTree {v x : V} (hx : ¬ G.Reaches x v) : IsEmpty (G.OrientedSpanningTree v) := by
  refine ⟨fun t => ?_⟩
  obtain ⟨ρ, hρ⟩ := t
  -- one rotor step never leaves the reachability relation
  have step : ∀ u, G.Reaches u (G.rotorNext ρ u) := by
    intro u
    by_cases hu : u ∈ ({v} : Set V)
    · unfold rotorNext
      rw [dif_neg (show ¬ (u ∉ ({v} : Set V)) from fun h => h hu)]
      exact Relation.ReflTransGen.refl
    · unfold rotorNext
      rw [dif_pos hu]
      exact Relation.ReflTransGen.single ⟨_, rfl⟩
  -- if the rotor walk from `u` reaches `v`, then `u` reaches `v` in `G`
  have key : ∀ n u, (G.rotorNext ρ)^[n] u = v → G.Reaches u v := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [Function.iterate_zero_apply] at hu
      subst hu
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply] at hu
      exact Relation.ReflTransGen.trans (step u) (ih _ hu)
  obtain ⟨n, hn⟩ := hρ x
  exact hx (key n x hn)

theorem det_reduced_lap_eq_zero {v x : V} (hx : ¬ G.Reaches x v) :
    Matrix.det (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1) = 0 := by
  classical
  have hxv : x ≠ v := by
    rintro rfl
    exact hx Relation.ReflTransGen.refl
  -- no entry from a vertex that cannot reach `v` to one that can
  have hcol : ∀ a b : {u : V // u ≠ v}, ¬ G.Reaches a.1 v → ¬ ¬ G.Reaches b.1 v → G.lap a.1 b.1 = 0 := by
    intro a b ha hb
    have hab : a.1 ≠ b.1 := by
      intro h
      apply ha
      rw [h]
      exact not_not.mp hb
    have hadj : G.adj a.1 b.1 = 0 := by
      apply divSupp_adj_eq_zero G
      rintro ⟨i, hi⟩
      have h1 : G.Reaches a.1 b.1 := Relation.ReflTransGen.single ⟨i, hi⟩
      exact ha (Relation.ReflTransGen.trans h1 (not_not.mp hb))
    simp only [lap]
    rw [if_neg hab, hadj, Nat.cast_zero, sub_zero]
  -- row sums vanish on the vertices that cannot reach `v`
  have hrow : ∀ a : {u : V // u ≠ v}, ¬ G.Reaches a.1 v → ∑ b : {u : V // u ≠ v}, G.lap a.1 b.1 = 0 := by
    intro a ha
    have hcast : ∑ b : {u : V // u ≠ v}, (G.adj a.1 b.1 : ℤ) = (G.deg a.1 : ℤ) := by
      exact_mod_cast sum_adj_subtype G ha
    simp only [lap]
    rw [Finset.sum_sub_distrib, hcast]
    simp [Subtype.coe_inj]
  exact det_eq_zero_of_block (fun a b : {u : V // u ≠ v} => G.lap a.1 b.1) (fun a => ¬ G.Reaches a.1 v) hcol hrow
    ⟨x, hxv⟩ hx

end LaplacianGrowth.Digraph
