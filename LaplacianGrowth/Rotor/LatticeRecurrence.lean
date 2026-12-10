import LaplacianGrowth.Rotor.ReflectingBoundary

/-!
# A recurrent rotor configuration on `ℤ^d` (`l.zd-recurrent-rotor`)

`chapter-rotor-basic.tex` (pin 65beea4), statement lines 789-792, proof lines 794-804: point each rotor's first advance at
the neighbour of smallest `ℓ∞` norm; then every cube `S_k = {|x|_∞ ≤ k}` has reflecting boundary.
-/

namespace LaplacianGrowth.Digraph

/-- The `ℓ∞` norm of `x : ℤ^d`, as a natural number. -/
def supNormZ {d : ℕ} (x : Fin d → ℤ) : ℕ := Finset.univ.sup fun i => (|x i|).toNat

theorem supNormZ_le_iff {d : ℕ} {x : Fin d → ℤ} {k : ℕ} : supNormZ x ≤ k ↔ ∀ i, |x i| ≤ k := by
  simp only [supNormZ, Finset.sup_le_iff, Finset.mem_univ, true_implies, Int.toNat_le]

/-- The cube `S_k = {x : |x|_∞ ≤ k}`. -/
def zCube (d k : ℕ) : Set (Fin d → ℤ) := {x | supNormZ x ≤ k}

theorem mem_zCube {d k : ℕ} {x : Fin d → ℤ} : x ∈ zCube d k ↔ ∀ i, |x i| ≤ k :=
  supNormZ_le_iff

theorem zCube_finite (d k : ℕ) : (zCube d k).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-(k : ℤ)) k) fun _ => Set.finite_Icc _ _).subset ?_
  intro x hx i _
  exact abs_le.1 (mem_zCube.1 hx i)

/-- Coordinate form of `∑ |x i - y i| = 1`: exactly one coordinate differs, by `1`. -/
theorem sum_abs_eq_one_iff {d : ℕ} (x y : Fin d → ℤ) :
    ∑ i, |x i - y i| = 1 ↔ ∃ j, |x j - y j| = 1 ∧ ∀ l, l ≠ j → x l = y l := by
  constructor
  · intro hsum
    have hne : ∑ i, |x i - y i| ≠ 0 := by rw [hsum]; exact one_ne_zero
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsplit : |x j - y j| + ∑ i ∈ Finset.univ.erase j, |x i - y i| = 1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hsum
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase j, |x i - y i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    have hpos : 0 < |x j - y j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hj)
    have hj1 : |x j - y j| = 1 := by omega
    have hz : ∑ i ∈ Finset.univ.erase j, |x i - y i| = 0 := by omega
    refine ⟨j, hj1, fun l hl => ?_⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i - y i)).1 hz l
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  · rintro ⟨j, hj, hl⟩
    refine (Finset.sum_eq_single j ?_ ?_).trans hj
    · intro l _ hlj
      rw [hl l hlj, sub_self, abs_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h

theorem adj_iff_coord {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (x y : Fin d → ℤ) :
    G.Adj x y ↔ ∃ j, |x j - y j| = 1 ∧ ∀ l, l ≠ j → x l = y l :=
  (hadj x y).trans (sum_abs_eq_one_iff x y)

theorem adj_comm_of {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) {x y : Fin d → ℤ} (h : G.Adj x y) : G.Adj y x := by
  rw [hadj] at h ⊢
  exact (Finset.sum_congr rfl fun i _ => abs_sub_comm (y i) (x i)).trans h

/-- `l.zd-recurrent-rotor`, lines 800-801: "Each vertex of `∂S_k` has exactly one coordinate equal to `±(k+1)`".
A vertex `y ∉ S_k` adjacent to some `x ∈ S_k` differs from `x` in exactly one coordinate `i`, by `1`; that coordinate has
`|y i| = k + 1`, and every other coordinate equals that of `x`, so lies in `[-k, k]`. -/
theorem coord_of_mem_boundary_zCube {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (k : ℕ) {x y : Fin d → ℤ}
    (hy : y ∉ zCube d k) (hx : x ∈ zCube d k) (hxy : G.Adj x y) :
    ∃ i, |y i| = k + 1 ∧ ∀ l, l ≠ i → |y l| ≤ k := by
  obtain ⟨i, hi, hl⟩ := (adj_iff_coord G hadj x y).1 hxy
  rw [mem_zCube] at hx
  refine ⟨i, ?_, fun l hli => by rw [← hl l hli]; exact hx l⟩
  simp only [mem_zCube, not_forall, not_le] at hy
  obtain ⟨j, hj⟩ := hy
  have hji : j = i := by
    by_contra hne
    have h := hx j
    rw [hl j hne] at h
    linarith
  subst hji
  have a := abs_le.1 (hx j)
  have b := (abs_eq (zero_le_one' ℤ)).1 hi
  have c := lt_abs.1 hj
  rw [abs_eq (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)]
  omega

/-- `l.zd-recurrent-rotor`, lines 800-802: "... so it has a unique neighbor in `S_k`". If `|y i| = k + 1`, a neighbour
`w ∈ S_k` of `y` changes exactly one coordinate by `1`; it cannot keep the coordinate `i` (then `|w i| = k + 1 > k`), so it
changes `i`, to the only value in `[-k, k]` at distance `1` from `y i`, and keeps the others. Two such neighbours
coincide. -/
theorem zCube_nbr_unique_of_coord {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (k : ℕ) {y w₁ w₂ : Fin d → ℤ} (i : Fin d)
    (hi : |y i| = k + 1) (h₁ : w₁ ∈ zCube d k) (h₂ : w₂ ∈ zCube d k)
    (a₁ : G.Adj y w₁) (a₂ : G.Adj y w₂) : w₁ = w₂ := by
  rw [adj_iff_coord G hadj] at a₁ a₂
  obtain ⟨j₁, hj₁, hl₁⟩ := a₁
  obtain ⟨j₂, hj₂, hl₂⟩ := a₂
  rw [mem_zCube] at h₁ h₂
  -- the coordinate that changes is `i`
  have e₁ : j₁ = i := by
    by_contra hne
    have e := hl₁ i (Ne.symm hne)
    have := h₁ i
    rw [← e] at this
    linarith
  have e₂ : j₂ = i := by
    by_contra hne
    have e := hl₂ i (Ne.symm hne)
    have := h₂ i
    rw [← e] at this
    linarith
  rw [e₁] at hj₁ hl₁
  rw [e₂] at hj₂ hl₂
  funext l
  by_cases hli : l = i
  · subst hli
    have a1 := abs_le.1 (h₁ l)
    have a2 := abs_le.1 (h₂ l)
    have b1 := (abs_eq (zero_le_one' ℤ)).1 hj₁
    have b2 := (abs_eq (zero_le_one' ℤ)).1 hj₂
    have c := (abs_eq (by positivity : (0 : ℤ) ≤ (k : ℤ) + 1)).1 hi
    omega
  · rw [← hl₁ l hli, ← hl₂ l hli]

/-- Every lattice point has a neighbour (in `ℤ^d` with `d ≥ 1`): step up by one in the first coordinate. -/
theorem exists_nbr_of_dim {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (hd : 1 ≤ d) (y : Fin d → ℤ) : ∃ w, G.Adj y w := by
  refine ⟨Function.update y ⟨0, hd⟩ (y ⟨0, hd⟩ + 1), (adj_iff_coord G hadj _ _).2 ⟨⟨0, hd⟩, ?_, fun l hl => ?_⟩⟩
  · rw [Function.update_self, show y ⟨0, hd⟩ - (y ⟨0, hd⟩ + 1) = -1 by ring]
    simp
  · rw [Function.update_of_ne hl]

/-- One step of the walk towards `w` in a coordinate where they differ. -/
theorem exists_step {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (v w : Fin d → ℤ) (i : Fin d) (hne : v i ≠ w i) :
    ∃ v', G.Adj v v' ∧ ∑ j, (v' j - w j).natAbs + 1 = ∑ j, (v j - w j).natAbs := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℤ, |v i - (v i + s)| = 1 ∧ (v i + s - w i).natAbs + 1 = (v i - w i).natAbs := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1, by rw [show v i - (v i + 1) = -1 by ring]; simp, by omega⟩
    · exact ⟨-1, by rw [show v i - (v i + -1) = 1 by ring]; simp, by omega⟩
  refine ⟨Function.update v i (v i + s), (adj_iff_coord G hadj _ _).2 ⟨i, ?_, fun l hl => ?_⟩, ?_⟩
  · rw [Function.update_self]
    exact hs1
  · rw [Function.update_of_ne hl]
  · have herase : ∑ j ∈ Finset.univ.erase i, (Function.update v i (v i + s) j - w j).natAbs =
        ∑ j ∈ Finset.univ.erase i, (v j - w j).natAbs :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), herase,
      Function.update_self]
    omega

/-- The lattice is strongly connected: move one coordinate at a time, by induction on the `ℓ¹` distance. -/
theorem reaches_of_sum {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) :
    ∀ n : ℕ, ∀ v w : Fin d → ℤ, ∑ i, (v i - w i).natAbs = n → Relation.ReflTransGen G.Adj v w := by
  intro n
  induction n with
  | zero =>
    intro v w h
    have hvw : v = w := funext fun i =>
      sub_eq_zero.1 (Int.natAbs_eq_zero.1 ((Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)))
    subst hvw
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro v w h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, (v j - w j).natAbs ≠ 0 by omega)
    have hne : v i ≠ w i := fun e => hi (by simp [e])
    obtain ⟨v', hav, hsum⟩ := exists_step G hadj v w i hne
    exact Relation.ReflTransGen.head hav (ih v' w (by omega))

/-- `l.zd-recurrent-rotor`, lines 799-803: with the first advance of each rotor at a neighbour of smallest `ℓ∞` norm,
every cube `S_k` has a reflecting boundary. For `y ∈ ∂S_k` (adjacent to `x ∈ S_k`), the first-advance neighbour has norm
at most `|x|_∞ ≤ k`, so it lies in `S_k`; by lines 800-802 (`coord_of_mem_boundary_zCube`,
`zCube_nbr_unique_of_coord`) it is the unique neighbour of `y` in `S_k`, so the first advance already returns to `S_k`. -/
theorem zCube_hasReflectingBoundary {d : ℕ} (G : Digraph (Fin d → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) (i₀ : (y : Fin d → ℤ) → Fin (G.deg y))
    (hi₀ : ∀ (y : Fin d → ℤ) (j : Fin (G.deg y)), supNormZ (G.head y (i₀ y)) ≤ supNormZ (G.head y j))
    (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)))
    (hρ : ∀ (y : Fin d → ℤ) (h : y ∉ (∅ : Set (Fin d → ℤ))), finRotate (G.deg y) (ρ ⟨y, h⟩) = i₀ y) (k : ℕ) :
    G.HasReflectingBoundary (zCube d k) ρ := by
  intro y hy k' hk1 _ hout w hw hyw
  obtain ⟨hyS, x, hx, hxy⟩ := hy
  obtain ⟨ix, hix⟩ := adj_comm_of G hadj hxy
  have hcS : G.head y (i₀ y) ∈ zCube d k := by
    have h1 := hi₀ y ix
    rw [hix] at h1
    exact le_trans h1 (show supNormZ x ≤ k from hx)
  have hy0 : y ∉ (∅ : Set (Fin d → ℤ)) := by simp
  have hfirst : G.head y ((finRotate _)^[1] (ρ ⟨y, hy0⟩)) = G.head y (i₀ y) := by
    rw [Function.iterate_one, hρ]
  have hk2 : 2 ≤ k' := by
    by_contra hlt
    have h1 : k' = 1 := by omega
    subst h1
    exact hout (by rw [hfirst]; exact hcS)
  refine ⟨1, le_rfl, by omega, ?_⟩
  rw [hfirst]
  -- lines 800-802: `y` has exactly one coordinate `±(k+1)`, hence a unique neighbour in `S_k`
  obtain ⟨i, hi, -⟩ := coord_of_mem_boundary_zCube G hadj k hyS hx hxy
  exact zCube_nbr_unique_of_coord G hadj k i hi hcS hw (Exists.intro (i₀ y) rfl) hyw

/-- `l.zd-recurrent-rotor`, library form (proof lines 796-804): choose the rotors (line 799-800), every `S_k` has a
reflecting boundary (`zCube_hasReflectingBoundary`), and conclude by `p.reflecting-boundary-one-step`
(`isRecurrentWalk_of_reflecting`, lines 796-798). FILL: the hypotheses of that proposition for `ℤ^d` (simple, symmetric,
strongly connected, infinite; every finite set lies in some `S_k`) and the existence of a neighbour (`d ≥ 1`), which the
book does not spell out. -/
theorem exists_recurrent_lattice (d : ℕ) (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hs : G.IsSimple)
    (hadj : ∀ x y, G.Adj x y ↔ ∑ i, |x i - y i| = 1) :
    ∃ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)), ∀ x, G.IsRecurrentWalk ρ x := by
  have hfin : ∀ y : Fin d → ℤ, Nonempty (Fin (G.deg y)) := by
    intro y
    obtain ⟨w, hw⟩ := exists_nbr_of_dim G hadj hd y
    obtain ⟨i, -⟩ := hw
    exact ⟨i⟩
  -- the first advance goes to a neighbour of smallest `ℓ∞` norm
  have hmin : ∀ y : Fin d → ℤ, ∃ i : Fin (G.deg y),
      ∀ j : Fin (G.deg y), supNormZ (G.head y i) ≤ supNormZ (G.head y j) := by
    intro y
    haveI := hfin y
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin (G.deg y) => supNormZ (G.head y j)) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose i₀ hi₀ using hmin
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)),
      ∀ (y : Fin d → ℤ) (h : y ∉ (∅ : Set (Fin d → ℤ))), finRotate (G.deg y) (ρ ⟨y, h⟩) = i₀ y :=
    ⟨fun v => (finRotate (G.deg v.1)).symm (i₀ v.1), fun y h => Equiv.apply_symm_apply _ _⟩
  have hsym : G.IsSymmetric := fun v w => ⟨adj_comm_of G hadj, adj_comm_of G hadj⟩
  have hsc : G.IsStronglyConnected := fun v w => reaches_of_sum G hadj _ v w rfl
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Infinite (Fin d → ℤ) := Pi.infinite_of_right
  refine ⟨ρ, fun x => G.isRecurrentWalk_of_reflecting hs hsym hsc ρ ?_ x⟩
  intro F hF
  obtain ⟨k, hk⟩ := (hF.image supNormZ).bddAbove
  exact ⟨zCube d k, fun z hz => hk ⟨z, hz, rfl⟩, zCube_finite d k,
    zCube_hasReflectingBoundary G hadj i₀ hi₀ ρ hρ k⟩

end LaplacianGrowth.Digraph
