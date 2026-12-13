import LaplacianGrowth.Sandpile.Parallel
import LaplacianGrowth.Sandpile.LeastAction
import LaplacianGrowth.Sandpile.Toppling

/-!
# Parallel toppling on `ℤ^d`: the Laplacian formula, symmetry, monotonicity, domination

Library proofs of `l.symmetry_lemma`, `l.lemma:monotonicity_lemma` and `l.parallel-dominates` (`chapter-sandpile.tex`, lines
1341-1571), following the book: the pointwise recursion `σ_t = σ_0 + Δu_t` and the closed recursion
`parallel_toppling_recursion` (step 1), invariance under automorphisms (step 2), directional monotonicity (step 3) and
domination of the odometer of every finite legal sequence (step 4).
-/

namespace LaplacianGrowth

/-! ### The integer Laplacian -/

namespace Digraph

variable {V : Type*} (G : Digraph V)

theorem laplacianZ_add (f g : V → ℤ) (v : V) :
    G.laplacianZ (fun y => f y + g y) v = G.laplacianZ f v + G.laplacianZ g v := by
  simp only [laplacianZ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laplacianZ_eq (f : V → ℤ) (v : V) :
    G.laplacianZ f v = ∑ i : Fin (G.deg v), f (G.head v i) - (G.deg v : ℤ) * f v := by
  simp [laplacianZ, Finset.sum_sub_distrib]

theorem laplacianZ_zero (v : V) : G.laplacianZ (fun _ => 0) v = 0 := by simp [laplacianZ]

variable [DecidableEq V]

/-- The Laplacian of the indicator of a vertex `a`: `a_{va} - deg(a)` at `a`, and `a_{va}` elsewhere. -/
theorem laplacianZ_ind (a v : V) :
    G.laplacianZ (fun y => if y = a then (1 : ℤ) else 0) v = (G.adj v a : ℤ) - if v = a then (G.deg v : ℤ) else 0 := by
  rw [laplacianZ_eq]
  have h : ∑ i : Fin (G.deg v), (if G.head v i = a then (1 : ℤ) else 0) = G.adj v a := by
    simp only [adj, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h]
  by_cases hva : v = a
  · simp [hva]
  · simp [hva]

end Digraph

/-! ### Neighbours in `ℤ^d` -/

theorem zd_deg {d : ℕ} (x : Fin d → ℤ) : (zd d).deg x = 2 * d := rfl

theorem zd_adj_comm {d : ℕ} (x y : Fin d → ℤ) : (zd d).adj x y = (zd d).adj y x := by
  classical
  rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), Digraph.adj_eq_ite_of_simple _ (zd_isSimple d)]
  by_cases h : (zd d).Adj x y
  · rw [if_pos h, if_pos ((zd_isSymmetric d x y).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((zd_isSymmetric d x y).2 h'))]

/-- Splitting a sum over the `2d` out-edges of `x` into the `+e_i` and `-e_i` neighbours. -/
theorem zd_sum_head {d : ℕ} {M : Type*} [AddCommMonoid M] (g : (Fin d → ℤ) → M) (x : Fin d → ℤ) :
    ∑ i : Fin ((zd d).deg x), g ((zd d).head x i) = ∑ i : Fin d, (g (x + Pi.single i 1) + g (x - Pi.single i 1)) := by
  have key : ∀ (n : ℕ) (_ : n = d + d) (g' : Fin n → M), ∑ k, g' k =
      ∑ i : Fin d, (g' ⟨i.val, by have := i.isLt; omega⟩ + g' ⟨d + i.val, by have := i.isLt; omega⟩) := by
    rintro n rfl g'
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    rfl
  refine (key ((zd d).deg x) (two_mul d) (fun k => g ((zd d).head x k))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]

/-- The neighbours of `x` in `ℤ^d`, as a finset. -/
def zdNbrs (d : ℕ) (x : Fin d → ℤ) : Finset (Fin d → ℤ) := Finset.univ.image ((zd d).head x)

theorem mem_zdNbrs {d : ℕ} {x y : Fin d → ℤ} : y ∈ zdNbrs d x ↔ (zd d).Adj x y := by
  simp [zdNbrs, Digraph.Adj]

theorem zd_sum_head_nbrs {d : ℕ} {M : Type*} [AddCommMonoid M] (g : (Fin d → ℤ) → M) (x : Fin d → ℤ) :
    ∑ i : Fin ((zd d).deg x), g ((zd d).head x i) = ∑ y ∈ zdNbrs d x, g y :=
  (Finset.sum_image (fun _ _ _ _ h => (zd_isSimple d).2 x h)).symm

theorem zdNbrs_aut {d : ℕ} (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ) (x : Fin d → ℤ) :
    zdNbrs d (φ x) = (zdNbrs d x).image φ := by
  ext y
  rw [mem_zdNbrs, Finset.mem_image]
  constructor
  · intro h
    refine ⟨φ.symm y, mem_zdNbrs.2 ?_, φ.apply_symm_apply y⟩
    rw [hφ]
    simpa using h
  · rintro ⟨a, ha, rfl⟩
    exact (hφ x a).1 (mem_zdNbrs.1 ha)

/-- The discrete Laplacian commutes with automorphisms of `ℤ^d`: `(Δf)(φ x) = Δ(f ∘ φ)(x)`. -/
theorem zd_laplacianZ_comp {d : ℕ} (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (f : (Fin d → ℤ) → ℤ) (x : Fin d → ℤ) :
    (zd d).laplacianZ f (φ x) = (zd d).laplacianZ (f ∘ φ) x := by
  rw [Digraph.laplacianZ_eq, Digraph.laplacianZ_eq, zd_sum_head_nbrs, zd_sum_head_nbrs, zdNbrs_aut φ hφ,
    Finset.sum_image (fun a _ b _ h => φ.injective h)]
  simp [zd_deg]

/-! ### Step 1: `σ_t = σ_0 + Δu_t` and the closed recursion -/

theorem zd_odometer_succ {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    (zd d).parallelToppleOdometer σ₀ (t + 1) x =
      (zd d).parallelToppleOdometer σ₀ t x + if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t x then 1 else 0 := by
  simp only [Digraph.parallelToppleOdometer, Digraph.parallelSandpile, zd_parallelToppling_succ hd, zdRound]
  rfl

theorem zd_sandpile_succ {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    (zd d).parallelSandpile σ₀ (t + 1) x =
      (zd d).parallelSandpile σ₀ t x +
        (zd d).laplacianZ (fun y => if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y then 1 else 0) x := by
  simp only [Digraph.parallelSandpile, zd_parallelToppling_succ hd, zdRound]
  rfl

/-- The book's `σ_t = σ_0 + Δu_t` (`chapter-sandpile.tex` line 1380), by induction on `t`. -/
theorem zd_parallelSandpile_eq {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    (zd d).parallelSandpile σ₀ t x =
      σ₀ x + (zd d).laplacianZ (fun y => ((zd d).parallelToppleOdometer σ₀ t y : ℤ)) x := by
  induction t generalizing x with
  | zero =>
    have h : (fun y => (((zd d).parallelToppleOdometer σ₀ 0 y : ℕ) : ℤ)) = fun _ => 0 := rfl
    rw [h, Digraph.laplacianZ_zero]
    show σ₀ x = σ₀ x + 0
    simp
  | succ t ih =>
    rw [zd_sandpile_succ hd, ih]
    have h : (fun y => (((zd d).parallelToppleOdometer σ₀ (t + 1) y : ℕ) : ℤ)) =
        fun y => (((zd d).parallelToppleOdometer σ₀ t y : ℕ) : ℤ) +
          (if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y then 1 else 0) := by
      funext y
      rw [zd_odometer_succ hd]
      split_ifs <;> simp
    rw [h, Digraph.laplacianZ_add]
    ring

/-- The right side of the closed recursion `parallel_toppling_recursion` (`chapter-sandpile.tex` line 1385):
`max{u, min{⌊(a + s) / 2d⌋, u + 1}}`, with `u = u_t(x)`, `a = σ_0(x)` and `s = ∑_{y∼x} u_t(y)`; the floor is integer division. -/
def zdClosedStep (d : ℕ) (u a s : ℤ) : ℤ := max u (min ((a + s) / (2 * d)) (u + 1))

/-- The closed recursion `u_{t+1}(x) = max{u_t(x), min{⌊(σ_0(x) + ∑_{y∼x} u_t(y)) / 2d⌋, u_t(x) + 1}}`. -/
theorem zd_odometer_succ_closed {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    (((zd d).parallelToppleOdometer σ₀ (t + 1) x : ℕ) : ℤ) =
      zdClosedStep d ((zd d).parallelToppleOdometer σ₀ t x) (σ₀ x)
        (∑ i : Fin ((zd d).deg x), (((zd d).parallelToppleOdometer σ₀ t ((zd d).head x i) : ℕ) : ℤ)) := by
  have hσ := zd_parallelSandpile_eq hd σ₀ t x
  rw [Digraph.laplacianZ_eq] at hσ
  have hdeg : (((zd d).deg x : ℕ) : ℤ) = 2 * d := by rw [zd_deg]; push_cast; ring
  rw [hdeg] at hσ
  rw [zd_odometer_succ hd]
  have hD : (0 : ℤ) < 2 * d := by omega
  set u : ℤ := (((zd d).parallelToppleOdometer σ₀ t x : ℕ) : ℤ) with hu
  set s : ℤ := ∑ i : Fin ((zd d).deg x), (((zd d).parallelToppleOdometer σ₀ t ((zd d).head x i) : ℕ) : ℤ) with hs
  unfold zdClosedStep
  by_cases h : (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t x
  · rw [if_pos h]
    have h1 : u + 1 ≤ (σ₀ x + s) / (2 * d) := by
      rw [Int.le_ediv_iff_mul_le hD]
      nlinarith
    rw [min_eq_right h1, max_eq_right (by omega)]
    push_cast
    ring
  · rw [if_neg h]
    have h1 : (σ₀ x + s) / (2 * d) < u + 1 := by
      rw [Int.ediv_lt_iff_lt_mul hD]
      nlinarith
    rw [min_eq_left (by omega), max_eq_left (by omega)]
    push_cast
    ring

theorem zdClosedStep_mono (d : ℕ) (hd : 1 ≤ d) {u u' a a' s s' : ℤ} (hu : u ≤ u') (ha : a ≤ a') (hs : s ≤ s') :
    zdClosedStep d u a s ≤ zdClosedStep d u' a' s' := by
  have hD : (0 : ℤ) < 2 * d := by omega
  exact max_le_max hu (min_le_min (Int.ediv_le_ediv hD (add_le_add ha hs)) (add_le_add_left hu 1))

/-! ### Step 2: symmetry -/

/-- `l.symmetry_lemma` (`chapter-sandpile.tex` line 1454): if `φ` is an automorphism of `ℤ^d` and `σ₀ ∘ φ = σ₀`, then
`σ_t ∘ φ = σ_t` and `u_t ∘ φ = u_t`, by induction on `t`; the Laplacian commutes with `φ` (`zd_laplacianZ_comp`). -/
theorem zd_parallel_symm {d : ℕ} (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ₀ : (Fin d → ℤ) → ℤ) (h : σ₀ ∘ φ = σ₀) (t : ℕ) :
    (zd d).parallelSandpile σ₀ t ∘ φ = (zd d).parallelSandpile σ₀ t ∧
      (zd d).parallelToppleOdometer σ₀ t ∘ φ = (zd d).parallelToppleOdometer σ₀ t := by
  induction t with
  | zero => exact ⟨h, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : ∀ y, (zd d).parallelSandpile σ₀ t (φ y) = (zd d).parallelSandpile σ₀ t y := fun y => congrFun h1 y
    have e2 : ∀ y, (zd d).parallelToppleOdometer σ₀ t (φ y) = (zd d).parallelToppleOdometer σ₀ t y :=
      fun y => congrFun h2 y
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩
    · have hI : (fun y => if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y then (1 : ℤ) else 0) ∘ φ =
          fun y => if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y then (1 : ℤ) else 0 := by
        funext y
        simp only [Function.comp, e1]
      show (zd d).parallelSandpile σ₀ (t + 1) (φ x) = (zd d).parallelSandpile σ₀ (t + 1) x
      rw [zd_sandpile_succ hd, zd_sandpile_succ hd, e1, zd_laplacianZ_comp φ hφ, hI]
    · show (zd d).parallelToppleOdometer σ₀ (t + 1) (φ x) = (zd d).parallelToppleOdometer σ₀ (t + 1) x
      rw [zd_odometer_succ hd, zd_odometer_succ hd, e1, e2]

/-! ### Reflections -/

theorem zdReflection_single {d : ℕ} (i : Fin d) (x : Fin d → ℤ) :
    zdReflection (Pi.single i 1) x = fun k => if k = i then -x k else x k := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [zdReflection, dotProduct_single]
    ring
  · simp [zdReflection, dotProduct_single, hk]

theorem zdReflection_sub {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : Fin d → ℤ) :
    zdReflection (Pi.single i 1 - Pi.single j 1) x = fun k => x (Equiv.swap i j k) := by
  have h1 : (Pi.single i 1 - Pi.single j 1 : Fin d → ℤ) ⬝ᵥ (Pi.single i 1 - Pi.single j 1) = 2 := by
    simp [dotProduct_sub, dotProduct_single, hij, hij.symm]
  have h2 : x ⬝ᵥ (Pi.single i 1 - Pi.single j 1 : Fin d → ℤ) = x i - x j := by
    simp [dotProduct_sub, dotProduct_single]
  funext k
  unfold zdReflection
  rw [h1, h2]
  have h3 : 2 * (x i - x j) / 2 = x i - x j := by omega
  rw [h3]
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- The sign change of the `i`-th coordinate, as an equivalence. -/
def zdFlip {d : ℕ} (i : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
  Function.Involutive.toPerm (fun x k => if k = i then -x k else x k) (by
    intro x
    funext k
    by_cases hk : k = i <;> simp [hk])

/-- The transposition of the coordinates `i` and `j`, as an equivalence. -/
def zdSwap {d : ℕ} (i j : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
  Function.Involutive.toPerm (fun x k => x (Equiv.swap i j k)) (by
    intro x
    funext k
    simp)

theorem zd_aut_of_sum_abs {d : ℕ} (φ : (Fin d → ℤ) ≃ (Fin d → ℤ))
    (h : ∀ x y, ∑ k, |φ x k - φ y k| = ∑ k, |x k - y k|) : (zd d).IsAutomorphism φ := fun x y => by
  rw [zd_adj_iff, zd_adj_iff, h]

theorem zdFlip_aut {d : ℕ} (i : Fin d) : (zd d).IsAutomorphism (zdFlip i) := by
  refine zd_aut_of_sum_abs _ fun x y => Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · simp [zdFlip, hk]
    rw [← abs_neg]; ring_nf
  · simp [zdFlip, hk]

theorem zdSwap_aut {d : ℕ} (i j : Fin d) : (zd d).IsAutomorphism (zdSwap i j) := by
  refine zd_aut_of_sum_abs _ fun x y => ?_
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => |x k - y k|)

/-- For `e = 𝐞_i` or `e = 𝐞_i - 𝐞_j`, the reflection `φ_e` is an automorphism of `ℤ^d`. -/
theorem zd_reflection_aut {d : ℕ} (e : Fin d → ℤ)
    (he : (∃ i : Fin d, e = Pi.single i 1) ∨ (∃ i j : Fin d, i ≠ j ∧ e = Pi.single i 1 - Pi.single j 1)) :
    ∃ φ : (Fin d → ℤ) ≃ (Fin d → ℤ), (zd d).IsAutomorphism φ ∧ ∀ x, φ x = zdReflection e x := by
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨zdFlip i, zdFlip_aut i, fun x => by rw [zdReflection_single]; rfl⟩
  · exact ⟨zdSwap i j, zdSwap_aut i j, fun x => by rw [zdReflection_sub hij]; rfl⟩

/-! ### Step 3: monotonicity -/

/-- The generic induction of the proof of `l.lemma:monotonicity_lemma` (`chapter-sandpile.tex` lines 1512-1570): `hexc`
is the treatment of the neighbours `y` of `x` with `y · e < 0` (the cases `x · e = 0` of the book). -/
theorem zd_monotone_aux {d : ℕ} (hd : 1 ≤ d) (e : Fin d → ℤ) (σ₀ : (Fin d → ℤ) → ℤ)
    (hσ₀ : IsDecreasingOn σ₀ (zdHalfSpace e) e) (hee : 0 ≤ e ⬝ᵥ e)
    (hexc : ∀ t x, 0 ≤ x ⬝ᵥ e →
      (zd d).parallelToppleOdometer σ₀ t x = (zd d).parallelToppleOdometer σ₀ t (x + e) →
      ∀ y, ((∃ k, y = x + Pi.single k 1) ∨ ∃ k, y = x - Pi.single k 1) → y ⬝ᵥ e < 0 →
        (zd d).parallelToppleOdometer σ₀ t (y + e) ≤ (zd d).parallelToppleOdometer σ₀ t y) (t : ℕ) :
    IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) (zdHalfSpace e) e := by
  induction t with
  | zero => intro x _ _; exact le_refl _
  | succ t ih =>
    intro x hx hx'
    have hsucc : ∀ y, (zd d).parallelToppleOdometer σ₀ t y ≤ (zd d).parallelToppleOdometer σ₀ (t + 1) y ∧
        (zd d).parallelToppleOdometer σ₀ (t + 1) y ≤ (zd d).parallelToppleOdometer σ₀ t y + 1 := by
      intro y
      rw [zd_odometer_succ hd]
      split_ifs <;> omega
    by_cases hlt : (zd d).parallelToppleOdometer σ₀ t (x + e) < (zd d).parallelToppleOdometer σ₀ t x
    · have h1 := hsucc x
      have h2 := hsucc (x + e)
      omega
    · have hle : (zd d).parallelToppleOdometer σ₀ t (x + e) ≤ (zd d).parallelToppleOdometer σ₀ t x := ih x hx hx'
      have heq : (zd d).parallelToppleOdometer σ₀ t x = (zd d).parallelToppleOdometer σ₀ t (x + e) :=
        le_antisymm (not_lt.1 hlt) hle
      have hnb : ∀ y, ((∃ k, y = x + Pi.single k 1) ∨ (∃ k, y = x - Pi.single k 1)) →
          (zd d).parallelToppleOdometer σ₀ t (y + e) ≤ (zd d).parallelToppleOdometer σ₀ t y := by
        intro y hy
        by_cases hy0 : 0 ≤ y ⬝ᵥ e
        · apply ih y hy0
          show 0 ≤ (y + e) ⬝ᵥ e
          rw [add_dotProduct]
          exact add_nonneg hy0 hee
        · exact hexc t x hx heq y hy (not_le.1 hy0)
      have hS : ∀ z : Fin d → ℤ,
          ∑ i : Fin ((zd d).deg z), (((zd d).parallelToppleOdometer σ₀ t ((zd d).head z i) : ℕ) : ℤ) =
            ∑ i : Fin d, ((((zd d).parallelToppleOdometer σ₀ t (z + Pi.single i 1) : ℕ) : ℤ) +
              (((zd d).parallelToppleOdometer σ₀ t (z - Pi.single i 1) : ℕ) : ℤ)) := fun z =>
        zd_sum_head (fun y => (((zd d).parallelToppleOdometer σ₀ t y : ℕ) : ℤ)) z
      have key : (((zd d).parallelToppleOdometer σ₀ (t + 1) (x + e) : ℕ) : ℤ) ≤
          (((zd d).parallelToppleOdometer σ₀ (t + 1) x : ℕ) : ℤ) := by
        rw [zd_odometer_succ_closed hd, zd_odometer_succ_closed hd]
        refine zdClosedStep_mono d hd (by exact_mod_cast hle) (hσ₀ x hx hx') ?_
        rw [hS, hS]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hnb (x + Pi.single i 1) (Or.inl ⟨i, rfl⟩)
        have h2 := hnb (x - Pi.single i 1) (Or.inr ⟨i, rfl⟩)
        have e1 : x + e + Pi.single i 1 = x + Pi.single i 1 + e := add_right_comm _ _ _
        have e2 : x + e - Pi.single i 1 = x - Pi.single i 1 + e := add_sub_right_comm _ _ _
        rw [e1, e2]
        exact add_le_add (by exact_mod_cast h1) (by exact_mod_cast h2)
      exact_mod_cast key

theorem zd_hexc_single {d : ℕ} (i : Fin d) (σ₀ : (Fin d → ℤ) → ℤ)
    (hsym : ∀ t z, (zd d).parallelToppleOdometer σ₀ t (zdReflection (Pi.single i 1) z) =
      (zd d).parallelToppleOdometer σ₀ t z) (t : ℕ) (x : Fin d → ℤ) (hx : 0 ≤ x ⬝ᵥ (Pi.single i 1 : Fin d → ℤ))
    (heq : (zd d).parallelToppleOdometer σ₀ t x = (zd d).parallelToppleOdometer σ₀ t (x + Pi.single i 1))
    (y : Fin d → ℤ) (hy : (∃ k, y = x + Pi.single k 1) ∨ ∃ k, y = x - Pi.single k 1)
    (hyn : y ⬝ᵥ (Pi.single i 1 : Fin d → ℤ) < 0) :
    (zd d).parallelToppleOdometer σ₀ t (y + Pi.single i 1) ≤ (zd d).parallelToppleOdometer σ₀ t y := by
  rw [dotProduct_single, mul_one] at hx hyn
  rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exfalso
    simp only [Pi.add_apply, Pi.single_apply] at hyn
    split_ifs at hyn <;> omega
  · have hk : k = i ∧ x i = 0 := by
      simp only [Pi.sub_apply, Pi.single_apply] at hyn
      by_cases h : i = k
      · subst h
        refine ⟨rfl, ?_⟩
        simp at hyn
        omega
      · exfalso
        simp [h] at hyn
        omega
    obtain ⟨rfl, hx0⟩ := hk
    rw [sub_add_cancel]
    have hrefl : zdReflection (Pi.single k 1) (x - Pi.single k 1) = x + Pi.single k 1 := by
      rw [zdReflection_single]
      funext m
      by_cases hm : m = k
      · subst hm
        simp [hx0]
      · simp [hm]
    rw [← hsym t (x - Pi.single k 1), hrefl]
    exact le_of_eq heq

theorem zd_hexc_sub {d : ℕ} {i j : Fin d} (hij : i ≠ j) (σ₀ : (Fin d → ℤ) → ℤ)
    (hsym : ∀ t z, (zd d).parallelToppleOdometer σ₀ t (zdReflection (Pi.single i 1 - Pi.single j 1) z) =
      (zd d).parallelToppleOdometer σ₀ t z) (t : ℕ) (x : Fin d → ℤ)
    (hx : 0 ≤ x ⬝ᵥ (Pi.single i 1 - Pi.single j 1 : Fin d → ℤ))
    (y : Fin d → ℤ) (hy : (∃ k, y = x + Pi.single k 1) ∨ ∃ k, y = x - Pi.single k 1)
    (hyn : y ⬝ᵥ (Pi.single i 1 - Pi.single j 1 : Fin d → ℤ) < 0) :
    (zd d).parallelToppleOdometer σ₀ t (y + (Pi.single i 1 - Pi.single j 1)) ≤
      (zd d).parallelToppleOdometer σ₀ t y := by
  simp only [dotProduct_sub, dotProduct_single, mul_one] at hx hyn
  rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : k = j ∧ x i = x j := by
      simp only [Pi.add_apply, Pi.single_apply] at hyn
      by_cases h1 : i = k
      · by_cases h2 : j = k
        · exact absurd (h1.trans h2.symm) hij
        · rw [if_pos h1, if_neg h2] at hyn
          omega
      · by_cases h2 : j = k
        · rw [if_neg h1, if_pos h2] at hyn
          exact ⟨h2.symm, by omega⟩
        · rw [if_neg h1, if_neg h2] at hyn
          omega
    obtain ⟨rfl, hxij⟩ := hk
    have e1 : x + Pi.single k 1 + (Pi.single i 1 - Pi.single k 1) = x + Pi.single i 1 := by abel
    have hrefl : zdReflection (Pi.single i 1 - Pi.single k 1) (x + Pi.single k 1) = x + Pi.single i 1 := by
      rw [zdReflection_sub hij]
      funext m
      by_cases hmi : m = i
      · subst hmi
        simp [hxij]
      · by_cases hmk : m = k
        · subst hmk
          simp [hij, hij.symm, hxij]
        · simp [hmi, hmk, Equiv.swap_apply_of_ne_of_ne hmi hmk]
    rw [e1, ← hsym t (x + Pi.single k 1), hrefl]
  · have hk : k = i ∧ x i = x j := by
      simp only [Pi.sub_apply, Pi.single_apply] at hyn
      by_cases h1 : i = k
      · by_cases h2 : j = k
        · exact absurd (h1.trans h2.symm) hij
        · rw [if_pos h1, if_neg h2] at hyn
          exact ⟨h1.symm, by omega⟩
      · by_cases h2 : j = k
        · rw [if_neg h1, if_pos h2] at hyn
          omega
        · rw [if_neg h1, if_neg h2] at hyn
          omega
    obtain ⟨rfl, hxij⟩ := hk
    have e1 : x - Pi.single k 1 + (Pi.single k 1 - Pi.single j 1) = x - Pi.single j 1 := by abel
    have hrefl : zdReflection (Pi.single k 1 - Pi.single j 1) (x - Pi.single k 1) = x - Pi.single j 1 := by
      rw [zdReflection_sub hij]
      funext m
      by_cases hmi : m = k
      · subst hmi
        simp [hij, hxij]
      · by_cases hmj : m = j
        · subst hmj
          simp [hxij]
        · simp [hmi, hmj, Equiv.swap_apply_of_ne_of_ne hmi hmj]
    rw [e1, ← hsym t (x - Pi.single k 1), hrefl]

/-- `l.lemma:monotonicity_lemma` (`chapter-sandpile.tex` line 1487). -/
theorem zd_monotonicity {d : ℕ} (hd : 1 ≤ d) (e : Fin d → ℤ)
    (he : (∃ i : Fin d, e = Pi.single i 1) ∨ (∃ i j : Fin d, i ≠ j ∧ e = Pi.single i 1 - Pi.single j 1))
    (σ₀ : (Fin d → ℤ) → ℤ) (hrefl : σ₀ ∘ zdReflection e = σ₀)
    (hdec : IsDecreasingOn σ₀ (zdHalfSpace e) e) (t : ℕ) :
    (zd d).parallelToppleOdometer σ₀ t ∘ zdReflection e = (zd d).parallelToppleOdometer σ₀ t ∧
      IsDecreasingOn ((zd d).parallelToppleOdometer σ₀ t) (zdHalfSpace e) e := by
  obtain ⟨φ, hφ, hφe⟩ := zd_reflection_aut e he
  have hφfun : (φ : (Fin d → ℤ) → (Fin d → ℤ)) = zdReflection e := funext hφe
  have hsymm : ∀ t, (zd d).parallelToppleOdometer σ₀ t ∘ zdReflection e = (zd d).parallelToppleOdometer σ₀ t := by
    intro t
    rw [← hφfun]
    exact (zd_parallel_symm hd φ hφ σ₀ (by rw [hφfun]; exact hrefl) t).2
  have hsymm' : ∀ t z, (zd d).parallelToppleOdometer σ₀ t (zdReflection e z) =
      (zd d).parallelToppleOdometer σ₀ t z := fun t z => congrFun (hsymm t) z
  refine ⟨hsymm t, ?_⟩
  have hee : 0 ≤ e ⬝ᵥ e := Finset.sum_nonneg fun k _ => mul_self_nonneg (e k)
  refine zd_monotone_aux hd e σ₀ hdec hee ?_ t
  rcases he with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · intro t x hx heq y hy hyn
    exact zd_hexc_single i σ₀ hsymm' t x hx heq y hy hyn
  · intro t x hx _ y hy hyn
    exact zd_hexc_sub hij σ₀ hsymm' t x hx y hy hyn

/-! ### Step 4: domination -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling distinct unstable vertices one after the other is legal: toppling `v` only adds grains at the other
vertices, so they stay unstable (`chapter-sandpile.tex`, proof of `l.parallel-dominates` (b): "toppling them one at a time
is legal"). -/
theorem isLegal_of_nodup_unstable (τ : G.Sandpile) (M : List G.NonSink) (hnd : M.Nodup)
    (hun : ∀ w ∈ M, G.IsUnstable τ w) : G.IsLegal τ M := by
  induction M generalizing τ with
  | nil => exact G.isLegal_nil τ
  | cons v M ih =>
    rw [isLegal_cons]
    refine ⟨hun v (by simp), ih _ (List.nodup_cons.1 hnd).2 ?_⟩
    intro w hw
    have hwv : w ≠ v := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hw)
    have h1 := hun w (List.mem_cons_of_mem _ hw)
    unfold IsUnstable at h1 ⊢
    rw [topple_apply, if_neg hwv]
    have h2 : (0 : ℤ) ≤ G.adj v w := Int.natCast_nonneg _
    linarith

end Digraph

/-- The number of topplings at the vertex `y` of `ℤ^d` in the list `l` of non-sink vertices. -/
def zdCnt {d : ℕ} (l : List (zd d).NonSink) (y : Fin d → ℤ) : ℕ := (l.map Subtype.val).count y

theorem zdCnt_eq_count {d : ℕ} (l : List (zd d).NonSink) (w : (zd d).NonSink) : zdCnt l w.1 = l.count w :=
  List.count_map_of_injective l Subtype.val Subtype.val_injective w

theorem zdCnt_append {d : ℕ} (l M : List (zd d).NonSink) (y : Fin d → ℤ) :
    zdCnt (l ++ M) y = zdCnt l y + zdCnt M y := by
  simp [zdCnt, List.count_append]

theorem zdCnt_cons {d : ℕ} (v : (zd d).NonSink) (l : List (zd d).NonSink) (y : Fin d → ℤ) :
    zdCnt (v :: l) y = zdCnt l y + if y = v.1 then 1 else 0 := by
  by_cases hy : y = v.1 <;> simp [zdCnt, hy, eq_comm]

theorem zdCnt_single {d : ℕ} (x : (zd d).NonSink) (y : Fin d → ℤ) :
    zdCnt [x] y = if y = x.1 then 1 else 0 := by
  have := zdCnt_cons x [] y
  simpa [zdCnt] using this

/-- The height formula on `ℤ^d`: toppling the list `l` from `τ` gives `τ + Δ(count of topplings)`. -/
theorem zd_toppleList_apply {d : ℕ} (τ : (zd d).Sandpile) (l : List (zd d).NonSink) (w : (zd d).NonSink) :
    (zd d).toppleList τ l w = τ w + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) w.1 := by
  induction l generalizing τ with
  | nil => simp [zdCnt, Digraph.laplacianZ]
  | cons v l ih =>
    rw [Digraph.toppleList_cons, ih, Digraph.topple_apply]
    have h : (fun y => ((zdCnt (v :: l) y : ℕ) : ℤ)) = fun y => (zdCnt l y : ℤ) + if y = v.1 then 1 else 0 := by
      funext y
      rw [zdCnt_cons]
      split_ifs <;> simp
    rw [h, Digraph.laplacianZ_add, Digraph.laplacianZ_ind, zd_adj_comm w.1 v.1]
    by_cases hwv : w = v
    · subst hwv
      simp
      ring
    · have hwv' : w.1 ≠ v.1 := fun h => hwv (Subtype.ext h)
      simp [hwv, hwv']
      ring

theorem zd_odometer_cast_succ {d : ℕ} (hd : 1 ≤ d) (σ₀ : (Fin d → ℤ) → ℤ) (t : ℕ) (y : Fin d → ℤ) :
    (((zd d).parallelToppleOdometer σ₀ (t + 1) y : ℕ) : ℤ) =
      ((zd d).parallelToppleOdometer σ₀ t y : ℤ) + if (2 * d : ℤ) ≤ (zd d).parallelSandpile σ₀ t y then 1 else 0 := by
  rw [zd_odometer_succ hd]
  split_ifs <;> simp

/-- `l.parallel-dominates` (a) for one legal sequence (`chapter-sandpile.tex` line 1421): induction on the length of the legal
sequence. -/
theorem zd_dominates_a {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) :
    ∃ t : ℕ, ∀ y, (zdCnt l y : ℤ) ≤ ((zd d).parallelToppleOdometer σ t y : ℤ) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, fun y => by simp [zdCnt]⟩
  | append_singleton l x ih =>
    obtain ⟨hl1, hl2⟩ := (Digraph.isLegal_append _ _ _ _).1 hl
    obtain ⟨hun, -⟩ := (Digraph.isLegal_cons _ _ _ _).1 hl2
    obtain ⟨t, ht⟩ := ih hl1
    have hdeg : (((zd d).deg x.1 : ℕ) : ℤ) = 2 * d := by rw [zd_deg]; push_cast; ring
    have hun' : (2 * d : ℤ) ≤ σ x.1 + (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x.1 := by
      have h1 := hun
      unfold Digraph.IsUnstable at h1
      rw [zd_toppleList_apply, hdeg] at h1
      exact h1
    by_cases hlt : (zdCnt l x.1 : ℤ) < ((zd d).parallelToppleOdometer σ t x.1 : ℤ)
    · refine ⟨t, fun y => ?_⟩
      rw [zdCnt_append, zdCnt_single]
      by_cases hy : y = x.1
      · subst hy
        simp
        omega
      · simp only [if_neg hy]
        have := ht y
        omega
    · have heq : (zdCnt l x.1 : ℤ) = ((zd d).parallelToppleOdometer σ t x.1 : ℤ) := le_antisymm (ht _) (not_lt.1 hlt)
      have hσt := zd_parallelSandpile_eq hd σ t x.1
      have hΔ : (zd d).laplacianZ (fun y => (zdCnt l y : ℤ)) x.1 ≤
          (zd d).laplacianZ (fun y => (((zd d).parallelToppleOdometer σ t y : ℕ) : ℤ)) x.1 := by
        rw [Digraph.laplacianZ_eq, Digraph.laplacianZ_eq, heq]
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht ((zd d).head x.1 i))
        linarith
      have hstab : (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t x.1 := by linarith
      have hsx : (((zd d).parallelToppleOdometer σ (t + 1) x.1 : ℕ) : ℤ) =
          ((zd d).parallelToppleOdometer σ t x.1 : ℤ) + 1 := by
        rw [zd_odometer_cast_succ hd, if_pos hstab]
      have hsucc : ∀ y, ((zd d).parallelToppleOdometer σ t y : ℤ) ≤ (((zd d).parallelToppleOdometer σ (t + 1) y : ℕ) : ℤ) := by
        intro y
        rw [zd_odometer_cast_succ hd]
        split_ifs <;> omega
      refine ⟨t + 1, fun y => ?_⟩
      rw [zdCnt_append, zdCnt_single]
      by_cases hy : y = x.1
      · subst hy
        simp
        omega
      · simp only [if_neg hy]
        have := ht y
        have := hsucc y
        omega

/-- The odometer of the first `t` rounds of parallel toppling is the odometer of a finite legal sequence, provided
the sandpile stabilizes (`chapter-sandpile.tex` lines 1436-1445, proof of `l.parallel-dominates` (b)). -/
theorem zd_dominates_b {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (xs : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) xs)) (t : ℕ) :
    ∃ L : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) L ∧
      ∀ y, zdCnt L y = (zd d).parallelToppleOdometer σ t y := by
  have hne : ∀ y : Fin d → ℤ, (zd d).deg y ≠ 0 := fun y => by show 2 * d ≠ 0; omega
  have hdeg : ∀ y : Fin d → ℤ, (((zd d).deg y : ℕ) : ℤ) = 2 * d := fun y => by rw [zd_deg]; push_cast; ring
  induction t with
  | zero => exact ⟨[], (zd d).isLegal_nil _, fun y => by simp [zdCnt, Digraph.parallelToppleOdometer,
      Digraph.parallelToppling]⟩
  | succ t ih =>
    obtain ⟨L, hL, hLc⟩ := ih
    have hheight : ∀ w : (zd d).NonSink,
        (zd d).toppleList (zdSandpile σ) L w = (zd d).parallelSandpile σ t w.1 := by
      intro w
      rw [zd_toppleList_apply, zd_parallelSandpile_eq hd σ t]
      have hf : (fun y => (zdCnt L y : ℤ)) = fun y => (((zd d).parallelToppleOdometer σ t y : ℕ) : ℤ) := by
        funext y
        rw [hLc y]
      rw [hf]
      rfl
    have hunst : ∀ w : (zd d).NonSink, (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1 →
        (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) L) w := by
      intro w hw
      unfold Digraph.IsUnstable
      rw [hheight, hdeg]
      exact hw
    have hinxs : ∀ w : (zd d).NonSink, (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1 → w ∈ xs := by
      intro w hw
      have hleg : (zd d).IsLegal (zdSandpile σ) (L ++ [w]) :=
        ((Digraph.isLegal_append _ _ _ _).2 ⟨hL, (Digraph.isLegal_cons _ _ _ _).2 ⟨hunst w hw, (zd d).isLegal_nil _⟩⟩)
      have h1 := (zd d).count_le_of_isStable_of_isLegal (zdSandpile σ) xs (L ++ [w]) hst hleg w
      have h2 : 0 < (L ++ [w]).count w := List.count_pos_iff.2 (by simp)
      exact List.count_pos_iff.1 (lt_of_lt_of_le h2 h1)
    classical
    let M : List (zd d).NonSink := (xs.toFinset.filter (fun w => (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1)).toList
    have hMmem : ∀ w, w ∈ M ↔ w ∈ xs ∧ (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t w.1 := by
      intro w
      simp [M]
    refine ⟨L ++ M, (Digraph.isLegal_append _ _ _ _).2 ⟨hL, ?_⟩, fun y => ?_⟩
    · refine (zd d).isLegal_of_nodup_unstable _ _ (Finset.nodup_toList _) fun w hw => hunst w ((hMmem w).1 hw).2
    · rw [zdCnt_append, hLc y, zd_odometer_succ hd]
      congr 1
      rw [show y = (⟨y, hne y⟩ : (zd d).NonSink).1 from rfl, zdCnt_eq_count]
      by_cases hy : (2 * d : ℤ) ≤ (zd d).parallelSandpile σ t y
      · rw [if_pos hy]
        exact List.count_eq_one_of_mem (Finset.nodup_toList _) ((hMmem _).2 ⟨hinxs _ hy, hy⟩)
      · rw [if_neg hy]
        refine List.count_eq_zero.2 fun hmem => hy ((hMmem _).1 hmem).2

/-- `l.parallel-dominates` (b) (`chapter-sandpile.tex` lines 1436-1445): if `σ` stabilizes with final odometer `u`, then
`u_t = u` for some `t`. -/
theorem zd_dominates_b' {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (u : (zd d).NonSink → ℕ)
    (h : ∃ l : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) l ∧
      (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l) ∧ ∀ v, (zd d).odometer l v = u v) :
    ∃ t : ℕ, ∀ v : (zd d).NonSink, (zd d).parallelToppleOdometer σ t v.1 = u v := by
  obtain ⟨xs, hxs, hst, hu⟩ := h
  obtain ⟨t, ht⟩ := zd_dominates_a hd σ xs hxs
  refine ⟨t, fun v => ?_⟩
  obtain ⟨L, hL, hLc⟩ := zd_dominates_b hd σ xs hst t
  have h1 : (zd d).parallelToppleOdometer σ t v.1 ≤ u v := by
    rw [← hu v, ← hLc v.1, zdCnt_eq_count]
    exact (zd d).count_le_of_isStable_of_isLegal (zdSandpile σ) xs L hst hL v
  have h2 : u v ≤ (zd d).parallelToppleOdometer σ t v.1 := by
    have h3 := ht v.1
    rw [zdCnt_eq_count] at h3
    have h4 : (zd d).odometer xs v = u v := hu v
    unfold Digraph.odometer at h4
    omega
  omega

end LaplacianGrowth
