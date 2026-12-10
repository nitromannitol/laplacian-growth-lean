import LaplacianGrowth.Divisible.ExercisesThoroughRounds
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.Quadrature
import LaplacianGrowth.Divisible.LeastAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Toppling a finite proper set infinitely often gives a finite odometer (`x.subset-thorough` (a))

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.subset-thorough`, lines 4669-4700. The rounds of
`Rounds.roundOdometer` topple sets of vertices in parallel; a toppling sequence is the case of rounds of one vertex. The
set `V_*` of vertices toppled in infinitely many rounds is finite and proper. The steps of the solution:

* a vertex toppled in finitely many rounds has a bounded odometer (`bounded_of_finite_rounds`, lines 4670-4671);
* if `v` has an unbounded odometer and its neighbour `w` a bounded one, then `σ_k(w) → ∞`
  (`roundConfig_ge_of_adj_unbounded`, lines 4672-4677), which contradicts the infinitely many topplings of `w`: under
  sequential toppling its mass is then at most `1` (`sequence_mass_not_above`), under parallel toppling the masses it
  emits would not tend to zero (`rounds_mass_not_above`), lines 4678-4680;
* a connected graph has an edge leaving every nonempty proper set (`exists_edge_leaving`, lines 4682-4683);
* summing `σ_k = σ_0 + Δu_k` over `V_*` cancels the internal edges (`sum_internal_eq_zero`,
  `sum_laplacian_eq_boundary`, `bounded_of_boundary_edge`, lines 4683-4699), with
  `σ_k ≥ min {σ_0, 1}` (`min_le_roundConfig`, line 4698).
-/

universe u

open scoped ENNReal

namespace LaplacianGrowth.Digraph.Rounds

variable {V : Type u} (G : Digraph V)

/-! ### One round -/

/-- The mass emitted to each neighbour in the round `k`. -/
noncomputable def roundInc (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (y : V) : ℝ :=
  (A k).indicator (fun z => max (roundConfig G σ A k z - 1) 0 / G.deg z) y

theorem roundInc_nonneg' (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (y : V) : 0 ≤ roundInc G σ A k y :=
  roundInc_nonneg G σ A k y

theorem roundInc_of_mem (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) {y : V} (hy : y ∈ A k) :
    roundInc G σ A k y = max (roundConfig G σ A k y - 1) 0 / G.deg y :=
  Set.indicator_of_mem hy _

theorem roundInc_of_notMem (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) {y : V} (hy : y ∉ A k) :
    roundInc G σ A k y = 0 :=
  Set.indicator_of_notMem hy _

theorem roundInc_le (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (y : V) :
    roundInc G σ A k y ≤ max (roundConfig G σ A k y - 1) 0 / G.deg y := by
  by_cases hy : y ∈ A k
  · exact (roundInc_of_mem G σ A k hy).le
  · rw [roundInc_of_notMem G σ A k hy]
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

/-- The configuration after one more round: `σ_{k+1} = σ_k + Δ(u_{k+1} - u_k)`. -/
theorem roundConfig_succ (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    roundConfig G σ A (k + 1) x = roundConfig G σ A k x + G.laplacian (roundInc G σ A k) x := by
  have h : roundOdometer G σ A (k + 1) = roundOdometer G σ A k + roundInc G σ A k := by
    funext y
    rfl
  show σ x + G.laplacian (roundOdometer G σ A (k + 1)) x =
    σ x + G.laplacian (roundOdometer G σ A k) x + G.laplacian (roundInc G σ A k) x
  rw [h, G.laplacian_add, Pi.add_apply]
  ring

/-- Algebra: `d (m / d) ≤ m` for `m, d ≥ 0` (with `m / 0 = 0`). -/
theorem rnd_mul_div_le (m d : ℝ) (hm : 0 ≤ m) (hd : 0 ≤ d) : d * (m / d) ≤ m := by
  rcases hd.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hm
  · have hd' : d ≠ 0 := h.ne'
    have h1 : d * (m / d) = m := by field_simp
    exact h1.le

/-- Algebra: `d (m / d) = m` for `d > 0`. -/
theorem rnd_mul_div_cancel (m d : ℝ) (hd : 0 < d) : d * (m / d) = m := by
  have hd' : d ≠ 0 := hd.ne'
  field_simp

/-- Algebra: `min {a, 1} ≤ a - (a - 1)_+`. -/
theorem rnd_min_le_sub_max (a : ℝ) : min a 1 ≤ a - max (a - 1) 0 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_right (show a - 1 ≤ 0 by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_left (show 0 ≤ a - 1 by linarith), min_eq_right h]
    linarith

/-- In one round a vertex keeps at least `min {σ_k(x), 1}`: it emits at most its excess, and receives a nonnegative
mass from each neighbour. -/
theorem min_le_roundConfig_succ (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    min (roundConfig G σ A k x) 1 ≤ roundConfig G σ A (k + 1) x := by
  have hsum : 0 ≤ ∑ i : Fin (G.deg x), roundInc G σ A k (G.head x i) :=
    Finset.sum_nonneg fun i _ => roundInc_nonneg' G σ A k (G.head x i)
  have hx : (G.deg x : ℝ) * roundInc G σ A k x ≤ max (roundConfig G σ A k x - 1) 0 :=
    (mul_le_mul_of_nonneg_left (roundInc_le G σ A k x) (Nat.cast_nonneg _)).trans
      (rnd_mul_div_le _ _ (le_max_right _ _) (Nat.cast_nonneg _))
  have hmin := rnd_min_le_sub_max (roundConfig G σ A k x)
  rw [roundConfig_succ, G.laplacian_apply_eq]
  linarith

/-- Solution line 4698: `σ_k(x) ≥ min {σ_0(x), 1}` for every `x`. -/
theorem min_le_roundConfig (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    min (σ x) 1 ≤ roundConfig G σ A k x := by
  induction k with
  | zero =>
    have h0 : roundConfig G σ A 0 x = σ x := by
      have hz : roundOdometer G σ A 0 = 0 := rfl
      show σ x + G.laplacian (roundOdometer G σ A 0) x = σ x
      rw [hz, G.laplacian_zero, Pi.zero_apply, add_zero]
    rw [h0]
    exact min_le_left _ _
  | succ k ih =>
    exact (le_min ih (min_le_right _ _)).trans (min_le_roundConfig_succ G σ A k x)

/-! ### The steps of the solution -/

/-- Solution lines 4670-4671: a vertex toppled only finitely many times has a finite odometer. -/
theorem bounded_of_finite_rounds (σ : V → ℝ) (A : ℕ → Set V) {x : V} (hx : {k | x ∈ A k}.Finite) :
    ∃ C : ℝ, ∀ k, roundOdometer G σ A k x ≤ C := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, K ≤ k → x ∉ A k := by
    obtain ⟨K, hK⟩ := hx.bddAbove
    refine ⟨K + 1, fun k hk hmem => ?_⟩
    have hkK : k ≤ K := hK hmem
    exact lt_irrefl k (lt_of_le_of_lt hkK (Nat.lt_of_succ_le hk))
  have hconst : ∀ n, roundOdometer G σ A (K + n) x = roundOdometer G σ A K x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, roundOdometer_succ_of_notMem G σ A (K + n) (hK _ (Nat.le_add_right K n)), ih]
  refine ⟨roundOdometer G σ A K x, fun k => ?_⟩
  rcases le_total k K with h | h
  · exact roundOdometer_mono G σ A x h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (hconst n).le

/-- Solution lines 4672-4677: if `v` has an unbounded odometer and `w ∼ v` a bounded one, then
`σ_k(w) ≥ σ_0(w) + u_k(v) - deg(w) u_∞(w) → ∞`. -/
theorem roundConfig_ge_of_adj_unbounded (σ : V → ℝ) (A : ℕ → Set V) {w v : V} (hwv : G.Adj w v) {C : ℝ}
    (hC : ∀ k, roundOdometer G σ A k w ≤ C) (hv : ¬ ∃ C' : ℝ, ∀ k, roundOdometer G σ A k v ≤ C') (M : ℝ) :
    ∃ K, ∀ k, K ≤ k → M ≤ roundConfig G σ A k w := by
  obtain ⟨K, hK⟩ : ∃ K, M - σ w + (G.deg w : ℝ) * C < roundOdometer G σ A K v := by
    by_contra hcon
    exact hv ⟨M - σ w + (G.deg w : ℝ) * C, fun k => not_lt.1 fun h => hcon ⟨k, h⟩⟩
  obtain ⟨j, hj⟩ := hwv
  refine ⟨K, fun k hk => ?_⟩
  have hmono : roundOdometer G σ A K v ≤ roundOdometer G σ A k v := roundOdometer_mono G σ A v hk
  have hsum : roundOdometer G σ A k v ≤ ∑ i : Fin (G.deg w), roundOdometer G σ A k (G.head w i) := by
    calc roundOdometer G σ A k v = roundOdometer G σ A k (G.head w j) := by rw [hj]
      _ ≤ _ := Finset.single_le_sum (f := fun i => roundOdometer G σ A k (G.head w i))
          (fun i _ => roundOdometer_nonneg G σ A k (G.head w i)) (Finset.mem_univ j)
  have hbnd : (G.deg w : ℝ) * roundOdometer G σ A k w ≤ (G.deg w : ℝ) * C :=
    mul_le_mul_of_nonneg_left (hC k) (Nat.cast_nonneg _)
  rw [roundConfig_apply, G.laplacian_apply_eq]
  linarith

/-- Solution lines 4678-4680, parallel toppling: a vertex `w` toppled in infinitely many rounds, with a bounded
odometer, does not keep a mass `≥ c > 1` from some round on, since "the masses it emits would not tend to zero": each
of its later topplings would add at least `(c - 1) / deg w` to its odometer. -/
theorem rounds_mass_not_above (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (A : ℕ → Set V) {w : V}
    (hw : {k | w ∈ A k}.Infinite) (hb : ∃ C : ℝ, ∀ k, roundOdometer G σ A k w ≤ C) (c : ℝ) (hc : 1 < c) :
    ¬ ∃ K, ∀ k, K ≤ k → c ≤ roundConfig G σ A k w := by
  rintro ⟨K, hK⟩
  obtain ⟨C, hC⟩ := hb
  have hD : (0 : ℝ) < G.deg w := Nat.cast_pos.mpr (hdeg w)
  have hδ : 0 < (c - 1) / G.deg w := div_pos (by linarith) hD
  have hgrow : ∀ n : ℕ, ∃ k, (n : ℝ) * ((c - 1) / G.deg w) ≤ roundOdometer G σ A k w := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [Nat.cast_zero, zero_mul]
      exact roundOdometer_nonneg G σ A 0 w
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, hm, hkm⟩ := hw.exists_gt (max k K)
      have hmem : w ∈ A m := hm
      have hkm' : k ≤ m := le_of_lt (lt_of_le_of_lt (le_max_left k K) hkm)
      have hKm : K ≤ m := le_of_lt (lt_of_le_of_lt (le_max_right k K) hkm)
      refine ⟨m + 1, ?_⟩
      have h1 : roundOdometer G σ A k w ≤ roundOdometer G σ A m w := roundOdometer_mono G σ A w hkm'
      have h2 : (c - 1) / G.deg w ≤ max (roundConfig G σ A m w - 1) 0 / G.deg w :=
        div_le_div_of_nonneg_right
          (le_trans (show c - 1 ≤ roundConfig G σ A m w - 1 by linarith [hK m hKm]) (le_max_left _ _)) hD.le
      have h4 : ((n + 1 : ℕ) : ℝ) * ((c - 1) / G.deg w) = (n : ℝ) * ((c - 1) / G.deg w) + (c - 1) / G.deg w := by
        push_cast
        ring
      rw [roundOdometer_succ_of_mem G σ A m hmem, h4]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ((c - 1) / G.deg w))
  obtain ⟨k, hk⟩ := hgrow n
  have h3 : C < (n : ℝ) * ((c - 1) / G.deg w) := (div_lt_iff₀ hδ).1 hn
  linarith [hC k]

/-- Solution lines 4678-4679, sequential toppling: a vertex `w` that occurs infinitely often in the toppling sequence
does not keep a mass `≥ c > 1` from some time on, since just after each of its topplings "its mass is at most `1`". -/
theorem sequence_mass_not_above [DecidableEq V] (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ)
    (v : ℕ → V) {w : V} (hw : {k | v k = w}.Infinite) (c : ℝ) (hc : 1 < c) :
    ¬ ∃ K, ∀ k, K ≤ k → c ≤ roundConfig G σ (fun j => {v j}) k w := by
  rintro ⟨K, hK⟩
  obtain ⟨m, hm, hKm⟩ := hw.exists_gt K
  have hm' : v m = w := hm
  have h1 := G.divConfig_succ_self_le hsimple σ v m (hdeg (v m))
  rw [hm'] at h1
  have h2 := hK (m + 1) (by omega)
  rw [roundConfig_singleton] at h2
  linarith

/-- Solution lines 4682-4683: in a connected graph, a set `W` that contains `x₀` and not `z` has an edge leaving it. -/
theorem exists_edge_leaving (hc : G.IsStronglyConnected) {W : Set V} {x₀ z : V} (hx₀ : x₀ ∈ W) (hz : z ∉ W) :
    ∃ x ∈ W, ∃ i, G.head x i ∉ W := by
  by_contra hcon
  have hall : ∀ x ∈ W, ∀ i, G.head x i ∈ W := fun x hx i => by
    by_contra h
    exact hcon ⟨x, hx, i, h⟩
  have key : ∀ y, Relation.ReflTransGen G.Adj x₀ y → y ∈ W := by
    intro y hr
    induction hr with
    | refl => exact hx₀
    | tail _ hab ih =>
      obtain ⟨i, rfl⟩ := hab
      exact hall _ ih i
  exact hz (key z (hc x₀ z))

/-! ### Summing over `V_*` -/

/-- A sum of nonnegative terms restricted by a condition is nonnegative. -/
theorem rnd_ite_nonneg (p : Prop) [Decidable p] {a : ℝ} (ha : 0 ≤ a) : 0 ≤ if p then 0 else a := by
  by_cases h : p
  · rw [if_pos h]
  · rw [if_neg h]
    exact ha

/-- Solution line 4684, "cancels all internal edges": on an undirected graph the differences `u(y) - u(x)` over the
edges `x ∼ y` with both ends in a finite set `T` add up to zero (the two orientations of an edge cancel). -/
theorem sum_internal_eq_zero [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (T : Finset V)
    (u : V → ℝ) :
    ∑ x ∈ T, ∑ i : Fin (G.deg x), (if G.head x i ∈ T then u (G.head x i) - u x else 0) = 0 := by
  classical
  have hrow : ∀ x, ∑ i : Fin (G.deg x), (if G.head x i ∈ T then u (G.head x i) - u x else 0) =
      ∑ y ∈ T, if G.Adj x y then u y - u x else 0 := by
    intro x
    have h1 : ∑ i : Fin (G.deg x), (if G.head x i ∈ T then u (G.head x i) - u x else 0) =
        ∑ y ∈ Finset.univ.image (G.head x), (if y ∈ T then u y - u x else 0) :=
      (Finset.sum_image (s := Finset.univ) (f := fun y => if y ∈ T then u y - u x else 0)
        (hsimple.2 x).injOn).symm
    have h2 : ∑ y ∈ Finset.univ.image (G.head x), (if y ∈ T then u y - u x else 0) =
        ∑ y ∈ (Finset.univ.image (G.head x)).filter (fun y => y ∈ T), (u y - u x) :=
      (Finset.sum_filter (fun y => y ∈ T) fun y => u y - u x).symm
    have h3 : ∑ y ∈ T, (if G.Adj x y then u y - u x else 0) = ∑ y ∈ T.filter (fun y => G.Adj x y), (u y - u x) :=
      (Finset.sum_filter (fun y => G.Adj x y) fun y => u y - u x).symm
    have h4 : (Finset.univ.image (G.head x)).filter (fun y => y ∈ T) = T.filter (fun y => G.Adj x y) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, -, hi⟩, hy⟩
        exact ⟨hy, i, hi⟩
      · rintro ⟨hy, i, hi⟩
        exact ⟨⟨i, Finset.mem_univ i, hi⟩, hy⟩
    rw [h1, h2, h3, h4]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x ∈ T, ∑ y ∈ T, (if G.Adj x y then u y - u x else 0) := ⟨_, rfl⟩
  have hswap : S = ∑ x ∈ T, ∑ y ∈ T, (if G.Adj x y then u x - u y else 0) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : G.Adj a b
    · rw [if_pos h, if_pos ((hsymm a b).1 h)]
    · rw [if_neg h, if_neg fun h' => h ((hsymm b a).1 h')]
  have hzero : (∑ x ∈ T, ∑ y ∈ T, (if G.Adj x y then u y - u x else 0)) +
      ∑ x ∈ T, ∑ y ∈ T, (if G.Adj x y then u x - u y else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h]
      ring
    · rw [if_neg h, if_neg h, add_zero]
  rw [Finset.sum_congr rfl fun x _ => hrow x, ← hS]
  rw [← hS, ← hswap] at hzero
  linarith

/-- Solution lines 4683-4692: summing `Δu` over a finite set `T` cancels all internal edges and gives
`∑_{x ∈ T} Δu(x) = ∑_{x ∈ T, y ∉ T, x ∼ y} (u(y) - u(x))`. -/
theorem sum_laplacian_eq_boundary [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (T : Finset V)
    (u : V → ℝ) :
    ∑ x ∈ T, G.laplacian u x =
      ∑ x ∈ T, ∑ i : Fin (G.deg x), (if G.head x i ∈ T then 0 else u (G.head x i) - u x) := by
  have hsplit : ∀ x, G.laplacian u x =
      ∑ i : Fin (G.deg x), (if G.head x i ∈ T then u (G.head x i) - u x else 0) +
        ∑ i : Fin (G.deg x), (if G.head x i ∈ T then 0 else u (G.head x i) - u x) := by
    intro x
    rw [← Finset.sum_add_distrib]
    show ∑ i : Fin (G.deg x), (u (G.head x i) - u x) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : G.head x i ∈ T
    · rw [if_pos hi, if_pos hi, add_zero]
    · rw [if_neg hi, if_neg hi, zero_add]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, sum_internal_eq_zero G hsimple hsymm T u,
    zero_add]

/-- Solution lines 4683-4699: let `T` be a finite set outside which the odometers are bounded, and `x'` a vertex of `T`
with an edge leaving `T`. Summing `σ_k = σ_0 + Δu_k` over `T`, the terms `u_k(y)` with `y ∉ T` are bounded and the
term `-u_k(x')` occurs, while `σ_k ≥ min {σ_0, 1}`: so the odometer of `x'` is bounded (the displayed sum does not
tend to `-∞`). -/
theorem bounded_of_boundary_edge [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ)
    (A : ℕ → Set V) (T : Finset V) (Cb : V → ℝ) (hCb : ∀ y, y ∉ T → ∀ k, roundOdometer G σ A k y ≤ Cb y) {x' : V}
    (hx' : x' ∈ T) (i : Fin (G.deg x')) (hi : G.head x' i ∉ T) : ∃ C : ℝ, ∀ k, roundOdometer G σ A k x' ≤ C := by
  refine ⟨∑ y ∈ T, σ y + ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else Cb (G.head x j)) -
    ∑ y ∈ T, min (σ y) 1, fun k => ?_⟩
  have hlow : ∑ y ∈ T, min (σ y) 1 ≤ ∑ y ∈ T, roundConfig G σ A k y :=
    Finset.sum_le_sum fun y _ => min_le_roundConfig G σ A k y
  have hsplit : ∑ y ∈ T, roundConfig G σ A k y =
      ∑ y ∈ T, σ y + ∑ y ∈ T, G.laplacian (roundOdometer G σ A k) y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hparts := sum_laplacian_eq_boundary G hsimple hsymm T (roundOdometer G σ A k)
  have hterm : ∀ x, ∀ j : Fin (G.deg x),
      (if G.head x j ∈ T then 0 else roundOdometer G σ A k (G.head x j) - roundOdometer G σ A k x) ≤
        (if G.head x j ∈ T then 0 else Cb (G.head x j)) - (if G.head x j ∈ T then 0 else roundOdometer G σ A k x) := by
    intro x j
    by_cases h : G.head x j ∈ T
    · simp only [if_pos h, sub_zero, le_refl]
    · simp only [if_neg h]
      linarith [hCb _ h k]
  have hsum : ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else roundOdometer G σ A k (G.head x j) - roundOdometer G σ A k x) ≤
      ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else Cb (G.head x j)) -
        ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else roundOdometer G σ A k x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hterm x j
  have hδ : roundOdometer G σ A k x' ≤ ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else roundOdometer G σ A k x) := by
    have h1 : (if G.head x' i ∈ T then 0 else roundOdometer G σ A k x') ≤
        ∑ j : Fin (G.deg x'), (if G.head x' j ∈ T then 0 else roundOdometer G σ A k x') :=
      Finset.single_le_sum (f := fun j : Fin (G.deg x') => if G.head x' j ∈ T then (0 : ℝ) else roundOdometer G σ A k x')
        (fun j _ => rnd_ite_nonneg _ (roundOdometer_nonneg G σ A k x')) (Finset.mem_univ i)
    have h2 : ∑ j : Fin (G.deg x'), (if G.head x' j ∈ T then 0 else roundOdometer G σ A k x') ≤
        ∑ x ∈ T, ∑ j : Fin (G.deg x), (if G.head x j ∈ T then 0 else roundOdometer G σ A k x) :=
      Finset.single_le_sum
        (f := fun x => ∑ j : Fin (G.deg x), if G.head x j ∈ T then (0 : ℝ) else roundOdometer G σ A k x)
        (fun x _ => Finset.sum_nonneg fun j _ => rnd_ite_nonneg _ (roundOdometer_nonneg G σ A k x)) hx'
    rw [if_neg hi] at h1
    exact h1.trans h2
  linarith

/-! ### Part (a) -/

/-- Solution of `x.subset-thorough` (a), lines 4669-4700: if the set `S = V_*` of vertices toppled in infinitely many
rounds is finite and not all of `V`, every odometer is bounded. The hypothesis `hmass` is the step "which contradicts
the infinitely many topplings of `w`" (lines 4678-4680), which the solution proves separately for sequential and for
parallel toppling. -/
theorem roundOdometer_bounded [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (A : ℕ → Set V) (S : Set V)
    (hS : ∀ y, y ∈ S ↔ {k | y ∈ A k}.Infinite) (hfin : S.Finite) (hne : S ≠ Set.univ)
    (hmass : ∀ w, {k | w ∈ A k}.Infinite → (∃ C : ℝ, ∀ k, roundOdometer G σ A k w ≤ C) →
      ¬ ∃ K, ∀ k, K ≤ k → (2 : ℝ) ≤ roundConfig G σ A k w)
    (x : V) : ∃ C : ℝ, ∀ k, roundOdometer G σ A k x ≤ C := by
  by_contra hx
  -- A vertex outside `S` is toppled finitely often, so its odometer is bounded: `W ⊆ V_*`.
  have hoff : ∀ y, y ∉ S → ∃ C : ℝ, ∀ k, roundOdometer G σ A k y ≤ C := fun y hy =>
    bounded_of_finite_rounds G σ A (Set.not_infinite.1 fun h => hy ((hS y).2 h))
  -- No edge joins `W` to `V_* \ W`.
  have hstep : ∀ v w, (¬ ∃ C : ℝ, ∀ k, roundOdometer G σ A k v ≤ C) → G.Adj v w → w ∈ S →
      ¬ ∃ C : ℝ, ∀ k, roundOdometer G σ A k w ≤ C := by
    intro v w hv hvw hwS hwb
    obtain ⟨C, hC⟩ := id hwb
    obtain ⟨K, hK⟩ := roundConfig_ge_of_adj_unbounded G σ A ((hsymm v w).1 hvw) hC hv 2
    exact hmass w ((hS w).1 hwS) hwb ⟨K, hK⟩
  -- There is an edge from `W` to `V \ V_*`.
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
    by_contra h
    exact hne (Set.eq_univ_of_forall fun z => by
      by_contra hz
      exact h ⟨z, hz⟩)
  have hzW : z ∉ {y | ¬ ∃ C : ℝ, ∀ k, roundOdometer G σ A k y ≤ C} := fun h => h (hoff z hz)
  obtain ⟨x', hx'W, i, hi⟩ :=
    exists_edge_leaving G hc (W := {y | ¬ ∃ C : ℝ, ∀ k, roundOdometer G σ A k y ≤ C}) hx hzW
  have hx'S : x' ∈ S := by
    by_contra h
    exact hx'W (hoff x' h)
  have hiS : G.head x' i ∉ S := fun h => hi (hstep x' _ hx'W ⟨i, rfl⟩ h)
  -- Summing over `V_*` bounds the odometer of `x'`.
  obtain ⟨T, hT⟩ : ∃ T : Finset V, ∀ y, y ∈ T ↔ y ∈ S := ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  choose! Cb hCb using hoff
  exact hx'W (bounded_of_boundary_edge G hsimple hsymm σ A T Cb
    (fun y hy k => hCb y (fun h => hy ((hT y).2 h)) k) ((hT x').2 hx'S) i fun h => hiS ((hT _).1 h))

/-- A bounded sequence of reals has a finite supremum in `[0, ∞]`. -/
theorem iSup_ofReal_lt_top {f : ℕ → ℝ} (h : ∃ C : ℝ, ∀ k, f k ≤ C) : ⨆ k, ENNReal.ofReal (f k) < ⊤ := by
  obtain ⟨C, hC⟩ := h
  exact lt_of_le_of_lt (iSup_le fun k => ENNReal.ofReal_le_ofReal (hC k)) ENNReal.ofReal_lt_top

/-- The odometer of a toppling sequence is the supremum of the odometers of the rounds of one vertex. -/
theorem divOdometerLim_eq_rounds [DecidableEq V] (σ : V → ℝ) (v : ℕ → V) (x : V) :
    G.divOdometerLim σ v x = ⨆ k, ENNReal.ofReal (roundOdometer G σ (fun j => {v j}) k x) := by
  unfold divOdometerLim
  exact iSup_congr fun _ => by rw [roundOdometer_singleton]

/-- `x.subset-thorough` (a), second claim (rounds of parallel toppling of sets of vertices): the odometer is finite. -/
theorem iSup_roundOdometer_lt_top [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (A : ℕ → Set V) (hfin : {x | {k | x ∈ A k}.Infinite}.Finite)
    (hne : {x | {k | x ∈ A k}.Infinite} ≠ Set.univ) (x : V) :
    ⨆ k, ENNReal.ofReal (roundOdometer G σ A k x) < ⊤ :=
  iSup_ofReal_lt_top (roundOdometer_bounded G hsimple hsymm hc σ A _ (fun _ => Iff.rfl) hfin hne
    (fun _ hw hb => rounds_mass_not_above G (G.one_le_deg_of_isStronglyConnected hc) σ A hw hb 2 one_lt_two) x)

/-- The vertices that occur infinitely often in `v` are those toppled in infinitely many rounds of one vertex. -/
theorem infinite_singleton_rounds_iff (v : ℕ → V) (y : V) :
    {k | v k = y}.Infinite ↔ {k | y ∈ (fun j => ({v j} : Set V)) k}.Infinite := by
  constructor
  · intro h
    exact Set.Infinite.mono (fun k (hk : v k = y) => (hk.symm : y = v k)) h
  · intro h
    exact Set.Infinite.mono (fun k (hk : y = v k) => (hk.symm : v k = y)) h

/-- The rounds of one vertex of a toppling sequence, with `V_*` finite and proper, have bounded odometers. -/
theorem sequence_bounded [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (v : ℕ → V) (hfin : {x | {k | v k = x}.Infinite}.Finite)
    (hne : {x | {k | v k = x}.Infinite} ≠ Set.univ) (x : V) :
    ∃ C : ℝ, ∀ k, roundOdometer G σ (fun j => {v j}) k x ≤ C :=
  roundOdometer_bounded G hsimple hsymm hc σ (fun j => {v j}) {x | {k | v k = x}.Infinite}
    (fun y => infinite_singleton_rounds_iff v y) hfin hne
    (fun w hw _ => sequence_mass_not_above G hsimple (G.one_le_deg_of_isStronglyConnected hc) σ v
      ((infinite_singleton_rounds_iff v w).2 hw) 2 one_lt_two) x

/-- `x.subset-thorough` (a), first claim (toppling sequences): the odometer `u_∞` is finite on `V`. -/
theorem divOdometerLim_lt_top_of_finite [DecidableEq V] [Nontrivial V] (hsimple : G.IsSimple)
    (hsymm : G.IsSymmetric) (hc : G.IsStronglyConnected) (σ : V → ℝ) (v : ℕ → V)
    (hfin : {x | {k | v k = x}.Infinite}.Finite) (hne : {x | {k | v k = x}.Infinite} ≠ Set.univ) (x : V) :
    G.divOdometerLim σ v x < ⊤ := by
  rw [divOdometerLim_eq_rounds]
  exact iSup_ofReal_lt_top (sequence_bounded G hsimple hsymm hc σ v hfin hne x)

end LaplacianGrowth.Digraph.Rounds
