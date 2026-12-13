import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Graph.AdjSum

/-!
# Vertices that topple end with mass one; finitely supported configurations stabilize (`l.odom-support`)

`divisible-foundations.tex` (book pin `65beea4`), lines 223-285.
-/

open Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- One step of toppling: `σ_{j+1}(x) = σ_j(x) + c_j · Δδ_{v j}(x)` with `c_j = (σ_j(v j) - 1)_+ / deg(v j)`. -/
theorem divSupp_config_succ (σ : V → ℝ) (v : ℕ → V) (j : ℕ) (x : V) :
    G.divConfig σ v (j + 1) x = G.divConfig σ v j x +
      (max (G.divConfig σ v j (v j) - 1) 0 / G.deg (v j)) * G.laplacian (Pi.single (v j) 1) x := by
  simp only [divConfig, divTopple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The Laplacian of `δ_y` is nonnegative away from `y`: `Δδ_y(x) = #{i : head x i = y} ≥ 0` for `x ≠ y`. -/
theorem divSupp_laplacian_single_ne (y x : V) (hxy : x ≠ y) : 0 ≤ G.laplacian (Pi.single y (1 : ℝ)) x := by
  rw [laplacian_apply_eq, Pi.single_eq_of_ne hxy, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases h : G.head x i = y
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

/-- At a loopless vertex, `Δδ_x(x) = -deg x`. -/
theorem divSupp_laplacian_single_self (hsimple : G.IsSimple) (x : V) :
    G.laplacian (Pi.single x (1 : ℝ)) x = -(G.deg x : ℝ) := by
  have hz : ∀ i : Fin (G.deg x), (Pi.single x (1 : ℝ) : V → ℝ) (G.head x i) = 0 :=
    fun i => Pi.single_eq_of_ne (hsimple.1 x i) _
  rw [laplacian_apply_eq]
  simp only [hz, Finset.sum_const_zero, Pi.single_eq_same]
  ring

/-- If `1 ≤ σ_j(x)` then `1 ≤ σ_{j+1}(x)`: toppling `x` leaves it at `min(σ_j x, 1) = 1`, and a toppling of another vertex
adds `c · Δδ_y(x) ≥ 0`. -/
theorem divSupp_one_le_succ (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V) (j : ℕ) (x : V)
    (h : 1 ≤ G.divConfig σ v j x) : 1 ≤ G.divConfig σ v (j + 1) x := by
  rw [divSupp_config_succ]
  have hc : 0 ≤ max (G.divConfig σ v j (v j) - 1) 0 / G.deg (v j) :=
    div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  by_cases hvx : v j = x
  · subst hvx
    have hD : (G.deg (v j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg (v j); omega)
    rw [divSupp_laplacian_single_self G hsimple, mul_neg, div_mul_cancel₀ _ hD]
    have hm : max (G.divConfig σ v j (v j) - 1) 0 = G.divConfig σ v j (v j) - 1 := max_eq_left (by linarith)
    rw [hm]
    linarith
  · have hne : x ≠ v j := Ne.symm hvx
    have := mul_nonneg hc (divSupp_laplacian_single_ne G (v j) x hne)
    linarith

/-- Once `1 ≤ σ_i(x)`, the bound `1 ≤ σ_j(x)` persists for all `j ≥ i`. -/
theorem divSupp_one_le_of_le (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V) (x : V)
    {i j : ℕ} (hij : i ≤ j) (h : 1 ≤ G.divConfig σ v i x) : 1 ≤ G.divConfig σ v j x := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact G.divSupp_one_le_succ hsimple hdeg σ v m x ih

/-- A positive odometer value at `x` comes from a time `i < k` with `v i = x` and `σ_i(x) ≥ 1` (indeed `> 1`). -/
theorem divSupp_exists_of_odometer_pos (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (x : V) (hx : 0 < G.divOdometer σ v k x) :
    ∃ i < k, v i = x ∧ 1 ≤ G.divConfig σ v i x := by
  have hsum : (∑ j ∈ Finset.range k, (max (G.divConfig σ v j (v j) - 1) 0 / G.deg (v j)) •
      (Pi.single (v j) (1 : ℝ) : V → ℝ)) x ≠ 0 := by
    unfold divOdometer at hx
    exact (ne_of_gt hx)
  rw [Finset.sum_apply] at hsum
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [Finset.mem_range] at hi
  have hvi : v i = x := by
    by_contra hvi
    apply hne
    simp [Pi.single_eq_of_ne (Ne.symm hvi)]
  refine ⟨i, hi, hvi, ?_⟩
  by_contra hlt
  apply hne
  have hm : max (G.divConfig σ v i (v i) - 1) 0 = 0 :=
    max_eq_right (by rw [hvi]; linarith [not_le.1 hlt])
  simp [hm]

/-- Book eq. `toppled-mass-one` (lines 237-245): once a vertex has emitted positive mass, its mass stays at least `1`. -/
theorem one_le_divConfig_of_divOdometer_pos (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V)
    {k j : ℕ} (hkj : k ≤ j) (x : V) (hx : 0 < G.divOdometer σ v k x) : 1 ≤ G.divConfig σ v j x := by
  obtain ⟨i, hik, -, hσi⟩ := G.divSupp_exists_of_odometer_pos σ v k x hx
  have h1 : 1 ≤ G.divConfig σ v (i + 1) x := G.divSupp_one_le_succ hsimple hdeg σ v i x hσi
  exact G.divSupp_one_le_of_le hsimple hdeg σ v x (by omega) h1

/-- `l.odom-support` (i) (lines 247-253). -/
theorem divFinal_eq_one_of_pos (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (hσ : G.DivStabilizes σ)
    (v : ℕ → V) (hv : IsThorough v) (x : V) (hx : 0 < G.divOdometerLim σ v x) : G.divFinal σ v x = 1 := by
  have hfin : ∀ y, G.divOdometerLim σ v y < ⊤ := (G.divOdometerLim_isLeast hsimple hdeg σ hσ v hv).1
  -- `u_∞(x) > 0` gives a time `k` with `u_k(x) > 0` (the odometer limit is a supremum).
  obtain ⟨k, hk⟩ : ∃ k, 0 < G.divOdometer σ v k x := by
    unfold divOdometerLim at hx
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hx
    exact ⟨k, ENNReal.ofReal_pos.1 hk⟩
  -- Lower bound: `σ_j(x) ≥ 1` for `j ≥ k`, so the limit is `≥ 1`.
  have hlow : 1 ≤ G.divFinal σ v x :=
    ge_of_tendsto (G.tendsto_divConfig σ v hfin x)
      (Filter.eventually_atTop.2 ⟨k, fun j hj => G.one_le_divConfig_of_divOdometer_pos hsimple hdeg σ v hj x hk⟩)
  -- Upper bound: the limit odometer lies in `𝓕_σ`, so `σ + Δu_∞ ≤ 1`.
  have hup : G.divFinal σ v x ≤ 1 := by
    obtain ⟨-, hle⟩ := G.toReal_divOdometerLim_mem_divF hsimple hdeg σ v hv hfin
    unfold divFinal
    exact Pi.le_def.1 hle x
  exact le_antisymm hup hlow

/-- In a simple graph, an edge `a → b` is counted once: `adj a b = 1`. -/
theorem divSupp_adj_eq_one (hsimple : G.IsSimple) {a b : V} (h : G.Adj a b) : G.adj a b = 1 := by
  obtain ⟨i, hi⟩ := h
  unfold adj
  rw [Finset.card_eq_one]
  refine ⟨i, Finset.ext fun j => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    exact hsimple.2 a (hj.trans hi.symm)
  · intro hj
    rw [hj]
    exact hi

/-- The edge counts are symmetric when the graph is symmetric. -/
theorem divSupp_adj_symm (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (a b : V) : G.adj a b = G.adj b a := by
  by_cases h : G.Adj a b
  · rw [divSupp_adj_eq_one G hsimple h, divSupp_adj_eq_one G hsimple ((hsymm a b).1 h)]
  · have h' : ¬ G.Adj b a := fun h'' => h ((hsymm a b).2 h'')
    rw [divSupp_adj_eq_zero G a b h, divSupp_adj_eq_zero G b a h']

theorem divSupp_adj_self (hsimple : G.IsSimple) (a : V) : G.adj a a = 0 :=
  divSupp_adj_eq_zero G a a (by rintro ⟨i, hi⟩; exact hsimple.1 a i hi)

/-- `∑_i (δ_w)(head y i) = adj y w`. -/
theorem divSupp_sum_single (y w : V) :
    ∑ i : Fin (G.deg y), (Pi.single w (1 : ℝ) : V → ℝ) (G.head y i) = (G.adj y w : ℝ) := by
  simp [Pi.single_apply, adj, Finset.sum_boole]

/-- `Δδ_w(y) = adj y w - [y = w] deg w`. -/
theorem divSupp_lap_single (y w : V) :
    G.laplacian (Pi.single w (1 : ℝ)) y = (G.adj y w : ℝ) - if y = w then (G.deg w : ℝ) else 0 := by
  rw [laplacian_apply_eq, ← divSupp_sum_single G y w]
  by_cases hyw : y = w
  · subst hyw
    simp
  · simp [hyw]

theorem divSupp_topple_apply (σ : V → ℝ) (w y : V) :
    G.divTopple σ w y = σ y + (max (σ w - 1) 0 / G.deg w) * G.laplacian (Pi.single w 1) y := by
  simp only [divTopple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Real arithmetic of one toppling at `w` with `a = (σ w - 1)_+`: `(σ w - a)_+ + a ≤ (σ w)_+`. -/
theorem divSupp_alg (s a : ℝ) (ha : a = max (s - 1) 0) : max (s - a) 0 + a ≤ max s 0 := by
  rcases le_total s 1 with h | h
  · have ha0 : a = 0 := by
      rw [ha]
      exact max_eq_right (by linarith)
    rw [ha0]
    simp
  · have ha1 : a = s - 1 := by
      rw [ha]
      exact max_eq_left (by linarith)
    rw [ha1]
    have h1 : s - (s - 1) = 1 := by ring
    rw [h1, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_left (by linarith : (0 : ℝ) ≤ s)]
    linarith

/-- One toppling `w` does not increase the total positive mass on a finite set `U` that contains the support of `σ`, `w`
and all in-neighbours of `w` (book Step 1). -/
theorem divSupp_topple_mass (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ)
    (U : Finset V) (w : V) (hwU : w ∈ U) (hσU : ∀ y, σ y ≠ 0 → y ∈ U) (hU : ∀ y, G.adj y w ≠ 0 → y ∈ U) :
    (∀ y, G.divTopple σ w y ≠ 0 → y ∈ U) ∧
      ∑ y ∈ U, max (G.divTopple σ w y) 0 ≤ ∑ y ∈ U, max (σ y) 0 := by
  have hD : (0 : ℝ) < G.deg w := Nat.cast_pos.mpr (by have := hdeg w; omega)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (σ w - 1) 0 / G.deg w := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have ha : c * G.deg w = max (σ w - 1) 0 := by
    rw [hc]
    exact div_mul_cancel₀ _ hD.ne'
  -- pointwise: the positive part at `y` drops by `a` at `w` and rises by at most `c · adj y w` elsewhere
  have hpt : ∀ y ∈ U, max (G.divTopple σ w y) 0 + (if y = w then c * G.deg w else 0) ≤
      max (σ y) 0 + c * (G.adj y w : ℝ) := by
    intro y _
    rcases eq_or_ne y w with hyw | hyw
    · have hL : G.laplacian (Pi.single w (1 : ℝ)) w = -(G.deg w : ℝ) := by
        rw [divSupp_lap_single, if_pos rfl, divSupp_adj_self G hsimple, Nat.cast_zero, zero_sub]
      have hτ : G.divTopple σ w w = σ w - c * G.deg w := by
        rw [divSupp_topple_apply, ← hc, hL]
        ring
      rw [hyw, if_pos rfl, hτ, divSupp_adj_self G hsimple, Nat.cast_zero, mul_zero, add_zero]
      have := divSupp_alg (σ w) (c * G.deg w) ha
      linarith
    · rw [divSupp_topple_apply, ← hc, divSupp_lap_single]
      simp only [if_neg hyw, add_zero, sub_zero]
      have ht : 0 ≤ c * (G.adj y w : ℝ) := mul_nonneg hc0 (Nat.cast_nonneg _)
      exact max_le (by linarith [le_max_left (σ y) 0]) (by linarith [le_max_right (σ y) 0])
  -- the in-neighbours of `w` carry total edge count at most `deg w` (`sum_adj_le`, by symmetry)
  have hNR : ∑ y ∈ U, (G.adj y w : ℝ) ≤ G.deg w := by
    have hN : ∑ y ∈ U, G.adj w y ≤ G.deg w := by
      have := G.sum_adj_le id Function.injective_id w U (fun _ => True)
      simpa using this
    have hsw : ∑ y ∈ U, G.adj y w = ∑ y ∈ U, G.adj w y :=
      Finset.sum_congr rfl fun y _ => divSupp_adj_symm G hsimple hsymm y w
    have hNat : ∑ y ∈ U, G.adj y w ≤ G.deg w := by
      rw [hsw]
      exact hN
    exact_mod_cast hNat
  -- support
  have hsupp : ∀ y, G.divTopple σ w y ≠ 0 → y ∈ U := by
    intro y hy
    by_contra hyU
    apply hy
    have hσ0 : σ y = 0 := by
      by_contra h
      exact hyU (hσU y h)
    have hyw : y ≠ w := fun h => hyU (by rw [h]; exact hwU)
    have hadj0 : G.adj y w = 0 := by
      by_contra h
      exact hyU (hU y h)
    rw [divSupp_topple_apply, ← hc, divSupp_lap_single, if_neg hyw, hadj0, hσ0]
    simp
  refine ⟨hsupp, ?_⟩
  have hsum : ∑ y ∈ U, (max (G.divTopple σ w y) 0 + (if y = w then c * G.deg w else 0)) ≤
      ∑ y ∈ U, (max (σ y) 0 + c * (G.adj y w : ℝ)) := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hite : ∑ y ∈ U, (if y = w then c * G.deg w else 0) = c * G.deg w := by
    simp [hwU]
  have hmul : c * ∑ y ∈ U, (G.adj y w : ℝ) ≤ c * G.deg w := mul_le_mul_of_nonneg_left hNR hc0
  linarith

/-- Step 1 of `l.odom-support` (ii) (lines 258-263): toppling keeps the support finite and never increases the total
positive mass `M = ∑ σ(v)_+`. -/
theorem divConfig_posMass_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ)
    (hσ : (Function.support σ).Finite) (v : ℕ → V) (k : ℕ) :
    (Function.support (G.divConfig σ v k)).Finite ∧
      ∑ᶠ x, max (G.divConfig σ v k x) 0 ≤ ∑ᶠ x, max (σ x) 0 := by
  induction k with
  | zero =>
    have h0 : G.divConfig σ v 0 = σ := rfl
    rw [h0]
    exact ⟨hσ, le_rfl⟩
  | succ k ih =>
    obtain ⟨hfin, hmass⟩ := ih
    obtain ⟨U, hU_def⟩ : ∃ U : Finset V, U = hfin.toFinset ∪ insert (v k) (Finset.univ.image (G.head (v k))) :=
      ⟨_, rfl⟩
    have hmemU : ∀ y, G.divConfig σ v k y ≠ 0 → y ∈ U := by
      intro y hy
      rw [hU_def]
      exact Finset.mem_union_left _ (hfin.mem_toFinset.2 (Function.mem_support.2 hy))
    have hwU : v k ∈ U := by
      rw [hU_def]
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hnbU : ∀ y, G.adj y (v k) ≠ 0 → y ∈ U := by
      intro y hy
      rw [hU_def]
      apply Finset.mem_union_right
      apply Finset.mem_insert_of_mem
      have hAdj : G.Adj y (v k) := by
        by_contra h
        exact hy (divSupp_adj_eq_zero G y (v k) h)
      obtain ⟨j, hj⟩ := (hsymm y (v k)).1 hAdj
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
    obtain ⟨hsupp, hmu⟩ :=
      G.divSupp_topple_mass hsimple hsymm hdeg (G.divConfig σ v k) U (v k) hwU hmemU hnbU
    have hstep : G.divConfig σ v (k + 1) = G.divTopple (G.divConfig σ v k) (v k) := rfl
    rw [hstep]
    have hsuppτ : Function.support (fun x => max (G.divTopple (G.divConfig σ v k) (v k) x) 0) ⊆ ↑U :=
      fun y hy => hsupp y (fun h0 => hy (by simp [h0]))
    have hsuppσ : Function.support (fun x => max (G.divConfig σ v k x) 0) ⊆ ↑U :=
      fun y hy => hmemU y (fun h0 => hy (by simp [h0]))
    refine ⟨(U.finite_toSet).subset (fun y hy => hsupp y (Function.mem_support.1 hy)), ?_⟩
    have e1 := finsum_eq_sum_of_support_subset (fun x => max (G.divTopple (G.divConfig σ v k) (v k) x) 0) hsuppτ
    have e2 := finsum_eq_sum_of_support_subset (fun x => max (G.divConfig σ v k x) 0) hsuppσ
    calc ∑ᶠ x, max (G.divTopple (G.divConfig σ v k) (v k) x) 0
        = ∑ x ∈ U, max (G.divTopple (G.divConfig σ v k) (v k) x) 0 := e1
      _ ≤ ∑ x ∈ U, max (G.divConfig σ v k x) 0 := hmu
      _ = ∑ᶠ x, max (G.divConfig σ v k x) 0 := e2.symm
      _ ≤ ∑ᶠ x, max (σ x) 0 := hmass

/-- Step 2 (lines 265-278): at most `M` vertices have emitted mass by time `k`. -/
theorem ncard_divOdometer_pos_le (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hdeg : ∀ x, 1 ≤ G.deg x)
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V) (k : ℕ) :
    {x | 0 < G.divOdometer σ v k x}.Finite ∧ ({x | 0 < G.divOdometer σ v k x}.ncard : ℝ) ≤ ∑ᶠ x, max (σ x) 0 := by
  obtain ⟨hfin, hM⟩ := G.divConfig_posMass_le hsimple hsymm hdeg σ hσ v k
  -- Vertices that have emitted by time `k` carry mass at least `1` at time `k` (item 1 with `j = k`).
  have hA : {x | 0 < G.divOdometer σ v k x} ⊆ Function.support (G.divConfig σ v k) := by
    intro x hx
    have h1 : 1 ≤ G.divConfig σ v k x :=
      G.one_le_divConfig_of_divOdometer_pos hsimple hdeg σ v le_rfl x hx
    exact Function.mem_support.2 (lt_of_lt_of_le one_pos h1).ne'
  have hAfin : {x | 0 < G.divOdometer σ v k x}.Finite := hfin.subset hA
  refine ⟨hAfin, ?_⟩
  have hsub : hAfin.toFinset ⊆ hfin.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rw [Set.Finite.mem_toFinset]
    exact hA hx
  have hsupp : Function.support (fun x => max (G.divConfig σ v k x) 0) ⊆ ↑hfin.toFinset := by
    intro y hy
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Function.mem_support.2 (fun h0 => Function.mem_support.1 hy (by simp [h0]))
  have h1 : ((hAfin.toFinset.card : ℕ) : ℝ) = ∑ x ∈ hAfin.toFinset, (1 : ℝ) := by simp
  have h2 : ∑ x ∈ hAfin.toFinset, (1 : ℝ) ≤ ∑ x ∈ hAfin.toFinset, max (G.divConfig σ v k x) 0 := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    exact le_max_of_le_left (G.one_le_divConfig_of_divOdometer_pos hsimple hdeg σ v le_rfl x hx)
  have h3 : ∑ x ∈ hAfin.toFinset, max (G.divConfig σ v k x) 0 ≤
      ∑ x ∈ hfin.toFinset, max (G.divConfig σ v k x) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => le_max_right _ _)
  have h4 : ∑ x ∈ hfin.toFinset, max (G.divConfig σ v k x) 0 = ∑ᶠ x, max (G.divConfig σ v k x) 0 :=
    (finsum_eq_sum_of_support_subset _ hsupp).symm
  rw [Set.ncard_eq_toFinset_card _ hAfin]
  calc ((hAfin.toFinset.card : ℕ) : ℝ) = ∑ x ∈ hAfin.toFinset, (1 : ℝ) := h1
    _ ≤ ∑ x ∈ hAfin.toFinset, max (G.divConfig σ v k x) 0 := h2
    _ ≤ ∑ x ∈ hfin.toFinset, max (G.divConfig σ v k x) 0 := h3
    _ = ∑ᶠ x, max (G.divConfig σ v k x) 0 := h4
    _ ≤ ∑ᶠ x, max (σ x) 0 := hM

/-- `l.odom-support` (ii) (lines 255-284): on an infinite graph a finitely supported `σ` stabilizes, and its odometer has
finite support. -/
theorem divStabilizes_of_finite_support (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Nontrivial V] [Infinite V] (σ : V → ℝ) (hσ : (Function.support σ).Finite) :
    G.DivStabilizes σ ∧ ∀ v : ℕ → V, IsThorough v → {x | 0 < G.divOdometerLim σ v x}.Finite := by
  have hdeg : ∀ x, 1 ≤ G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ᶠ x, max (σ x) 0 := ⟨_, rfl⟩
  -- Step 2 (lines 265-278): the vertices that ever emit form a finite set, since at most `M` of them have emitted by
  -- any time (`ncard_divOdometer_pos_le`).
  have hunion : ∀ v : ℕ → V, {x | ∃ k, 0 < G.divOdometer σ v k x}.Finite := by
    intro v
    by_contra hinf
    have hinf' : {x | ∃ k, 0 < G.divOdometer σ v k x}.Infinite := hinf
    obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (⌈M⌉₊ + 1)
    -- A finite subset of the union lies in a single `{u_K > 0}`, since the odometers increase.
    have hcover : ∀ T' : Finset V, (↑T' : Set V) ⊆ {x | ∃ k, 0 < G.divOdometer σ v k x} →
        ∃ K, ∀ x ∈ T', 0 < G.divOdometer σ v K x := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => intro _; exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
      | insert a T' ha ih =>
        intro hsub
        obtain ⟨K1, hK1⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
        obtain ⟨k2, hk2⟩ := hsub (Finset.mem_insert_self a T')
        refine ⟨max K1 k2, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact lt_of_lt_of_le hk2 (Pi.le_def.1 (G.divOdometer_mono σ v (le_max_right K1 k2)) x)
        · exact lt_of_lt_of_le (hK1 x hx') (Pi.le_def.1 (G.divOdometer_mono σ v (le_max_left K1 k2)) x)
    obtain ⟨K, hK⟩ := hcover T hTsub
    obtain ⟨hfinK, hbK⟩ := G.ncard_divOdometer_pos_le hsimple hsymm hdeg σ hσ v K
    have hT1 : T.card ≤ ({x | 0 < G.divOdometer σ v K x}).ncard := by
      rw [← Set.ncard_coe_finset T]
      exact Set.ncard_le_ncard (fun x hx => hK x hx) hfinK
    have hT2 : (T.card : ℝ) ≤ ({x | 0 < G.divOdometer σ v K x}).ncard := by
      exact_mod_cast hT1
    rw [hTcard] at hT2
    push_cast at hT2
    rw [← hMdef] at hbK
    have hceil : M ≤ ⌈M⌉₊ := Nat.le_ceil M
    linarith
  -- The odometer limit has finite support for every toppling sequence.
  have hfinite : ∀ v : ℕ → V, {x | 0 < G.divOdometerLim σ v x}.Finite := by
    intro v
    apply (hunion v).subset
    intro x hx
    have hx' : (0 : ℝ≥0∞) < G.divOdometerLim σ v x := hx
    unfold divOdometerLim at hx'
    obtain ⟨k, hk⟩ := lt_iSup_iff.1 hx'
    show ∃ k, 0 < G.divOdometer σ v k x
    exact ⟨k, ENNReal.ofReal_pos.1 hk⟩
  have hv0 : ∃ v : ℕ → V, IsThorough v := by
    haveI : Countable V := countable_of_isStronglyConnected G hc
    exact exists_isThorough (V := V)
  obtain ⟨v, hv⟩ := hv0
  refine ⟨?_, fun v' _ => hfinite v'⟩
  -- Step 3 (lines 280-284): by `l.dichot-odometer` the odometer is finite everywhere or infinite everywhere; infinite
  -- everywhere would make the finite set of Step 2 all of the infinite `V`.
  rcases G.divOdometerLim_lt_top_or_eq_top hsimple hsymm hc hdeg σ v hv with h | h
  · exact ⟨v, hv, h⟩
  · exfalso
    have hsub : (Set.univ : Set V) ⊆ {x | ∃ k, 0 < G.divOdometer σ v k x} := by
      intro x _
      show ∃ k, 0 < G.divOdometer σ v k x
      have hx' : (0 : ℝ≥0∞) < G.divOdometerLim σ v x := by
        rw [h x]
        exact ENNReal.zero_lt_top
      unfold divOdometerLim at hx'
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 hx'
      exact ⟨k, ENNReal.ofReal_pos.1 hk⟩
    exact (Set.infinite_univ (α := V)) ((hunion v).subset hsub)

end LaplacianGrowth.Digraph
