import LaplacianGrowth.Divisible.FiniteVolume

/-!
# Exponential tails of `τ_s` (`x.swee.hong.lemma35`)

`chapter-solutions.tex` (pin 65beea4), solution of `x.swee.hong.lemma35`, lines 5058-5059: "These numbers are finite,
since `τ_s` has exponential tails on the finite connected graph `G`". The solution states the tail bound without proof;
FILL: from every vertex `y` there is a path to `s` of length `dist(y, s) ≤ D` (`D` the largest distance to `s`), which the
walk follows with probability at least `δ = μ^D`, `μ = 1/max deg`; so `P_y(τ_s > D + 1) ≤ 1 - δ` for every `y`, and by the
Markov property (`killedProb_add`) `P_y(τ_s > (D + 1) q + m) ≤ (1 - δ)^q`. Then `K_s(y, x) = ∑_k P_y{X_k = x, k < τ_s}`
is finite (`summable_killedProb`).

Here `A = V ∖ {s}`, `P_y{X_k = x, k < τ_s}` is `FiniteVolume.killedProb` and `P_y{k < τ_s} = ∑_x P_y{X_k = x, k < τ_s}`
is `survProb`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesVisits

open Digraph FiniteVolume

variable {V : Type*} [DecidableEq V] (G : Digraph V)

section Tail

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Fintype V]

/-- `P_y{k < τ_s} = ∑_x P_y{X_k = x, k < τ_s}`: the probability that the walk from `y` has not hit `s` by time `k`. -/
noncomputable def survProb (s : V) (k : ℕ) (y : V) : ℝ := ∑ x, killedProb G ({s}ᶜ : Set V) k y x

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Fintype V] in
theorem killedProb_nonneg (A : Set V) (k : ℕ) (y x : V) : 0 ≤ killedProb G A k y x := ENNReal.toReal_nonneg

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem survProb_nonneg (s : V) (k : ℕ) (y : V) : 0 ≤ survProb G s k y :=
  Finset.sum_nonneg fun x _ => killedProb_nonneg G _ k y x

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The walk from `s` has hit `s` at time `0`. -/
theorem survProb_sink (s : V) (k : ℕ) : survProb G s k s = 0 := by
  unfold survProb
  simp [killedProb_of_notMem_left G (show s ∉ ({s}ᶜ : Set V) by simp)]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem survProb_zero_le (s y : V) : survProb G s 0 y ≤ 1 := by
  unfold survProb
  calc ∑ x, killedProb G ({s}ᶜ : Set V) 0 y x ≤ ∑ x, (if x = y then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => by
          rw [killedProb_zero]
          by_cases h : y = x ∧ y ∈ ({s}ᶜ : Set V)
          · rw [if_pos h, if_pos h.1.symm]
          · rw [if_neg h]
            split_ifs <;> norm_num
    _ = 1 := by simp

omit [DecidableEq V] in
/-- First step: `P_y{k + 1 < τ_s} = deg(y)⁻¹ ∑_i P_{y_i}{k < τ_s}` for `y ≠ s` (`killedProb_succ`). -/
theorem survProb_succ (hdeg : ∀ v, 1 ≤ G.deg v) (s : V) (k : ℕ) {y : V} (hy : y ≠ s) :
    survProb G s (k + 1) y = (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), survProb G s k (G.head y i) := by
  have hyA : y ∈ ({s}ᶜ : Set V) := hy
  have h : ∀ x, killedProb G ({s}ᶜ : Set V) (k + 1) y x =
      (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), killedProb G ({s}ᶜ : Set V) k (G.head y i) x := fun x => by
    rw [killedProb_succ G hdeg _ k y x, if_pos hyA]
  unfold survProb
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]

theorem survProb_le_one (hdeg : ∀ v, 1 ≤ G.deg v) (s : V) : ∀ (k : ℕ) (y : V), survProb G s k y ≤ 1 := by
  intro k
  induction k with
  | zero => exact survProb_zero_le G s
  | succ k ih =>
    intro y
    by_cases hy : y = s
    · rw [hy, survProb_sink]
      norm_num
    · rw [survProb_succ G hdeg s k hy]
      have hd : (G.deg y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hdeg y; omega)
      calc (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), survProb G s k (G.head y i)
          ≤ (G.deg y : ℝ)⁻¹ * ∑ _i : Fin (G.deg y), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih _) (inv_nonneg.2 (Nat.cast_nonneg _))
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hd]

variable [Nontrivial V]

/-- FILL (lines 5058-5059): if `dist(y, s) = d ≤ k`, then `P_y{k < τ_s} ≤ 1 - μ^d`, where `μ ≤ 1/deg(v)` for every
`v`: the first step goes to a neighbour closer to `s` with probability `1/deg(y) ≥ μ` (induction on `d`). -/
theorem survProb_le_of_distTo (hc : G.IsStronglyConnected) (s : V) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ y, μ ≤ (G.deg y : ℝ)⁻¹) :
    ∀ (d : ℕ) (y : V), G.distTo s y = d → ∀ k, d ≤ k → survProb G s k y ≤ 1 - μ ^ d := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  intro d
  induction d with
  | zero =>
    intro y hy k _
    have hys : y = s := by
      by_contra h
      have := distTo_pos' G hc h
      omega
    rw [hys, survProb_sink]
    norm_num
  | succ d ih =>
    intro y hy k hk
    have hys : y ≠ s := by
      rintro rfl
      rw [G.distTo_self] at hy
      omega
    obtain ⟨i, hi⟩ := exists_head_distTo' G hc hys
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := ih (G.head y i) (by omega) k' (by omega)
    have hd1 : 1 ≤ G.deg y := hdeg y
    have hdpos : (0 : ℝ) < G.deg y := by exact_mod_cast hd1
    rw [survProb_succ G hdeg s k' hys]
    have hsum : ∑ j : Fin (G.deg y), survProb G s k' (G.head y j) ≤ (G.deg y : ℝ) - μ ^ d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, survProb G s k' (G.head y j) ≤
          ((Finset.univ.erase i).card : ℝ) := by
        calc _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => survProb_le_one G hdeg s k' _
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hd1, Nat.cast_one] at hrest
      linarith
    have hμd : μ ^ d * μ ≤ μ ^ d * (G.deg y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left (hμ y) (pow_nonneg hμ0 d)
    calc (G.deg y : ℝ)⁻¹ * ∑ j : Fin (G.deg y), survProb G s k' (G.head y j)
        ≤ (G.deg y : ℝ)⁻¹ * ((G.deg y : ℝ) - μ ^ d) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hdpos.le)
      _ = 1 - (G.deg y : ℝ)⁻¹ * μ ^ d := by rw [mul_sub, inv_mul_cancel₀ hdpos.ne']
      _ ≤ 1 - μ ^ (d + 1) := by
          rw [pow_succ]
          linarith

/-- Markov property at time `D` (`killedProb_add`): `P_y{D + j < τ_s} ≤ P_y{D < τ_s} · max_z P_z{j < τ_s}`. -/
theorem survProb_add_le (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s : V) (D j : ℕ) {M : ℝ}
    (hM : ∀ z, survProb G s j z ≤ M) (y : V) : survProb G s (D + j) y ≤ survProb G s D y * M := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  have hA : ({s}ᶜ : Set V).Finite := Set.toFinite _
  have hM0 : 0 ≤ M := (survProb_nonneg G s j s).trans (hM s)
  unfold survProb
  simp_rw [killedProb_add G hs hdeg hA D j y]
  rw [Finset.sum_comm]
  calc ∑ z ∈ hA.toFinset, ∑ v, killedProb G ({s}ᶜ : Set V) D y z * killedProb G ({s}ᶜ : Set V) j z v
      ≤ ∑ z ∈ hA.toFinset, killedProb G ({s}ᶜ : Set V) D y z * M := Finset.sum_le_sum fun z _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM z) (killedProb_nonneg G _ D y z)
    _ ≤ ∑ z, killedProb G ({s}ᶜ : Set V) D y z * M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ => mul_nonneg (killedProb_nonneg G _ D y z) hM0
    _ = (∑ z, killedProb G ({s}ᶜ : Set V) D y z) * M := by rw [Finset.sum_mul]

/-- Iterating the Markov property: if `P_y{D < τ_s} ≤ r` for every `y`, then `P_y{D q + m < τ_s} ≤ r^q`. -/
theorem survProb_tail (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s : V) {D : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hD : ∀ y, survProb G s D y ≤ r) : ∀ (q m : ℕ) (y : V), survProb G s (D * q + m) y ≤ r ^ q := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  intro q
  induction q with
  | zero =>
    intro m y
    simp only [mul_zero, zero_add, pow_zero]
    exact survProb_le_one G hdeg s m y
  | succ q ih =>
    intro m y
    rw [show D * (q + 1) + m = D + (D * q + m) by ring]
    calc survProb G s (D + (D * q + m)) y ≤ survProb G s D y * r ^ q :=
          survProb_add_le G hs hc s D _ (fun z => ih m z) y
      _ ≤ r * r ^ q := mul_le_mul_of_nonneg_right (hD y) (pow_nonneg hr0 q)
      _ = r ^ (q + 1) := by ring

/-- FILL (lines 5058-5059), "`τ_s` has exponential tails": there are `N ≥ 1` and `δ ∈ (0, 1]` with
`P_y{N q + m < τ_s} ≤ (1 - δ)^q` for all `q, m, y`. Take `D` the largest distance to `s`, `N = D + 1`, `μ = 1/max deg`,
`δ = μ^D` (`survProb_le_of_distTo`, then `survProb_tail`). -/
theorem exists_exponential_tail (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s : V) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (q m : ℕ) (y : V), survProb G s (N * q + m) y ≤ (1 - δ) ^ q := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  set Mx := Finset.univ.sup G.deg with hMx
  have hMy : ∀ y, G.deg y ≤ Mx := fun y => Finset.le_sup (f := G.deg) (Finset.mem_univ y)
  have hM1 : (1 : ℝ) ≤ Mx := by exact_mod_cast (hdeg s).trans (hMy s)
  set μ : ℝ := (Mx : ℝ)⁻¹ with hμdef
  have hμ0 : 0 < μ := inv_pos.2 (by linarith)
  have hμ1 : μ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hμ : ∀ y, μ ≤ (G.deg y : ℝ)⁻¹ := fun y =>
    inv_anti₀ (by exact_mod_cast hdeg y) (by exact_mod_cast hMy y)
  set D := Finset.univ.sup (G.distTo s) with hD
  have hDy : ∀ y, G.distTo s y ≤ D := fun y => Finset.le_sup (f := G.distTo s) (Finset.mem_univ y)
  refine ⟨D + 1, by omega, μ ^ D, pow_pos hμ0 D, pow_le_one₀ hμ0.le hμ1, ?_⟩
  have hδ1 : μ ^ D ≤ 1 := pow_le_one₀ hμ0.le hμ1
  refine survProb_tail G hs hc s (by linarith) fun y => ?_
  have h := survProb_le_of_distTo G hc s hμ0.le hμ (G.distTo s y) y rfl (D + 1) (by have := hDy y; omega)
  have h' : μ ^ D ≤ μ ^ G.distTo s y := pow_le_pow_of_le_one hμ0.le hμ1 (hDy y)
  linarith

/-- Solution lines 5058-5059, "these numbers are finite, since `τ_s` has exponential tails": the killed visit
probabilities from `y` to `x` are summable. With the tail bound (`exists_exponential_tail`) and `ρ = 1 - δ/(2N)`
(so `1 - δ ≤ ρ^N`, Bernoulli), `P_y{X_k = x, k < τ_s} ≤ P_y{k < τ_s} ≤ (1 - δ)^{⌊k/N⌋} ≤ ρ^k / ρ^N`. -/
theorem summable_killedProb (hs : G.IsSimple) (hc : G.IsStronglyConnected) (s y x : V) :
    Summable fun k : ℕ => killedProb G ({s}ᶜ : Set V) k y x := by
  obtain ⟨N, hN, δ, hδ0, hδ1, ht⟩ := exists_exponential_tail G hs hc s
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set ρ : ℝ := 1 - δ / (2 * N) with hρ
  have hq : δ / (2 * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 < δ / (2 * N) := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hbern : 1 - δ ≤ ρ ^ N := by
    have h := one_add_mul_le_pow (a := -(δ / (2 * N))) (by linarith) N
    have e : (N : ℝ) * -(δ / (2 * N)) = -(δ / 2) := by field_simp
    rw [e, show 1 + -(δ / (2 * N)) = ρ by ring] at h
    linarith
  refine Summable.of_nonneg_of_le (fun k => killedProb_nonneg G _ k y x) (fun k => ?_)
    ((summable_geometric_of_lt_one hρ0.le hρ1).div_const (ρ ^ N))
  have h1 : killedProb G ({s}ᶜ : Set V) k y x ≤ survProb G s k y :=
    Finset.single_le_sum (f := fun x => killedProb G ({s}ᶜ : Set V) k y x)
      (fun x _ => killedProb_nonneg G _ k y x) (Finset.mem_univ x)
  have h2 : survProb G s k y ≤ (1 - δ) ^ (k / N) := by
    have := ht (k / N) (k % N) y
    rwa [Nat.div_add_mod] at this
  have h3 : (1 - δ) ^ (k / N) ≤ ρ ^ (N * (k / N)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hbern _
  have h4 : ρ ^ (N * (k / N)) * ρ ^ N ≤ ρ ^ k := by
    calc ρ ^ (N * (k / N)) * ρ ^ N ≤ ρ ^ (N * (k / N)) * ρ ^ (k % N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.mod_lt k (by omega)).le)
            (pow_nonneg hρ0.le _)
      _ = ρ ^ k := by rw [← pow_add, Nat.div_add_mod]
  have h5 : ρ ^ (N * (k / N)) ≤ ρ ^ k / ρ ^ N := by
    rw [le_div_iff₀ (pow_pos hρ0 N)]
    exact h4
  linarith

end Tail

end LaplacianGrowth.ExercisesVisits
