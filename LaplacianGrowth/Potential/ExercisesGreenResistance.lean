import LaplacianGrowth.Walk.HitProb
import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Potential.FiniteMaximum

/-!
# Resistance and escape probability on a finite graph (exercise `x.finite-resistance-escape`)

`chapter-solutions.tex` (pin `65beea4`), solution of `x.finite-resistance-escape`, lines 2081-2107. Let `G` be a finite
connected simple graph, `g` symmetric with `Δ_y g(x, y) = |V|⁻¹ - 1{x = y}`, `R(u, v) = g(u, u) + g(v, v) - 2 g(u, v)`.

* Lines 2082-2088, `η(x) = g(x, u) - g(x, v)` has `Δη = -δ_u + δ_v` and `η(u) - η(v) = R(u, v)`: `laplacian_eta` (the
  second identity is used inside `resistance_mul_escape`).
* Line 2089, `ψ(x) = P_x{τ_u < τ_v}`: `G.hitProbIn {u, v} {u} x`, harmonic off `{u, v}` (`laplacian_hitProbIn`, from the
  library lemma `Digraph.hitProbIn_harmonic`).
* Lines 2089-2097, "`η - η(v) - R(u, v) ψ` is harmonic off `{u, v}` and vanishes at `u` and `v`; by the argument of
  `l.discreteMP`, applied to this function and its negative on the connected graph `G`, it vanishes identically":
  `eq_zero_of_harmonic_off_pair` (from `Digraph.exists_mem_outerBoundary_le`, the maximum principle on a graph).
* Lines 2098-2104, "Applying `Δ` at `u` gives `1 = R(u, v) deg(u) P_u{τ_v < τ_u^+}`": `resistance_mul_escape`, with
  two FILLs: `hitProbIn_pair_add` (`P_x{τ_u < τ_v} + P_x{τ_v < τ_u} = 1`, by the same uniqueness argument) and
  `escape_firstStep` (`deg(u) P_u{τ_v < τ_u^+} = ∑_{y∼u} P_y{τ_v < τ_u}`, the first step from `u`).
* Lines 2105-2106, "interchanging `u` and `v` (using `R(u, v) = R(v, u)`)": `escape_symm`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGreenResistance

open Digraph

variable {V : Type*}

/-- The escape probability `P_u{τ_v < τ_u^+}` of simple random walk on `G` from `u`: `τ_v` is the hitting time of `v`
and `τ_u^+ = inf {t ≥ 1 : X_t = u}` is one plus the hitting time of `u` by the path shifted by one step. -/
noncomputable def escapeProb (G : Digraph V) (u v : V) : ℝ :=
  (driverLaw {ω | hitTime ({v} : Set V) (G.walkPath u ω) <
    hitTime ({u} : Set V) (fun k => G.walkPath u ω (k + 1)) + 1}).toReal

/-! ### The Laplacian of combinations -/

theorem laplacian_lin (G : Digraph V) (a b c : ℝ) (f g : V → ℝ) (x : V) :
    G.laplacian (fun w => a * f w + b * g w + c) x = a * G.laplacian f x + b * G.laplacian g x := by
  unfold Digraph.laplacian
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Solution line 2089: `ψ(x) = P_x{τ_u < τ_v}` (here for any stopping set `Z` and target `Y ⊆ Z`) is harmonic off
`Z`. -/
theorem laplacian_hitProbIn (G : Digraph V) (Z Y : Set V) (hY : Y ⊆ Z) (x : V) (hx : x ∉ Z) :
    G.laplacian (G.hitProbIn Z Y) x = 0 := by
  rcases Nat.eq_zero_or_pos (G.deg x) with h0 | hpos
  · exact laplacian_of_deg_eq_zero G _ h0
  · have h := G.hitProbIn_harmonic Z Y hY x hx hpos
    show ∑ i : Fin (G.deg x), (G.hitProbIn Z Y (G.head x i) - G.hitProbIn Z Y x) = 0
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun i _ => by ring).trans h

/-! ### Uniqueness (solution lines 2089-2097, "by the argument of `l.discreteMP`") -/

/-- The maximum principle on the connected graph `G`, for the set `V ∖ {u, v}`: a function with `Δf ≥ 0` off
`{u, v}` that vanishes at `u` and `v` is nowhere positive. -/
theorem le_zero_of_subharmonic_off_pair [Finite V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (u v : V) (f : V → ℝ) (hh : ∀ x, x ≠ u → x ≠ v → 0 ≤ G.laplacian f x)
    (hu : f u = 0) (hv : f v = 0) (x : V) : f x ≤ 0 := by
  by_cases hxu : x = u
  · exact le_of_eq (by rw [hxu]; exact hu)
  by_cases hxv : x = v
  · exact le_of_eq (by rw [hxv]; exact hv)
  have hprop : ({y | y ≠ u ∧ y ≠ v} : Set V) ≠ Set.univ := fun h => by
    have hmem : u ∈ ({y | y ≠ u ∧ y ≠ v} : Set V) := by
      rw [h]
      exact Set.mem_univ u
    exact hmem.1 rfl
  obtain ⟨y, hy, hxy⟩ := G.exists_mem_outerBoundary_le hs hsym hc {y | y ≠ u ∧ y ≠ v} (Set.toFinite _)
    ⟨x, hxu, hxv⟩ hprop f (fun z hz => hh z hz.1 hz.2) x ⟨hxu, hxv⟩
  have hyA : y ∉ ({y | y ≠ u ∧ y ≠ v} : Set V) := hy.1
  have hy0 : f y = 0 := by
    by_cases hyu : y = u
    · rw [hyu]
      exact hu
    · have hyv : y = v := by
        by_contra hyv
        exact hyA ⟨hyu, hyv⟩
      rw [hyv]
      exact hv
  linarith

/-- Solution lines 2091-2093: a function harmonic off `{u, v}` that vanishes at `u` and `v` vanishes identically
(the maximum principle applied to the function and its negative). -/
theorem eq_zero_of_harmonic_off_pair [Finite V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (u v : V) (f : V → ℝ) (hh : ∀ x, x ≠ u → x ≠ v → G.laplacian f x = 0)
    (hu : f u = 0) (hv : f v = 0) (x : V) : f x = 0 := by
  have h1 := le_zero_of_subharmonic_off_pair G hs hsym hc u v f (fun z hzu hzv => (hh z hzu hzv).ge) hu hv x
  have h2 : -f x ≤ 0 := le_zero_of_subharmonic_off_pair G hs hsym hc u v (fun w => -f w)
    (fun z hzu hzv => le_of_eq (by rw [Digraph.fmax_lap_neg, hh z hzu hzv, neg_zero])) (by simp [hu]) (by simp [hv]) x
  linarith

/-- FILL (used at solution lines 2098-2104): `P_x{τ_u < τ_v} + P_x{τ_v < τ_u} = 1` on the finite connected graph. The
sum minus one is harmonic off `{u, v}` and vanishes at `u` and `v`, so it vanishes identically. -/
theorem hitProbIn_pair_add [Finite V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) {u v : V} (huv : u ≠ v) (x : V) :
    G.hitProbIn {u, v} {u} x + G.hitProbIn {u, v} {v} x = 1 := by
  have s1 : ({u} : Set V) ⊆ {u, v} := by simp
  have s2 : ({v} : Set V) ⊆ {u, v} := by simp
  have key : ∀ x, 1 * G.hitProbIn {u, v} {u} x + 1 * G.hitProbIn {u, v} {v} x + (-1) = 0 := by
    refine eq_zero_of_harmonic_off_pair G hs hsym hc u v
      (fun w => 1 * G.hitProbIn {u, v} {u} w + 1 * G.hitProbIn {u, v} {v} w + (-1)) ?_ ?_ ?_
    · intro z hzu hzv
      have hz : z ∉ ({u, v} : Set V) := by simp [hzu, hzv]
      rw [laplacian_lin G 1 1 (-1) (G.hitProbIn {u, v} {u}) (G.hitProbIn {u, v} {v}) z,
        laplacian_hitProbIn G {u, v} {u} s1 z hz, laplacian_hitProbIn G {u, v} {v} s2 z hz]
      ring
    · show 1 * G.hitProbIn {u, v} {u} u + 1 * G.hitProbIn {u, v} {v} u + (-1) = 0
      rw [G.hitProbIn_eq_one {u, v} {u} s1 u (Set.mem_singleton u),
        G.hitProbIn_eq_zero {u, v} {v} u (Set.mem_insert u {v}) (by simpa using huv)]
      ring
    · show 1 * G.hitProbIn {u, v} {u} v + 1 * G.hitProbIn {u, v} {v} v + (-1) = 0
      rw [G.hitProbIn_eq_zero {u, v} {u} v (by simp) (by simpa using huv.symm),
        G.hitProbIn_eq_one {u, v} {v} s2 v (Set.mem_singleton v)]
      ring
  linarith [key x]

/-! ### The first step from `u` (FILL, used at solution lines 2098-2104) -/

/-- For a path `q` and `u ≠ v`: the path `u, q_0, q_1, …` has `τ_v < τ_u^+` if and only if `q` reaches `v` before
`u` (it is at `v` at some time `n` and outside `{u, v}` before `n`). -/
theorem escape_seqCons_iff {u v : V} (huv : u ≠ v) (q : ℕ → V) :
    hitTime ({v} : Set V) (seqCons u q) < hitTime ({u} : Set V) (fun k => seqCons u q (k + 1)) + 1 ↔
      ∃ n, q n ∈ ({v} : Set V) ∧ ∀ k < n, q k ∉ ({u, v} : Set V) := by
  have e1 : hitTime ({v} : Set V) (seqCons u q) = hitTime ({v} : Set V) q + 1 :=
    hitTime_seqCons_of_not_mem {v} u q (by simpa using huv)
  have e2 : (fun k => seqCons u q (k + 1)) = q := rfl
  rw [e1, e2]
  constructor
  · intro H
    have hfin : hitTime ({v} : Set V) q ≠ ⊤ := by
      intro htop
      rw [htop] at H
      simp at H
    obtain ⟨n, hn, hneq⟩ := hitT_attain ({v} : Set V) q hfin
    refine ⟨n, hn, fun k hk hmem => ?_⟩
    rcases hmem with hku | hkv
    · have hle : hitTime ({u} : Set V) q ≤ (k : ℕ∞) := hitT_le_of_mem ({u} : Set V) q k hku
      rw [hneq] at H
      have h4 : (n : ℕ∞) + 1 < (k : ℕ∞) + 1 := lt_of_lt_of_le H (add_le_add hle le_rfl)
      have h5 : n + 1 < k + 1 := by exact_mod_cast h4
      omega
    · exact ((hitT_eq_nat_iff ({v} : Set V) q n).1 hneq).2 k hk hkv
  · rintro ⟨n, hn, hav⟩
    have ha : hitTime ({v} : Set V) q ≤ (n : ℕ∞) := hitT_le_of_mem ({v} : Set V) q n hn
    have hb : ((n + 1 : ℕ) : ℕ∞) ≤ hitTime ({u} : Set V) q := by
      refine hitT_ge_of_forall ({u} : Set V) q (n + 1) fun j hj => ?_
      by_contra hcon
      have hjn : j ≤ n := by omega
      rcases Nat.lt_or_eq_of_le hjn with hlt | heq
      · exact hav j hlt (Set.mem_insert_iff.2 (Or.inl hj))
      · rw [heq] at hj
        exact huv ((show q n = u from hj).symm.trans (show q n = v from hn))
    by_cases htop : hitTime ({u} : Set V) q = ⊤
    · have h7 : hitTime ({u} : Set V) q + 1 = ⊤ := by
        rw [htop]
        simp
      rw [h7]
      exact lt_of_le_of_lt (add_le_add ha le_rfl) (by exact_mod_cast ENat.coe_lt_top (n + 1))
    · obtain ⟨m, -, hm⟩ := hitT_attain ({u} : Set V) q htop
      rw [hm] at hb ⊢
      have hnm : n + 1 ≤ m := by exact_mod_cast hb
      have h6 : (n : ℕ∞) + 1 < (m : ℕ∞) + 1 := by exact_mod_cast (by omega : n + 1 < m + 1)
      exact lt_of_le_of_lt (add_le_add ha le_rfl) h6

/-- FILL (the first step from `u`): `deg(u) P_u{τ_v < τ_u^+} = ∑_{y∼u} P_y{τ_v < τ_u}`. -/
theorem escape_firstStep (G : Digraph V) {u v : V} (huv : u ≠ v) (hdeg : 0 < G.deg u) :
    (G.deg u : ℝ) * escapeProb G u v = ∑ i : Fin (G.deg u), G.hitProbIn {u, v} {v} (G.head u i) := by
  letI : MeasurableSpace V := ⊤
  have hm : ∀ y, MeasurableSet {ω : ℕ → ℝ |
      ∃ n, G.walkPath y ω n ∈ ({v} : Set V) ∧ ∀ k < n, G.walkPath y ω k ∉ ({u, v} : Set V)} := fun y =>
    hitP_measurableSet_of_measurableSet {u, v} {v} MeasurableSpace.measurableSet_top
      MeasurableSpace.measurableSet_top (fun ω => G.walkPath y ω) fun n => measurable_walkPath_apply G y n
  have hset : ∀ y, {ω : ℕ → ℝ | hitTime ({v} : Set V) (seqCons u (G.walkPath y ω)) <
      hitTime ({u} : Set V) (fun k => seqCons u (G.walkPath y ω) (k + 1)) + 1} =
      {ω : ℕ → ℝ | ∃ n, G.walkPath y ω n ∈ ({v} : Set V) ∧ ∀ k < n, G.walkPath y ω k ∉ ({u, v} : Set V)} :=
    fun y => Set.ext fun ω => escape_seqCons_iff huv (G.walkPath y ω)
  have hcons : ∀ y, driverLaw {ω : ℕ → ℝ | hitTime ({v} : Set V) (seqCons u (G.walkPath y ω)) <
      hitTime ({u} : Set V) (fun k => seqCons u (G.walkPath y ω) (k + 1)) + 1} =
      driverLaw {ω : ℕ → ℝ |
        ∃ n, G.walkPath y ω n ∈ ({v} : Set V) ∧ ∀ k < n, G.walkPath y ω k ∉ ({u, v} : Set V)} :=
    fun y => congrArg driverLaw (hset y)
  have hsplit := G.driverLaw_walkPath_firstStep u hdeg
    (fun p => hitTime ({v} : Set V) p < hitTime ({u} : Set V) (fun k => p (k + 1)) + 1)
    (fun y => by
      have h := hm y
      rw [← hset y] at h
      exact h)
  simp only [hcons] at hsplit
  have hdegR : (G.deg u : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
  have hreal : escapeProb G u v = ∑ i : Fin (G.deg u), (G.deg u : ℝ)⁻¹ * G.hitProbIn {u, v} {v} (G.head u i) := by
    unfold escapeProb Digraph.hitProbIn
    rw [hsplit, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro i _
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')) (measure_ne_top _ _)
  rw [hreal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_inv_cancel₀ hdegR, one_mul]

/-! ### The identities of the solution -/

/-- Solution lines 2082-2087: `η(x) = g(x, u) - g(x, v)` has `Δη = -δ_u + δ_v`, "by symmetry and the defining
equation". -/
theorem laplacian_eta [Fintype V] [DecidableEq V] (G : Digraph V) (g : V → V → ℝ) (hsymg : ∀ x y, g x y = g y x)
    (hlap : ∀ x y, G.laplacian (fun w => g x w) y = (Fintype.card V : ℝ)⁻¹ - (if x = y then 1 else 0))
    (u v x : V) :
    G.laplacian (fun w => g w u - g w v) x = -(if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  have e : (fun w => g w u - g w v) = fun w => 1 * g u w + (-1) * g v w + 0 :=
    funext fun w => by rw [hsymg w u, hsymg w v]; ring
  rw [e, laplacian_lin G 1 (-1) 0 (fun w => g u w) (fun w => g v w) x, hlap u x, hlap v x]
  ring

/-- Solution lines 2089-2104: with `ψ(x) = P_x{τ_u < τ_v}`, the function `η - η(v) - R(u, v) ψ` vanishes
identically, and applying `Δ` at `u` gives `1 = R(u, v) deg(u) P_u{τ_v < τ_u^+}`. -/
theorem resistance_mul_escape [Fintype V] [DecidableEq V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (g : V → V → ℝ) (hsymg : ∀ x y, g x y = g y x)
    (hlap : ∀ x y, G.laplacian (fun w => g x w) y = (Fintype.card V : ℝ)⁻¹ - (if x = y then 1 else 0))
    {u v : V} (huv : u ≠ v) :
    (g u u + g v v - 2 * g u v) * ((G.deg u : ℝ) * escapeProb G u v) = 1 := by
  have s1 : ({u} : Set V) ⊆ {u, v} := by simp
  have hηu : G.laplacian (fun w => g w u - g w v) u = -1 := by
    rw [laplacian_eta G g hsymg hlap u v u, if_pos rfl, if_neg (Ne.symm huv)]
    ring
  have hdeg : 0 < G.deg u := Nat.pos_of_ne_zero fun h0 => by
    rw [laplacian_of_deg_eq_zero G _ h0] at hηu
    norm_num at hηu
  -- `η - η(v) - R ψ` vanishes identically
  have key : ∀ x, 1 * (g x u - g x v) + (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} x +
      (-(g v u - g v v)) = 0 := by
    refine eq_zero_of_harmonic_off_pair G hs hsym hc u v
      (fun w => 1 * (g w u - g w v) + (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} w +
        (-(g v u - g v v))) ?_ ?_ ?_
    · intro z hzu hzv
      have hz : z ∉ ({u, v} : Set V) := by simp [hzu, hzv]
      rw [laplacian_lin G 1 (-(g u u + g v v - 2 * g u v)) (-(g v u - g v v)) (fun w => g w u - g w v)
          (G.hitProbIn {u, v} {u}) z,
        laplacian_eta G g hsymg hlap u v z, if_neg (Ne.symm hzu), if_neg (Ne.symm hzv),
        laplacian_hitProbIn G {u, v} {u} s1 z hz]
      ring
    · show 1 * (g u u - g u v) + (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} u +
        (-(g v u - g v v)) = 0
      rw [G.hitProbIn_eq_one {u, v} {u} s1 u (Set.mem_singleton u), hsymg v u]
      ring
    · show 1 * (g v u - g v v) + (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} v +
        (-(g v u - g v v)) = 0
      rw [G.hitProbIn_eq_zero {u, v} {u} v (by simp) (by simpa using huv.symm)]
      ring
  -- apply `Δ` at `u`
  have hfun : (fun w => 1 * (g w u - g w v) + (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} w +
      (-(g v u - g v v))) = fun _ => (0 : ℝ) := funext key
  have hΔ : G.laplacian (fun w => 1 * (g w u - g w v) +
      (-(g u u + g v v - 2 * g u v)) * G.hitProbIn {u, v} {u} w + (-(g v u - g v v))) u = 0 := by
    rw [hfun]
    simp [Digraph.laplacian]
  have hψ : G.laplacian (G.hitProbIn {u, v} {u}) u = -((G.deg u : ℝ) * escapeProb G u v) := by
    rw [escape_firstStep G huv hdeg]
    show ∑ i : Fin (G.deg u), (G.hitProbIn {u, v} {u} (G.head u i) - G.hitProbIn {u, v} {u} u) =
      -∑ i : Fin (G.deg u), G.hitProbIn {u, v} {v} (G.head u i)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hitProbIn_pair_add G hs hsym hc huv (G.head u i)
    rw [G.hitProbIn_eq_one {u, v} {u} s1 u (Set.mem_singleton u)]
    linarith
  rw [laplacian_lin G 1 (-(g u u + g v v - 2 * g u v)) (-(g v u - g v v)) (fun w => g w u - g w v)
    (G.hitProbIn {u, v} {u}) u, hηu, hψ] at hΔ
  linear_combination hΔ

/-- Solution lines 2105-2106: "interchanging `u` and `v` (using `R(u, v) = R(v, u)`) proves the final identity"
`deg(u) P_u{τ_v < τ_u^+} = deg(v) P_v{τ_u < τ_v^+}`. -/
theorem escape_symm [Fintype V] [DecidableEq V] (G : Digraph V) (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (g : V → V → ℝ) (hsymg : ∀ x y, g x y = g y x)
    (hlap : ∀ x y, G.laplacian (fun w => g x w) y = (Fintype.card V : ℝ)⁻¹ - (if x = y then 1 else 0))
    {u v : V} (huv : u ≠ v) :
    (G.deg u : ℝ) * escapeProb G u v = (G.deg v : ℝ) * escapeProb G v u := by
  have h1 := resistance_mul_escape G hs hsym hc g hsymg hlap huv
  have h2 := resistance_mul_escape G hs hsym hc g hsymg hlap huv.symm
  have hR : g v v + g u u - 2 * g v u = g u u + g v v - 2 * g u v := by
    rw [hsymg v u]
    ring
  rw [hR] at h2
  have hR0 : g u u + g v v - 2 * g u v ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hR0 (h1.trans h2.symm)

end LaplacianGrowth.ExercisesGreenResistance
