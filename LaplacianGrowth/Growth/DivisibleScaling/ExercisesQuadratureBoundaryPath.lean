import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc
import LaplacianGrowth.Growth.ExternalDLA.Defs

/-!
# Exercise `x.boundarypath`: the path to the origin along which the odometer increases

`chapter-divisible-zd-scaling.tex` (pin `65beea4`), lines 777-789; solution in `chapter-solutions.tex`, lines 3038-3047
(the line numbers in the docstrings below are lines of the solution unless a chapter line is named). The solution cites
Step 2 of the proof of `t.divsandcirc` (chapter lines 322-331), whose step is the library lemma `exists_adj_add_le`.

* Lines 3039-3043: from `x ∈ D_m` a nearest-neighbour path to `0` in `D_m` along which the odometer increases by at
  least `1/(2d)` at each step; it terminates since `u_∞` is bounded (`exists_increasing_path`, `pointSource_step`,
  `pointSource_bounded`).
* Line 3044: the path is simple since the odometer increases along it (`lt_of_increasing`, `injOn_of_increasing`).
* Lines 3045-3046: these paths connect every pair of sites through `0` (`reachable_of_path`, `isZdConnected_of_paths`).
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling.ExBoundaryPath

open Digraph

variable {d : ℕ}

/-- Solution lines 3039-3043 (Step 2 of the proof of `t.divsandcirc`, chapter lines 328-331): let `u` be bounded above
and suppose every `w ∈ D ∖ {0}` has a neighbour `y ∈ D` with `u(y) ≥ u(w) + 1/(2d)`. Iterating from `x ∈ D` gives a
path `x = p 0, …, p k = 0` in `D` along which `u` increases by at least `1/(2d)` at each step; the path reaches `0`,
since otherwise `u` would increase without bound along it. -/
theorem exists_increasing_path (hd : 1 ≤ d) {u : (Fin d → ℤ) → ℝ} {D : Set (Fin d → ℤ)} {M : ℝ} (hM : ∀ x, u x ≤ M)
    (hstep : ∀ w ∈ D, w ≠ 0 → ∃ y, (zd d).Adj w y ∧ y ∈ D ∧ u w + 1 / (2 * d) ≤ u y) {x : Fin d → ℤ} (hxD : x ∈ D) :
    ∃ (k : ℕ) (p : ℕ → (Fin d → ℤ)), p 0 = x ∧ p k = 0 ∧ (∀ i ≤ k, p i ∈ D) ∧
      (∀ i < k, (zd d).Adj (p i) (p (i + 1))) ∧ ∀ i < k, u (p i) + 1 / (2 * d) ≤ u (p (i + 1)) := by
  classical
  have h2d : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hstep' : ∀ w, ∃ y, w ∈ D → w ≠ 0 → (zd d).Adj w y ∧ y ∈ D ∧ u w + 1 / (2 * d) ≤ u y := by
    intro w
    by_cases h : w ∈ D ∧ w ≠ 0
    · obtain ⟨y, hy⟩ := hstep w h.1 h.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨w, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nxt hnxt using hstep'
  -- the path `p k = nxt^[k] x` from `x`
  obtain ⟨p, hp⟩ : ∃ p : ℕ → Fin d → ℤ, p = fun k => nxt^[k] x := ⟨_, rfl⟩
  have hp0 : p 0 = x := by rw [hp]; rfl
  have hpsucc : ∀ k, p (k + 1) = nxt (p k) := fun k => by rw [hp]; exact Function.iterate_succ_apply' nxt k x
  -- while it avoids `0`, the path stays in `D` and `u` increases by `1/(2d)` per step
  have ha : ∀ k, (∀ j < k, p j ≠ 0) → p k ∈ D ∧ u x + k / (2 * d) ≤ u (p k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hp0, Nat.cast_zero, zero_div, add_zero]
      exact ⟨hxD, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hkD, hku⟩ := ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
      obtain ⟨-, hD, hinc⟩ := hnxt (p k) hkD (hk k (Nat.lt_succ_self k))
      rw [hpsucc]
      refine ⟨hD, ?_⟩
      have e : ((k + 1 : ℕ) : ℝ) / (2 * d) = k / (2 * d) + 1 / (2 * d) := by
        push_cast
        ring
      rw [e]
      linarith
  -- the path reaches `0`, since `u` is bounded
  have hzero : ∃ k, p k = 0 := by
    by_contra hcon
    simp only [not_exists] at hcon
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * d * (M - u x))
    have h1 := (ha k fun j _ => hcon j).2
    have h2 := hM (p k)
    have : M - u x < k / (2 * d) := by
      rw [lt_div_iff₀ h2d]
      linarith
    linarith
  have hmin : ∀ i < Nat.find hzero, p i ≠ 0 := fun i hi => Nat.find_min hzero hi
  have hD : ∀ i ≤ Nat.find hzero, p i ∈ D := fun i hi => (ha i fun j hj => hmin j (lt_of_lt_of_le hj hi)).1
  refine ⟨Nat.find hzero, p, hp0, Nat.find_spec hzero, hD, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hpsucc]
    exact (hnxt (p i) (hD i hi.le) (hmin i hi)).1
  · rw [hpsucc]
    exact (hnxt (p i) (hD i hi.le) (hmin i hi)).2.2

/-- Solution line 3044: the odometer increases along the path, so `u(p i) < u(p j)` for `i < j ≤ k`. -/
theorem lt_of_increasing {u : (Fin d → ℤ) → ℝ} {p : ℕ → (Fin d → ℤ)} {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hinc : ∀ i < k, u (p i) + c ≤ u (p (i + 1))) : ∀ j, j ≤ k → ∀ i < j, u (p i) < u (p j) := by
  intro j
  induction j with
  | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
  | succ j ih =>
    intro hj i hi
    have hstep := hinc j (Nat.lt_of_succ_le hj)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have := ih (Nat.le_of_succ_le hj) i h
      linarith
    · rw [h]
      linarith

/-- Solution line 3044: the path is simple since the odometer increases along it. -/
theorem injOn_of_increasing {u : (Fin d → ℤ) → ℝ} {p : ℕ → (Fin d → ℤ)} {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hinc : ∀ i < k, u (p i) + c ≤ u (p (i + 1))) : ∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · have := lt_of_increasing hc hinc j hj i h
    rw [hij] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have := lt_of_increasing hc hinc i hi j h
    rw [hij] at this
    exact absurd this (lt_irrefl _)

/-- Solution lines 3045-3046: the two ends of a nearest-neighbour path in `D` are joined in the subgraph of `ℤ^d`
induced on `D`. -/
theorem reachable_of_path {D : Set (Fin d → ℤ)} {p : ℕ → (Fin d → ℤ)} {k : ℕ} (hD : ∀ i ≤ k, p i ∈ D)
    (hadj : ∀ i < k, (zd d).Adj (p i) (p (i + 1))) (a b : D) (ha : (a : Fin d → ℤ) = p 0)
    (hb : (b : Fin d → ℤ) = p k) : ((zdGraph d).induce D).Reachable a b := by
  have main : ∀ i (hi : i ≤ k), ((zdGraph d).induce D).Reachable ⟨p 0, hD 0 (Nat.zero_le k)⟩ ⟨p i, hD i hi⟩ := by
    intro i
    induction i with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have hstep : ((zdGraph d).induce D).Adj ⟨p i, hD i (Nat.le_of_succ_le hi)⟩ ⟨p (i + 1), hD (i + 1) hi⟩ :=
        hadj i (Nat.lt_of_succ_le hi)
      exact (ih (Nat.le_of_succ_le hi)).trans hstep.reachable
  obtain ⟨a, haD⟩ := a
  obtain ⟨b, hbD⟩ := b
  simp only at ha hb
  subst ha
  subst hb
  exact main k le_rfl

/-- Solution lines 3045-3046: if `0 ∈ D` and every site of `D` has a nearest-neighbour path in `D` to `0`, then `D` is
nearest-neighbour connected: the paths connect every pair of sites through `0`. -/
theorem isZdConnected_of_paths {D : Set (Fin d → ℤ)} (h0 : (0 : Fin d → ℤ) ∈ D)
    (hpath : ∀ x ∈ D, ∃ (k : ℕ) (p : ℕ → (Fin d → ℤ)), p 0 = x ∧ p k = 0 ∧ (∀ i ≤ k, p i ∈ D) ∧
      ∀ i < k, (zd d).Adj (p i) (p (i + 1))) : IsZdConnected D := by
  unfold IsZdConnected
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, h0⟩, fun w => ?_⟩
  obtain ⟨k, p, hp0, hpk, hD, hadj⟩ := hpath w.1 w.2
  exact (reachable_of_path hD hadj w ⟨0, h0⟩ hp0.symm hpk.symm).symm

/-- Solution lines 3042-3043 (`l.odom-support` (ii)): the odometer of `m δ₀` is bounded, having finite support. -/
theorem pointSource_bounded (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v) :
    ∃ M : ℝ, ∀ y, ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal ≤ M := by
  have hA : {x | 0 < ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal}.Finite :=
    ((pointSource_divStabilizes hd m).2 v hv).subset fun x hx => (ENNReal.toReal_pos_iff.1 hx).1
  obtain ⟨M, hM⟩ := (hA.image fun x => ((zd d).divOdometerLim (Pi.single 0 m) v x).toReal).bddAbove
  refine ⟨max M 0, fun y => ?_⟩
  by_cases hy : 0 < ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal
  · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · exact (not_lt.1 hy).trans (le_max_right _ _)

/-- Solution lines 3039-3041 (Step 2 of the proof of `t.divsandcirc`, chapter lines 322-328): if `w ∈ D_m ∖ {0}`, then
`Δu_∞(w) = σ_∞(w) = 1`, so a neighbour `y` of `w` maximizing `u_∞(y)` satisfies `u_∞(y) ≥ u_∞(w) + 1/(2d) > 0`, and
hence `y ∈ D_m` (`l.odom-support` (i)). -/
theorem pointSource_step (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v) :
    ∀ w ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}, w ≠ 0 →
      ∃ y, (zd d).Adj w y ∧ y ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ∧
        ((zd d).divOdometerLim (Pi.single 0 m) v w).toReal + 1 / (2 * d) ≤
          ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal := by
  intro w hw hw0
  have hw1 : (zd d).divFinal (Pi.single 0 m) v w = 1 := hw
  have hΔw : (zd d).laplacian (fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal) w = 1 := by
    simp only [Digraph.divFinal, Pi.add_apply, Pi.single_apply, if_neg hw0, zero_add] at hw1
    exact hw1
  obtain ⟨y, hadj, hy⟩ := exists_adj_add_le hd hΔw
  refine ⟨y, hadj, ?_, hy⟩
  have h1 : 0 < 1 / (2 * (d : ℝ)) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have h2 : (0 : ℝ) ≤ ((zd d).divOdometerLim (Pi.single 0 m) v w).toReal := ENNReal.toReal_nonneg
  have h3 : 0 < ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal := by linarith
  exact pointSource_divFinal_eq_one hd m hv (ENNReal.toReal_pos_iff.1 h3).1

/-- Exercise `x.boundarypath` (solution lines 3038-3047) for `σ = m δ₀` on `ℤ^d`, `d ≥ 1`, and a thorough toppling
sequence: `u_∞` is finite; every `x ∈ D_m = {σ_∞ = 1}` has a simple path `x = p 0, …, p k = 0` in `D_m` along which
`u_∞` increases by at least `1/(2d)` at each step; and `D_m` is empty or nearest-neighbour connected. -/
theorem boundarypath (hd : 1 ≤ d) (m : ℝ) {v : ℕ → (Fin d → ℤ)} (hv : IsThorough v) :
    (∀ x, (zd d).divOdometerLim (Pi.single 0 m) v x < ⊤) ∧
    (∀ x ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1},
      ∃ (k : ℕ) (p : ℕ → (Fin d → ℤ)), p 0 = x ∧ p k = 0 ∧
        (∀ i ≤ k, p i ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}) ∧
        (∀ i < k, (zd d).Adj (p i) (p (i + 1))) ∧
        (∀ i ≤ k, ∀ j ≤ k, p i = p j → i = j) ∧
        ∀ i < k, ((zd d).divOdometerLim (Pi.single 0 m) v (p i)).toReal + 1 / (2 * d) ≤
          ((zd d).divOdometerLim (Pi.single 0 m) v (p (i + 1))).toReal) ∧
    ({x | (zd d).divFinal (Pi.single 0 m) v x = 1} = ∅ ∨
      IsZdConnected {x | (zd d).divFinal (Pi.single 0 m) v x = 1}) := by
  have h1 : 0 < 1 / (2 * (d : ℝ)) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  obtain ⟨M, hM⟩ := pointSource_bounded hd m hv
  have hpath : ∀ x ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1},
      ∃ (k : ℕ) (p : ℕ → (Fin d → ℤ)), p 0 = x ∧ p k = 0 ∧
        (∀ i ≤ k, p i ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1}) ∧
        (∀ i < k, (zd d).Adj (p i) (p (i + 1))) ∧
        ∀ i < k, ((zd d).divOdometerLim (Pi.single 0 m) v (p i)).toReal + 1 / (2 * d) ≤
          ((zd d).divOdometerLim (Pi.single 0 m) v (p (i + 1))).toReal :=
    fun x hx => exists_increasing_path hd hM (pointSource_step hd m hv) hx
  refine ⟨pointSource_odometer_lt_top hd m hv, fun x hx => ?_, ?_⟩
  · obtain ⟨k, p, hp0, hpk, hD, hadj, hinc⟩ := hpath x hx
    exact ⟨k, p, hp0, hpk, hD, hadj, injOn_of_increasing (u := fun y => ((zd d).divOdometerLim (Pi.single 0 m) v y).toReal) h1 hinc,
      hinc⟩
  · -- solution lines 3045-3046: if `D_m ⊂ {0}` the conclusion is immediate; otherwise the paths connect every pair
    -- of sites through `0`
    by_cases hsub : {x | (zd d).divFinal (Pi.single 0 m) v x = 1} ⊆ {0}
    · rcases Set.subset_singleton_iff_eq.1 hsub with h | h
      · exact Or.inl h
      · rw [h]
        exact Or.inr (isZdConnected_singleton 0)
    · obtain ⟨x, hx, -⟩ := Set.not_subset.1 hsub
      obtain ⟨k, p, -, hpk, hD, -, -⟩ := hpath x hx
      have h0 : (0 : Fin d → ℤ) ∈ {x | (zd d).divFinal (Pi.single 0 m) v x = 1} := hpk ▸ hD k le_rfl
      refine Or.inr (isZdConnected_of_paths h0 fun y hy => ?_)
      obtain ⟨k', p', hp0', hpk', hD', hadj', -⟩ := hpath y hy
      exact ⟨k', p', hp0', hpk', hD', hadj'⟩

end LaplacianGrowth.DivisibleScaling.ExBoundaryPath
