import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Potential.GreenAsymptotics
import LaplacianGrowth.Potential.ReflectionCouplingProof
import LaplacianGrowth.Continuum.BallPotential

/-! # Paths from their steps and the reflection across `Π` (for `l.boxshells`)

Part of `LaplacianGrowth.Growth.IDLA.BoxShells` (split along its sections; the main results are in that module). -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.IDLA

open LaplacianGrowth BallExit

variable {d : ℕ}

/-! ### Paths from their steps -/

/-- The lattice path of length `n` from `y` whose steps are the out-edges `t` of `zd d` (the path stays at its endpoint
after time `n`). -/
def pathOfSteps (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) : ℕ → Fin d → ℤ
  | 0 => y
  | j + 1 => if h : j < n then (zd d).head (pathOfSteps y t j) (t ⟨j, h⟩) else pathOfSteps y t j

/-- The first `n` steps of simple random walk driven by `ω` (out-edge indices of `zd d`). -/
noncomputable def walkSteps (hd : 1 ≤ d) (n : ℕ) (ω : ℕ → ℝ) : Fin n → Fin (2 * d) := fun j => idx hd (ω j)

theorem pathOfSteps_zero (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) : pathOfSteps y t 0 = y := rfl

theorem pathOfSteps_succ (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) {j : ℕ} (h : j < n) :
    pathOfSteps y t (j + 1) = (zd d).head (pathOfSteps y t j) (t ⟨j, h⟩) := by
  simp [pathOfSteps, h]

theorem pathOfSteps_succ_of_le (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) {j : ℕ} (h : n ≤ j) :
    pathOfSteps y t (j + 1) = pathOfSteps y t j := by
  simp [pathOfSteps, not_lt.2 h]

/-- The path stays at its endpoint after time `n`. -/
theorem pathOfSteps_of_le (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) {j : ℕ} (h : n ≤ j) :
    pathOfSteps y t j = pathOfSteps y t n := by
  induction j with
  | zero => obtain rfl : n = 0 := Nat.le_zero.1 h; rfl
  | succ j ih =>
    rcases Nat.lt_or_ge n (j + 1) with h' | h'
    · rw [pathOfSteps_succ_of_le y t (by omega), ih (by omega)]
    · obtain rfl : n = j + 1 := by omega
      rfl

/-- Up to time `n`, the walk driven by `ω` is the path of its first `n` steps. -/
theorem walkPath_eq_pathOfSteps (hd : 1 ≤ d) (y : Fin d → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    ∀ j ≤ n, (zd d).walkPath y ω j = pathOfSteps y (walkSteps hd n ω) j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [walkPath_succ_zd hd, ih (by omega), pathOfSteps_succ y _ (by omega)]
    rfl

theorem measurableSet_walkSteps_eq (hd : 1 ≤ d) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    MeasurableSet {ω : ℕ → ℝ | walkSteps hd n ω = t} := by
  have : {ω : ℕ → ℝ | walkSteps hd n ω = t} = ⋂ j : Fin n, (fun ω : ℕ → ℝ => ω j) ⁻¹' {u | idx hd u = t j} := by
    ext ω
    simp [walkSteps, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (measurableSet_idx hd (t j))

/-- Each path of length `n` has probability `(2d)^{-n}` (65beea4 lines 482-483). -/
theorem driverLaw_walkSteps_eq (hd : 1 ≤ d) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    driverLaw {ω | walkSteps hd n ω = t} = (2 * d : ℝ≥0∞)⁻¹ ^ n := by
  have hset : {ω : ℕ → ℝ | walkSteps hd n ω = t} =
      Set.pi (↑(Finset.range n)) (fun j => if h : j < n then {u | idx hd u = t ⟨j, h⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, funext_iff, walkSteps]
    constructor
    · intro h j hj
      rw [dif_pos hj]
      exact h ⟨j, hj⟩
    · intro h j
      have := h j j.isLt
      rw [dif_pos j.isLt] at this
      exact this
  rw [hset, driverLaw, Measure.infinitePi_pi]
  · rw [Finset.prod_congr rfl (g := fun _ => (2 * d : ℝ≥0∞)⁻¹)]
    · simp
    · intro j hj
      rw [dif_pos (Finset.mem_range.1 hj)]
      exact stepLaw_idx hd _
  · intro j _
    split_ifs
    · exact measurableSet_idx hd _
    · exact MeasurableSet.univ

/-- An event of the first `n` steps has probability the number of its paths times `(2d)^{-n}`. -/
theorem driverLaw_walkSteps_mem (hd : 1 ≤ d) {n : ℕ} (S : Finset (Fin n → Fin (2 * d))) :
    driverLaw {ω | walkSteps hd n ω ∈ S} = S.card * (2 * d : ℝ≥0∞)⁻¹ ^ n := by
  have : {ω | walkSteps hd n ω ∈ S} = ⋃ t ∈ S, {ω | walkSteps hd n ω = t} := by
    ext ω
    simp
  rw [this, measure_biUnion_finset]
  · simp [driverLaw_walkSteps_eq hd]
  · intro t _ t' _ hne
    exact Set.disjoint_left.2 fun ω h h' => hne ((Set.mem_setOf_eq ▸ h).symm.trans h')
  · intro t _
    exact measurableSet_walkSteps_eq hd t

/-- An event `E` of the path that depends only on its first `n + 1` positions has probability the number of paths of
length `n` in `E` times `(2d)^{-n}` (65beea4 lines 482-483: "each path of length `k` has probability
`(2d)^{-k}`"); `S` is the set of these paths. -/
theorem driverLaw_walk_event (hd : 1 ≤ d) (y : Fin d → ℤ) (n : ℕ) (E : (ℕ → Fin d → ℤ) → Prop)
    (hE : ∀ p p' : ℕ → Fin d → ℤ, (∀ j ≤ n, p j = p' j) → (E p ↔ E p')) (S : Finset (Fin n → Fin (2 * d)))
    (hS : ∀ t, t ∈ S ↔ E (pathOfSteps y t)) :
    driverLaw {ω | E ((zd d).walkPath y ω)} = S.card * (2 * d : ℝ≥0∞)⁻¹ ^ n := by
  rw [← driverLaw_walkSteps_mem hd]
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, hS]
  exact hE _ _ (walkPath_eq_pathOfSteps hd y ω n)

/-! ### Reflection across `Π` -/

/-- The hyperplane `Π = {x ∈ ℤ^d : x_i = 0}` (65beea4 line 444, with `i` the first coordinate). -/
abbrev hyperplane (i : Fin d) : Set (Fin d → ℤ) := {x | x i = 0}

/-- The reflection across `Π`: the coordinate `x_i` changes sign. -/
def reflectPi (i : Fin d) (x : Fin d → ℤ) : Fin d → ℤ := fun j => if j = i then -x j else x j

/-- The index `d + i` of the step `-𝐞_i` of `zd d`. -/
def negStep (i : Fin d) : Fin (2 * d) := ⟨d + i.val, by have := i.isLt; omega⟩

/-- The reflection of the steps across `Π`: the steps `+𝐞_i` (index `i`) and `-𝐞_i` (index `d + i`) are exchanged. -/
def swapStep (i : Fin d) : Equiv.Perm (Fin (2 * d)) :=
  Equiv.swap ⟨i.val, by have := i.isLt; omega⟩ (negStep i)

/-- The coordinates of a neighbour: the step `k < d` adds `𝐞_k`, the step `k ≥ d` subtracts `𝐞_{k-d}`. -/
theorem head_apply (x : Fin d → ℤ) (k : Fin (2 * d)) (j : Fin d) :
    (zd d).head x k j = x j + (if j.val = k.val then 1 else 0) - (if j.val + d = k.val then 1 else 0) := by
  obtain ⟨k, hk⟩ := k
  have hj := j.isLt
  by_cases h : k < d
  · refine (congrFun (zdAux_head_lt x k hk h) j).trans ?_
    simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · refine (congrFun (zdAux_head_ge x k hk h) j).trans ?_
    simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega

theorem head_negStep (i : Fin d) (x : Fin d → ℤ) : (zd d).head x (negStep i) = x - Pi.single i 1 := by
  funext j
  have := j.isLt
  rw [head_apply]
  simp only [negStep, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> omega

theorem swapStep_val (i : Fin d) (k : Fin (2 * d)) :
    (swapStep i k).val = if k.val = i.val then d + i.val else if k.val = d + i.val then i.val else k.val := by
  simp only [swapStep, negStep, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

/-- Reflecting a step across `Π` reflects its endpoint. -/
theorem head_reflectPi (i : Fin d) (x : Fin d → ℤ) (k : Fin (2 * d)) :
    (zd d).head (reflectPi i x) (swapStep i k) = reflectPi i ((zd d).head x k) := by
  funext j
  have hj := j.isLt
  have hi := i.isLt
  have hk := k.isLt
  rw [head_apply, swapStep_val]
  simp only [reflectPi, Fin.ext_iff]
  rw [head_apply]
  split_ifs <;> omega

theorem reflectPi_of_mem (i : Fin d) {x : Fin d → ℤ} (hx : x ∈ hyperplane i) : reflectPi i x = x := by
  funext j
  simp only [reflectPi]
  split_ifs with h
  · subst h
    simp only [Set.mem_setOf_eq] at hx
    rw [hx, neg_zero]
  · rfl

theorem reflectPi_single (i : Fin d) : reflectPi i (Pi.single i 1) = -Pi.single i 1 := by
  funext j
  simp only [reflectPi, Pi.neg_apply]
  split_ifs with h
  · rfl
  · simp [h]

theorem reflectPi_neg_single (i : Fin d) : reflectPi i (-Pi.single i 1) = Pi.single i 1 := by
  funext j
  simp only [reflectPi, Pi.neg_apply]
  split_ifs with h
  · rw [neg_neg]
  · simp [h]

/-- Reflect across `Π` the part of the path after its first visit to `Π` (65beea4 lines 477-478): the steps at the
times `j ≥ τ_Π` are reflected. -/
noncomputable def reflectAfterHit (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    Fin n → Fin (2 * d) :=
  fun j => if ((j : ℕ) : ℕ∞) < Digraph.hitTime (hyperplane i) (pathOfSteps y t) then t j else swapStep i (t j)

theorem reflectAfterHit_apply (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) (j : Fin n) :
    reflectAfterHit i y t j =
      if ((j : ℕ) : ℕ∞) < Digraph.hitTime (hyperplane i) (pathOfSteps y t) then t j else swapStep i (t j) := rfl

/-- Up to the first visit to `Π`, the reflected path is the path. -/
theorem pathOfSteps_reflectAfterHit_of_le (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) (j : ℕ)
    (hj : (j : ℕ∞) ≤ Digraph.hitTime (hyperplane i) (pathOfSteps y t)) :
    pathOfSteps y (reflectAfterHit i y t) j = pathOfSteps y t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt : (j : ℕ∞) < Digraph.hitTime (hyperplane i) (pathOfSteps y t) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [pathOfSteps_succ _ _ hjn, pathOfSteps_succ _ _ hjn, ih hlt.le, reflectAfterHit_apply, if_pos hlt]
    · rw [pathOfSteps_succ_of_le _ _ hjn, pathOfSteps_succ_of_le _ _ hjn, ih hlt.le]

/-- After the first visit to `Π`, the reflected path is the reflection of the path. -/
theorem pathOfSteps_reflectAfterHit_of_ge (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) (j : ℕ)
    (hj : Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≤ j) :
    pathOfSteps y (reflectAfterHit i y t) j = reflectPi i (pathOfSteps y t j) := by
  induction j with
  | zero =>
    have h0 : Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ((0 : ℕ) : ℕ∞) :=
      le_antisymm hj zero_le
    rw [pathOfSteps_reflectAfterHit_of_le i y t 0 (le_of_eq h0.symm),
      reflectPi_of_mem i ((Digraph.hitT_eq_nat_iff _ _ 0).1 h0).1]
  | succ j ih =>
    by_cases hTj : Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ((j + 1 : ℕ) : ℕ∞)
    · rw [pathOfSteps_reflectAfterHit_of_le i y t (j + 1) (le_of_eq hTj.symm),
        reflectPi_of_mem i ((Digraph.hitT_eq_nat_iff _ _ _).1 hTj).1]
    · have hTj' : Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≤ j := by
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) hj)
        rw [← hm] at hj hTj ⊢
        have h1 : m ≤ j + 1 := by exact_mod_cast hj
        have h2 : m ≠ j + 1 := fun h => hTj (by rw [h])
        exact_mod_cast (show m ≤ j by omega)
      have hnlt : ¬ ((j : ℕ) : ℕ∞) < Digraph.hitTime (hyperplane i) (pathOfSteps y t) := not_lt.2 hTj'
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [pathOfSteps_succ _ _ hjn, pathOfSteps_succ _ _ hjn, ih hTj', reflectAfterHit_apply, if_neg hnlt,
          head_reflectPi]
      · rw [pathOfSteps_succ_of_le _ _ hjn, pathOfSteps_succ_of_le _ _ hjn, ih hTj']

/-- The reflected path first visits `Π` at the same time as the path. -/
theorem hitTime_reflectAfterHit (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    Digraph.hitTime (hyperplane i) (pathOfSteps y (reflectAfterHit i y t)) =
      Digraph.hitTime (hyperplane i) (pathOfSteps y t) := by
  by_cases hT : Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ⊤
  · have : reflectAfterHit i y t = t := by
      funext j
      rw [reflectAfterHit_apply, if_pos (by rw [hT]; exact ENat.coe_lt_top _)]
    rw [this]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hT
    have hm' := (Digraph.hitT_eq_nat_iff _ _ m).1 hm.symm
    rw [← hm, Digraph.hitT_eq_nat_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [pathOfSteps_reflectAfterHit_of_le i y t m hm.le]
      exact hm'.1
    · rw [pathOfSteps_reflectAfterHit_of_le i y t j (by rw [← hm]; exact_mod_cast hj.le)]
      exact hm'.2 j hj

/-- Reflecting twice gives back the path: `reflectAfterHit` is a bijection. -/
theorem reflectAfterHit_involutive (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    reflectAfterHit i y (reflectAfterHit i y t) = t := by
  funext j
  rw [reflectAfterHit_apply, hitTime_reflectAfterHit, reflectAfterHit_apply]
  split_ifs
  · rfl
  · exact Equiv.swap_apply_self _ _ _

/-- A path of length `n` that visits `Π` does so by time `n`. -/
theorem hitTime_le_of_ne_top (i : Fin d) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d))
    (h : Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≠ ⊤) :
    Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≤ n := by
  obtain ⟨m, hm, -⟩ := Digraph.hitT_attain _ _ h
  rcases le_total m n with hmn | hmn
  · exact (Digraph.hitT_le_of_mem _ _ m hm).trans (by exact_mod_cast hmn)
  · rw [pathOfSteps_of_le y t hmn] at hm
    exact Digraph.hitT_le_of_mem _ _ n hm

theorem head_apply_ge (x : Fin d → ℤ) (k : Fin (2 * d)) (i : Fin d) : x i - 1 ≤ (zd d).head x k i := by
  rw [head_apply]
  split_ifs <;> omega

/-- A path from `y` with `y_i ≥ 1` that has not visited `Π` stays in `{x_i ≥ 1}`: each step changes `x_i` by at
most one. -/
theorem pathOfSteps_coord_pos (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) {n : ℕ} (t : Fin n → Fin (2 * d)) :
    ∀ j, (∀ j' ≤ j, pathOfSteps y t j' i ≠ 0) → 1 ≤ pathOfSteps y t j i := by
  intro j
  induction j with
  | zero => intro _; exact hy
  | succ j ih =>
    intro h
    have h1 := ih fun j' hj' => h j' (by omega)
    have h2 : pathOfSteps y t j i - 1 ≤ pathOfSteps y t (j + 1) i := by
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [pathOfSteps_succ _ _ hjn]
        exact head_apply_ge _ _ _
      · rw [pathOfSteps_succ_of_le _ _ hjn]
        omega
    have h3 := h (j + 1) le_rfl
    omega

open Classical in
/-- The reflection bijection (65beea4 lines 477-480): the paths of length `n` from `y` to `𝐞_i` that visit `Π` are as
many as the paths of length `n` from `y` to `-𝐞_i`. -/
theorem card_visit_eq (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) (n : ℕ) :
    (Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = Pi.single i 1 ∧
        Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≠ ⊤).card =
      (Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = -Pi.single i 1).card := by
  refine Finset.card_nbij' (reflectAfterHit i y) (reflectAfterHit i y) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    rw [pathOfSteps_reflectAfterHit_of_ge i y t n (hitTime_le_of_ne_top i y t ht.2), ht.1, reflectPi_single]
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    have hT : Digraph.hitTime (hyperplane i) (pathOfSteps y t) ≠ ⊤ := by
      intro hT
      have := pathOfSteps_coord_pos i hy t n fun j' _ => (IDLA.Trenches.hitTime_eq_top_iff _ _).1 hT j'
      rw [ht] at this
      simp at this
    refine ⟨?_, by rwa [hitTime_reflectAfterHit]⟩
    rw [pathOfSteps_reflectAfterHit_of_ge i y t n (hitTime_le_of_ne_top i y t hT), ht, reflectPi_neg_single]
  · intro t _
    exact reflectAfterHit_involutive i y t
  · intro t _
    exact reflectAfterHit_involutive i y t

/-- The first `n` steps of a path of length `n + 1` give the same positions up to time `n`. -/
theorem pathOfSteps_init (y : Fin d → ℤ) {n : ℕ} (t : Fin (n + 1) → Fin (2 * d)) :
    ∀ j ≤ n, pathOfSteps y (Fin.init t) j = pathOfSteps y t j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [pathOfSteps_succ _ _ (by omega : j < n), pathOfSteps_succ _ _ (by omega : j < n + 1), ih (by omega)]
    rfl

theorem pathOfSteps_last (y : Fin d → ℤ) {n : ℕ} (t : Fin (n + 1) → Fin (2 * d)) :
    pathOfSteps y t (n + 1) = (zd d).head (pathOfSteps y (Fin.init t) n) (t (Fin.last n)) := by
  rw [pathOfSteps_succ _ _ (Nat.lt_succ_self n), pathOfSteps_init y t n le_rfl]
  rfl

/-- A step from `x` with `x_i ≥ 1` to `0` is the step `-𝐞_i` from `𝐞_i`. -/
theorem head_eq_zero (i : Fin d) {x : Fin d → ℤ} {k : Fin (2 * d)} (h : (zd d).head x k = 0) (hx : 1 ≤ x i) :
    x = Pi.single i 1 ∧ k = negStep i := by
  have hi := i.isLt
  have hk : k = negStep i := by
    have := congrFun h i
    rw [head_apply] at this
    simp only [Pi.zero_apply] at this
    apply Fin.ext
    simp only [negStep]
    split_ifs at this <;> omega
  refine ⟨?_, hk⟩
  funext j
  have hj := j.isLt
  have := congrFun h j
  rw [head_apply, hk] at this
  simp only [negStep, Pi.zero_apply, Pi.single_apply, Fin.ext_iff] at this ⊢
  split_ifs at this ⊢ <;> omega

open Classical in
/-- The paths that first hit `Π` at `0` at time `n + 1` are the paths of length `n` from `y` to `𝐞_i` that do not visit
`Π`, followed by the step to `0` (65beea4 lines 480-482). -/
theorem card_firstHit_eq (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) (n : ℕ) :
    (Finset.univ.filter fun t : Fin (n + 1) → Fin (2 * d) =>
        Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ((n + 1 : ℕ) : ℕ∞) ∧ pathOfSteps y t (n + 1) = 0).card =
      (Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = Pi.single i 1 ∧
        Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ⊤).card := by
  have key : ∀ t : Fin (n + 1) → Fin (2 * d),
      Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ((n + 1 : ℕ) : ℕ∞) → pathOfSteps y t (n + 1) = 0 →
        (∀ j ≤ n, pathOfSteps y (Fin.init t) j ∉ hyperplane i) ∧
          pathOfSteps y (Fin.init t) n = Pi.single i 1 ∧ t (Fin.last n) = negStep i := by
    intro t hT h0
    have hT' := (Digraph.hitT_eq_nat_iff _ _ _).1 hT
    have hoff : ∀ j ≤ n, pathOfSteps y (Fin.init t) j ∉ hyperplane i := fun j hj => by
      rw [pathOfSteps_init y t j hj]
      exact hT'.2 j (by omega)
    have hpos := pathOfSteps_coord_pos i hy (Fin.init t) n hoff
    rw [pathOfSteps_last] at h0
    exact ⟨hoff, head_eq_zero i h0 hpos⟩
  refine Finset.card_nbij' Fin.init (fun t => Fin.snoc t (negStep i)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    obtain ⟨hoff, he, -⟩ := key t ht.1 ht.2
    refine ⟨he, (IDLA.Trenches.hitTime_eq_top_iff _ _).2 fun j => ?_⟩
    rcases le_total j n with hjn | hjn
    · exact hoff j hjn
    · rw [pathOfSteps_of_le y _ hjn]
      exact hoff n le_rfl
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    obtain ⟨he, hT⟩ := ht
    have hinit : Fin.init (Fin.snoc t (negStep i) : Fin (n + 1) → Fin (2 * d)) = t := Fin.init_snoc _ _
    have hlast : pathOfSteps y (Fin.snoc t (negStep i) : Fin (n + 1) → Fin (2 * d)) (n + 1) = 0 := by
      rw [pathOfSteps_last, hinit, he, Fin.snoc_last, head_negStep, sub_self]
    refine ⟨(Digraph.hitT_eq_nat_iff _ _ _).2 ⟨?_, fun j hj => ?_⟩, hlast⟩
    · rw [hlast]
      rfl
    · rw [← pathOfSteps_init y _ j (by omega), hinit]
      exact (IDLA.Trenches.hitTime_eq_top_iff _ _).1 hT j
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
    obtain ⟨-, -, hlast⟩ := key t ht.1 ht.2
    show Fin.snoc (Fin.init t) (negStep i) = t
    rw [← hlast]
    exact Fin.snoc_init_self t
  · intro t _
    exact Fin.init_snoc _ _

open Classical in
/-- `P_y{τ_Π = n + 1, X_{τ_Π} = 0} = (1/2d) (P_y{X_n = 𝐞_i} - P_y{X_n = -𝐞_i})` (65beea4 lines 477-488). -/
theorem hitAt_succ (hd : 1 ≤ d) (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) (n : ℕ) :
    (driverLaw {ω | Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) = ((n + 1 : ℕ) : ℕ∞) ∧
        (zd d).walkPath y ω (n + 1) = 0}).toReal =
      (1 / (2 * d : ℝ)) * (GreenAsymptotics.walkProb d n y (Pi.single i 1) -
        GreenAsymptotics.walkProb d n y (-Pi.single i 1)) := by
  have hE1 : ∀ p p' : ℕ → Fin d → ℤ, (∀ j ≤ n + 1, p j = p' j) →
      ((Digraph.hitTime (hyperplane i) p = ((n + 1 : ℕ) : ℕ∞) ∧ p (n + 1) = 0) ↔
        (Digraph.hitTime (hyperplane i) p' = ((n + 1 : ℕ) : ℕ∞) ∧ p' (n + 1) = 0)) := by
    intro p p' h
    rw [Digraph.hitT_eq_nat_iff, Digraph.hitT_eq_nat_iff, h (n + 1) le_rfl]
    have : ∀ j < n + 1, (p j ∉ hyperplane i ↔ p' j ∉ hyperplane i) := fun j hj => by rw [h j hj.le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun j hj => (this j hj).1 (h2 j hj)⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun j hj => (this j hj).2 (h2 j hj)⟩, h3⟩
  have hE2 : ∀ x : Fin d → ℤ, ∀ p p' : ℕ → Fin d → ℤ, (∀ j ≤ n, p j = p' j) → (p n = x ↔ p' n = x) :=
    fun x p p' h => by rw [h n le_rfl]
  have h1 := driverLaw_walk_event hd y (n + 1) _ hE1 (Finset.univ.filter fun t : Fin (n + 1) → Fin (2 * d) =>
    Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ((n + 1 : ℕ) : ℕ∞) ∧ pathOfSteps y t (n + 1) = 0)
    (fun t => by simp)
  have h2 := driverLaw_walk_event hd y n _ (hE2 (Pi.single i 1))
    (Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = Pi.single i 1) (fun t => by simp)
  have h3 := driverLaw_walk_event hd y n _ (hE2 (-Pi.single i 1))
    (Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = -Pi.single i 1) (fun t => by simp)
  beta_reduce at h1 h2 h3
  unfold GreenAsymptotics.walkProb
  rw [h1, h2, h3, card_firstHit_eq i hy n]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun t : Fin n → Fin (2 * d) => pathOfSteps y t n = Pi.single i 1)
    (fun t => Digraph.hitTime (hyperplane i) (pathOfSteps y t) = ⊤)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hv := card_visit_eq i hy n
  simp only [ne_eq] at hv
  rw [hv] at hsplit
  rw [← hsplit]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  push_cast
  ring

/-- The symmetry `x ↦ -x` of the walk (65beea4 lines 489-490), with its translation invariance:
`P_y{X_k = x} = P_0{X_k = y - x}`. -/
theorem walkProb_reflect (hd : 1 ≤ d) (k : ℕ) (y x : Fin d → ℤ) :
    GreenAsymptotics.walkProb d k y x = GreenAsymptotics.walkProb d k 0 (y - x) := by
  have htr : GreenAsymptotics.walkProb d k y x = GreenAsymptotics.walkProb d k 0 (x - y) := by
    unfold GreenAsymptotics.walkProb
    congr 2
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [PolynomialGrowth.walkPath_start_add hd y ω k]
    constructor <;> intro h
    · rw [← h]
      abel
    · rw [h]
      abel
  have hneg := GreenAsymptotics.walkProb_symm d (by omega)
    (GreenAsymptotics.isLatticeSymm_symmFun 1 (fun _ => -1) (fun _ => Or.inr rfl)) k 0 (x - y)
  have hs : ∀ v : Fin d → ℤ, GreenAsymptotics.symmFun 1 (fun _ => -1) v = -v := fun v => by
    funext l
    simp [GreenAsymptotics.symmFun]
  rw [hs, hs, neg_zero, neg_sub] at hneg
  rw [htr, hneg]

theorem measurableSet_hitAt (i : Fin d) (y : Fin d → ℤ) (k : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) = ((k + 1 : ℕ) : ℕ∞) ∧
      (zd d).walkPath y ω (k + 1) = 0} :=
  (((Digraph.measurable_hitTime (hyperplane i)).comp (Digraph.measurable_walkPath (zd d) y))
    (measurableSet_singleton _)).inter
      ((Digraph.measurable_walkPath_apply (zd d) y (k + 1)) (measurableSet_singleton 0))

/-- `P_y{τ_Π ≤ t + 1, X_{τ_Π} = 0} = 𝒢_t(y - 𝐞_i) - 𝒢_t(y + 𝐞_i)` (65beea4 lines 490-497): the sum over
`0 ≤ k ≤ t` of `hitAt_succ`. The event is the disjoint union of the events `{τ_Π = k + 1, X_{τ_Π} = 0}`,
`0 ≤ k ≤ t` (`τ_Π ≥ 1` since `y ∉ Π`). -/
theorem hitBy_eq_greenN (hd : 1 ≤ d) (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) (t : ℕ) :
    (driverLaw (⋃ k ∈ Finset.range (t + 1), {ω | Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) =
        ((k + 1 : ℕ) : ℕ∞) ∧ (zd d).walkPath y ω (k + 1) = 0})).toReal =
      zdGreenN d t (y - Pi.single i 1) - zdGreenN d t (y + Pi.single i 1) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hdisj : (↑(Finset.range (t + 1)) : Set ℕ).PairwiseDisjoint fun k => {ω : ℕ → ℝ |
      Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) = ((k + 1 : ℕ) : ℕ∞) ∧
        (zd d).walkPath y ω (k + 1) = 0} := by
    intro k _ k' _ hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    have := h.1.symm.trans h'.1
    have : k + 1 = k' + 1 := by exact_mod_cast this
    omega
  rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_hitAt i y k),
    ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
  simp_rw [hitAt_succ hd i hy, walkProb_reflect hd _ y, sub_neg_eq_add]
  simp only [zdGreenN, GreenAsymptotics.walkProb]
  rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]

/-- Step 1 of the proof (65beea4 lines 472-505): `P_y{X_{τ_Π} = 0} = 𝒢(y - 𝐞_1) - 𝒢(y + 𝐞_1)`, from the sum over
`0 ≤ k ≤ t` and the limit `t → ∞` (lines 498-503; for `d = 2` through the potential kernel, `𝒢 = -a`). -/
theorem hitProb_eq_green (hd : 2 ≤ d) (i : Fin d) {y : Fin d → ℤ} (hy : 1 ≤ y i) :
    zdHitProb d (hyperplane i) y 0 = zdGreen d (y - Pi.single i 1) - zdGreen d (y + Pi.single i 1) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set F : ℕ → Set (ℕ → ℝ) := fun t => ⋃ k ∈ Finset.range (t + 1), {ω | Digraph.hitTime (hyperplane i)
    ((zd d).walkPath y ω) = ((k + 1 : ℕ) : ℕ∞) ∧ (zd d).walkPath y ω (k + 1) = 0} with hF
  have hmono : Monotone F := fun t t' htt' =>
    Set.biUnion_subset_biUnion_left (by intro k; simp only [Finset.coe_range, Set.mem_Iio]; omega)
  have hU : ⋃ t, F t = {ω | Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω) ≠ ⊤ ∧
      (zd d).walkPath y ω (Digraph.hitTime (hyperplane i) ((zd d).walkPath y ω)).toNat = 0} := by
    ext ω
    simp only [hF, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨t, k, -, hT, h0⟩
      rw [hT, ENat.toNat_coe]
      exact ⟨ENat.coe_ne_top _, h0⟩
    · rintro ⟨hT, h0⟩
      obtain ⟨m, hm, hTm⟩ := Digraph.hitT_attain _ _ hT
      have hm0 : m ≠ 0 := by
        rintro rfl
        have : y i = 0 := hm
        omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      refine ⟨k, k, by omega, hTm, ?_⟩
      rw [hTm, ENat.toNat_coe] at h0
      exact h0
  have hlim : Tendsto (fun t => (driverLaw (F t)).toReal) atTop (𝓝 (zdHitProb d (hyperplane i) y 0)) := by
    have := tendsto_measure_iUnion_atTop (μ := driverLaw) hmono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hG : Tendsto (fun t => zdGreenN d t (y - Pi.single i 1) - zdGreenN d t (y + Pi.single i 1)) atTop
      (𝓝 (zdGreen d (y - Pi.single i 1) - zdGreen d (y + Pi.single i 1))) := by
    rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
    · have ha : ∀ x : Fin 2 → ℤ,
          Tendsto (fun t => zdGreenN 2 t 0 - zdGreenN 2 t x) atTop (𝓝 (potentialKernel 2 x)) := fun x => by
        obtain ⟨L, hL⟩ := PotentialKernel.exists_tendsto x
        rw [potentialKernel, hL.limUnder_eq]
        exact hL
      have h2 := (ha (y + Pi.single i 1)).sub (ha (y - Pi.single i 1))
      have he : ∀ x, zdGreen 2 x = -potentialKernel 2 x := fun x => by simp [zdGreen]
      have e1 : (fun t => zdGreenN 2 t (y - Pi.single i 1) - zdGreenN 2 t (y + Pi.single i 1)) =
          fun t => (zdGreenN 2 t 0 - zdGreenN 2 t (y + Pi.single i 1)) -
            (zdGreenN 2 t 0 - zdGreenN 2 t (y - Pi.single i 1)) := by
        funext t
        ring
      rw [he, he, e1, show -potentialKernel 2 (y - Pi.single i 1) - -potentialKernel 2 (y + Pi.single i 1) =
        potentialKernel 2 (y + Pi.single i 1) - potentialKernel 2 (y - Pi.single i 1) by ring]
      exact h2
    · rw [KilledGreen.zdGreen_eq hd3, KilledGreen.zdGreen_eq hd3]
      exact (KilledGreen.tendsto_zdGreenN hd3 _).sub (KilledGreen.tendsto_zdGreenN hd3 _)
  have hF' : ∀ t, (driverLaw (F t)).toReal = zdGreenN d t (y - Pi.single i 1) - zdGreenN d t (y + Pi.single i 1) :=
    fun t => hitBy_eq_greenN (by omega) i hy t
  simp_rw [hF'] at hlim
  exact tendsto_nhds_unique hlim hG

end LaplacianGrowth.IDLA
