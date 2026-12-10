import LaplacianGrowth.Potential.ExercisesExitTimeChangeLaw

/-!
# The time change to the last coordinates: the walk (`chapter-solutions.tex`, book pin `65beea4`)

FILL for the solutions of `x.halfspace-conditioning` (lines 1862-1865) and `x.coordinate-subspaces` (lines 1890-1891):
the last `d - m` coordinates of `X_n` are the walk `Y` of `zd (d - m)` driven by the new instructions `PhiSeq`, at the
number `N n` of changes before time `n`:

* `Nice`: all instructions in `[0,1)` and infinitely many good ones; `ae_nice`: almost every sequence is nice;
* `N d m ω n`: the number of good instructions among the first `n`;
* `proj_walkPath`: `proj (X_n) = Y_{N n}` for nice `ω`;
* `N_zero`, `N_succ_le`, `N_mono`, `N_le`, `N_unbounded`: `N` starts at `0`, moves by steps `0` or `1`, and tends to
  infinity;
* `exists_N_eq`, `reach_iff`: consequences for the times and for "reach `A` before leaving `B`" events.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LaplacianGrowth.TimeChange

open BallExit

variable {d m : ℕ}

/-! ### Nice instruction sequences -/

/-- All instructions in `[0,1)`, and good instructions after every time. -/
def Nice (d m : ℕ) (ω : ℕ → ℝ) : Prop :=
  (∀ t, ω t ∈ Ico (0 : ℝ) 1) ∧ ∀ K, ∃ t, K ≤ t ∧ ω t ∈ goodSet d m

theorem ae_mem_Ico : ∀ᵐ ω ∂driverLaw, ∀ t, ω t ∈ Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) t).measure_preimage
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1)).compl.nullMeasurableSet
  calc driverLaw {ω : ℕ → ℝ | ¬ ω t ∈ Ico (0 : ℝ) 1}
      = (Measure.infinitePi fun _ : ℕ => stepLaw) (Function.eval t ⁻¹' (Ico (0 : ℝ) 1)ᶜ) := rfl
    _ = stepLaw (Ico (0 : ℝ) 1)ᶜ := h
    _ = 0 := by rw [stepLaw, Measure.restrict_apply' measurableSet_Ico, compl_inter_self, measure_empty]

theorem ae_nice (hm : m < d) : ∀ᵐ ω ∂driverLaw, Nice d m ω :=
  ae_mem_Ico.and (ae_infinitely_good hm)

theorem Nice.shift {ω : ℕ → ℝ} (h : Nice d m ω) (n : ℕ) : Nice d m (shiftDrivers n ω) := by
  refine ⟨fun t => h.1 (n + t), fun K => ?_⟩
  obtain ⟨t, ht, hg⟩ := h.2 (n + K)
  refine ⟨t - n, by omega, ?_⟩
  show ω (n + (t - n)) ∈ goodSet d m
  rwa [show n + (t - n) = t by omega]

theorem Nice.not_neverGood {ω : ℕ → ℝ} (h : Nice d m ω) : ω ∉ neverGood d m := fun h' => by
  obtain ⟨t, _, ht⟩ := h.2 0
  exact h' t ht

theorem sigma0_spec {ω : ℕ → ℝ} (h : ω ∉ neverGood d m) :
    ω (sigma0 d m ω) ∈ goodSet d m ∧ ∀ i < sigma0 d m ω, ω i ∉ goodSet d m := by
  obtain ⟨k, hk, hlt⟩ := exists_first_good h
  rw [sigma0_eq hk hlt]
  exact ⟨hk, hlt⟩

theorem PhiSeq_shift (ω : ℕ → ℝ) :
    PhiSeq d m (shiftDrivers (sigma0 d m ω + 1) ω) = shiftDrivers 1 (PhiSeq d m ω) := by
  funext j
  show Phi d m j _ = Phi d m (1 + j) ω
  rw [add_comm 1 j]
  rfl

/-! ### The number of changes -/

open scoped Classical in
/-- The number of good instructions among the first `n`. -/
noncomputable def N (d m : ℕ) (ω : ℕ → ℝ) (n : ℕ) : ℕ := Nat.count (fun t => ω t ∈ goodSet d m) n

open scoped Classical in
theorem N_zero (ω : ℕ → ℝ) : N d m ω 0 = 0 := by
  unfold N
  exact Nat.count_zero _

open scoped Classical in
theorem N_succ (ω : ℕ → ℝ) (n : ℕ) : N d m ω (n + 1) = N d m ω n + if ω n ∈ goodSet d m then 1 else 0 := by
  unfold N
  exact Nat.count_succ _ n

open scoped Classical in
theorem N_add (ω : ℕ → ℝ) (a b : ℕ) : N d m ω (a + b) = N d m ω a + N d m (shiftDrivers a ω) b := by
  unfold N
  exact Nat.count_add _ a b

open scoped Classical in
theorem N_le (ω : ℕ → ℝ) (n : ℕ) : N d m ω n ≤ n := by
  unfold N
  exact Nat.count_le _

open scoped Classical in
theorem N_mono (ω : ℕ → ℝ) : Monotone (N d m ω) := by
  unfold N
  exact Nat.count_monotone _

theorem N_succ_le (ω : ℕ → ℝ) (n : ℕ) : N d m ω (n + 1) ≤ N d m ω n + 1 := by
  rw [N_succ]
  split_ifs <;> omega

theorem N_succ_of_good {ω : ℕ → ℝ} {n : ℕ} (h : ω n ∈ goodSet d m) : N d m ω (n + 1) = N d m ω n + 1 := by
  rw [N_succ, if_pos h]

theorem N_before {ω : ℕ → ℝ} (hω : Nice d m ω) : ∀ n ≤ sigma0 d m ω, N d m ω n = 0 := by
  intro n
  induction n with
  | zero => intro _; exact N_zero ω
  | succ n ih =>
    intro hn
    rw [N_succ, ih (by omega), if_neg ((sigma0_spec hω.not_neverGood).2 n (by omega))]

theorem N_unbounded {ω : ℕ → ℝ} (hω : Nice d m ω) (J : ℕ) : ∃ n, J ≤ N d m ω n := by
  induction J with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ J ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨t, ht, hg⟩ := hω.2 n
    exact ⟨t + 1, by rw [N_succ_of_good hg]; have := N_mono (d := d) (m := m) ω ht; omega⟩

/-! ### The walk relation -/

/-- Before the first good time the last coordinates do not move. -/
theorem proj_walkPath_before (hm : m < d) (hd : 1 ≤ d) {ω : ℕ → ℝ} (hω : Nice d m ω) (x : Fin d → ℤ) :
    ∀ n ≤ sigma0 d m ω, proj hm ((zd d).walkPath x ω n) = proj hm x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [walkPath_succ_zd hd, proj_step_of_not_good hm hd _ (hω.1 n).1 (hω.1 n).2
      ((sigma0_spec hω.not_neverGood).2 n (by omega)), ih (by omega)]

/-- FILL ("observed at the times when they change, the last coordinates perform simple random walk"): for a nice
instruction sequence, the last `d - m` coordinates of `X_n` are the walk of `zd (d - m)` driven by the new instructions,
at the number of changes before time `n`. -/
theorem proj_walkPath (hm : m < d) (hd : 1 ≤ d) (he : 1 ≤ d - m) (n : ℕ) :
    ∀ ω, Nice d m ω → ∀ x : Fin d → ℤ,
      proj hm ((zd d).walkPath x ω n) = (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) (N d m ω n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ω hω x
  obtain ⟨hgood, -⟩ := sigma0_spec hω.not_neverGood
  rcases le_or_gt n (sigma0 d m ω) with hn | hn
  · rw [proj_walkPath_before hm hd hω x n hn, N_before hω n hn]
    rfl
  · obtain ⟨r, rfl⟩ : ∃ r, n = (sigma0 d m ω + 1) + r := ⟨n - (sigma0 d m ω + 1), by omega⟩
    have hY1 : (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) 1 =
        (zd (d - m)).head (proj hm x) (idx he (PhiSeq d m ω 0)) := walkPath_succ_zd he _ _ 0
    have h1 : proj hm ((zd d).walkPath x ω (sigma0 d m ω + 1)) =
        (zd (d - m)).walkPath (proj hm x) (PhiSeq d m ω) 1 := by
      rw [hY1, walkPath_succ_zd hd, proj_step_of_good hm hd he _ hgood,
        proj_walkPath_before hm hd hω x _ le_rfl]
      rfl
    have hN1 : N d m ω (sigma0 d m ω + 1) = 1 := by
      rw [N_succ_of_good hgood, N_before hω _ le_rfl]
    rw [Digraph.walkPath_add, ih r (by omega) _ (hω.shift _) _, h1, PhiSeq_shift, N_add, hN1,
      Digraph.walkPath_add (zd (d - m)) (proj hm x) (PhiSeq d m ω) 1]

/-! ### Discrete consequences -/

/-- A path of steps `0` or `1` from `0` passes through every value below its current one. -/
theorem exists_eq_of_le (f : ℕ → ℕ) (h0 : f 0 = 0) (hs : ∀ n, f (n + 1) ≤ f n + 1) :
    ∀ n, ∀ j ≤ f n, ∃ i ≤ n, f i = j := by
  intro n
  induction n with
  | zero => intro j hj; exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro j hj
    rcases le_or_gt j (f n) with h | h
    · obtain ⟨i, hi, hfi⟩ := ih j h
      exact ⟨i, by omega, hfi⟩
    · exact ⟨n + 1, le_rfl, by have := hs n; omega⟩

/-- FILL: "reach `A` before leaving `B`" holds for a path `X` iff it holds for its time change `Y`, `X n = Y (f n)`,
when `f` starts at `0`, moves by steps `0` or `1`, and is unbounded. -/
theorem reach_iff {α : Type*} (A B : α → Prop) (X Y : ℕ → α) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hs : ∀ n, f (n + 1) ≤ f n + 1) (hmono : Monotone f) (hunb : ∀ J, ∃ n, J ≤ f n) (hrel : ∀ n, X n = Y (f n)) :
    (∃ k, A (X k) ∧ ∀ i < k, B (X i)) ↔ (∃ j, A (Y j) ∧ ∀ i < j, B (Y i)) := by
  classical
  constructor
  · rintro ⟨k, hA, hB⟩
    refine ⟨f k, by rw [← hrel]; exact hA, fun i hi => ?_⟩
    obtain ⟨i', hi', hfi⟩ := exists_eq_of_le f h0 hs k i hi.le
    have hlt : i' < k := lt_of_le_of_ne hi' fun h => by rw [h] at hfi; omega
    rw [← hfi, ← hrel]
    exact hB i' hlt
  · rintro ⟨j, hA, hB⟩
    have hex : ∃ n, f n = j := by
      obtain ⟨n, hn⟩ := hunb j
      obtain ⟨i, -, hi⟩ := exists_eq_of_le f h0 hs n j hn
      exact ⟨i, hi⟩
    refine ⟨Nat.find hex, by rw [hrel, Nat.find_spec hex]; exact hA, fun i hi => ?_⟩
    have hle : f i ≤ j := by rw [← Nat.find_spec hex]; exact hmono hi.le
    have hne : f i ≠ j := Nat.find_min hex hi
    rw [hrel]
    exact hB (f i) (lt_of_le_of_ne hle hne)

/-- The first time in `A`: "reach `A` before leaving `B`" is "reach `A` before leaving `B` or entering `A`". -/
theorem reach_first_iff (A B : ℕ → Prop) :
    (∃ k, A k ∧ ∀ i < k, B i) ↔ (∃ k, A k ∧ ∀ i < k, B i ∧ ¬ A i) := by
  classical
  constructor
  · rintro ⟨k, hA, hB⟩
    have hex : ∃ k, A k := ⟨k, hA⟩
    have hle : Nat.find hex ≤ k := Nat.find_min' hex hA
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ⟨hB i (by omega), Nat.find_min hex hi⟩⟩
  · rintro ⟨k, hA, hB⟩
    exact ⟨k, hA, fun i hi => (hB i hi).1⟩

end LaplacianGrowth.TimeChange
