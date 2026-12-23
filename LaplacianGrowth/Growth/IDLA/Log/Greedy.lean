import LaplacianGrowth.Growth.IDLA.Log.Statements

/-!
# Internal DLA: the choice of the shells

`W j` counts the occupied sites of depth at least `j` in a cube. If `W 0 ≤ b k^d` and `k ≤ W k` then the depths below
`k` contain disjoint shells, each of which holds at most `a h^d` occupied sites on its width `h ≥ h₀`, and such that the
numbers `W j` at their first depths add up to at least `c k² / ℓ(k)` (`logGreedy_holds`). No probability enters.

The shells are chosen one after another, each as thin as possible; those across which `W` falls by more than a half are
discarded. All the sums over the shells are bounded by telescoping, and Hölder's inequality gives the conclusion.
-/

namespace LaplacianGrowth.IDLALog

namespace Greedy

/-- Telescoping over shells taken one after another. -/
theorem sum_sub_le {k : ℕ} (Φ : ℕ → ℝ) (hΦ : ∀ i j, i ≤ j → j ≤ k → Φ j ≤ Φ i) :
    ∀ L : List (ℕ × ℕ), (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) → (∀ s ∈ L, s.1 + s.2 ≤ k) → ∀ j ≤ k,
      (∀ s ∈ L, j ≤ s.1) → (L.map fun s => Φ s.1 - Φ (s.1 + s.2)).sum ≤ Φ j - Φ k
  | [], _, _, j, hj, _ => by simpa using hΦ j k hj le_rfl
  | s :: L, hL, hk, j, hj, hjs => by
    obtain ⟨hs, hL'⟩ := List.pairwise_cons.1 hL
    have hsk := hk s List.mem_cons_self
    have h1 := sum_sub_le Φ hΦ L hL' (fun t ht => hk t (List.mem_cons_of_mem _ ht)) (s.1 + s.2) hsk hs
    have h2 := hΦ j s.1 (hjs s List.mem_cons_self) (by omega)
    rw [List.map_cons, List.sum_cons]
    linarith

/-- The greedy choice of the shells below depth `k`, from depth `j` on. -/
theorem exists_shells {d h₀ k : ℕ} {a α β : ℝ} (hd : d ≠ 0) (h1 : 1 ≤ h₀) {W : ℕ → ℕ} (hW : Antitone W)
    (ha : 0 < a) (hα : 0 < α) (hαd : α ^ d = a) (hβ : 0 ≤ β) (hβd : β ^ d = W 0) {j : ℕ} (hj : j ≤ k) :
    ∃ L : List (ℕ × ℕ), (L.Pairwise fun s t => s.1 + s.2 ≤ t.1) ∧
      (∀ s ∈ L, j ≤ s.1 ∧ h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k ∧ (W s.1 : ℝ) - W (s.1 + s.2) ≤ a * (s.2 : ℝ) ^ d ∧
        (s.2 : ℝ) ^ d ≤ max ((h₀ : ℝ) ^ d) (2 ^ d / a) * (1 + ((W s.1 : ℝ) - W (s.1 + s.2)))) ∧
      (k : ℝ) - j ≤ (L.map fun s => (s.2 : ℝ)).sum + h₀ + β / α := by
  classical
  induction hn : k - j using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have hmono : ∀ i m : ℕ, i ≤ m → (W m : ℝ) ≤ W i := fun i m h => by exact_mod_cast hW h
    by_cases H : ∃ h, h₀ ≤ h ∧ j + h ≤ k ∧ (W j : ℝ) - W (j + h) ≤ a * (h : ℝ) ^ d
    · obtain ⟨hh0, hjk, hF⟩ := Nat.find_spec H
      set h := Nat.find H with hh
      obtain ⟨L, hord, hL, hdepth⟩ := ih (k - (j + h)) (by omega) hjk rfl
      have hFnn : 0 ≤ (W j : ℝ) - W (j + h) := sub_nonneg.2 (hmono _ _ (Nat.le_add_right _ _))
      have hwidth : (h : ℝ) ^ d ≤ max ((h₀ : ℝ) ^ d) (2 ^ d / a) * (1 + ((W j : ℝ) - W (j + h))) := by
        have hK : 0 ≤ max ((h₀ : ℝ) ^ d) (2 ^ d / a) := le_max_of_le_left (by positivity)
        rcases hh0.eq_or_lt with heq | hlt
        · rw [← heq] at hFnn ⊢
          exact (le_max_left _ _).trans (le_mul_of_one_le_right hK (by linarith))
        have hmin := Nat.find_min H (m := h - 1) (by omega)
        have hrej : a * ((h - 1 : ℕ) : ℝ) ^ d < (W j : ℝ) - W (j + (h - 1)) :=
          lt_of_not_ge fun hc => hmin ⟨by omega, by omega, hc⟩
        have hle : (W j : ℝ) - W (j + (h - 1)) ≤ (W j : ℝ) - W (j + h) :=
          sub_le_sub_left (hmono _ _ (by omega)) _
        have hhalf : (h : ℝ) / 2 ≤ ((h - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h by omega)
          linarith
        have hpow : a * ((h : ℝ) / 2) ^ d ≤ (W j : ℝ) - W (j + h) :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf d) ha.le).trans (hrej.le.trans hle)
        have h2 : (h : ℝ) ^ d ≤ 2 ^ d / a * ((W j : ℝ) - W (j + h)) := by
          rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at hpow
          rw [div_mul_eq_mul_div, le_div_iff₀ ha]
          linarith
        exact h2.trans (mul_le_mul (le_max_right _ _) (by linarith) hFnn hK)
      refine ⟨(j, h) :: L, List.pairwise_cons.2 ⟨fun t ht => (hL t ht).1, hord⟩, fun s hs => ?_, ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact ⟨le_rfl, hh0, hjk, hF, hwidth⟩
        · obtain ⟨h5, h6⟩ := hL s hs
          exact ⟨le_trans (Nat.le_add_right _ _) h5, h6⟩
      · rw [List.map_cons, List.sum_cons]
        push_cast at hdepth ⊢
        linarith
    · refine ⟨[], List.Pairwise.nil, by simp, ?_⟩
      rw [List.map_nil, List.sum_nil, zero_add]
      have hβα : 0 ≤ β / α := div_nonneg hβ hα.le
      by_cases hlt : k - j < h₀
      · have : (k : ℝ) - j ≤ h₀ := by
          rw [← Nat.cast_sub hj]
          exact_mod_cast hlt.le
        linarith
      have hjk : j + (k - j) = k := by omega
      have hrej : a * ((k - j : ℕ) : ℝ) ^ d < (W j : ℝ) - W (j + (k - j)) :=
        lt_of_not_ge fun hc => H ⟨k - j, by omega, by omega, hc⟩
      have hle : (α * ((k - j : ℕ) : ℝ)) ^ d ≤ β ^ d := by
        rw [mul_pow, hαd, hβd]
        have h3 := hmono 0 j (Nat.zero_le _)
        have h4 : (0 : ℝ) ≤ W (j + (k - j)) := Nat.cast_nonneg _
        linarith
      have h5 := (pow_le_pow_iff_left₀ (by positivity) hβ hd).1 hle
      have h6 : ((k - j : ℕ) : ℝ) ≤ β / α := by
        rw [le_div_iff₀ hα, mul_comm]
        exact h5
      rw [Nat.cast_sub hj] at h6
      have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
      linarith

/-- A function `g` whose increments bound `(U - V) / U^(d-1)` and add up to at most `ℓ(k) / k^(d-2)` on `[k, k^d]`:
the logarithm for `d = 2` and `-v^(2-d)` for `d ≥ 3`. -/
theorem exists_potential {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) : ∃ g : ℝ → ℝ,
    (∀ U V : ℝ, (k : ℝ) ≤ V → V ≤ U → (U - V) / U ^ (d - 1) ≤ g U - g V) ∧
      ∀ U V : ℝ, (k : ℝ) ≤ V → V ≤ U → U ≤ (k : ℝ) ^ d → g U - g V ≤ idlaLogFactor d k / (k : ℝ) ^ (d - 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold idlaLogFactor
  rcases hd.eq_or_lt with rfl | hd3
  · refine ⟨Real.log, fun U V hV hVU => ?_, fun U V hV hVU hU => ?_⟩
    · have hV0 : 0 < V := hk0.trans_le hV
      have hU0 : 0 < U := hV0.trans_le hVU
      have h := Real.log_le_sub_one_of_pos (div_pos hV0 hU0)
      rw [Real.log_div hV0.ne' hU0.ne'] at h
      rw [show 2 - 1 = 1 from rfl, pow_one, sub_div, div_self hU0.ne']
      linarith
    · have hV0 : 0 < V := hk0.trans_le hV
      have hU0 : 0 < U := hV0.trans_le hVU
      have h1 := Real.log_le_log hU0 hU
      have h2 := Real.log_le_log hk0 hV
      have h3 : Real.log k ≤ Real.log (Real.exp 1 + k) :=
        Real.log_le_log hk0 (by linarith [Real.exp_pos 1])
      rw [Real.log_pow] at h1
      push_cast at h1
      rw [if_pos rfl, Nat.sub_self, pow_zero, div_one]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
    rw [if_neg (by omega), show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    refine ⟨fun v => -(v ^ (m + 1))⁻¹, fun U V hV hVU => ?_, fun U V hV hVU _ => ?_⟩
    · have hV0 : 0 < V := hk0.trans_le hV
      have hU0 : 0 < U := hV0.trans_le hVU
      have hVm : 0 < V ^ (m + 1) := pow_pos hV0 _
      have hUm : 0 < U ^ (m + 1) := pow_pos hU0 _
      have hnum : (U - V) * U ^ m ≤ U ^ (m + 1) - V ^ (m + 1) := by
        have : V ^ (m + 1) ≤ U ^ m * V := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV0.le hVU m) hV0.le
        rw [pow_succ]
        linarith
      calc (U - V) / U ^ (m + 2) = (U - V) * U ^ m / (U ^ (m + 1) * U ^ (m + 1)) := by
            rw [div_eq_div_iff (pow_pos hU0 _).ne' (mul_pos hUm hUm).ne']
            ring
        _ ≤ (U ^ (m + 1) - V ^ (m + 1)) / (V ^ (m + 1) * U ^ (m + 1)) :=
            div_le_div₀ (sub_nonneg.2 (pow_le_pow_left₀ hV0.le hVU _)) hnum (mul_pos hVm hUm)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV0.le hVU _) hUm.le)
        _ = -(U ^ (m + 1))⁻¹ - -(V ^ (m + 1))⁻¹ := by
            rw [neg_sub_neg, inv_sub_inv hVm.ne' hUm.ne']
    · have hV0 : 0 < V := hk0.trans_le hV
      have hU0 : 0 < U := hV0.trans_le hVU
      have h1 : (V ^ (m + 1))⁻¹ ≤ ((k : ℝ) ^ (m + 1))⁻¹ :=
        inv_anti₀ (pow_pos hk0 _) (pow_le_pow_left₀ hk0.le hV _)
      have h2 : 0 ≤ (U ^ (m + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hU0.le _)
      rw [one_div]
      linarith

/-- Hölder's inequality in the form `(∑ h)^(n+1) ≤ (∑ w)^n ∑ h^(n+1) / w^n`. -/
theorem pow_sum_le {ι : Type*} (T : Finset ι) (w h : ι → ℝ) (hw : ∀ i ∈ T, 0 < w i)
    (hh : ∀ i ∈ T, 0 ≤ h i) (n : ℕ) :
    (∑ i ∈ T, h i) ^ (n + 1) ≤ (∑ i ∈ T, w i) ^ n * ∑ i ∈ T, h i ^ (n + 1) / w i ^ n := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set S := ∑ i ∈ T, w i with hS
  have hS0 : 0 < S := Finset.sum_pos hw hne
  have key := Real.pow_arith_mean_le_arith_mean_pow T (fun i => w i / S) (fun i => h i / w i)
    (fun i hi => div_nonneg (hw i hi).le hS0.le) (by rw [← Finset.sum_div, ← hS, div_self hS0.ne'])
    (fun i hi => div_nonneg (hh i hi) (hw i hi).le) (n + 1)
  have e1 : ∑ i ∈ T, w i / S * (h i / w i) = (∑ i ∈ T, h i) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hw i hi).ne'
    field_simp
  have e2 : ∑ i ∈ T, w i / S * (h i / w i) ^ (n + 1) = (∑ i ∈ T, h i ^ (n + 1) / w i ^ n) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hw i hi).ne'
    rw [div_pow, pow_succ (w i)]
    field_simp
  rw [e1, e2, div_pow, div_le_iff₀ (pow_pos hS0 _)] at key
  refine key.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp

/-- The discarded shells, across which the number of sites more than halves, are short: `W ^ (1/d)` falls by the
factor `2 ^ (-1/d)` across each of them. -/
theorem sum_discarded_le {d k : ℕ} (hd : d ≠ 0) {K₁ : ℝ} (hK1 : 1 ≤ K₁) {W : ℕ → ℕ} (hW : Antitone W)
    (D : List (ℕ × ℕ)) (hord : D.Pairwise fun s t => s.1 + s.2 ≤ t.1)
    (hD : ∀ s ∈ D, s.1 + s.2 ≤ k ∧ 2 * W (s.1 + s.2) < W s.1 ∧
      (s.2 : ℝ) ^ d ≤ K₁ * (1 + ((W s.1 : ℝ) - W (s.1 + s.2)))) :
    (D.map fun s => (s.2 : ℝ)).sum
      ≤ (2 * K₁) ^ (d : ℝ)⁻¹ * ((W 0 : ℝ) ^ (d : ℝ)⁻¹ / (1 - (1 / 2 : ℝ) ^ (d : ℝ)⁻¹)) := by
  set ρ : ℝ := (d : ℝ)⁻¹ with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact inv_pos.2 (by exact_mod_cast (Nat.pos_of_ne_zero hd))
  set κ : ℝ := (2 * K₁) ^ ρ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith) _
  have hκd : κ ^ d = 2 * K₁ := Real.rpow_inv_natCast_pow (by linarith) hd
  set r : ℝ := (1 / 2 : ℝ) ^ ρ with hr
  have hr1 : 0 < 1 - r := sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hρ0)
  have hmono : ∀ i j : ℕ, i ≤ j → (W j : ℝ) ≤ W i := fun i j h => by exact_mod_cast hW h
  set Φ : ℕ → ℝ := fun i => (W i : ℝ) ^ ρ / (1 - r) with hΦdef
  have hΦ : ∀ i j, i ≤ j → j ≤ k → Φ j ≤ Φ i := fun i j hij _ =>
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) (hmono i j hij) hρ0.le) hr1.le
  have hterm : ∀ s ∈ D, (s.2 : ℝ) ≤ κ * (Φ s.1 - Φ (s.1 + s.2)) := by
    intro s hs
    obtain ⟨-, hlt, hw⟩ := hD s hs
    have hW1 : (1 : ℝ) ≤ W s.1 := by exact_mod_cast (show 1 ≤ W s.1 by omega)
    have hVnn : (0 : ℝ) ≤ W (s.1 + s.2) := Nat.cast_nonneg _
    have hh : (s.2 : ℝ) ≤ κ * (W s.1 : ℝ) ^ ρ := by
      refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
        (mul_nonneg hκ0.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hd).1 ?_
      rw [mul_pow, hκd, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd, mul_comm 2 K₁, mul_assoc]
      exact hw.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hhalf : (W (s.1 + s.2) : ℝ) ^ ρ ≤ r * (W s.1 : ℝ) ^ ρ := by
      have h2 : (W (s.1 + s.2) : ℝ) ≤ 1 / 2 * W s.1 := by
        have : (2 : ℝ) * W (s.1 + s.2) ≤ W s.1 := by exact_mod_cast hlt.le
        linarith
      rw [hr, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow hVnn h2 hρ0.le
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
    rw [hΦdef]
    dsimp only
    rw [← sub_div, le_div_iff₀ hr1]
    linarith
  have htel := sum_sub_le Φ hΦ D hord (fun s hs => (hD s hs).1) 0 (Nat.zero_le _) fun _ _ => Nat.zero_le _
  refine (List.sum_le_sum hterm).trans ?_
  rw [List.sum_map_mul_left]
  refine mul_le_mul_of_nonneg_left (htel.trans ?_) hκ0.le
  exact sub_le_self _ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr1.le)

end Greedy

open Greedy

/-- Disjoint sparse shells below depth `k` whose numbers of sites add up to at least `c k² / ℓ(k)`. -/
theorem logGreedy_holds : LogGreedyStatement := by
  intro d hd a ha h₀ h1
  have hd0 : d ≠ 0 := by omega
  set ρ : ℝ := (d : ℝ)⁻¹ with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact inv_pos.2 (by exact_mod_cast (show 0 < d by omega))
  set K₁ : ℝ := max ((h₀ : ℝ) ^ d) (2 ^ d / a) with hK₁
  have hK1 : 1 ≤ K₁ := le_max_of_le_left (one_le_pow₀ (by exact_mod_cast h1))
  set α : ℝ := a ^ ρ with hα
  have hα0 : 0 < α := Real.rpow_pos_of_pos ha _
  have hαd : α ^ d = a := Real.rpow_inv_natCast_pow ha.le hd0
  set κ : ℝ := (2 * K₁) ^ ρ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith) _
  set r : ℝ := (1 / 2 : ℝ) ^ ρ with hr
  have hr1 : 0 < 1 - r := sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hρ0)
  set C : ℝ := α⁻¹ + κ / (1 - r) with hC
  have hC0 : 0 < C := add_pos (inv_pos.2 hα0) (div_pos hκ0 hr1)
  set β : ℝ := min 1 (1 / (4 * C)) with hβ
  have hβ0 : 0 < β := lt_min one_pos (div_pos one_pos (by positivity))
  have hCβ : C * β ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (4 * C))) hC0.le).trans (le_of_eq ?_)
    field_simp
  set c : ℝ := 1 / (2 ^ (d + 1) * K₁) with hc
  have hc0 : 0 < c := div_pos one_pos (mul_pos (by positivity) (by linarith))
  refine ⟨β ^ d, c, pow_pos hβ0 d, hc0, 4 * h₀, fun k hk hk1 W hW hW0 hWk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hmono : ∀ i j : ℕ, i ≤ j → (W j : ℝ) ≤ W i := fun i j h => by exact_mod_cast hW h
  have hWge : ∀ i ≤ k, (k : ℝ) ≤ W i := fun i hi => by exact_mod_cast hWk.trans (hW hi)
  set R : ℝ := (W 0 : ℝ) ^ ρ with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRd : R ^ d = W 0 := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd0
  have hRk : R ≤ β * k := by
    refine (pow_le_pow_iff_left₀ hR0 (by positivity) hd0).1 ?_
    rw [hRd, mul_pow]
    exact hW0
  obtain ⟨L, hord, hL, hdepth⟩ :=
    exists_shells (k := k) (j := 0) hd0 h1 hW ha hα0 hαd hR0 hRd (Nat.zero_le _)
  set keep : ℕ × ℕ → Bool := fun s => decide (W s.1 ≤ 2 * W (s.1 + s.2)) with hkeep
  set K := L.filter keep with hK
  set D := L.filter (fun s => !keep s) with hD
  have hKL : ∀ s ∈ K, s ∈ L ∧ W s.1 ≤ 2 * W (s.1 + s.2) := fun s hs => by
    obtain ⟨hsL, h⟩ := List.mem_filter.1 hs
    exact ⟨hsL, by simpa [hkeep] using h⟩
  have hKord : K.Pairwise fun s t => s.1 + s.2 ≤ t.1 := hord.filter _
  refine ⟨K, hKord, fun s hs => ?_, ?_⟩
  · obtain ⟨hsL, hsk⟩ := hKL s hs
    obtain ⟨-, h2, h3, h4, -⟩ := hL s hsL
    exact ⟨h2, h3, h4, hsk⟩
  -- the discarded shells are short
  have hDsum : (D.map fun s => (s.2 : ℝ)).sum ≤ κ * (R / (1 - r)) := by
    refine sum_discarded_le (k := k) hd0 hK1 hW D (hord.filter _) fun s hs => ?_
    obtain ⟨hsL, h⟩ := List.mem_filter.1 hs
    obtain ⟨-, -, h3, -, hw⟩ := hL s hsL
    exact ⟨h3, by simpa [hkeep] using h, hw⟩
  -- so the kept shells fill half of the depths
  have hKsum : (k : ℝ) / 2 ≤ (K.map fun s => (s.2 : ℝ)).sum := by
    have hsplit : (L.map fun s => (s.2 : ℝ)).sum =
        (K.map fun s => (s.2 : ℝ)).sum + (D.map fun s => (s.2 : ℝ)).sum := by
      rw [← ((List.filter_append_perm keep L).map _).sum_eq, List.map_append, List.sum_append]
    have hCR : R / α + κ * (R / (1 - r)) = C * R := by
      rw [hC]
      ring
    have h2 : C * R ≤ k / 4 := by
      refine (mul_le_mul_of_nonneg_left hRk hC0.le).trans ?_
      have := mul_le_mul_of_nonneg_right hCβ hk0.le
      linarith
    have h3 : (h₀ : ℝ) ≤ k / 4 := by
      have : (4 : ℝ) * h₀ ≤ k := by exact_mod_cast hk
      linarith
    rw [Nat.cast_zero, sub_zero, hsplit] at hdepth
    linarith
  have hnodup : K.Nodup := by
    refine hKord.imp_of_mem fun {s t} hs _ hst he => ?_
    have h2 := (hL s (hKL s hs).1).2.1
    rw [← he] at hst
    omega
  have hsum : ∀ f : ℕ × ℕ → ℝ, (K.map f).sum = ∑ s ∈ K.toFinset, f s := fun f =>
    (List.sum_toFinset f hnodup).symm
  set T := K.toFinset with hT
  have hTL : ∀ s ∈ T, s ∈ L := fun s hs => (hKL s (List.mem_toFinset.1 hs)).1
  have hcount : (T.card : ℝ) ≤ k := by
    have htel := sum_sub_le (k := k) (fun i => -(i : ℝ)) (fun i j hij _ => neg_le_neg (by exact_mod_cast hij)) K
      hKord (fun s hs => (hL s (hKL s hs).1).2.2.1) 0 (Nat.zero_le _) fun _ _ => Nat.zero_le _
    have he : (fun s : ℕ × ℕ => -(s.1 : ℝ) - -((s.1 + s.2 : ℕ) : ℝ)) = fun s => (s.2 : ℝ) := by
      funext s
      push_cast
      ring
    rw [he, hsum, Nat.cast_zero, neg_zero, zero_sub, neg_neg] at htel
    refine le_trans ?_ htel
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    exact_mod_cast h1.trans (hL s (hTL s hs)).2.1
  -- the two parts of `∑ h^d / W^(d-1)`
  obtain ⟨g, hstep, htot⟩ := exists_potential hd hk1
  set ℓ := idlaLogFactor d k with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ]
    unfold idlaLogFactor
    split_ifs
    · rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    · exact le_rfl
  have hFsum : ∑ s ∈ T, ((W s.1 : ℝ) - W (s.1 + s.2)) / (W s.1 : ℝ) ^ (d - 1) ≤ ℓ / (k : ℝ) ^ (d - 2) := by
    have hg : ∀ i j, i ≤ j → j ≤ k → g (W j) ≤ g (W i) := by
      intro i j hij hj
      have h2 := hstep (W i) (W j) (hWge j hj) (hmono i j hij)
      have h3 : (0 : ℝ) ≤ ((W i : ℝ) - W j) / (W i : ℝ) ^ (d - 1) :=
        div_nonneg (sub_nonneg.2 (hmono i j hij)) (pow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have htel := sum_sub_le (fun i => g (W i)) hg K hKord (fun s hs => (hL s (hKL s hs).1).2.2.1) 0
      (Nat.zero_le _) fun _ _ => Nat.zero_le _
    rw [hsum] at htel
    have hW0k : (W 0 : ℝ) ≤ (k : ℝ) ^ d :=
      hW0.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hβ0.le (min_le_left _ _)))
    refine (Finset.sum_le_sum fun s hs => ?_).trans
      (htel.trans (htot _ _ (hWge k le_rfl) (hmono 0 k (Nat.zero_le _)) hW0k))
    exact hstep _ _ (hWge _ (hL s (hTL s hs)).2.2.1) (hmono _ _ (Nat.le_add_right _ _))
  have hOsum : ∑ s ∈ T, 1 / (W s.1 : ℝ) ^ (d - 1) ≤ 1 / (k : ℝ) ^ (d - 2) := by
    have h2 : ∀ s ∈ T, 1 / (W s.1 : ℝ) ^ (d - 1) ≤ 1 / (k : ℝ) ^ (d - 1) := fun s hs => by
      have h3 := (hL s (hTL s hs)).2.2.1
      exact one_div_le_one_div_of_le (pow_pos hk0 _)
        (pow_le_pow_left₀ hk0.le (hWge _ (le_trans (Nat.le_add_right _ _) h3)) _)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans (le_of_eq ?_)
    rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
    field_simp
  have hQ : ∑ s ∈ T, (s.2 : ℝ) ^ d / (W s.1 : ℝ) ^ (d - 1) ≤ 2 * K₁ * ℓ / (k : ℝ) ^ (d - 2) := by
    have h2 : ∀ s ∈ T, (s.2 : ℝ) ^ d / (W s.1 : ℝ) ^ (d - 1) ≤
        K₁ * (1 / (W s.1 : ℝ) ^ (d - 1) + ((W s.1 : ℝ) - W (s.1 + s.2)) / (W s.1 : ℝ) ^ (d - 1)) := by
      intro s hs
      rw [← add_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hL s (hTL s hs)).2.2.2.2 (pow_nonneg (Nat.cast_nonneg _) _)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add hOsum hFsum) (by linarith)).trans ?_
    rw [← add_div, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ K₁ by linarith)
    linarith
  -- Hölder
  obtain ⟨n, hn⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hn1 : d - 1 = n + 1 := by omega
  have hn2 : d - 2 = n := by omega
  have hWpos : ∀ s ∈ T, (0 : ℝ) < W s.1 := fun s hs =>
    hk0.trans_le (hWge _ (le_trans (Nat.le_add_right _ _) (hL s (hTL s hs)).2.2.1))
  have hH := pow_sum_le T (fun s => (W s.1 : ℝ)) (fun s => (s.2 : ℝ)) hWpos (fun _ _ => Nat.cast_nonneg _) (n + 1)
  rw [hsum] at hKsum ⊢
  set S := ∑ s ∈ T, (W s.1 : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ => Nat.cast_nonneg _
  have hmain : ((k : ℝ) / 2) ^ (n + 2) ≤ S ^ (n + 1) * (2 * K₁ * ℓ / (k : ℝ) ^ n) := by
    rw [hn1, hn2, hn] at hQ
    exact ((pow_le_pow_left₀ (by positivity) hKsum _).trans hH).trans
      (mul_le_mul_of_nonneg_left hQ (pow_nonneg hS0 _))
  have hℓ0 : 0 < ℓ := by linarith
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (mul_pos (by positivity) (by linarith))]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hK1
  refine (pow_le_pow_iff_left₀ (by positivity) hS0 (Nat.succ_ne_zero n)).1 ?_
  have h2 : (c * (k : ℝ) ^ 2 / ℓ) ^ (n + 1) ≤ c * (k : ℝ) ^ (2 * n + 2) / ℓ := by
    rw [div_pow, mul_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) hℓ0 ?_
    · exact pow_le_of_le_one hc0.le hc1 (Nat.succ_ne_zero n)
    · exact le_self_pow₀ hℓ1 (Nat.succ_ne_zero n)
  refine h2.trans ?_
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hk0 _)] at hmain
  have hK10 : 0 < K₁ := by linarith
  have h3 : c * (k : ℝ) ^ (2 * n + 2) / ℓ = ((k : ℝ) / 2) ^ (n + 2) * (k : ℝ) ^ n / (2 * K₁ * ℓ) := by
    rw [hc, show d + 1 = n + 3 by omega, show 2 * n + 2 = (n + 2) + n by ring, pow_add (k : ℝ), div_pow,
      pow_succ (2 : ℝ) (n + 2)]
    field_simp
  rw [h3, div_le_iff₀ (by positivity)]
  exact hmain

end LaplacianGrowth.IDLALog
