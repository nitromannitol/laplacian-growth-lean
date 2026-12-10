import LaplacianGrowth.Sandpile.ExercisesLineRobust
import LaplacianGrowth.Sandpile.RobustCriteria

/-!
# A background with lines of twos is robust (exercise `x.line-background-robust`)

`chapter-sandpile.tex`, lines 2570-2580; solution `chapter-solutions.tex`, lines 4327-4363 ("S").

`ℤ^2` is `Fin 2 → ℤ` with `zd 2`; a point `x` has the coordinates `(x 0, x 1)`. The column `{j} × ℤ` is `{x | x 0 = j}`
and the row `ℤ × {j}` is `{x | x 1 = j}`. The discrete Laplacian of a function on `ℤ^2` is the library `lapZ`
(`toppleBy_zd`: toppling every `x` exactly `g x` times adds `lapZ g`).

* `colTwo`, `rowTwo`, `etaT`, `le_etaT` (S 4328-4331): `η̃ = 2` on the lines where `η ≡ 2`, `3` elsewhere; `η ≤ η̃`.
* `sigOf`, `isRobust_sigOf` (S 4333-4337): the sandpiles `σ_1`, `σ_2` on `ℤ`, robust by `x.sandpile.robust` (b) (library
  `isRobust_of_zgood`).
* `exists_odometer` (S 4338-4339): the final odometer `u_i` of the stabilization of `σ_i + n δ_0` on `ℤ`.
* `lapZ_lift0`, `lapZ_lift1` (S 4345-4347): `ΔU_i(x)` is the one-dimensional discrete Laplacian of `u_i` at `x_i`.
* `support_min_finite` (S 4340-4343): `u = min{U_1, U_2}` has finite support.
* `lapZ_min_le` (`eq:ptwisemonotonicity-of-laplacian`, S 4352-4354): `Δ min{f, g} ≤ max{Δf, Δg}`.
* `bound_lift` (S 4344-4351): `η̃ + n δ_0 + ΔU_i ≤ 3`.
* `stabilizes_etaT_add` (S 4353-4361): `η̃ + n δ_0` stabilizes (`c.corollary:least-action-principle`).
* `isRobust_etaT`, `line_background_robust` (S 4361-4362, 4328-4331): `η̃` is robust (`l.lemma:robust-test` (b)), hence so
  is `η ≤ η̃`.
-/

namespace LaplacianGrowth.ExercisesLineBackground

open LaplacianGrowth Digraph ExercisesLine

/-! ### The background `η̃` and the sandpiles `σ_1`, `σ_2` -/

/-- `η ≡ 2` on the column `{j} × ℤ`. -/
def colTwo (η : (Fin 2 → ℤ) → ℤ) (j : ℤ) : Prop := ∀ x : Fin 2 → ℤ, x 0 = j → η x = 2

/-- `η ≡ 2` on the row `ℤ × {j}`. -/
def rowTwo (η : (Fin 2 → ℤ) → ℤ) (j : ℤ) : Prop := ∀ x : Fin 2 → ℤ, x 1 = j → η x = 2

open Classical in
/-- S 4328-4329: `η̃` equals `2` on every horizontal or vertical line on which `η ≡ 2`, and `3` elsewhere. -/
noncomputable def etaT (η : (Fin 2 → ℤ) → ℤ) (x : Fin 2 → ℤ) : ℤ :=
  if colTwo η (x 0) ∨ rowTwo η (x 1) then 2 else 3

/-- S 4329-4330: `η ≤ η̃` for a background `η ≤ 3`. -/
theorem le_etaT (η : (Fin 2 → ℤ) → ℤ) (h3 : ∀ x, η x ≤ 3) (x : Fin 2 → ℤ) : η x ≤ etaT η x := by
  unfold etaT
  split_ifs with h
  · rcases h with h | h
    · exact (h x rfl).le
    · exact (h x rfl).le
  · exact h3 x

open Classical in
/-- S 4333-4335: the sandpile on `ℤ` that is `0` at `j` if the line `L j` carries `η ≡ 2`, and `1` otherwise (`L` the
columns for `σ_1`, the rows for `σ_2`). -/
noncomputable def sigOf (L : ℤ → Prop) (j : ℤ) : ℤ := if L j then 0 else 1

/-- S 4335-4337: `σ` is robust by `x.sandpile.robust` (b): it takes the values zero and one, and its zeros (the lines
with `η ≡ 2`) are unbounded above and below (library `isRobust_of_zgood`). -/
theorem isRobust_sigOf (L : ℤ → Prop) (hup : ∀ N : ℤ, ∃ j, N ≤ j ∧ L j) (hdown : ∀ N : ℤ, ∃ j, j ≤ N ∧ L j) :
    (zd 1).IsRobust (zlift (sigOf L)) := by
  classical
  refine isRobust_of_zgood _ ⟨fun k => ?_, fun N => ?_, fun N => ?_⟩
  · show sigOf L k = 0 ∨ sigOf L k = 1
    unfold sigOf
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨j, hj, hL⟩ := hup N
    exact ⟨j, hj, show sigOf L j = 0 by unfold sigOf; rw [if_pos hL]⟩
  · obtain ⟨j, hj, hL⟩ := hdown N
    exact ⟨j, hj, show sigOf L j = 0 by unfold sigOf; rw [if_pos hL]⟩

/-! ### The odometers on `ℤ` and their lifts -/

/-- S 4338-4339: let `n ≥ 0` and let `u` be the final odometer of the stabilization of `σ + n δ_0` on `ℤ` (`σ` robust).
Then `u` has finite support and `σ + n δ_0 + Δu ≤ 1` (the final sandpile is stable; library `toppleList_zpt`). -/
theorem exists_odometer (f : ℤ → ℤ) (hr : (zd 1).IsRobust (zlift f)) (n : ℕ) :
    ∃ u : ℤ → ℕ, (Function.support u).Finite ∧
      ∀ k, f k + (if k = 0 then (n : ℤ) else 0) + u (k - 1) + u (k + 1) - 2 * u k ≤ 1 := by
  classical
  obtain ⟨l, -, hst⟩ := hr (Pi.single (zpt 0) (n : ℤ))
    (fun w => by
      show (0 : ℤ) ≤ (Pi.single (zpt 0) (n : ℤ) : (zd 1).Sandpile) w
      rw [Pi.single_apply]
      split_ifs <;> omega)
    ((Set.finite_singleton _).subset Pi.support_single_subset)
  refine ⟨fun k => l.count (zpt k), ?_, fun k => ?_⟩
  · refine (l.toFinset.image fun w : (zd 1).NonSink => w.1 0).finite_toSet.subset fun k hk => ?_
    rw [Function.mem_support] at hk
    rw [Finset.coe_image, Set.mem_image]
    exact ⟨zpt k, List.mem_toFinset.2 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hk)), rfl⟩
  · show f k + _ + ((l.count (zpt (k - 1)) : ℕ) : ℤ) + ((l.count (zpt (k + 1)) : ℕ) : ℤ)
      - 2 * ((l.count (zpt k) : ℕ) : ℤ) ≤ 1
    have h := hst (zpt k)
    rw [toppleList_zpt, zdeg_eq, Pi.add_apply, zlift_apply, Pi.single_apply] at h
    simp only [zpt_eq_iff] at h
    split_ifs at h ⊢ <;> omega

/-- S 4345-4347: the lift `U(x) = u(x_0)` depends only on `x_0`, so its discrete Laplacian is the one-dimensional
discrete Laplacian of `u` at `x_0`. -/
theorem lapZ_lift0 (u : ℤ → ℕ) (x : Fin 2 → ℤ) :
    lapZ (fun y => u (y 0)) x = (u (x 0 + 1) : ℤ) + u (x 0 - 1) - 2 * u (x 0) := by
  unfold lapZ
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, sub_zero]
  push_cast
  ring

/-- S 4345-4347: the same for the lift `U(x) = u(x_1)`. -/
theorem lapZ_lift1 (u : ℤ → ℕ) (x : Fin 2 → ℤ) :
    lapZ (fun y => u (y 1)) x = (u (x 1 + 1) : ℤ) + u (x 1 - 1) - 2 * u (x 1) := by
  unfold lapZ
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, sub_zero]
  push_cast
  ring

/-- S 4340-4343: although each lift has infinite support, the minimum `u = min{U_1, U_2}` has finite support, since its
support lies in `supp(u_1) × supp(u_2)`. -/
theorem support_min_finite (u₁ u₂ : ℤ → ℕ) (h₁ : (Function.support u₁).Finite) (h₂ : (Function.support u₂).Finite) :
    (Function.support fun x : Fin 2 → ℤ => min (u₁ (x 0)) (u₂ (x 1))).Finite := by
  refine ((h₁.prod h₂).image fun p : ℤ × ℤ => (![p.1, p.2] : Fin 2 → ℤ)).subset fun x hx => ?_
  rw [Function.mem_support] at hx
  refine ⟨(x 0, x 1), ⟨?_, ?_⟩, ?_⟩
  · show u₁ (x 0) ≠ 0
    intro h
    apply hx
    simp [h]
  · show u₂ (x 1) ≠ 0
    intro h
    apply hx
    simp [h]
  · funext i
    fin_cases i <;> rfl

/-- `eq:ptwisemonotonicity-of-laplacian` (S 4352-4354): `Δ min{f, g} ≤ max{Δf, Δg}`. If `f(x) ≤ g(x)`, the minimum is
`f(x)` at `x` and at most `f` at the neighbours of `x`, so `Δ min{f, g}(x) ≤ Δf(x)`; the other case is symmetric. -/
theorem lapZ_min_le {d : ℕ} (f g : (Fin d → ℤ) → ℕ) (x : Fin d → ℤ) :
    lapZ (fun y => min (f y) (g y)) x ≤ max (lapZ f x) (lapZ g x) := by
  unfold lapZ
  beta_reduce
  rcases le_total (f x) (g x) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [min_eq_left h]
    gcongr with i _
    · exact_mod_cast min_le_left _ _
    · exact_mod_cast min_le_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    rw [min_eq_right h]
    gcongr with i _
    · exact_mod_cast min_le_right _ _
    · exact_mod_cast min_le_right _ _

/-! ### The bound and the stabilization -/

/-- S 4344-4351: with the bounds `η̃(x) ≤ 2 + σ(x_i)` and `δ_0(x) ≤ δ_0(x_i)`, and `σ + n δ_0 + Δu ≤ 1` on `ℤ`, the lift
`U(x) = u(x_i)` satisfies `η̃(x) + n δ_0(x) + ΔU(x) ≤ 3`. Stated for a coordinate value `c = x_i` and the one-dimensional
Laplacian `Δu(c)` of the lift. -/
theorem bound_lift (e c : ℤ) (s : ℤ) (n : ℕ) (u : ℤ → ℕ) (hx0 : Prop) [Decidable hx0] (hc : hx0 → c = 0)
    (he : e ≤ 2 + s) (hu : s + (if c = 0 then (n : ℤ) else 0) + u (c - 1) + u (c + 1) - 2 * u c ≤ 1) :
    e + (if hx0 then (n : ℤ) else 0) + ((u (c + 1) : ℤ) + u (c - 1) - 2 * u c) ≤ 3 := by
  by_cases h : hx0
  · rw [if_pos h]
    rw [if_pos (hc h)] at hu
    omega
  · rw [if_neg h]
    split_ifs at hu <;> omega

/-- S 4328-4335: `η̃(x) ≤ 2 + σ_1(x_0)` (if `η ≡ 2` on the column of `x`, then `η̃(x) = 2`). -/
theorem etaT_le_col (η : (Fin 2 → ℤ) → ℤ) (x : Fin 2 → ℤ) : etaT η x ≤ 2 + sigOf (colTwo η) (x 0) := by
  unfold etaT sigOf
  by_cases hc : colTwo η (x 0)
  · rw [if_pos (Or.inl hc), if_pos hc]
    norm_num
  · rw [if_neg hc]
    split_ifs <;> omega

/-- S 4328-4335: `η̃(x) ≤ 2 + σ_2(x_1)`. -/
theorem etaT_le_row (η : (Fin 2 → ℤ) → ℤ) (x : Fin 2 → ℤ) : etaT η x ≤ 2 + sigOf (rowTwo η) (x 1) := by
  unfold etaT sigOf
  by_cases hc : rowTwo η (x 1)
  · rw [if_pos (Or.inr hc), if_pos hc]
    norm_num
  · rw [if_neg hc]
    split_ifs <;> omega

/-- S 4339-4361: if `σ_1` and `σ_2` are robust, then for every `n ≥ 0` the sandpile `η̃ + n δ_0` stabilizes: with the
odometers `u_1`, `u_2` of `exists_odometer` and `u = min{U_1, U_2}` (finite support, `support_min_finite`),
`η̃ + n δ_0 + Δu ≤ max_i (η̃ + n δ_0 + ΔU_i) ≤ 3` (`lapZ_min_le`, `bound_lift`), so toppling every `x` exactly `u(x)`
times gives a stable sandpile, and `η̃ + n δ_0` stabilizes by `c.corollary:least-action-principle` (library
`stabilizes_of_isStable_toppleList`). -/
theorem stabilizes_etaT_add (η : (Fin 2 → ℤ) → ℤ) (h₁ : (zd 1).IsRobust (zlift (sigOf (colTwo η))))
    (h₂ : (zd 1).IsRobust (zlift (sigOf (rowTwo η)))) (n : ℕ) :
    (zd 2).Stabilizes (zdSandpile (etaT η + Pi.single 0 (n : ℤ))) := by
  obtain ⟨u₁, hu₁, hb₁⟩ := exists_odometer _ h₁ n
  obtain ⟨u₂, hu₂, hb₂⟩ := exists_odometer _ h₂ n
  set u : (Fin 2 → ℤ) → ℕ := fun x => min (u₁ (x 0)) (u₂ (x 1)) with hu
  have hfin : (Function.support fun v : (zd 2).NonSink => u v.1).Finite :=
    (support_min_finite u₁ u₂ hu₁ hu₂).preimage Subtype.val_injective.injOn
  obtain ⟨l, hl⟩ := (zd 2).exists_list_count _ hfin
  have hcount : (fun v : (zd 2).NonSink => l.count v) = fun v => u v.1 := funext hl
  refine stabilizes_of_isStable_toppleList (zd 2) _ l fun w => ?_
  rw [← toppleBy_count, hcount, toppleBy_zd (by norm_num)]
  have hdeg : (((zd 2).deg w : ℕ) : ℤ) = 4 := rfl
  rw [hdeg]
  show etaT η w.1 + (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) w.1 + lapZ u w.1 < 4
  have hmin := lapZ_min_le (fun y => u₁ (y 0)) (fun y => u₂ (y 1)) w.1
  rw [lapZ_lift0, lapZ_lift1] at hmin
  have hs : (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) w.1 = if w.1 = 0 then (n : ℤ) else 0 := Pi.single_apply _ _ _
  rw [hs]
  have hc0 : w.1 = 0 → w.1 0 = 0 := fun h => by rw [h]; rfl
  have hc1 : w.1 = 0 → w.1 1 = 0 := fun h => by rw [h]; rfl
  have b₁ := bound_lift (etaT η w.1) (w.1 0) _ n u₁ (w.1 = 0) hc0 (etaT_le_col η w.1) (hb₁ (w.1 0))
  have b₂ := bound_lift (etaT η w.1) (w.1 1) _ n u₂ (w.1 = 0) hc1 (etaT_le_row η w.1) (hb₂ (w.1 1))
  have hle : lapZ u w.1 ≤ max ((u₁ (w.1 0 + 1) : ℤ) + u₁ (w.1 0 - 1) - 2 * u₁ (w.1 0))
      ((u₂ (w.1 1 + 1) : ℤ) + u₂ (w.1 1 - 1) - 2 * u₂ (w.1 1)) := hmin
  rcases le_total ((u₁ (w.1 0 + 1) : ℤ) + u₁ (w.1 0 - 1) - 2 * u₁ (w.1 0))
      ((u₂ (w.1 1 + 1) : ℤ) + u₂ (w.1 1 - 1) - 2 * u₂ (w.1 1)) with h | h
  · rw [max_eq_right h] at hle
    linarith
  · rw [max_eq_left h] at hle
    linarith

/-! ### Robustness -/

/-- S 4361-4362: `η̃` is robust, by `l.lemma:robust-test` (b) (library `isRobust_iff_stabilizes_add_single`), since
`η̃ + n δ_0` stabilizes for every `n ≥ 0` (`stabilizes_etaT_add`). -/
theorem isRobust_etaT (η : (Fin 2 → ℤ) → ℤ) (h₁ : (zd 1).IsRobust (zlift (sigOf (colTwo η))))
    (h₂ : (zd 1).IsRobust (zlift (sigOf (rowTwo η)))) : (zd 2).IsRobust (zdSandpile (etaT η)) := by
  classical
  have hdeg : (zd 2).deg 0 ≠ 0 := by show 2 * 2 ≠ 0; omega
  refine (isRobust_iff_stabilizes_add_single (zd 2) (zd_isStronglyConnected 2) ⟨0, hdeg⟩ _).2 fun n => ?_
  have e : zdSandpile (etaT η) + Pi.single (⟨0, hdeg⟩ : (zd 2).NonSink) (n : ℤ) =
      zdSandpile (etaT η + Pi.single 0 (n : ℤ)) := by
    funext v
    by_cases hv : v = ⟨0, hdeg⟩
    · subst hv
      simp [zdSandpile]
    · have : v.1 ≠ 0 := fun h => hv (Subtype.ext h)
      simp [zdSandpile, hv, this]
  rw [e]
  exact stabilizes_etaT_add η h₁ h₂ n

/-- `x.line-background-robust` (S 4327-4362): let `η ≤ 3` be a background on `ℤ^2` with lines `η ≡ 2` in both directions,
unbounded above and below. The sandpiles `σ_1`, `σ_2` are robust (`isRobust_sigOf`), so `η̃` is robust
(`isRobust_etaT`); since `η ≤ η̃` (`le_etaT`), `η` is robust (S 4329-4331, by `c.corollary:least-action-principle`:
library `stabilizes_of_le`). -/
theorem line_background_robust (η : (Fin 2 → ℤ) → ℤ) (h3 : ∀ x, η x ≤ 3)
    (hrU : ∀ N : ℤ, ∃ y, N ≤ y ∧ rowTwo η y) (hrD : ∀ N : ℤ, ∃ y, y ≤ N ∧ rowTwo η y)
    (hcU : ∀ N : ℤ, ∃ c, N ≤ c ∧ colTwo η c) (hcD : ∀ N : ℤ, ∃ c, c ≤ N ∧ colTwo η c) :
    (zd 2).IsRobust (zdSandpile η) := by
  have hT := isRobust_etaT η (isRobust_sigOf _ hcU hcD) (isRobust_sigOf _ hrU hrD)
  intro ξ hξ hfin
  refine stabilizes_of_le (zd 2) _ _ (fun w => ?_) (hT ξ hξ hfin)
  show η w.1 + ξ w ≤ etaT η w.1 + ξ w
  linarith [le_etaT η h3 w.1]

end LaplacianGrowth.ExercisesLineBackground
