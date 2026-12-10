import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.OdometerSup
import LaplacianGrowth.Potential.Polya
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Parallel toppling on `ℤ` simulated by a thorough toppling sequence (`x.explodesbutlimitexists` (b), (c))

`chapter-solutions.tex` (pin `65beea4`), lines 4547-4581, for `σ = 1 + δ_0` on `ℤ` (`zd 1`, sites `Fin 1 → ℤ`). With
`p_n(v) = P_0{X_n = v}` (`Polya.q n v`, the law of simple random walk on `ℤ`), the toppling sequence `explSeq` has
configuration `1 + p_n` after `n` rounds (`expl_config_round`). During round `n` it first topples the sites of parity
opposite to `n` in `[-n, n]` (which are stable: `expl_phase_one`), then the sites of parity `n` in that interval from
left to right (`expl_phase_two`); these are not adjacent, so their topplings send `p_n(v)/2` to each neighbour and
produce `1 + p_{n+1}` (`F_last`). Round `n` has `2n + 1` topplings, so it starts at time `n²`. During round `n`
the largest excess is at most `max_v p_n(v)` (solution lines 4573-4574 at `65beea4`, `expl_excess_le_iSup`), which is
`O(n^{-1/2})` (`q_le_book`, `expl_excess_le`), so the configurations converge to `1` (`expl_tendsto`) and after `k`
topplings the excess is `O(k^{-1/4})` (`expl_excess_rpow`). Every site belongs to all large intervals, so the sequence is thorough (`expl_thorough`).
-/

open Filter Topology

namespace LaplacianGrowth.Explodes

open Digraph Polya

theorem zs_inj_iff (x : Fin 1 → ℤ) (b : ℤ) : x = ExercisesLine.site b ↔ x 0 = b :=
  ⟨fun h => by rw [h], fun h => by rw [← zs_eta x, h]⟩

theorem single_zs (b : ℤ) (y : Fin 1 → ℤ) :
    (Pi.single (ExercisesLine.site b) (1 : ℝ) : (Fin 1 → ℤ) → ℝ) y = if y 0 = b then 1 else 0 := by
  rw [Pi.single_apply]
  exact if_congr (zs_inj_iff y b) rfl rfl

/-- Toppling the site `b` of `ℤ` in the configuration `1 + g`: the excess `(g b)_+` is split between the two
neighbours. -/
theorem topple_zs (g : ℤ → ℝ) (b : ℤ) :
    (zd 1).divTopple (fun x => 1 + g (x 0)) (ExercisesLine.site b) = fun x => 1 + (g (x 0) + max (g b) 0 / 2 *
      ((if x 0 + 1 = b then 1 else 0) + (if x 0 - 1 = b then 1 else 0) - 2 * (if x 0 = b then 1 else 0))) := by
  funext x
  have hd : ((zd 1).deg (ExercisesLine.site b) : ℝ) = 2 := by
    show (((2 * 1 : ℕ)) : ℝ) = 2
    norm_num
  have hb : 1 + g b - 1 = g b := by ring
  simp only [divTopple, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zd_laplacian_apply,
    Fin.sum_univ_one, single_zs, Pi.single_eq_same, hd, hb]
  ring

/-- (b), first claim (solution lines 4547-4548): `σ = 1 + δ_0` does not stabilize on `ℤ`, by `p.diracplusone` (b)
since the walk on `ℤ` is recurrent (`Polya.recurrent_one`). The argument of `p.diracplusone` (b): the least odometer
is the odometer `𝒢(0, ·)` of parallel toppling (`procOdometer_diracPlusOne`), infinite at `0`. -/
theorem expl_not_stabilizes : ¬ (zd 1).DivStabilizes (diracPlusOne 0 1) := by
  have hs := zd_isSimple 1
  have hsym := zd_isSymmetric 1
  have hc := zd_isStronglyConnected 1
  have hdeg : ∀ x, 0 < (zd 1).deg x := (zd 1).one_le_deg_of_isStronglyConnected hc
  have hodo : ∀ v, (zd 1).divOdometerInf (diracPlusOne 0 1) v = ENNReal.ofReal 1 * (zd 1).green 0 v := fun v => by
    rw [← (zd 1).procOdometer_parallelProc_eq_divOdometerInf hs hsym hc (diracPlusOne 0 1) v]
    exact DiracPlusOne.procOdometer_diracPlusOne (zd 1) hs hsym hdeg 0 1 zero_le_one v
  rw [(zd 1).divStabilizes_iff_nonempty hs hc]
  rintro ⟨f, hf⟩
  have h1 : (zd 1).divOdometerInf (diracPlusOne 0 1) 0 ≤ ENNReal.ofReal (f 0) := by
    unfold Digraph.divOdometerInf
    exact iInf₂_le f hf
  rw [hodo 0, DiracPlusOne.green_eq_top_of_recurrent (zd 1) hdeg hc 0 (recurrent_one 0) 0, ENNReal.ofReal_one,
    one_mul] at h1
  exact absurd h1 (by simp)

/-! ### The law of the walk on `ℤ`: support -/

/-- `p_n(b) ≠ 0` only for `|b| ≤ n` with `b ≡ n (mod 2)`. -/
theorem q_supp (n : ℕ) (b : ℤ) (h : q n b ≠ 0) : -(n : ℤ) ≤ b ∧ b ≤ n ∧ (b + n) % 2 = 0 := by
  by_cases hk : ∃ k : ℕ, b = 2 * (k : ℤ) - n
  · obtain ⟨k, rfl⟩ := hk
    rw [(q_closed n).1 k] at h
    split_ifs at h with hkn
    · omega
    · exact absurd rfl h
  · exact absurd ((q_closed n).2 b hk) h

/-! ### The rounds -/

/-- The `i`-th site toppled in round `n` (`i ≤ 2n`): first `-n + 1, -n + 3, …, n - 1`, then `-n, -n + 2, …, n`. -/
def sched (n i : ℕ) : ℤ := if i < n then -(n : ℤ) + 1 + 2 * i else -(n : ℤ) + 2 * ((i : ℤ) - n)

/-- The toppling sequence: time `k` lies in round `n = ⌊√k⌋`, at position `k - n²`. -/
def explSeq (k : ℕ) : Fin 1 → ℤ := ExercisesLine.site (sched (Nat.sqrt k) (k - Nat.sqrt k ^ 2))

theorem explSeq_eq (n i : ℕ) (hi : i ≤ n + n) : explSeq (n ^ 2 + i) = ExercisesLine.site (sched n i) := by
  unfold explSeq
  rw [Nat.sqrt_add_eq' n hi, Nat.add_sub_cancel_left]

/-- The sites of parity `n` among the first `j` of `-n, -n + 2, …`. -/
def inT (n j : ℕ) (a : ℤ) : Prop := -(n : ℤ) ≤ a ∧ a < -(n : ℤ) + 2 * j ∧ (a + n) % 2 = 0

instance (n j : ℕ) (a : ℤ) : Decidable (inT n j a) := by unfold inT; infer_instance

/-- The indicator of `inT n j`. -/
noncomputable def chi (n j : ℕ) (a : ℤ) : ℝ := if inT n j a then 1 else 0

theorem chi_nonneg (n j : ℕ) (a : ℤ) : 0 ≤ chi n j a := by unfold chi; split_ifs <;> norm_num

theorem chi_le_one (n j : ℕ) (a : ℤ) : chi n j a ≤ 1 := by unfold chi; split_ifs <;> norm_num

theorem chi_succ (n j : ℕ) (b : ℤ) : chi n (j + 1) b = chi n j b + if b = -(n : ℤ) + 2 * j then 1 else 0 := by
  unfold chi inT
  push_cast
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The excess after the first `j` topplings of the second phase of round `n`: the toppled sites have excess `0`,
and each of their neighbours received half of their mass `p_n`. -/
noncomputable def F (n j : ℕ) (a : ℤ) : ℝ :=
  q n a * (1 - chi n j a) + (q n (a - 1) * chi n j (a - 1) + q n (a + 1) * chi n j (a + 1)) / 2

theorem F_zero (n : ℕ) (a : ℤ) : F n 0 a = q n a := by
  have h : ∀ b, chi n 0 b = 0 := fun b => by
    unfold chi inT
    rw [if_neg (by push_cast; omega)]
  simp [F, h]

/-- One toppling of the second phase, in algebraic form. -/
theorem F_step_alg (f c c' : ℤ → ℝ) (w a : ℤ) (hc : ∀ b, c' b = c b + if b = w then 1 else 0) :
    f a * (1 - c a) + (f (a - 1) * c (a - 1) + f (a + 1) * c (a + 1)) / 2 +
      f w / 2 * ((if a + 1 = w then 1 else 0) + (if a - 1 = w then 1 else 0) - 2 * (if a = w then 1 else 0)) =
    f a * (1 - c' a) + (f (a - 1) * c' (a - 1) + f (a + 1) * c' (a + 1)) / 2 := by
  rw [hc a, hc (a - 1), hc (a + 1)]
  rcases em (a = w) with h0 | h0
  · have h1 : ¬ a - 1 = w := by omega
    have h2 : ¬ a + 1 = w := by omega
    rw [if_pos h0, if_neg h1, if_neg h2, ← h0]
    ring
  · rcases em (a - 1 = w) with h1 | h1
    · have h2 : ¬ a + 1 = w := by omega
      rw [if_neg h0, if_pos h1, if_neg h2, ← h1]
      ring
    · rcases em (a + 1 = w) with h2 | h2
      · rw [if_neg h0, if_neg h1, if_pos h2, ← h2]
        ring
      · rw [if_neg h0, if_neg h1, if_neg h2]
        ring

/-- After the whole round the excess is `p_{n+1}` (solution lines 4552-4553). -/
theorem F_last (n : ℕ) (a : ℤ) : F n (n + 1) a = q (n + 1) a := by
  have hT : ∀ b, q n b * chi n (n + 1) b = q n b := fun b => by
    by_cases h : q n b = 0
    · rw [h, zero_mul]
    · have := q_supp n b h
      unfold chi
      rw [if_pos (by unfold inT; push_cast; omega), mul_one]
  have hT' : ∀ b, q n b * (1 - chi n (n + 1) b) = 0 := fun b => by
    rw [mul_sub, mul_one, hT, sub_self]
  rw [F, hT', hT, hT, q_succ]
  ring

/-! ### `max_v p_n(v) = O(n^{-1/2})`, as printed (solution lines 4557-4568) -/

/-- By the ratio of consecutive binomial coefficients, `p_{2m}(0) = b_m = ∏_{j=1}^m (1 - 1/(2j))` (solution lines
4557-4561; `b_{j+1}/b_j = (2j+1)/(2j+2)`). -/
theorem bm_eq_prod (m : ℕ) : bm m = ∏ j ∈ Finset.range m, (1 - 1 / (2 * ((j : ℝ) + 1))) := by
  induction m with
  | zero => simp [bm]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h' : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hc : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m / ((m : ℝ) + 1) := by
      rw [← h']
      field_simp
    unfold bm
    rw [hc, pow_succ]
    field_simp
    ring

/-- `∏_{j=1}^m (1 - 1/(2j)) ≤ exp(-½ ∑_{j=1}^m 1/j)`, from `1 - x ≤ e^{-x}` (solution lines 4562-4564). -/
theorem prod_le_exp (m : ℕ) :
    ∏ j ∈ Finset.range m, (1 - 1 / (2 * ((j : ℝ) + 1))) ≤
      Real.exp (-(1 / 2) * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have : (1 : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · have := Real.add_one_le_exp (-(1 / (2 * ((j : ℝ) + 1))))
    have e : -(1 / 2 : ℝ) * (1 / ((j : ℝ) + 1)) = -(1 / (2 * ((j : ℝ) + 1))) := by
      rw [neg_mul, one_div_mul_one_div]
    rw [e]
    linarith

/-- `exp(-½ ∑_{j=1}^m 1/j) ≤ (m+1)^{-1/2}`, from `∑_{j=1}^m 1/j ≥ log(m+1)` (solution lines 4564-4565). -/
theorem exp_harmonic_le (m : ℕ) :
    Real.exp (-(1 / 2) * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hH : Real.log ((m : ℝ) + 1) ≤ ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1) := by
    have := log_add_one_le_harmonic m
    unfold harmonic at this
    push_cast at this
    simpa only [one_div] using this
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc Real.exp (-(1 / 2) * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1))
      ≤ Real.exp (Real.log ((m : ℝ) + 1) * (-(1 / 2))) := Real.exp_le_exp.2 (by linarith)
    _ = ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := (Real.rpow_def_of_pos hpos _).symm
    _ = 1 / Real.sqrt ((m : ℝ) + 1) := by
      simp only [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow, one_div]

/-- `p_{2m}(v) ≤ p_{2m}(0) = b_m`: the maximum is at the centre, by the ratio of consecutive binomial coefficients
(solution lines 4557-4559). -/
theorem q_two_mul_le (m : ℕ) (y : ℤ) : q (2 * m) y ≤ bm m := by
  refine (q_le_choose_middle (2 * m) y).trans (le_of_eq ?_)
  rw [bm, Nat.centralBinom_eq_two_mul_choose, show 2 * m / 2 = m by omega, pow_mul]
  norm_num

theorem inv_sqrt_le_book (m n : ℕ) (h : n ≤ 2 * m + 1) :
    1 / Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.sqrt_mul (by norm_num)]
  have : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast h
  exact Real.sqrt_le_sqrt (by linarith)

/-- `max_v p_n(v) = O(n^{-1/2})` (solution lines 4557-4568): `p_{2m}(v) ≤ b_m ≤ (m+1)^{-1/2}`, and by conditioning on the
first step `p_{2m+1}(v) = (p_{2m}(v-1) + p_{2m}(v+1))/2 ≤ max_w p_{2m}(w)`. -/
theorem q_le_book (n : ℕ) (y : ℤ) : q n y ≤ Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1) := by
  have hb := fun m => (bm_eq_prod m).le.trans ((prod_le_exp m).trans (exp_harmonic_le m))
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (q_two_mul_le m y).trans ((hb m).trans (inv_sqrt_le_book m _ (by omega)))
  · rw [q_succ]
    have h1 := q_two_mul_le m (y - 1)
    have h2 := q_two_mul_le m (y + 1)
    have : (q (2 * m) (y - 1) + q (2 * m) (y + 1)) / 2 ≤ bm m := by linarith
    exact this.trans ((hb m).trans (inv_sqrt_le_book m _ le_rfl))

section Config

variable (σ : (Fin 1 → ℤ) → ℝ)

theorem config_succ (k : ℕ) :
    (zd 1).divConfig σ explSeq (k + 1) = (zd 1).divTopple ((zd 1).divConfig σ explSeq k) (explSeq k) := rfl

/-- First phase of round `n`: the sites of parity opposite to `n` are stable (solution line 4550). -/
theorem expl_phase_one (n : ℕ) (h0 : (zd 1).divConfig σ explSeq (n ^ 2) = fun x => 1 + q n (x 0)) :
    ∀ i ≤ n, (zd 1).divConfig σ explSeq (n ^ 2 + i) = fun x => 1 + q n (x 0) := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    rw [← add_assoc, config_succ, ih (by omega), explSeq_eq n i (by omega)]
    have hs : sched n i = -(n : ℤ) + 1 + 2 * i := by unfold sched; rw [if_pos (by omega)]
    have hq : q n (sched n i) = 0 := by
      by_contra h
      have := q_supp n _ h
      rw [hs] at this
      omega
    rw [topple_zs, hq]
    simp

/-- Second phase of round `n`: toppling `-n, -n + 2, …` in turn (solution lines 4550-4553). -/
theorem expl_phase_two (n : ℕ)
    (h0 : (zd 1).divConfig σ explSeq (n ^ 2 + n) = fun x => 1 + q n (x 0)) :
    ∀ j ≤ n + 1, (zd 1).divConfig σ explSeq (n ^ 2 + n + j) = fun x => 1 + F n j (x 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [add_zero, h0]
    simp only [F_zero]
  | succ j ih =>
    intro hj
    rw [← add_assoc, config_succ, ih (by omega), add_assoc, explSeq_eq n (n + j) (by omega)]
    have hs : sched n (n + j) = -(n : ℤ) + 2 * j := by
      unfold sched
      rw [if_neg (by omega)]
      push_cast
      ring
    have hw : ∀ b, b = -(n : ℤ) + 2 * j ∨ b = -(n : ℤ) + 2 * j - 1 ∨ b = -(n : ℤ) + 2 * j + 1 → chi n j b = 0 :=
      fun b hb => by
        unfold chi inT
        rw [if_neg (by omega)]
    have hFw : F n j (-(n : ℤ) + 2 * j) = q n (-(n : ℤ) + 2 * j) := by
      rw [F, hw _ (Or.inl rfl), hw _ (Or.inr (Or.inl rfl)), hw _ (Or.inr (Or.inr rfl))]
      ring
    rw [hs, topple_zs, hFw, max_eq_left (q_nonneg n _)]
    funext x
    congr 1
    unfold F
    exact F_step_alg (q n) (chi n j) (chi n (j + 1)) _ (x 0) (chi_succ n j)

/-- After `n` rounds, that is `n²` topplings, the configuration is `1 + p_n` (solution line 4549). -/
theorem expl_config_round (hσ : σ = diracPlusOne 0 1) (n : ℕ) :
    (zd 1).divConfig σ explSeq (n ^ 2) = fun x => 1 + q n (x 0) := by
  induction n with
  | zero =>
    funext x
    show σ x = 1 + q 0 (x 0)
    rw [hσ]
    show (1 + if x = 0 then (1 : ℝ) else 0) = 1 + q 0 (x 0)
    simp only [q]
    congr 1
    refine if_congr ⟨fun h => by rw [h]; rfl, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Subsingleton.elim i 0]
    exact h
  | succ n ih =>
    have h1 := expl_phase_one σ n ih n le_rfl
    have h2 := expl_phase_two σ n h1 (n + 1) le_rfl
    rw [show (n + 1) ^ 2 = n ^ 2 + n + (n + 1) by ring, h2]
    simp only [F_last]

/-- The values `p_n(v)` are bounded above (by `q_le_book`), so `max_v p_n(v) = ⨆ v, p_n(v)`. -/
theorem bddAbove_range_q (n : ℕ) : BddAbove (Set.range (q n)) :=
  ⟨_, Set.forall_mem_range.2 fun y => q_le_book n y⟩

/-- (c), solution `chapter-solutions.tex` lines 4573-4574 at `65beea4`: "During round `n` the largest excess is at most
`max_v p_n(v)`". In the first phase the excess is `p_n` (`expl_phase_one`). In the second phase (`expl_phase_two`) a
toppled site of parity `n` has excess `0`, an untoppled one `p_n(x)`, and a site of the other parity, where `p_n`
vanishes (`q_supp`), has received at most `(p_n(x - 1) + p_n(x + 1))/2`. The excess is also nonnegative. -/
theorem expl_excess_le_iSup (hσ : σ = diracPlusOne 0 1) (k : ℕ) (x : Fin 1 → ℤ) :
    0 ≤ (zd 1).divConfig σ explSeq k x - 1 ∧
      (zd 1).divConfig σ explSeq k x - 1 ≤ ⨆ v, q (Nat.sqrt k) v := by
  have hk1 : Nat.sqrt k ^ 2 ≤ k := Nat.sqrt_le' k
  have hk2 : k < Nat.sqrt k ^ 2 + 2 * Nat.sqrt k + 1 := by
    calc k < (Nat.sqrt k).succ ^ 2 := Nat.lt_succ_sqrt' k
      _ = Nat.sqrt k ^ 2 + 2 * Nat.sqrt k + 1 := by rw [Nat.succ_eq_add_one]; ring
  set n := Nat.sqrt k with hn
  have hM : ∀ v, q n v ≤ ⨆ w, q n w := fun v => le_ciSup (bddAbove_range_q n) v
  have h0 := expl_config_round σ hσ n
  have hq0 := q_nonneg n (x 0)
  by_cases hi : k - n ^ 2 ≤ n
  · have := expl_phase_one σ n h0 (k - n ^ 2) hi
    rw [Nat.add_sub_cancel' hk1] at this
    rw [this]
    simp only [add_sub_cancel_left]
    exact ⟨hq0, hM _⟩
  · have h1 := expl_phase_one σ n h0 n le_rfl
    have e1 : k - n ^ 2 - n ≤ n + 1 := by
      generalize n ^ 2 = N at hk1 hk2 hi ⊢
      omega
    have e2 : n ^ 2 + n + (k - n ^ 2 - n) = k := by
      generalize n ^ 2 = N at hk1 hk2 hi ⊢
      omega
    have := expl_phase_two σ n h1 (k - n ^ 2 - n) e1
    rw [e2] at this
    rw [this]
    simp only [add_sub_cancel_left]
    set j := k - n ^ 2 - n
    have c0 := chi_nonneg n j (x 0)
    have c1 := chi_le_one n j (x 0)
    have d0 := chi_nonneg n j (x 0 - 1)
    have d1 := chi_le_one n j (x 0 - 1)
    have e0 := chi_nonneg n j (x 0 + 1)
    have e1 := chi_le_one n j (x 0 + 1)
    have qa := q_nonneg n (x 0 - 1)
    have qb := q_nonneg n (x 0 + 1)
    rw [F]
    constructor
    · have := mul_nonneg hq0 (sub_nonneg.2 c1)
      have := mul_nonneg qa d0
      have := mul_nonneg qb e0
      linarith
    · by_cases hx : q n (x 0) = 0
      · -- a site of the other parity: at most half of `p_n(x - 1) + p_n(x + 1)`
        rw [hx, zero_mul, zero_add]
        have := mul_le_mul_of_nonneg_left d1 qa
        have := mul_le_mul_of_nonneg_left e1 qb
        have := hM (x 0 - 1)
        have := hM (x 0 + 1)
        linarith
      · -- a site of parity `n`: its neighbours carry no `p_n`
        have hp := q_supp n (x 0) hx
        have ha : q n (x 0 - 1) = 0 := by
          by_contra h
          have := q_supp n _ h
          omega
        have hb : q n (x 0 + 1) = 0 := by
          by_contra h
          have := q_supp n _ h
          omega
        rw [ha, hb, zero_mul, zero_mul, add_zero, zero_div, add_zero]
        have := mul_le_mul_of_nonneg_left (sub_le_self 1 c0) hq0
        have := hM (x 0)
        linarith

/-- (c), solution lines 4573-4574 and 4566-4568 at `65beea4`: the largest excess after `k` topplings is at most
`max_v p_n(v) ≤ A/√(n + 1)` with `n = ⌊√k⌋` the round of time `k`, for `A` with `p_m ≤ A/√(m+1)` (`A = √2` by
`q_le_book`: "`max_v p_n(v) = O(n^{-1/2})`"). -/
theorem expl_excess_le (hσ : σ = diracPlusOne 0 1) (A : ℝ)
    (hqA : ∀ (m : ℕ) (y : ℤ), q m y ≤ A / Real.sqrt ((m : ℝ) + 1)) (k : ℕ) (x : Fin 1 → ℤ) :
    0 ≤ (zd 1).divConfig σ explSeq k x - 1 ∧
      (zd 1).divConfig σ explSeq k x - 1 ≤ A / Real.sqrt ((Nat.sqrt k : ℝ) + 1) := by
  obtain ⟨h0, h1⟩ := expl_excess_le_iSup σ hσ k x
  exact ⟨h0, h1.trans (ciSup_le fun v => hqA (Nat.sqrt k) v)⟩

/-- (b): the configurations converge to `1` (solution lines 4568-4571 at `65beea4`: `p_n(v) → 0`). FILL (the solution
names only the configurations `1 + p_n` at the ends of the rounds): during round `n` the excess lies between `0` and
`max_v p_n(v)` (`expl_excess_le`, the bound printed in (c)). -/
theorem expl_tendsto (hσ : σ = diracPlusOne 0 1) (x : Fin 1 → ℤ) :
    Tendsto (fun k => (zd 1).divConfig σ explSeq k x) atTop (𝓝 1) := by
  obtain ⟨A, hqA⟩ : ∃ A : ℝ, ∀ (m : ℕ) (y : ℤ), q m y ≤ A / Real.sqrt ((m : ℝ) + 1) :=
    ⟨Real.sqrt 2, q_le_book⟩
  have hsq : Tendsto (fun k : ℕ => Real.sqrt ((Nat.sqrt k : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨⌈b ^ 2⌉₊ ^ 2, fun k hk => ?_⟩
    have h1 : ⌈b ^ 2⌉₊ ≤ Nat.sqrt k := Nat.le_sqrt'.2 hk
    have h2 : b ^ 2 ≤ (Nat.sqrt k : ℝ) + 1 := by
      have : b ^ 2 ≤ (⌈b ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have : (⌈b ^ 2⌉₊ : ℝ) ≤ Nat.sqrt k := by exact_mod_cast h1
      linarith
    exact (le_abs_self b).trans (Real.abs_le_sqrt h2)
  have hup : Tendsto (fun k : ℕ => 1 + A / Real.sqrt ((Nat.sqrt k : ℝ) + 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := A)).div_atTop hsq
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) (fun k => ?_)
  · have := (expl_excess_le σ hσ A hqA k x).1
    show 1 ≤ _
    linarith
  · have := (expl_excess_le σ hσ A hqA k x).2
    show _ ≤ 1 + _
    linarith

/-- (c), solution lines 4573-4581 at `65beea4`: after `k ≥ 1` topplings the largest excess is at most `A k^{-1/4}`
(`max_v p_n(v) ≤ A (n+1)^{-1/2}` during round `n`, `expl_excess_le`), since "the first `n` rounds contain `n²`
topplings" (round `n = ⌊√k⌋` starts at time `n²`, so `k < (n + 1)²`); `α = 1/4`. -/
theorem expl_excess_rpow (hσ : σ = diracPlusOne 0 1) (A : ℝ) (hA : 0 < A)
    (hqA : ∀ (m : ℕ) (y : ℤ), q m y ≤ A / Real.sqrt ((m : ℝ) + 1)) (k : ℕ) (hk : 1 ≤ k) (x : Fin 1 → ℤ) :
    (zd 1).divConfig σ explSeq k x - 1 ≤ A * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
  refine (expl_excess_le σ hσ A hqA k x).2.trans ?_
  set n := Nat.sqrt k
  have hk2 : k < (n + 1) ^ 2 := by
    calc k < (Nat.sqrt k).succ ^ 2 := Nat.lt_succ_sqrt' k
      _ = (n + 1) ^ 2 := rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk0 _
  have hle : (k : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    have h1 : (k : ℝ) ≤ ((n : ℝ) + 1) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast hk2.le
    calc (k : ℝ) ^ (1 / 4 : ℝ) ≤ (((n : ℝ) + 1) ^ (2 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hk0.le h1 (by norm_num)
      _ = Real.sqrt ((n : ℝ) + 1) := by
          rw [← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
          norm_num
  rw [Real.rpow_neg hk0.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hkpos hle) hA.le

end Config

/-- Every site is toppled in every round `n` with `|v| < n` (solution lines 4569-4570), so `explSeq` is
thorough. -/
theorem expl_thorough : IsThorough explSeq := by
  intro x
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  set b := x 0 with hbdef
  set n := a + 1 + b.natAbs with hn
  have hab := Int.natAbs_eq b
  have hb1 : -(n : ℤ) < b := by omega
  have hb2 : b < n := by omega
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b + n by omega)
  have hx : ∀ i, i ≤ n + n → sched n i = b → explSeq (n ^ 2 + i) = x := fun i hi hs => by
    rw [explSeq_eq n i hi, hs]
    exact zs_eta x
  have hn2 : a < n ^ 2 := by
    have : 1 ≤ n := by omega
    have : a < n := by omega
    nlinarith
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · refine ⟨n ^ 2 + (n + m), hx _ (by omega) ?_, lt_of_lt_of_le hn2 (Nat.le_add_right _ _)⟩
    unfold sched
    rw [if_neg (by omega)]
    push_cast at ht ⊢
    omega
  · refine ⟨n ^ 2 + m, hx _ (by omega) ?_, lt_of_lt_of_le hn2 (Nat.le_add_right _ _)⟩
    unfold sched
    rw [if_pos (by omega)]
    push_cast at ht ⊢
    omega

end LaplacianGrowth.Explodes
