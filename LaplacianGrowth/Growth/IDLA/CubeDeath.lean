import LaplacianGrowth.Growth.IDLA.CubeDeathShell

/-!
# `l.cubedeath`: a particle reaches the innermost cube only with exponentially small probability

`chapter-idla-single-source.tex` (book pin `65beea4`; the lines are the same at `e62dbdb`): `l.cubedeath`, statement lines 608-621, proof lines 623-717.
Line numbers below are lines of this file of the book.

Setting (lines 610-620): `O ⊂ ℤ^d ∖ 𝒬(0, 3ρ)` (any set), `k` additional particles released one at a time from the
sites `s 0, …, s (k - 1)` outside `𝒬(0, 3ρ)`; the occupied set when particle `j` is released is `releaseRun d O s ω j`
(`Defs.lean`), and particle `j` visits a set `Q` if its walk is in `Q` at some time up to its settling time, the
hitting time of the unoccupied sites (lines 659-660, the settling time included): `ParticleVisits d O s ω j Q`.
`Lemma l.thetrenches` is the hypothesis `htr` of `cubedeath`, the body of `Book.Statement.l_thetrenches`.

Map of the proof:

* Constants and radii (lines 628-634): `p` from `l.thetrenches`, `q = (1 + p)/2`, `b = ((1 - q^{1/d})/18)^d`,
  `R_j = 2ρ + ⌊(j/b)^{1/d}⌋`, `V_j` the number of additional particles that visit `𝒬(0, R_j)`
  (`visitCount d O s ω k ↑(zdCube d 0 R_j)`), `2ρ ≤ R_j ≤ 3ρ`, `V_j` nondecreasing in `j` (`visitCount_mono_right`),
  `V_k ≤ k` (`visitCount_le`).
* Step 1 (lines 636-680), for `1 ≤ j ≤ k` and `i ≤ qj`: `P{V_j ≤ j and V_i > qj} ≤ e^{-c₁ j}`.
  - The shell `R_j - R_i - 1 ≥ 16 j^{1/d}` and `2^{-2d-4} h^d ≥ j` (lines 643-651): `cubedeath_shell_gap`,
    `le_pow_div_of_shell_gap`.
  - The first `j` particles entering `𝒬(0, R_j)`: the cube is initially empty, so the occupied sites in it were settled
    by earlier particles that entered it (lines 653-656, `card_addedRun_inter_le`); the entrance site lies outside
    `𝒬(0, R_j - 1)` (lines 656-657, `walkPath_hitTime_zdCube_notMem`, each step changing each coordinate by at most one,
    `zd_stepTo_sub_le`).
  - The strong Markov property at the entrance time and `l.thetrenches` (lines 657-661):
    `driverLaw_settleVisit_le_of_entrance`, `driverLaw_settleVisit_cube_le`; given the earlier walks, the walk of a
    particle is an independent walk (line 616; `lintegral_walksLaw_eq_update`, `lintegral_indicator_shellWeight_le`).
  - `M_t` (lines 663-665, `firstVisitCount`) and `E 2^{M_t} ≤ (1 + p) E 2^{M_{t-1}}`, `E 2^{M_j} ≤ (1 + p)^j`
    (lines 665-668): `two_pow_firstVisitCount_succ_le`, `sum_indicator_shellWeight_le`,
    `lintegral_two_pow_firstVisitCount_le`.
  - `M_j = V_i` on `{V_j ≤ j}` (lines 668-670, `firstVisitCount_eq_visitCount`) and Markov's inequality (lines
    670-680): `walksLaw_shell_le`, `walksLaw_shell_cube_le`, `cubedeath_moment_bound`.
* Step 2 (lines 692-701): if an additional particle visits `𝒬(0, ρ)`, then `V_0 ≥ ρ + 1`
  (`visitCount_two_rho_of_visit`).
* Step 3 (lines 703-716): the least `j` with `V_j ≤ j`, the union bound over `ρ < j ≤ k`, and
  `∑_{j>ρ} e^{-c₁ j} = e^{-c₁ρ}/(e^{c₁} - 1)` (the value of the series, `tsum_expTail`; the finite union is bounded by
  it, `sum_exp_Ioc_le`); the lemma, `cubedeath`.

FILL (steps the book leaves out):

* the conditioning "given everything that happened before its entrance" (lines 660-661, 665-666) as an integral: the
  index `n` of the `t`-th particle entering `𝒬(0, R_j)` is summed over, on `{n is the t-th}` the weight `2^{M_{t-1}}`
  is a function of the walks of the particles before `n` (`shellWeight`), and the walk of particle `n` is integrated
  out with the earlier walks fixed (`lintegral_walksLaw_eq_update`, from `map_update_walksLaw` of `Product.lean`);
* "each step changes `|x|_∞` by at most one, so before its first visit to `𝒬(0, ρ)` it visits a site `x` for each of the
  values `ρ + 1, …, 2ρ`" (lines 694-696): the site where the walk first enters `𝒬(0, ℓ)` has `|x|_∞ = ℓ`
  (`walkPath_hitTime_zdCube_notMem`);
* the real-number computations of lines 643-651 and 673-680, and the geometric sum of lines 711-714.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA
open LaplacianGrowth

variable {d : ℕ}

/-! ### The real-number computations of Steps 1 and 3 -/

/-- Lines 643-647: with `b = ((1 - q^{1/d})/18)^d` and `i ≤ qj`, `j ≥ 1`, the integer parts of `(j/b)^{1/d}` and
`(i/b)^{1/d}` differ by `h + 1` with `h ≥ 16 j^{1/d}` (`R_j - R_i - 1 ≥ 18 j^{1/d} - 2 ≥ 16 j^{1/d}`, using
`⌊t⌋ > t - 1`). -/
theorem cubedeath_shell_gap (hd : 2 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {i j : ℕ} (hj : 1 ≤ j)
    (hij : (i : ℝ) ≤ q * j) :
    ∃ h : ℕ, ⌊((j : ℝ) / ((1 - q ^ (1 / (d : ℝ))) / 18) ^ d) ^ (1 / (d : ℝ))⌋₊ =
        ⌊((i : ℝ) / ((1 - q ^ (1 / (d : ℝ))) / 18) ^ d) ^ (1 / (d : ℝ))⌋₊ + h + 1 ∧
      16 * (j : ℝ) ^ (1 / (d : ℝ)) ≤ h := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hqe : q ^ (1 / (d : ℝ)) < 1 := Real.rpow_lt_one hq0.le hq1 he0
  have hβ0 : 0 < (1 - q ^ (1 / (d : ℝ))) / 18 := by
    apply div_pos _ (by norm_num)
    linarith
  have hy : ∀ x : ℝ, 0 ≤ x →
      (x / ((1 - q ^ (1 / (d : ℝ))) / 18) ^ d) ^ (1 / (d : ℝ)) =
        x ^ (1 / (d : ℝ)) / ((1 - q ^ (1 / (d : ℝ))) / 18) := by
    intro x hx
    have hpow : ∀ y : ℝ, 0 ≤ y → (y ^ d) ^ (1 / (d : ℝ)) = y := fun y hy => by
      rw [one_div, Real.pow_rpow_inv_natCast hy (by omega)]
    rw [Real.div_rpow hx (pow_nonneg hβ0.le d), hpow _ hβ0.le]
  rw [hy _ (Nat.cast_nonneg j), hy _ (Nat.cast_nonneg i)]
  set e : ℝ := 1 / (d : ℝ) with he
  set β : ℝ := (1 - q ^ e) / 18 with hβ
  have hje : 1 ≤ (j : ℝ) ^ e := Real.one_le_rpow (by exact_mod_cast hj) he0.le
  have hie : (i : ℝ) ^ e ≤ q ^ e * (j : ℝ) ^ e := by
    rw [← Real.mul_rpow hq0.le (Nat.cast_nonneg j)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg i) hij he0.le
  have hdiff : 18 * (j : ℝ) ^ e ≤ (j : ℝ) ^ e / β - (i : ℝ) ^ e / β := by
    rw [← sub_div, le_div_iff₀ hβ0, hβ]
    nlinarith
  have hfj := Nat.lt_floor_add_one ((j : ℝ) ^ e / β)
  have hfi := Nat.floor_le (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) e) hβ0.le)
  have hgapR : (⌊(i : ℝ) ^ e / β⌋₊ : ℝ) + 17 < ⌊(j : ℝ) ^ e / β⌋₊ := by linarith
  have hgapN : ⌊(i : ℝ) ^ e / β⌋₊ + 17 < ⌊(j : ℝ) ^ e / β⌋₊ := by exact_mod_cast hgapR
  refine ⟨⌊(j : ℝ) ^ e / β⌋₊ - ⌊(i : ℝ) ^ e / β⌋₊ - 1, by omega, ?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- Line 651: `h ≥ 16 j^{1/d}` gives `2^{-2d-4} h^d ≥ 2^{2d-4} j ≥ j`. -/
theorem le_pow_div_of_shell_gap (hd : 2 ≤ d) {j h : ℕ} (hh : 16 * (j : ℝ) ^ (1 / (d : ℝ)) ≤ h) :
    (j : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h16 : (16 : ℝ) ^ d * j ≤ (h : ℝ) ^ d := by
    have := pow_le_pow_left₀ (by positivity) hh d
    rwa [mul_pow, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg j) (by omega)] at this
  have h2 : (2 : ℝ) ^ (2 * d + 4) ≤ 16 ^ d := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Lines 673-680: `2^{-qj} (1 + p)^j = (q 2^{1-q})^j ≤ e^{-c₁ j}` with `1 + p = 2q`, `log q ≤ q - 1` and
`c₁ = (1 - q)(1 - log 2)`. -/
theorem cubedeath_moment_bound {p q : ℝ} (hp : 0 ≤ p) (hq : q = (1 + p) / 2) (j : ℕ) :
    (1 + ENNReal.ofReal p) ^ j / ENNReal.ofReal (2 ^ (q * j)) ≤
      ENNReal.ofReal (Real.exp (-((1 - q) * (1 - Real.log 2)) * j)) := by
  have hq0 : 0 < q := by rw [hq]; linarith
  have h2 : (0 : ℝ) < 2 ^ (q * j) := Real.rpow_pos_of_pos two_pos _
  rw [show (1 + ENNReal.ofReal p) ^ j = ENNReal.ofReal ((1 + p) ^ j) by
      rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hp, ENNReal.ofReal_one],
    ← ENNReal.ofReal_div_of_pos h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : Real.log (1 + p) = Real.log 2 + Real.log q := by
    rw [← Real.log_mul two_ne_zero hq0.ne']
    congr 1
    rw [hq]
    ring
  have hlq := Real.log_le_sub_one_of_pos hq0
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (show (0 : ℝ) < 1 + p by linarith), ← Real.exp_nat_mul,
    ← Real.exp_sub]
  refine Real.exp_le_exp.2 ?_
  rw [hlog]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left hlq hj]

/-- The terms of the series `∑_{j > ρ} e^{-c j}` (lines 711-714), as a series over all `j ∈ ℕ` with the terms `j ≤ ρ` set to `0`. -/
noncomputable def expTail (c : ℝ) (ρ j : ℕ) : ℝ := if ρ < j then Real.exp (-c * j) else 0

theorem expTail_nonneg (c : ℝ) (ρ j : ℕ) : 0 ≤ expTail c ρ j := by
  unfold expTail
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The series `∑_{j > ρ} e^{-c j}` converges for `c > 0` (it is dominated by the geometric series of ratio `e^{-c} < 1`). -/
theorem summable_expTail {c : ℝ} (hc : 0 < c) (ρ : ℕ) : Summable (expTail c ρ) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (expTail_nonneg c ρ) fun j => ?_
  unfold expTail
  split_ifs
  · rw [← Real.exp_nat_mul, mul_comm]
  · exact pow_nonneg hr0 j

/-- Lines 711-714, the value of the series: `∑_{j > ρ} e^{-c₁ j} = e^{-c₁ρ}/(e^{c₁} - 1)`. After the shift `j = ρ + 1 + i` it is the
geometric series `e^{-c(ρ+1)} ∑_i e^{-c i} = e^{-c(ρ+1)}/(1 - e^{-c})`. -/
theorem tsum_expTail {c : ℝ} (hc : 0 < c) (ρ : ℕ) :
    ∑' j, expTail c ρ j = 1 / (Real.exp c - 1) * Real.exp (-c * ρ) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hterm : ∀ j : ℕ, Real.exp (-c * j) = Real.exp (-c) ^ j := fun j => by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [← (summable_expTail hc ρ).sum_add_tsum_nat_add (ρ + 1)]
  have h1 : ∑ i ∈ Finset.range (ρ + 1), expTail c ρ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      unfold expTail
      rw [if_neg (by omega)]
  have h2 : (fun i => expTail c ρ (i + (ρ + 1))) = fun i => Real.exp (-c) ^ (ρ + 1) * Real.exp (-c) ^ i := by
    funext i
    unfold expTail
    rw [if_pos (by omega), hterm, ← pow_add, add_comm]
  rw [h1, zero_add, h2, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, hterm, pow_succ]
  have hfrac : Real.exp (-c) * (1 - Real.exp (-c))⁻¹ = 1 / (Real.exp c - 1) := by
    rw [Real.exp_neg]
    have hE : 1 < Real.exp c := by linarith [Real.add_one_lt_exp hc.ne']
    have h0 : Real.exp c - 1 ≠ 0 := by linarith
    field_simp
  rw [mul_assoc, hfrac, mul_comm]

/-- Lines 711-714: `∑_{ρ < j ≤ k} e^{-c₁ j} ≤ ∑_{j > ρ} e^{-c₁ j} = e^{-c₁ρ}/(e^{c₁} - 1)`: the finite sum is a partial sum of the series
of nonnegative terms `expTail` (`Summable.sum_le_tsum`), whose value is `tsum_expTail`. -/
theorem sum_exp_Ioc_le {c : ℝ} (hc : 0 < c) (ρ k : ℕ) :
    ∑ j ∈ Finset.Ioc ρ k, Real.exp (-c * j) ≤ 1 / (Real.exp c - 1) * Real.exp (-c * ρ) := by
  calc ∑ j ∈ Finset.Ioc ρ k, Real.exp (-c * j) = ∑ j ∈ Finset.Ioc ρ k, expTail c ρ j :=
        Finset.sum_congr rfl fun j hj => by
          unfold expTail
          rw [if_pos (Finset.mem_Ioc.1 hj).1]
    _ ≤ ∑' j, expTail c ρ j := (summable_expTail hc ρ).sum_le_tsum _ fun j _ => expTail_nonneg c ρ j
    _ = 1 / (Real.exp c - 1) * Real.exp (-c * ρ) := tsum_expTail hc ρ

/-! ### Step 2 -/

/-- Step 2 (lines 692-701): if additional particle `m` visits `𝒬(0, ρ)`, then `V_0 ≥ ρ + 1`. Before its visit, its walk
enters `𝒬(0, ℓ)` at a site with `|x|_∞ = ℓ` for each `ℓ = ρ + 1, …, 2ρ` (FILL, `walkPath_hitTime_zdCube_notMem`); these
`ρ` distinct sites of `𝒬(0, 2ρ)` are not in `O` and are occupied when visited, since the particle has not settled
yet; so `ρ` earlier particles settled at them and visit `𝒬(0, 2ρ)` (`card_addedRun_inter_le`), and so does `m`. -/
theorem visitCount_two_rho_of_visit (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) {ρ k m : ℕ}
    (hm : m < k) (hO : ∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) (hsm : s m ∉ zdCube d 0 (3 * ρ))
    (hv : ParticleVisits d O s ω m ↑(zdCube d 0 ρ)) :
    ρ + 1 ≤ visitCount d O s ω k ↑(zdCube d 0 (2 * ρ)) := by
  obtain ⟨t, ht, hpt⟩ := hv
  have hpt' : (zd d).walkPath (s m) (ω m) t ∈ zdCube d 0 ρ := hpt
  -- the site where the walk first enters `𝒬(0, ℓ)`, for `ρ < ℓ ≤ 2ρ`
  have hentry : ∀ ℓ : ℕ, ρ < ℓ → ℓ ≤ 2 * ρ → ∃ u : ℕ, u < t ∧
      (zd d).walkPath (s m) (ω m) u ∈ zdCube d 0 ℓ ∧ (zd d).walkPath (s m) (ω m) u ∉ zdCube d 0 (ℓ - 1) := by
    intro ℓ hℓ1 hℓ2
    have hle : Digraph.hitTime (zdCube d 0 ℓ : Set (Fin d → ℤ)) ((zd d).walkPath (s m) (ω m)) ≤ t :=
      Digraph.hitT_le_of_mem _ _ t (zdCube_zero_mono hℓ1.le hpt')
    obtain ⟨u, hu, huH⟩ := Digraph.hitT_attain _ _ (ne_top_of_le_ne_top (ENat.coe_ne_top t) hle)
    have hx : s m ∉ zdCube d 0 ((ℓ - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact fun h => hsm (zdCube_zero_mono (by omega) h)
    have hnot : (zd d).walkPath (s m) (ω m) u ∉ zdCube d 0 (ℓ - 1) := by
      refine walkPath_hitTime_zdCube_notMem hx ?_
      rw [Nat.sub_add_cancel (by omega)]
      exact huH
    have hut : u ≤ t := by
      rw [huH] at hle
      exact_mod_cast hle
    have hne : u ≠ t := fun h => hnot (h ▸ zdCube_zero_mono (by omega) hpt')
    exact ⟨u, lt_of_le_of_ne hut hne, hu, hnot⟩
  choose! U hUt hUin hUout using hentry
  -- these sites are occupied sites of `𝒬(0, 2ρ)` added by earlier particles
  have hmaps : Set.MapsTo (fun ℓ => (zd d).walkPath (s m) (ω m) (U ℓ)) ↑(Finset.Ioc ρ (2 * ρ))
      ↑(addedRun d O s ω m ∩ zdCube d 0 (2 * ρ)) := by
    intro ℓ hℓ
    rw [Finset.coe_Ioc, Set.mem_Ioc] at hℓ
    have hocc : (zd d).walkPath (s m) (ω m) (U ℓ) ∈ releaseRun d O s ω m :=
      mem_of_lt_hitTime (lt_of_lt_of_le (by exact_mod_cast hUt ℓ hℓ.1 hℓ.2) ht)
    rw [releaseRun_eq_union] at hocc
    have hcube : (zd d).walkPath (s m) (ω m) (U ℓ) ∈ zdCube d 0 (2 * ρ) :=
      zdCube_zero_mono hℓ.2 (hUin ℓ hℓ.1 hℓ.2)
    rcases hocc with hO' | hA
    · exact absurd (zdCube_zero_mono (by omega) hcube) (hO _ hO')
    · exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hA, hcube⟩)
  -- they are distinct: the one for `ℓ` lies in `𝒬(0, ℓ)`, the one for `ℓ' > ℓ` outside `𝒬(0, ℓ' - 1)`
  have hinj : Set.InjOn (fun ℓ => (zd d).walkPath (s m) (ω m) (U ℓ)) ↑(Finset.Ioc ρ (2 * ρ)) := by
    intro ℓ hℓ ℓ' hℓ' heq
    rw [Finset.coe_Ioc, Set.mem_Ioc] at hℓ hℓ'
    have heq' : (zd d).walkPath (s m) (ω m) (U ℓ) = (zd d).walkPath (s m) (ω m) (U ℓ') := heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine hUout ℓ' hℓ'.1 hℓ'.2 ?_
      rw [← heq']
      exact zdCube_zero_mono (by omega) (hUin ℓ hℓ.1 hℓ.2)
    · refine hUout ℓ hℓ.1 hℓ.2 ?_
      rw [heq']
      exact zdCube_zero_mono (by omega) (hUin ℓ' hℓ'.1 hℓ'.2)
  have hcard : ρ ≤ (addedRun d O s ω m ∩ zdCube d 0 (2 * ρ)).card := by
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Nat.card_Ioc] at this
    omega
  have hvm : ParticleVisits d O s ω m ↑(zdCube d 0 (2 * ρ)) :=
    ⟨t, ht, Finset.mem_coe.2 (zdCube_zero_mono (by omega) hpt')⟩
  have h1 := card_addedRun_inter_le O s ω (zdCube d 0 (2 * ρ)) m
  have h2 := visitCount_mono O s ω (↑(zdCube d 0 (2 * ρ)) : Set (Fin d → ℤ)) (show m + 1 ≤ k by omega)
  classical
  rw [visitCount_succ, if_pos hvm] at h2
  omega

/-- The radii of lines 630-634: `R_j = 2ρ + ⌊(j/b)^{1/d}⌋` is nondecreasing in `j`, `R_0 = 2ρ`, and, since `k ≤ bρ^d`,
`R_j ≤ 3ρ` for `j ≤ k`. -/
theorem cubedeath_radii (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 < b) {ρ k : ℕ} (hkb : (k : ℝ) ≤ b * (ρ : ℝ) ^ d)
    (R : ℕ → ℕ) (hR : ∀ j, R j = 2 * ρ + ⌊((j : ℝ) / b) ^ (1 / (d : ℝ))⌋₊) :
    (∀ j ≤ k, R j ≤ 3 * ρ) ∧ (∀ i j : ℕ, i ≤ j → R i ≤ R j) ∧ R 0 = 2 * ρ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hRle : ∀ j ≤ k, R j ≤ 3 * ρ := by
    intro j hj
    rw [hR j]
    have h1 : (j : ℝ) / b ≤ (ρ : ℝ) ^ d := by
      rw [div_le_iff₀ hb0]
      have : (j : ℝ) ≤ k := by exact_mod_cast hj
      linarith
    have h2 : ((j : ℝ) / b) ^ (1 / (d : ℝ)) ≤ ρ := by
      calc ((j : ℝ) / b) ^ (1 / (d : ℝ)) ≤ ((ρ : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
            Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg j) hb0.le) h1 he0.le
        _ = ρ := by rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg ρ) (by omega)]
    have := Nat.floor_le_of_le h2
    omega
  have hRmono : ∀ i j : ℕ, i ≤ j → R i ≤ R j := by
    intro i j hij
    rw [hR i, hR j]
    have : ((i : ℝ) / b) ^ (1 / (d : ℝ)) ≤ ((j : ℝ) / b) ^ (1 / (d : ℝ)) := by
      apply Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg i) hb0.le) _ he0.le
      gcongr
    have := Nat.floor_mono this
    omega
  have hR0 : R 0 = 2 * ρ := by
    rw [hR 0, Nat.cast_zero, zero_div, Real.zero_rpow he0.ne', Nat.floor_zero, add_zero]
  exact ⟨hRle, hRmono, hR0⟩

/-- Steps 2 and 3 (lines 692-716): if an additional particle visits `𝒬(0, ρ)`, then `V_0 > ρ` (Step 2,
`visitCount_two_rho_of_visit`), and the least `j ≤ k` with `V_j ≤ j` has `j > ρ` and `V_{⌊qj⌋} > qj` (Step 3), so the event
lies in the union over `ρ < j ≤ k` of the events of `eq:cubedeath-one-shell` with `i = ⌊qj⌋`. -/
theorem cubedeath_subset_iUnion (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) {ρ k : ℕ}
    (hO : ∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) (hs : ∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (R : ℕ → ℕ) (hRmono : ∀ i j : ℕ, i ≤ j → R i ≤ R j) (hR0 : R 0 = 2 * ρ) :
    {ω : ℕ → ℕ → ℝ | ∃ j < k, ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ} ⊆
      ⋃ j ∈ Finset.Ioc ρ k, {ω | visitCount d O s ω k ↑(zdCube d 0 (R j)) ≤ j ∧
        q * j < visitCount d O s ω k ↑(zdCube d 0 (R ⌊q * j⌋₊))} := by
  rintro ω ⟨m, hm, hv⟩
  -- Step 2
  have h2 : ρ + 1 ≤ visitCount d O s ω k ↑(zdCube d 0 (R 0)) := by
    rw [hR0]
    exact visitCount_two_rho_of_visit O s ω hm hO (hs m hm) hv
  -- Step 3: the least `j` with `V_j ≤ j`
  have hex : ∃ j, j ≤ k ∧ visitCount d O s ω k ↑(zdCube d 0 (R j)) ≤ j :=
    ⟨k, le_rfl, visitCount_le O s ω k _⟩
  obtain ⟨hj₀k, hVj₀⟩ := Nat.find_spec hex
  have hmono : visitCount d O s ω k ↑(zdCube d 0 (R 0)) ≤
      visitCount d O s ω k ↑(zdCube d 0 (R (Nat.find hex))) :=
    visitCount_mono_right O s ω k (Finset.coe_subset.2 (zdCube_zero_mono (hRmono 0 _ (Nat.zero_le _))))
  have hj₀ρ : ρ + 1 ≤ Nat.find hex := by omega
  have hj₀pos : (0 : ℝ) < Nat.find hex := by exact_mod_cast (show 0 < Nat.find hex by omega)
  have hqj : q * (Nat.find hex : ℕ) < (Nat.find hex : ℕ) := by nlinarith
  have hfl : ⌊q * (Nat.find hex : ℕ)⌋₊ < Nat.find hex := (Nat.floor_lt (by positivity)).2 hqj
  have hmin := Nat.find_min hex hfl
  have hV : ⌊q * (Nat.find hex : ℕ)⌋₊ <
      visitCount d O s ω k ↑(zdCube d 0 (R ⌊q * (Nat.find hex : ℕ)⌋₊)) := by
    by_contra hcon
    exact hmin ⟨by omega, not_lt.1 hcon⟩
  simp only [Set.mem_iUnion, Finset.mem_Ioc, Set.mem_setOf_eq, exists_prop]
  refine ⟨Nat.find hex, ⟨by omega, hj₀k⟩, hVj₀, ?_⟩
  have h3 := Nat.lt_floor_add_one (q * (Nat.find hex : ℕ))
  have h4 : ((⌊q * (Nat.find hex : ℕ)⌋₊ : ℕ) : ℝ) + 1 ≤
      visitCount d O s ω k ↑(zdCube d 0 (R ⌊q * (Nat.find hex : ℕ)⌋₊)) := by
    exact_mod_cast hV
  linarith

/-! ### The lemma -/

/-- `l.cubedeath` (lines 608-621), proved as printed (lines 623-717), with `l.thetrenches` (lines 540-553) as the
hypothesis `htr`, the body of `Book.Statement.l_thetrenches`: there are `b, c₀, c₁ > 0` such that, for `ρ, k ≥ 1` with
`k ≤ b ρ^d`, settled particles on `O ⊂ ℤ^d ∖ 𝒬(0, 3ρ)` and `k` additional particles released from sites outside
`𝒬(0, 3ρ)`, the probability that an additional particle visits `𝒬(0, ρ)` by its settling time is at most
`c₀ e^{-c₁ρ}`. The constants are those of lines 628-636 and 716: `q = (1 + p)/2`, `b = ((1 - q^{1/d})/18)^d`,
`c₁ = (1 - q)(1 - log 2)`, `c₀ = 1/(e^{c₁} - 1)`. Assembly in the printed order: the radii (`cubedeath_radii`, lines
630-634), Step 1 (lines 636-680), Steps 2 and 3 (`cubedeath_subset_iUnion`, lines 692-716) and the union bound
(lines 708-716). -/
theorem cubedeath
    (htr : ∀ d : ℕ, 2 ≤ d → ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ h ρ : ℕ, 1 ≤ ρ → 16 ≤ h → ∀ O : Set (Fin d → ℤ),
        ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) →
        ∀ x : Fin d → ℤ, x ∉ zdCube d 0 (ρ + h) →
          (driverLaw {ω | Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≠ ⊤ ∧
              Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≤
                Digraph.hitTime Oᶜ ((zd d).walkPath x ω)}).toReal ≤ p) :
    ∀ d : ℕ, 2 ≤ d → ∃ b c₀ c₁ : ℝ, 0 < b ∧ 0 < c₀ ∧ 0 < c₁ ∧
      ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
        ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
        ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
          (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
              (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
                (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
            c₀ * Real.exp (-c₁ * ρ) := by
  intro d hd
  -- the constants (lines 628-629, 636, 716)
  obtain ⟨p, hp0, hp1, htrd⟩ := htr d hd
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 + p) / 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he0 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((1 - q ^ (1 / (d : ℝ))) / 18) ^ d := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    apply pow_pos
    have := Real.rpow_lt_one hq0.le hq1 he0
    apply div_pos _ (by norm_num)
    linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (1 - q) * (1 - Real.log 2) := ⟨_, rfl⟩
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]
    apply mul_pos <;> linarith
  have hE : 1 < Real.exp c₁ := by linarith [Real.add_one_lt_exp hc₁0.ne']
  refine ⟨b, 1 / (Real.exp c₁ - 1), c₁, hb0, div_pos one_pos (by linarith), hc₁0, ?_⟩
  intro ρ k hρ hk hkb O hO s hs
  -- the radii `R_j = 2ρ + ⌊(j/b)^{1/d}⌋` (lines 630-634)
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, ∀ j, R j = 2 * ρ + ⌊((j : ℝ) / b) ^ (1 / (d : ℝ))⌋₊ := ⟨_, fun j => rfl⟩
  obtain ⟨hRle, hRmono, hR0⟩ := cubedeath_radii hd hb0 hkb R hR
  -- Step 1 (lines 636-680)
  have step1 : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ i : ℕ, (i : ℝ) ≤ q * j →
      walksLaw {ω | visitCount d O s ω k ↑(zdCube d 0 (R j)) ≤ j ∧
        q * j < visitCount d O s ω k ↑(zdCube d 0 (R i))} ≤ ENNReal.ofReal (Real.exp (-c₁ * j)) := by
    intro j hj1 hjk i hij
    obtain ⟨h, hfl, hh⟩ := cubedeath_shell_gap hd hq0 hq1 hj1 hij
    have hRj : R j = R i + h + 1 := by
      rw [hR j, hR i, hb, hfl]
      omega
    have hje : 1 ≤ (j : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow (by exact_mod_cast hj1) he0.le
    have hh16 : 16 ≤ h := by
      have : (16 : ℝ) ≤ h := by nlinarith
      exact_mod_cast this
    have hjh : (j : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) := le_pow_div_of_shell_gap hd hh
    have hRi1 : 1 ≤ R i := by
      rw [hR i]
      omega
    have hRjk := hRle j hjk
    have hO' : ∀ y ∈ O, y ∉ zdCube d 0 (R i + h + 1) := fun y hy hy' =>
      hO y hy (zdCube_zero_mono (by omega) hy')
    have hs' : ∀ n < k, s n ∉ zdCube d 0 (R i + h + 1) := fun n hn hn' =>
      hs n hn (zdCube_zero_mono (by omega) hn')
    rw [hRj]
    refine (walksLaw_shell_cube_le O s k hp0.le htrd hRi1 hh16 hjh hO' hs' q).trans ?_
    rw [hc₁]
    exact cubedeath_moment_bound hp0.le hq j
  -- Steps 2 and 3 (lines 692-716): the event lies in the union over `ρ < j ≤ k` of the events of Step 1
  have hsub := cubedeath_subset_iUnion O s hO hs hq0 hq1 R hRmono hR0
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc walksLaw {ω | ∃ j < k, ∃ t : ℕ,
        (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
          (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}
      ≤ walksLaw (⋃ j ∈ Finset.Ioc ρ k, {ω | visitCount d O s ω k ↑(zdCube d 0 (R j)) ≤ j ∧
          q * j < visitCount d O s ω k ↑(zdCube d 0 (R ⌊q * j⌋₊))}) := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.Ioc ρ k, walksLaw {ω | visitCount d O s ω k ↑(zdCube d 0 (R j)) ≤ j ∧
          q * j < visitCount d O s ω k ↑(zdCube d 0 (R ⌊q * j⌋₊))} := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Ioc ρ k, ENNReal.ofReal (Real.exp (-c₁ * j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Ioc] at hj
        exact step1 j (by omega) hj.2 _ (Nat.floor_le (by positivity))
    _ = ENNReal.ofReal (∑ j ∈ Finset.Ioc ρ k, Real.exp (-c₁ * j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (1 / (Real.exp c₁ - 1) * Real.exp (-c₁ * ρ)) :=
        ENNReal.ofReal_le_ofReal (sum_exp_Ioc_le hc₁0 ρ k)

end LaplacianGrowth.IDLA
