import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A monotone right-continuous function that increases only by jumps is a pure-jump function (`x.jump`)

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.jump`, lines 4736-4764. Here `F : [0, ∞) → ℝ` is
nondecreasing and right-continuous (the function `t ↦ U_t^σ(v)` of a toppling procedure). The steps of the solution:

* `J` is the set of discontinuities of `F`, `a_s = F(s) - F(s^-)` (`jump`) and `H(t) = ∑_{s ∈ J, s ≤ t} a_s`
  (`jumpSum`), lines 4737-4742;
* for `a < b` the increase `F(b) - F(a)` is at least the sum of the jumps in `(a, b]` (`sum_jump_le`,
  `tsum_jumpTerm_le`), so `F - H` is nondecreasing (`resid_mono`), and it is continuous (`resid_continuous`),
  lines 4743-4745;
* if `F - H` is not constant, there is a time `t` after which it increases at once, so that condition (ii) of
  `d.toppling` gives jump times decreasing to `t`, against condition (iii) (`resid_const`), lines 4747-4762;
* hence `F = H` (`eq_jumpSum`, lines 4762-4763).
-/

open Filter Topology Function Set
open scoped NNReal

namespace LaplacianGrowth.PureJump

variable {F : ℝ≥0 → ℝ}

theorem zero_le_nn (t : ℝ≥0) : (0 : ℝ≥0) ≤ t := zero_le

/-- Solution line 4738: the jump `a_s = F(s) - F(s^-)` of `F` at `s`. -/
noncomputable def jump (F : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := F s - leftLim F s

theorem jump_nonneg (hF : Monotone F) (s : ℝ≥0) : 0 ≤ jump F s := sub_nonneg.2 (hF.leftLim_le le_rfl)

/-- The jump of `F` at `s` if `s ∈ (a, b]`, and `0` otherwise. -/
noncomputable def jumpTerm (F : ℝ≥0 → ℝ) (a b s : ℝ≥0) : ℝ := if a < s ∧ s ≤ b then jump F s else 0

theorem jumpTerm_nonneg (hF : Monotone F) (a b s : ℝ≥0) : 0 ≤ jumpTerm F a b s := by
  by_cases h : a < s ∧ s ≤ b
  · have e : jumpTerm F a b s = jump F s := if_pos h
    rw [e]
    exact jump_nonneg hF s
  · have e : jumpTerm F a b s = 0 := if_neg h
    rw [e]

/-- Solution lines 4739-4742: `H(t) = ∑_{s ≤ t} a_s`, the sum of the jumps of `F` in `(0, t]`. -/
noncomputable def jumpSum (F : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := ∑' s, jumpTerm F 0 t s

/-- `F - H`. -/
noncomputable def resid (F : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := F t - jumpSum F t

/-! ### The increase of `F` is at least the sum of its jumps (solution lines 4743-4744) -/

/-- The jumps at finitely many times in `(a, b)` add up to at most `F(b^-) - F(a)`. -/
theorem sum_jump_le_leftLim (hF : Monotone F) (a : ℝ≥0) (T : Finset ℝ≥0) :
    ∀ b, a < b → (∀ s ∈ T, a < s ∧ s < b) → ∑ s ∈ T, jump F s ≤ leftLim F b - F a := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro b hab _
    rw [Finset.sum_empty]
    exact sub_nonneg.2 (hF.le_leftLim hab)
  | insert m T hmax ih =>
    intro b _ hT
    have hm := hT m (Finset.mem_insert_self m T)
    have hnotin : m ∉ T := fun h => lt_irrefl m (hmax m h)
    have h1 := ih m hm.1 fun s hs => ⟨(hT s (Finset.mem_insert_of_mem hs)).1, hmax s hs⟩
    have h2 : F m ≤ leftLim F b := hF.le_leftLim hm.2
    have hj : jump F m = F m - leftLim F m := rfl
    rw [Finset.sum_insert hnotin, hj]
    linarith

/-- Solution lines 4743-4744: for `a < b`, the jumps at finitely many times in `(a, b]` add up to at most
`F(b) - F(a)`. -/
theorem sum_jump_le (hF : Monotone F) {a b : ℝ≥0} (hab : a < b) (T : Finset ℝ≥0)
    (hT : ∀ s ∈ T, a < s ∧ s ≤ b) : ∑ s ∈ T, jump F s ≤ F b - F a := by
  by_cases hb : b ∈ T
  · have h1 := sum_jump_le_leftLim hF a (T.erase b) b hab fun s hs =>
      ⟨(hT s (Finset.mem_of_mem_erase hs)).1,
        lt_of_le_of_ne (hT s (Finset.mem_of_mem_erase hs)).2 (Finset.ne_of_mem_erase hs)⟩
    have h2 : jump F b + ∑ s ∈ T.erase b, jump F s = ∑ s ∈ T, jump F s := Finset.add_sum_erase T (jump F) hb
    have hj : jump F b = F b - leftLim F b := rfl
    linarith
  · have h1 := sum_jump_le_leftLim hF a T b hab fun s hs =>
      ⟨(hT s hs).1, lt_of_le_of_ne (hT s hs).2 fun e => hb (e ▸ hs)⟩
    have h2 : leftLim F b ≤ F b := hF.leftLim_le le_rfl
    linarith

theorem sum_jumpTerm_le (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) (T : Finset ℝ≥0) :
    ∑ s ∈ T, jumpTerm F a b s ≤ F b - F a := by
  rcases hab.eq_or_lt with h | h
  · subst h
    have h0 : ∀ s ∈ T, jumpTerm F a a s = 0 := fun _ _ =>
      if_neg fun hs => lt_irrefl a (lt_of_lt_of_le hs.1 hs.2)
    rw [Finset.sum_eq_zero h0, sub_self]
  · have e : ∑ s ∈ T, jumpTerm F a b s = ∑ s ∈ T.filter (fun s => a < s ∧ s ≤ b), jump F s :=
      (Finset.sum_filter (fun s => a < s ∧ s ≤ b) (jump F)).symm
    rw [e]
    exact sum_jump_le hF h _ fun s hs => (Finset.mem_filter.1 hs).2

theorem summable_jumpTerm (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) : Summable (jumpTerm F a b) :=
  summable_of_sum_le (Pi.le_def.2 fun s => jumpTerm_nonneg hF a b s) (sum_jumpTerm_le hF hab)

/-- Solution lines 4743-4744: the increase `F(b) - F(a)` is at least the sum of the jumps in `(a, b]`. -/
theorem tsum_jumpTerm_le (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) : ∑' s, jumpTerm F a b s ≤ F b - F a :=
  Real.tsum_le_of_sum_le (Pi.le_def.2 fun s => jumpTerm_nonneg hF a b s) (sum_jumpTerm_le hF hab)

theorem tsum_jumpTerm_nonneg (hF : Monotone F) (a b : ℝ≥0) : 0 ≤ ∑' s, jumpTerm F a b s :=
  tsum_nonneg fun s => jumpTerm_nonneg hF a b s

/-- The sum of the jumps in `(a, b]` contains the jump at `b`. -/
theorem jump_le_tsum_jumpTerm (hF : Monotone F) {a b : ℝ≥0} (hab : a < b) :
    jump F b ≤ ∑' s, jumpTerm F a b s := by
  have h := (summable_jumpTerm hF hab.le).le_tsum b fun s _ => jumpTerm_nonneg hF a b s
  have e : jumpTerm F a b b = jump F b := if_pos ⟨hab, le_rfl⟩
  rw [e] at h
  exact h

/-- The jumps in `(c, b]` are those in `(c, a]` and those in `(a, b]`. -/
theorem tsum_jumpTerm_add (hF : Monotone F) {c a b : ℝ≥0} (hca : c ≤ a) (hab : a ≤ b) :
    ∑' s, jumpTerm F c b s = ∑' s, jumpTerm F c a s + ∑' s, jumpTerm F a b s := by
  have e : ∀ s, jumpTerm F c b s = jumpTerm F c a s + jumpTerm F a b s := by
    intro s
    show (if c < s ∧ s ≤ b then jump F s else 0) =
      (if c < s ∧ s ≤ a then jump F s else 0) + (if a < s ∧ s ≤ b then jump F s else 0)
    by_cases h2 : s ≤ a
    · have h4 : ¬ (a < s ∧ s ≤ b) := fun h => not_lt.2 h2 h.1
      by_cases h1 : c < s
      · rw [if_pos ⟨h1, h2.trans hab⟩, if_pos ⟨h1, h2⟩, if_neg h4, add_zero]
      · have h6 : ¬ (c < s ∧ s ≤ b) := fun h => h1 h.1
        have h7 : ¬ (c < s ∧ s ≤ a) := fun h => h1 h.1
        rw [if_neg h6, if_neg h7, if_neg h4, add_zero]
    · have h5 : a < s := not_le.1 h2
      have h1 : c < s := lt_of_le_of_lt hca h5
      have h7 : ¬ (c < s ∧ s ≤ a) := fun h => h2 h.2
      by_cases h3 : s ≤ b
      · rw [if_pos ⟨h1, h3⟩, if_neg h7, if_pos ⟨h5, h3⟩, zero_add]
      · have h6 : ¬ (c < s ∧ s ≤ b) := fun h => h3 h.2
        have h8 : ¬ (a < s ∧ s ≤ b) := fun h => h3 h.2
        rw [if_neg h6, if_neg h7, if_neg h8, add_zero]
  calc ∑' s, jumpTerm F c b s = ∑' s, (jumpTerm F c a s + jumpTerm F a b s) := tsum_congr e
    _ = ∑' s, jumpTerm F c a s + ∑' s, jumpTerm F a b s :=
      (summable_jumpTerm hF hca).tsum_add (summable_jumpTerm hF hab)

/-! ### `F - H` is nondecreasing and continuous (solution lines 4744-4745) -/

theorem resid_sub (hF : Monotone F) {a b : ℝ≥0} (hab : a ≤ b) :
    resid F b - resid F a = F b - F a - ∑' s, jumpTerm F a b s := by
  have h := tsum_jumpTerm_add hF (zero_le_nn a) hab
  show F b - (∑' s, jumpTerm F 0 b s) - (F a - ∑' s, jumpTerm F 0 a s) = F b - F a - ∑' s, jumpTerm F a b s
  linarith

/-- Solution line 4744: `F - H` is nondecreasing. -/
theorem resid_mono (hF : Monotone F) : Monotone (resid F) := fun _ _ hab => by
  have h1 := resid_sub hF hab
  have h2 := tsum_jumpTerm_le hF hab
  linarith

theorem resid_sub_le_right (hF : Monotone F) {t b : ℝ≥0} (htb : t ≤ b) : resid F b - resid F t ≤ F b - F t := by
  have h1 := resid_sub hF htb
  have h2 := tsum_jumpTerm_nonneg hF t b
  linarith

theorem resid_sub_le_left (hF : Monotone F) {a t : ℝ≥0} (hat : a < t) :
    resid F t - resid F a ≤ leftLim F t - F a := by
  have h1 := resid_sub hF hat.le
  have h2 := jump_le_tsum_jumpTerm hF hat
  have hj : jump F t = F t - leftLim F t := rfl
  linarith

/-- Solution lines 4744-4745: the jump of `F - H` at each point is zero, so `F - H` is continuous. -/
theorem resid_continuous (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) : Continuous (resid F) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hmono := resid_mono hF
  have hsplit : 𝓝[<] t ⊔ 𝓝[≥] t = 𝓝 t := nhdsLT_sup_nhdsGE t
  show Tendsto (resid F) (𝓝 t) (𝓝 (resid F t))
  rw [← hsplit, tendsto_sup]
  constructor
  · have h1 : Tendsto (fun a => resid F t - (leftLim F t - F a)) (𝓝[<] t)
        (𝓝 (resid F t - (leftLim F t - leftLim F t))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.sub (hF.tendsto_leftLim t))
    rw [sub_self, sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun a ha => ?_
      have h2 := resid_sub_le_left hF (show a < t from ha)
      show resid F t - (leftLim F t - F a) ≤ resid F a
      linarith
    · exact eventually_nhdsWithin_of_forall fun a ha => hmono (le_of_lt (show a < t from ha))
  · have hrt : Tendsto F (𝓝[≥] t) (𝓝 (F t)) := hrc t
    have h1 : Tendsto (fun b => resid F t + (F b - F t)) (𝓝[≥] t) (𝓝 (resid F t + (F t - F t))) :=
      tendsto_const_nhds.add (hrt.sub tendsto_const_nhds)
    rw [sub_self, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun b hb => hmono (show t ≤ b from hb)
    · refine eventually_nhdsWithin_of_forall fun b hb => ?_
      have h2 := resid_sub_le_right hF (show t ≤ b from hb)
      show resid F b ≤ resid F t + (F b - F t)
      linarith

/-! ### `F - H` is constant (solution lines 4747-4763) -/

/-- Solution lines 4747-4762: if `F - H` is not constant, choose `a < b` with `(F - H)(a) < (F - H)(b)` and let `t` be
the last time of `[a, b]` at which `F - H` equals `(F - H)(a)`. Then `F - H`, and hence `F`, increases on every interval
`(t, t + ε]`, so by condition (ii) there are jump times `s_1 > s_2 > ⋯ > t`, which condition (iii) excludes. -/
theorem resid_const (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t)
    (hjump : ∀ s r : ℝ≥0, s < r → F s < F r → ∃ t ∈ Ioc s r, ¬ ContinuousAt F t)
    (hchain : ¬ ∃ τ : ℕ → ℝ≥0, StrictAnti τ ∧ ∀ i, ¬ ContinuousAt F (τ i)) {a b : ℝ≥0} (hab : a ≤ b) :
    resid F a = resid F b := by
  have hmono := resid_mono hF
  have hcont := resid_continuous hF hrc
  by_contra hne
  have hlt : resid F a < resid F b := lt_of_le_of_ne (hmono hab) hne
  have hcomp : IsCompact (Icc a b ∩ resid F ⁻¹' {resid F a}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  obtain ⟨t, ht, htmax⟩ := hcomp.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  obtain ⟨⟨hat, _⟩, hta⟩ := ht
  have hta' : resid F t = resid F a := hta
  -- `F - H` increases at once after `t`.
  have hinc : ∀ r, t < r → resid F t < resid F r := by
    intro r hr
    rcases le_total r b with hrb | hrb
    · refine lt_of_le_of_ne (hmono hr.le) fun h => ?_
      have hrmem : r ∈ Icc a b ∩ resid F ⁻¹' {resid F a} := ⟨⟨hat.trans hr.le, hrb⟩, h.symm.trans hta'⟩
      exact not_le.2 hr (htmax hrmem)
    · rw [hta']
      exact lt_of_lt_of_le hlt (hmono hrb)
  have hFinc : ∀ r, t < r → F t < F r := by
    intro r hr
    have h1 := resid_sub_le_right hF hr.le
    have h2 := hinc r hr
    linarith
  -- Condition (ii) between `t` and `(t + r) / 2`: below every time `r` after `t` there is a jump time after `t`.
  have hstep : ∀ r : {r : ℝ≥0 // t < r}, ∃ s : {r : ℝ≥0 // t < r}, s.1 < r.1 ∧ ¬ ContinuousAt F s.1 := by
    intro r
    have hr : (t : ℝ) < (r.1 : ℝ) := NNReal.coe_lt_coe.2 r.2
    have htm : t < (t + r.1) / 2 := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      linarith
    have hmr : (t + r.1) / 2 < r.1 := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      linarith
    obtain ⟨s, hs, hdisc⟩ := hjump t ((t + r.1) / 2) htm (hFinc _ htm)
    exact ⟨⟨s, hs.1⟩, lt_of_le_of_lt hs.2 hmr, hdisc⟩
  choose g hg using hstep
  have r₀ : {r : ℝ≥0 // t < r} := ⟨t + 1, lt_add_one t⟩
  have key : ∀ n, g^[n + 1] r₀ = g (g^[n] r₀) := fun n => Function.iterate_succ_apply' g n r₀
  refine hchain ⟨fun n => (g^[n + 1] r₀).1, strictAnti_nat_of_succ_lt fun n => ?_, fun n => ?_⟩
  · show (g^[n + 1 + 1] r₀).1 < (g^[n + 1] r₀).1
    rw [key (n + 1)]
    exact (hg _).1
  · show ¬ ContinuousAt F (g^[n + 1] r₀).1
    rw [key n]
    exact (hg _).2

/-- Solution lines 4762-4763: `F - H` is constant, and since `F(0) = H(0) = 0`, we have `F = H`. -/
theorem eq_jumpSum (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) (h0 : F 0 = 0)
    (hjump : ∀ s r : ℝ≥0, s < r → F s < F r → ∃ t ∈ Ioc s r, ¬ ContinuousAt F t)
    (hchain : ¬ ∃ τ : ℕ → ℝ≥0, StrictAnti τ ∧ ∀ i, ¬ ContinuousAt F (τ i)) (t : ℝ≥0) : F t = jumpSum F t := by
  have h : F 0 - jumpSum F 0 = F t - jumpSum F t := resid_const hF hrc hjump hchain (a := 0) (b := t) (zero_le_nn t)
  have hz : jumpSum F 0 = 0 := by
    have h1 : ∀ s, jumpTerm F 0 0 s = 0 := fun s =>
      if_neg fun hs => lt_irrefl s (lt_of_le_of_lt hs.2 hs.1)
    show ∑' s, jumpTerm F 0 0 s = 0
    rw [tsum_congr h1, tsum_zero]
  linarith

/-! ### The jump times and the jump sizes (solution lines 4737-4738) -/

theorem nhdsLT_zero : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
  have h : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => not_lt.2 (zero_le_nn s) hs
  rw [h, nhdsWithin_empty]

/-- A right-continuous nondecreasing function whose jump at `s` is zero is continuous at `s`. -/
theorem continuousAt_of_jump_eq_zero (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) {s : ℝ≥0}
    (hs : jump F s = 0) : ContinuousAt F s := by
  have hl : leftLim F s = F s := by
    have h : F s - leftLim F s = 0 := hs
    linarith
  have h1 : Tendsto F (𝓝[<] s) (𝓝 (F s)) := by
    have h := hF.tendsto_leftLim s
    rw [hl] at h
    exact h
  have h2 : Tendsto F (𝓝[≥] s) (𝓝 (F s)) := hrc s
  have hsplit : 𝓝[<] s ⊔ 𝓝[≥] s = 𝓝 s := nhdsLT_sup_nhdsGE s
  show Tendsto F (𝓝 s) (𝓝 (F s))
  rw [← hsplit]
  exact tendsto_sup.2 ⟨h1, h2⟩

/-- Solution line 4738: `a_s > 0` for `s ∈ J`. -/
theorem jump_pos_of_not_continuousAt (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) {s : ℝ≥0}
    (hs : ¬ ContinuousAt F s) : 0 < jump F s :=
  lt_of_le_of_ne (jump_nonneg hF s) fun h => hs (continuousAt_of_jump_eq_zero hF hrc h.symm)

/-- The jump times are positive: `F` is right-continuous at `0`. -/
theorem pos_of_not_continuousAt (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) {s : ℝ≥0}
    (hs : ¬ ContinuousAt F s) : 0 < s := by
  by_contra hpos
  have hs0 : s = 0 := le_antisymm (not_lt.1 hpos) (zero_le_nn s)
  subst hs0
  refine hs (continuousAt_of_jump_eq_zero hF hrc ?_)
  show F 0 - leftLim F 0 = 0
  rw [leftLim_eq_of_eq_bot F nhdsLT_zero, sub_self]

/-- A time at which `F` is continuous has jump zero. -/
theorem jump_eq_zero_of_continuousAt (hF : Monotone F) {s : ℝ≥0} (hs : ContinuousAt F s) : jump F s = 0 := by
  have hl := hF.continuousWithinAt_Iio_iff_leftLim_eq.1 hs.continuousWithinAt
  show F s - leftLim F s = 0
  rw [hl, sub_self]

/-- `x.jump` for a function `F` on `[0, ∞)`: if `F` is nondecreasing and right-continuous with `F(0) = 0`, increases
over an interval only if it jumps inside it (condition (ii) of `d.toppling`), and has no decreasing sequence of jump
times (condition (iii) with `v_i = v`), then `F(t) = ∑_{s ∈ J} a_s 1{s ≤ t}` for a countable set `J ⊂ (0, ∞)` and
positive `a_s`: `J` is the set of discontinuities of `F` and `a_s = F(s) - F(s^-)`. -/
theorem exists_jump_representation (hF : Monotone F) (hrc : ∀ t, ContinuousWithinAt F (Ici t) t) (h0 : F 0 = 0)
    (hjump : ∀ s r : ℝ≥0, s < r → F s < F r → ∃ t ∈ Ioc s r, ¬ ContinuousAt F t)
    (hchain : ¬ ∃ τ : ℕ → ℝ≥0, StrictAnti τ ∧ ∀ i, ¬ ContinuousAt F (τ i)) :
    ∃ (J : Set ℝ≥0) (a : ℝ≥0 → ℝ), J.Countable ∧ (∀ s ∈ J, 0 < s ∧ 0 < a s) ∧
      ∀ t : ℝ≥0, 0 < t → HasSum (fun s : J => if (s : ℝ≥0) ≤ t then a s else 0) (F t) := by
  refine ⟨{s | ¬ ContinuousAt F s}, jump F, hF.countable_not_continuousAt, fun _ hs =>
    ⟨pos_of_not_continuousAt hF hrc hs, jump_pos_of_not_continuousAt hF hrc hs⟩, fun t _ => ?_⟩
  have hsum : HasSum (jumpTerm F 0 t) (jumpSum F t) := (summable_jumpTerm hF (zero_le_nn t)).hasSum
  rw [← eq_jumpSum hF hrc h0 hjump hchain t] at hsum
  have hsupp : Function.support (jumpTerm F 0 t) ⊆ {s | ¬ ContinuousAt F s} := by
    intro s hs
    show ¬ ContinuousAt F s
    intro hcs
    refine Function.mem_support.1 hs ?_
    show (if 0 < s ∧ s ≤ t then jump F s else 0) = 0
    rw [jump_eq_zero_of_continuousAt hF hcs]
    exact ite_self 0
  have h2 : HasSum (jumpTerm F 0 t ∘ ((↑) : {s | ¬ ContinuousAt F s} → ℝ≥0)) (F t) :=
    (hasSum_subtype_iff_of_support_subset hsupp).2 hsum
  have e : (fun s : {s | ¬ ContinuousAt F s} => if (s : ℝ≥0) ≤ t then jump F s else 0) =
      jumpTerm F 0 t ∘ ((↑) : {s | ¬ ContinuousAt F s} → ℝ≥0) := by
    funext s
    have hpos : 0 < (s : ℝ≥0) := pos_of_not_continuousAt hF hrc s.2
    show (if (s : ℝ≥0) ≤ t then jump F s else 0) = if 0 < (s : ℝ≥0) ∧ (s : ℝ≥0) ≤ t then jump F s else 0
    by_cases hst : (s : ℝ≥0) ≤ t
    · rw [if_pos hst, if_pos ⟨hpos, hst⟩]
    · have hn : ¬ (0 < (s : ℝ≥0) ∧ (s : ℝ≥0) ≤ t) := fun h => hst h.2
      rw [if_neg hst, if_neg hn]
  have h3 : HasSum (fun s : {s | ¬ ContinuousAt F s} => if (s : ℝ≥0) ≤ t then jump F s else 0) (F t) := by
    rw [e]
    exact h2
  exact h3

end LaplacianGrowth.PureJump
