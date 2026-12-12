import LaplacianGrowth.Divisible.FiniteVolumePayoff

/-!
# The optimal stopping problem up to the exit time of a finite set (`p.finvol`)

`chapter-divisible-sandpile.tex`, lines 786-899 (pin `65beea4`): the killed Green function `eq:killedgreen`, the voltage identity
`eq:voltageidentity` and `p.finvol` with `eq:wK-bounded`, `eq:bellmanvK`, `eq:vKsup`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth

namespace FiniteVolume
open Digraph
variable {V : Type*} (G : Digraph V)

/-! ### Truncated exit times and the killed Green function -/

/-- `min(τ_B, n)` as a natural number. -/
noncomputable def exitTrunc (B : Set V) (n : ℕ) (p : ℕ → V) : ℕ := (min (hitTime B p) (n : ℕ∞)).toNat

theorem coe_exitTrunc (B : Set V) (n : ℕ) (p : ℕ → V) : ((exitTrunc B n p : ℕ) : ℕ∞) = min (hitTime B p) (n : ℕ∞) :=
  ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_right _ _))

theorem isPathStoppingTime_exitTrunc (B : Set V) (n : ℕ) : IsPathStoppingTime (exitTrunc B n) := by
  intro p p' k hk hpp
  have hk' : min (hitTime B p) (n : ℕ∞) = (k : ℕ∞) := by rw [← coe_exitTrunc, hk]
  by_cases h : hitTime B p ≤ (n : ℕ∞)
  · rw [min_eq_left h] at hk'
    obtain ⟨hmem, hlt⟩ := (hitT_eq_nat_iff B p k).1 hk'
    have h2 : hitTime B p' = k := (hitT_eq_nat_iff B p' k).2
      ⟨by rw [← hpp k le_rfl]; exact hmem, fun j hj hj' => hlt j hj (by rw [hpp j hj.le]; exact hj')⟩
    have hkn : (k : ℕ∞) ≤ n := hk' ▸ h
    show exitTrunc B n p' = k
    unfold exitTrunc
    rw [h2, min_eq_left hkn]
    simp
  · push Not at h
    rw [min_eq_right h.le] at hk'
    have hkn : k = n := by exact_mod_cast hk'.symm
    subst hkn
    have hnot : ∀ j ≤ k, p j ∉ B := fun j hj hj' => by
      have h1 := hitT_le_of_mem B p j hj'
      exact absurd (lt_of_lt_of_le h (h1.trans (by exact_mod_cast hj))) (lt_irrefl _)
    have h2 : ((k + 1 : ℕ) : ℕ∞) ≤ hitTime B p' :=
      hitT_ge_of_forall B p' (k + 1) fun j hj => by
        by_contra hjk
        push Not at hjk
        exact hnot j (by omega) (by rw [hpp j (by omega)]; exact hj)
    show exitTrunc B k p' = k
    unfold exitTrunc
    rw [min_eq_right (le_trans (by exact_mod_cast Nat.le_succ k) h2)]
    simp

theorem admissible_exitTrunc {A K : Set V} (hAK : A ⊆ K) (n : ℕ) : Admissible K (exitTrunc Aᶜ n) :=
  ⟨isPathStoppingTime_exitTrunc _ n, fun p => by
    rw [coe_exitTrunc]
    exact (min_le_left _ _).trans (hitTime_mono (Set.compl_subset_compl.2 hAK) p)⟩

/-- `𝒢_{A,n}(y, v) = (1/deg v) ∑_{k<n} P_y{X_k = v, k < τ_{A^c}}`. -/
noncomputable def killedGreenN (A : Set V) (n : ℕ) (y v : V) : ℝ :=
  (G.deg v : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    (driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)}).toReal

section Expansion

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

omit [DecidableEq V] in
theorem measurableSet_killedEvent (A : Set V) (y v : V) (k : ℕ) :
    MeasurableSet {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} :=
  (measurable_walkPath_apply G y k (measurableSet_singleton v)).inter
    (((measurable_hitTime Aᶜ).comp (measurable_walkPath G y)) ((Set.to_countable {t : ℕ∞ | (k : ℕ∞) < t}).measurableSet))

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem payoff_exitTrunc (ζ : V → ℝ) (A : Set V) (n : ℕ) (p : ℕ → V) :
    rwRepPayoff ζ (exitTrunc Aᶜ n) p =
      ∑ k ∈ Finset.range n, if (k : ℕ∞) < hitTime Aᶜ p then ζ (p k) else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold rwRepPayoff
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_range, Finset.mem_filter]
  have h1 : k < exitTrunc Aᶜ n p ↔ (k : ℕ∞) < ((exitTrunc Aᶜ n p : ℕ) : ℕ∞) := by exact_mod_cast Iff.rfl
  rw [h1, coe_exitTrunc, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by exact_mod_cast h1⟩

omit [DecidableEq V] in
/-- eq:voltageidentity (`chapter-divisible-sandpile.tex` lines 816-822) at the bounded time `τ_{A^c} ∧ n`, with the
truncated Green function `killedGreenN`: grouping the steps of the walk by the vertex visited. -/
theorem walkExp_exitTrunc (σ : V → ℝ) {A : Set V} (hA : A.Finite) (n : ℕ) (y : V) :
    G.walkExp y (rwRepPayoff (fun v => (σ v - 1) / G.deg v) (exitTrunc Aᶜ n)) =
      ∑ v ∈ hA.toFinset, killedGreenN G A n y v * (σ v - 1) := by
  classical
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  set S : ℕ → V → Set (ℕ → ℝ) := fun k v =>
    {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} with hS
  have hSm : ∀ k v, MeasurableSet (S k v) := fun k v => measurableSet_killedEvent G A y v k
  -- the integrand is a sum of indicators
  have hpt : ∀ ω, rwRepPayoff ζ (exitTrunc Aᶜ n) (G.walkPath y ω) =
      ∑ k ∈ Finset.range n, ∑ v ∈ hA.toFinset, (S k v).indicator (fun _ => ζ v) ω := by
    intro ω
    rw [payoff_exitTrunc]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)
    · have hmem : G.walkPath y ω k ∈ hA.toFinset := by
        rw [Set.Finite.mem_toFinset]
        by_contra hcon
        have := hitT_le_of_mem Aᶜ (G.walkPath y ω) k hcon
        exact absurd hk (not_lt_of_ge this)
      rw [if_pos hk, Finset.sum_eq_single (G.walkPath y ω k)]
      · exact (Set.indicator_of_mem (show ω ∈ S k (G.walkPath y ω k) from ⟨rfl, hk⟩)
          (fun _ => ζ (G.walkPath y ω k))).symm
      · intro v _ hv
        exact Set.indicator_of_notMem (fun h => hv h.1.symm) (fun _ => ζ v)
      · intro h; exact absurd hmem h
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun v _ => Set.indicator_of_notMem (fun h => hk h.2) (fun _ => ζ v)
  have hint : ∀ k v, Integrable (fun ω => (S k v).indicator (fun _ => ζ v) ω) driverLaw :=
    fun k v => (integrable_const (ζ v)).indicator (hSm k v)
  unfold Digraph.walkExp
  simp only [hpt]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun v _ => hint k v]
  have h2 : ∀ k, ∫ ω, ∑ v ∈ hA.toFinset, (S k v).indicator (fun _ => ζ v) ω ∂driverLaw =
      ∑ v ∈ hA.toFinset, (driverLaw (S k v)).toReal * ζ v := by
    intro k
    rw [integral_finsetSum _ fun v _ => hint k v]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const _ (hSm k v), measureReal_def, smul_eq_mul]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul]
  show (∑ k ∈ Finset.range n, (driverLaw (S k v)).toReal) * ((σ v - 1) / G.deg v) =
    killedGreenN G A n y v * (σ v - 1)
  unfold killedGreenN
  rw [div_eq_inv_mul]
  ring

theorem sum_ite_lt_le (t : ℕ∞) (n : ℕ) :
    ∑ k ∈ Finset.range n, (if ((k : ℕ) : ℕ∞) < t then (1 : ℝ≥0∞) else 0) ≤ (t : ℝ≥0∞) := by
  classical
  induction t using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [Finset.sum_boole, ENat.toENNReal_coe]
    have : ((Finset.range n).filter fun k : ℕ => (k : ℕ∞) < (m : ℕ∞)).card ≤ m := by
      calc _ ≤ (Finset.range m).card :=
            Finset.card_le_card (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
              exact_mod_cast hk.2)
        _ = m := Finset.card_range m
    exact_mod_cast this

omit [DecidableEq V] in
theorem sum_range_killed_le (A : Set V) (y v : V) (n : ℕ) :
    ∑ k ∈ Finset.range n, driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} ≤
      G.expHitTime Aᶜ y := by
  classical
  have hm := fun k => measurableSet_killedEvent G A y v k
  have h1 : ∑ k ∈ Finset.range n, driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} =
      ∫⁻ ω, ∑ k ∈ Finset.range n, ({ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} :
        Set (ℕ → ℝ)).indicator 1 ω ∂driverLaw := by
    rw [lintegral_finsetSum _ fun k _ => (measurable_one.indicator (hm k))]
    exact Finset.sum_congr rfl fun k _ => (lintegral_indicator_one (hm k)).symm
  rw [h1]
  refine lintegral_mono fun ω => ?_
  calc ∑ k ∈ Finset.range n, ({ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} :
        Set (ℕ → ℝ)).indicator 1 ω
      ≤ ∑ k ∈ Finset.range n, (if (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω) then (1 : ℝ≥0∞) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)
        · rw [if_pos hk]
          exact Set.indicator_le_self' (fun _ _ => zero_le) _ |>.trans (by simp)
        · rw [if_neg hk, Set.indicator_of_notMem (fun h => hk h.2)]
    _ ≤ _ := sum_ite_lt_le _ n

omit [DecidableEq V] in
theorem tsum_killed_ne_top (hc : G.IsStronglyConnected) [Nontrivial V] {A : Set V} (hA : A.Finite)
    (hAu : A ≠ Set.univ) (y v : V) :
    ∑' k : ℕ, driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} ≠ ⊤ :=
  ne_top_of_le_ne_top (expHitTime_compl_ne_top G hc A hA hAu y)
    (ENNReal.tsum_le_of_sum_range_le fun n => sum_range_killed_le G A y v n)

omit [DecidableEq V] in
theorem tendsto_killedGreenN (hc : G.IsStronglyConnected) [Nontrivial V] {A : Set V} (hA : A.Finite)
    (hAu : A ≠ Set.univ) (y v : V) :
    Filter.Tendsto (fun n => killedGreenN G A n y v) Filter.atTop (nhds (G.killedGreen A y v).toReal) := by
  have hne := tsum_killed_ne_top G hc hA hAu y v
  have h1 := ENNReal.tendsto_nat_tsum
    (fun k : ℕ => driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)})
  have h2 := ((ENNReal.tendsto_toReal hne).comp h1).const_mul ((G.deg v : ℝ)⁻¹)
  convert h2 using 1
  · funext n
    simp only [killedGreenN, Function.comp]
    rw [ENNReal.toReal_sum fun k _ => measure_ne_top _ _]
  · unfold Digraph.killedGreen
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `∑_{v ∈ A} 𝒢_A(y, v)(σ(v) - 1)` (`eq:voltageidentity`). -/
noncomputable def uA (σ : V → ℝ) {A : Set V} (hA : A.Finite) (y : V) : ℝ :=
  ∑ v ∈ hA.toFinset, (G.killedGreen A y v).toReal * (σ v - 1)

omit [DecidableEq V] in
theorem tendsto_walkExp_exitTrunc (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) {A : Set V}
    (hA : A.Finite) (hAu : A ≠ Set.univ) (y : V) :
    Filter.Tendsto (fun n => G.walkExp y (rwRepPayoff (fun v => (σ v - 1) / G.deg v) (exitTrunc Aᶜ n)))
      Filter.atTop (nhds (uA G σ hA y)) := by
  simp only [walkExp_exitTrunc G σ hA]
  exact tendsto_finsetSum _ fun v _ => (tendsto_killedGreenN G hc hA hAu y v).mul_const _

omit [DecidableEq V] in
/-- `p.finvol`, the lower bound (`chapter-divisible-sandpile.tex` lines 872-878 at 65beea4): for connected `A ⊆ K`
containing `o`, `∑_{v∈A} 𝒢_A(o, v)(σ(v) − 1) ≤ w_K(o)`. DIFFERENCE OF FORM (E-076): the book applies the definition of
`w_K` to `T = τ_{A^c}` ('τ_{A^c} is admissible, so by eq:voltageidentity'). In the statement's reading, stopping times are
`ℕ`-valued with `T ≤ τ_{K^c}` on every path, and `τ_{A^c}` is infinite on the paths that never leave `A`, so it is applied
at the admissible times `τ_{A^c} ∧ n` (`admissible_exitTrunc`, `le_Wval`). There eq:voltageidentity holds with the
truncated Green function, by grouping the steps by the vertex visited (`walkExp_exitTrunc`, lines 816-822), and `n → ∞`
(`tendsto_killedGreenN`, `tendsto_walkExp_exitTrunc`) gives the bound. -/
theorem uA_le_Wval (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) {K : Set V} (hK : K.Finite)
    (hKu : K ≠ Set.univ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |(σ v - 1) / G.deg v| ≤ C) {A : Set V}
    (hAK : A ⊆ K) (hA : A.Finite) (hAu : A ≠ Set.univ) (y : V) :
    uA G σ hA y ≤ Wval G (fun v => (σ v - 1) / G.deg v) K y :=
  le_of_tendsto' (tendsto_walkExp_exitTrunc G hc σ hA hAu y)
    fun n => le_Wval G hc _ hK hKu hC0 hC (admissible_exitTrunc hAK n) y

end Expansion

section Green

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem killedGreen_of_notMem_right {A : Set V} {v : V} (hv : v ∉ A) (y : V) : G.killedGreen A y v = 0 := by
  unfold Digraph.killedGreen
  have : ∀ k : ℕ, {ω : ℕ → ℝ | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} = ∅ := by
    intro k
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro h
    exact hitT_le_of_mem Aᶜ _ k (by rw [h]; exact hv)
  simp [this]


section Reversal

open scoped Classical

/-! ### Path reversal (`l.797-803`): `deg(y) P_y{X_k = v, k < τ} = deg(v) P_v{X_k = y, k < τ}`

Fill of "reversing paths": by induction on `k`, through the last step. The first-step decomposition gives
`P_y{X_{k+1} = v, k+1 < τ} = ∑_z K(y,z) P_z{X_k = v, k < τ}` with `K(y,z) = 1_{y ∈ A, y ∼ z} / deg y`; iterating gives
Chapman-Kolmogorov for the killed kernel, hence the last-step form `P_y{X_{k+1} = v} = ∑_z P_y{X_k = z} P_z{X_1 = v}`;
the induction hypothesis at `k` turns the last-step form from `v` into the first-step form from `y`. -/

/-- `P_y{X_k = v, k < τ_{A^c}}`. -/
noncomputable def killedProb (A : Set V) (k : ℕ) (y v : V) : ℝ :=
  (driverLaw {ω | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)}).toReal

/-- The killed one-step kernel `K(y,z) = 1_{y ∈ A, y ∼ z} / deg y`. -/
noncomputable def killedKernel (A : Set V) (y z : V) : ℝ :=
  if y ∈ A ∧ G.Adj y z then (G.deg y : ℝ)⁻¹ else 0

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem killedProb_of_notMem_left {A : Set V} {y : V} (hy : y ∉ A) (k : ℕ) (v : V) :
    killedProb G A k y v = 0 := by
  unfold killedProb
  have : ∀ k : ℕ, {ω : ℕ → ℝ | G.walkPath y ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} = ∅ := by
    intro k
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    rw [hitTime_of_mem Aᶜ _ (show G.walkPath y ω 0 ∈ Aᶜ from hy)]
    exact zero_le
  simp [this]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem killedProb_zero (A : Set V) (y v : V) :
    killedProb G A 0 y v = if y = v ∧ y ∈ A then 1 else 0 := by
  unfold killedProb
  by_cases h : y = v ∧ y ∈ A
  · rw [if_pos h]
    have : {ω : ℕ → ℝ | G.walkPath y ω 0 = v ∧ ((0 : ℕ) : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      refine ⟨h.1, ?_⟩
      have h1 : ((1 : ℕ) : ℕ∞) ≤ hitTime Aᶜ (G.walkPath y ω) :=
        hitT_ge_of_forall Aᶜ _ 1 fun j hj => by
          by_contra hj1
          have : j = 0 := by omega
          subst this
          exact hj (show G.walkPath y ω 0 ∈ A from h.2)
      exact lt_of_lt_of_le (by exact_mod_cast Nat.zero_lt_one) h1
    rw [this]
    simp
  · rw [if_neg h]
    have : {ω : ℕ → ℝ | G.walkPath y ω 0 = v ∧ ((0 : ℕ) : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hv
      have hy : y ∉ A := fun hyA => h ⟨hv, hyA⟩
      rw [hitTime_of_mem Aᶜ _ (show G.walkPath y ω 0 ∈ Aᶜ from hy)]
      exact zero_le
    rw [this]
    simp

omit [DecidableEq V] [Nontrivial V] in
/-- First-step decomposition of the killed visit probabilities. -/
theorem killedProb_succ (hdeg : ∀ v, 1 ≤ G.deg v) (A : Set V) (k : ℕ) (y v : V) :
    killedProb G A (k + 1) y v =
      if y ∈ A then (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), killedProb G A k (G.head y i) v else 0 := by
  by_cases hy : y ∈ A
  · rw [if_pos hy]
    have hcons : ∀ (z : V) (ω : ℕ → ℝ),
        (seqCons y (G.walkPath z ω) (k + 1) = v ∧ ((k + 1 : ℕ) : ℕ∞) < hitTime Aᶜ (seqCons y (G.walkPath z ω))) ↔
          (G.walkPath z ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath z ω)) := by
      intro z ω
      rw [hitTime_seqCons_of_not_mem Aᶜ y _ (by simpa using hy)]
      show G.walkPath z ω k = v ∧ _ ↔ _
      push_cast
      rw [ENat.add_lt_add_iff_right ENat.one_ne_top]
    have hm : ∀ z, MeasurableSet {ω : ℕ → ℝ | (fun p : ℕ → V => p (k + 1) = v ∧ ((k + 1 : ℕ) : ℕ∞) < hitTime Aᶜ p)
        (seqCons y (G.walkPath z ω))} := fun z => by
      have : {ω : ℕ → ℝ | (fun p : ℕ → V => p (k + 1) = v ∧ ((k + 1 : ℕ) : ℕ∞) < hitTime Aᶜ p)
          (seqCons y (G.walkPath z ω))} =
          {ω | G.walkPath z ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath z ω)} := Set.ext (hcons z)
      rw [this]
      exact measurableSet_killedEvent G A z v k
    have h := G.driverLaw_walkPath_firstStep y (hdeg y)
      (fun p : ℕ → V => p (k + 1) = v ∧ ((k + 1 : ℕ) : ℕ∞) < hitTime Aᶜ p) hm
    have h' : driverLaw {ω : ℕ → ℝ | G.walkPath y ω (k + 1) = v ∧ ((k + 1 : ℕ) : ℕ∞) < hitTime Aᶜ (G.walkPath y ω)} =
        ∑ i : Fin (G.deg y), (G.deg y : ℝ≥0∞)⁻¹ *
          driverLaw {ω | G.walkPath (G.head y i) ω k = v ∧ (k : ℕ∞) < hitTime Aᶜ (G.walkPath (G.head y i) ω)} :=
      h.trans (Finset.sum_congr rfl fun i _ =>
        congrArg (fun m => (G.deg y : ℝ≥0∞)⁻¹ * m) (congrArg driverLaw (Set.ext (hcons (G.head y i)))))
    unfold killedProb
    rw [h', ENNReal.toReal_sum fun i _ =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast (hdeg y).trans_lt' Nat.zero_lt_one |>.ne'))
        (measure_ne_top _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [if_neg hy]
    exact killedProb_of_notMem_left G hy _ _

omit [Nontrivial V] in
theorem killedProb_succ_kernel (hs : G.IsSimple) (hdeg : ∀ v, 1 ≤ G.deg v) {A : Set V} (hA : A.Finite) (k : ℕ)
    (y v : V) :
    killedProb G A (k + 1) y v = ∑ z ∈ hA.toFinset, killedKernel G A y z * killedProb G A k z v := by
  classical
  rw [killedProb_succ G hdeg]
  by_cases hy : y ∈ A
  · rw [if_pos hy, divHM_sum_head G y (hs.2 y) hA.toFinset (fun z => killedProb G A k z v), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      unfold killedKernel
      by_cases hadj : G.Adj y z
      · simp [hy, hadj]
      · simp [hadj]
    · intro z _ hz
      exact killedProb_of_notMem_left G (fun hzA => hz (hA.mem_toFinset.2 hzA)) _ _
  · rw [if_neg hy]
    symm
    exact Finset.sum_eq_zero fun z _ => by simp [killedKernel, hy]

omit [Nontrivial V] in
theorem killedProb_add (hs : G.IsSimple) (hdeg : ∀ v, 1 ≤ G.deg v) {A : Set V} (hA : A.Finite) (j l : ℕ) :
    ∀ y v : V, killedProb G A (j + l) y v =
      ∑ z ∈ hA.toFinset, killedProb G A j y z * killedProb G A l z v := by
  induction j with
  | zero =>
    intro y v
    by_cases hy : y ∈ A
    · simp [killedProb_zero, hy, ite_mul, Finset.sum_ite_eq, hA.mem_toFinset.2 hy]
    · simp [killedProb_of_notMem_left G hy]
  | succ j ih =>
    intro y v
    rw [show j + 1 + l = (j + l) + 1 by omega, killedProb_succ_kernel G hs hdeg hA]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [killedProb_succ_kernel G hs hdeg hA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring

omit [Nontrivial V] in
theorem killedProb_one (hs : G.IsSimple) (hdeg : ∀ v, 1 ≤ G.deg v) {A : Set V} (hA : A.Finite) (z y : V) :
    killedProb G A 1 z y = if y ∈ A then killedKernel G A z y else 0 := by
  classical
  rw [show (1 : ℕ) = 0 + 1 from rfl, killedProb_succ_kernel G hs hdeg hA]
  by_cases hy : y ∈ A
  · rw [if_pos hy, Finset.sum_eq_single y]
    · simp [killedProb_zero, hy]
    · intro b _ hb
      simp [killedProb_zero, hb]
    · intro h
      exact absurd (hA.mem_toFinset.2 hy) h
  · rw [if_neg hy]
    exact Finset.sum_eq_zero fun u _ => by
      rw [killedProb_zero]
      have : ¬ (u = y ∧ u ∈ A) := fun h => hy (h.1 ▸ h.2)
      simp [this]

omit [Nontrivial V] in
/-- Path reversal: `deg(y) P_y{X_k = v, k < τ_{A^c}} = deg(v) P_v{X_k = y, k < τ_{A^c}}`. -/
theorem killedProb_reverse (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 1 ≤ G.deg v) {A : Set V}
    (hA : A.Finite) (k : ℕ) : ∀ y v : V, (G.deg y : ℝ) * killedProb G A k y v = G.deg v * killedProb G A k v y := by
  induction k with
  | zero =>
    intro y v
    by_cases h : y = v
    · subst h; rfl
    · simp [killedProb_zero, h, Ne.symm h]
  | succ k ih =>
    intro y v
    have hpos : ∀ w, (0 : ℝ) < G.deg w := fun w => by exact_mod_cast hdeg w
    have hL : (G.deg y : ℝ) * killedProb G A (k + 1) y v =
        ∑ z ∈ hA.toFinset, (G.deg y * killedKernel G A y z) * killedProb G A k z v := by
      rw [killedProb_succ_kernel G hs hdeg hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    have hR : (G.deg v : ℝ) * killedProb G A (k + 1) v y =
        ∑ z ∈ hA.toFinset, (G.deg v * killedProb G A k v z) * killedProb G A 1 z y := by
      rw [show k + 1 = k + 1 from rfl, killedProb_add G hs hdeg hA k 1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzA : z ∈ A := hA.mem_toFinset.1 hz
    rw [killedProb_one G hs hdeg hA, ih v z]
    classical
    by_cases hy : y ∈ A
    · by_cases hadj : G.Adj y z
      · have hadj' : G.Adj z y := (hsym y z).1 hadj
        simp only [killedKernel, if_pos hy, if_pos (And.intro hy hadj), if_pos (And.intro hzA hadj')]
        have h1 := (hpos y).ne'
        have h2 := (hpos z).ne'
        field_simp
      · have hadj' : ¬ G.Adj z y := fun h => hadj ((hsym z y).1 h)
        simp [killedKernel, hadj, hadj']
    · simp [killedKernel, hy]

end Reversal

/-- Symmetry of the killed Green function (`l.797-803`): sum the path-reversal identity over `k`. -/
theorem green_symm (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) {A : Set V}
    (hA : A.Finite) (y v : V) :
    (G.killedGreen A y v).toReal = (G.killedGreen A v y).toReal := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  have hdy : (0 : ℝ) < G.deg y := by exact_mod_cast hdeg y
  have hdv : (0 : ℝ) < G.deg v := by exact_mod_cast hdeg v
  have hto : ∀ y v : V, (G.killedGreen A y v).toReal = (G.deg v : ℝ)⁻¹ * ∑' k : ℕ, killedProb G A k y v := by
    intro y v
    unfold Digraph.killedGreen killedProb
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _]
  rw [hto, hto]
  have hS : (G.deg y : ℝ) * ∑' k : ℕ, killedProb G A k y v = G.deg v * ∑' k : ℕ, killedProb G A k v y := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun k => killedProb_reverse G hs hsym hdeg hA k y v
  field_simp
  linarith

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
/-- `𝒢_A(y, v) = (deg v)⁻¹ ∑_k P_y{X_k = v, k < τ_{A^c}}`, as real numbers. -/
theorem killedGreen_toReal (A : Set V) (y v : V) :
    (G.killedGreen A y v).toReal = (G.deg v : ℝ)⁻¹ * ∑' k : ℕ, killedProb G A k y v := by
  unfold Digraph.killedGreen killedProb
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _]

/-- `Δ_y 𝒢_A(y, v) = -δ_v(y)` for `y, v ∈ A` (first-step decomposition, `l.804`): split the sum over `k` at `k = 0`
(`killedProb_zero`) and use the first-step decomposition `killedProb_succ` of the visit probabilities for the terms `k + 1`. -/
theorem green_step (hc : G.IsStronglyConnected) {A : Set V} (hA : A.Finite) (hAu : A ≠ Set.univ) {v : V}
    (hv : v ∈ A) {y : V} (hy : y ∈ A) :
    ∑ i : Fin (G.deg y), (G.killedGreen A (G.head y i) v).toReal - G.deg y * (G.killedGreen A y v).toReal =
      -(if y = v then 1 else 0) := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  have hdy : (0 : ℝ) < G.deg y := by exact_mod_cast hdeg y
  have hdv : (0 : ℝ) < G.deg v := by exact_mod_cast hdeg v
  -- the visit series are summable (finite expected exit time)
  have hsum : ∀ z : V, Summable fun k : ℕ => killedProb G A k z v := fun z =>
    ENNReal.summable_toReal (tsum_killed_ne_top G hc hA hAu z v)
  -- `s z = ∑_k P_z{X_k = v, k < τ}`
  set s : V → ℝ := fun z => ∑' k : ℕ, killedProb G A k z v with hs
  -- first step: `s y = δ_v(y) + deg(y)⁻¹ ∑_i s(head y i)`
  have hstep : s y = (if y = v then 1 else 0) + (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), s (G.head y i) := by
    rw [hs]
    simp only []
    rw [(hsum y).tsum_eq_zero_add]
    have h0 : killedProb G A 0 y v = if y = v then 1 else 0 := by
      rw [killedProb_zero]
      by_cases h : y = v
      · rw [if_pos ⟨h, hy⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.1), if_neg h]
    have h1 : ∑' k : ℕ, killedProb G A (k + 1) y v =
        (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), ∑' k : ℕ, killedProb G A k (G.head y i) v := by
      simp only [killedProb_succ G hdeg A _ y v, if_pos hy]
      rw [tsum_mul_left, ← Summable.tsum_finsetSum fun i _ => hsum (G.head y i)]
    rw [h0, h1]
  have hg : ∀ z, (G.killedGreen A z v).toReal = (G.deg v : ℝ)⁻¹ * s z := fun z => killedGreen_toReal G A z v
  simp only [hg]
  rw [← Finset.mul_sum]
  have h2 : (G.deg y : ℝ) * s y = G.deg y * (if y = v then 1 else 0) + ∑ i : Fin (G.deg y), s (G.head y i) := by
    rw [hstep]; field_simp
  by_cases hyv : y = v
  · subst hyv
    simp only [if_true] at h2 ⊢
    field_simp
    linarith
  · simp only [hyv, if_false] at h2 ⊢
    have : ∑ i : Fin (G.deg y), s (G.head y i) = G.deg y * s y := by linarith
    rw [this]; ring

/-- `eq:gAlaplacian`: `Δ_v 𝒢_A(o, v) = -δ_o(v)` for `v ∈ A`. -/
theorem green_laplacian (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) {A : Set V}
    (hA : A.Finite) (hAu : A ≠ Set.univ) {o : V} (ho : o ∈ A) {v : V} (hv : v ∈ A) :
    G.laplacian (fun z => (G.killedGreen A o z).toReal) v = -(if v = o then 1 else 0) := by
  have hall : ∀ z, (G.killedGreen A o z).toReal = (G.killedGreen A z o).toReal :=
    fun z => green_symm G hs hsym hc hA o z
  simp only [hall]
  rw [Digraph.laplacian_apply_eq]
  exact green_step G hc hA hAu ho hv

end Green

/-! The reverse inequality of `p.finvol` by summation by parts against `g = 𝒢_D(o, ·)`. -/
section SBP

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V]

theorem le_uA_of_laplacian (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (σ : V → ℝ)
    {D : Set V} (hD : D.Finite) (hDu : D ≠ Set.univ) {o : V} (hoD : o ∈ D) (w : V → ℝ)
    (hw0 : ∀ v ∈ D, 1 - σ v ≤ G.laplacian w v)
    (hwout : ∀ v, v ∉ D → (∃ i, G.head v i ∈ D) → w v = 0) : w o ≤ uA G σ hD o := by
  classical
  set g : V → ℝ := fun v => (G.killedGreen D o v).toReal with hg
  have hgnn : ∀ v, 0 ≤ g v := fun v => ENNReal.toReal_nonneg
  have hg0 : ∀ v, v ∉ D → g v = 0 := fun v hv => by simp [hg, killedGreen_of_notMem_right G hv]
  have hgsupp : (Function.support g).Finite := hD.subset fun v hv => by by_contra h; exact hv (hg0 v h)
  have hsbp := finsum_laplacian_mul_eq G hs hsym g w hgsupp
  have hA : ∑ᶠ x, g x * G.laplacian w x = ∑ x ∈ hD.toFinset, g x * G.laplacian w x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hxD
    exact hx (by simp [hg0 x hxD])
  have hB : ∑ᶠ x, G.laplacian g x * w x = ∑ x ∈ hD.toFinset, G.laplacian g x * w x := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hxD
    apply hx
    by_cases hnb : ∃ i, G.head x i ∈ D
    · simp [hwout x hxD hnb]
    · push Not at hnb
      have : G.laplacian g x = 0 := by
        unfold Digraph.laplacian
        simp [hg0 x hxD, hg0 _ (hnb _)]
      simp [this]
  have hC : ∑ x ∈ hD.toFinset, G.laplacian g x * w x = -w o := by
    rw [Finset.sum_congr rfl fun x hx => by
      rw [green_laplacian G hs hsym hc hD hDu hoD (hD.mem_toFinset.1 hx)]]
    simp [hD.mem_toFinset.2 hoD, eq_comm]
  have hle : ∑ x ∈ hD.toFinset, -(g x * G.laplacian w x) ≤ ∑ x ∈ hD.toFinset, g x * (σ x - 1) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have := hw0 x (hD.mem_toFinset.1 hx)
    have h2 := mul_le_mul_of_nonneg_left (show -G.laplacian w x ≤ σ x - 1 by linarith) (hgnn x)
    linarith
  rw [Finset.sum_neg_distrib, ← hA, ← hsbp, hB, hC] at hle
  show w o ≤ ∑ v ∈ hD.toFinset, (G.killedGreen D o v).toReal * (σ v - 1)
  simpa [hg] using hle

end SBP

section Upper

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V] in
theorem ne_univ_of_subset {A K : Set V} (hAK : A ⊆ K) (hKu : K ≠ Set.univ) : A ≠ Set.univ := fun h =>
  hKu (Set.eq_univ_of_univ_subset (h ▸ hAK))

/-- The reverse inequality of `eq:vKsup`: if `w_K(o) > 0`, the component `D` of `o` in `{w_K > 0}` has voltage at least
`w_K(o)`. -/
theorem exists_component (hs : G.IsSimple) (hc : G.IsStronglyConnected) (hsym : G.IsSymmetric) (σ : V → ℝ) {K : Set V}
    (hK : K.Finite) (hKu : K ≠ Set.univ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v ∈ K, |(σ v - 1) / G.deg v| ≤ C) {o : V}
    (hpos : 0 < Wval G (fun v => (σ v - 1) / G.deg v) K o) :
    ∃ (A : Set V) (hA : A.Finite), A ⊆ K ∧ o ∈ A ∧ G.IsConnectedSet A ∧
      Wval G (fun v => (σ v - 1) / G.deg v) K o ≤ uA G σ hA o := by
  have hW0 : ∀ x ∉ K, Wval G (fun v => (σ v - 1) / G.deg v) K x = 0 := fun x hx =>
    Wval_of_notMem G _ hc hK hKu hC0 hC x hx
  have hWnn : ∀ x, 0 ≤ Wval G (fun v => (σ v - 1) / G.deg v) K x := fun x => Wval_nonneg G hc _ hK hKu hC0 hC x
  let P : Set V := {x | 0 < Wval G (fun v => (σ v - 1) / G.deg v) K x}
  have hPK : P ⊆ K := fun x hx => by
    by_contra h
    have := hW0 x h
    have hx' : 0 < Wval G (fun v => (σ v - 1) / G.deg v) K x := hx
    linarith
  have hP : ∀ x ∈ P, Wval G (fun v => (σ v - 1) / G.deg v) K x ≤
      (σ x - 1) / G.deg x + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G (fun v => (σ v - 1) / G.deg v) K (G.head x i) := by
    intro x hx
    have hb : Wval G (fun v => (σ v - 1) / G.deg v) K x ≤ max 0 ((σ x - 1) / G.deg x +
        (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G (fun v => (σ v - 1) / G.deg v) K (G.head x i)) :=
      Wval_le_bellman G hc _ hK hKu hC0 hC (hPK hx)
    rcases le_total 0 ((σ x - 1) / G.deg x +
        (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), Wval G (fun v => (σ v - 1) / G.deg v) K (G.head x i)) with h | h
    · rwa [max_eq_right h] at hb
    · rw [max_eq_left h] at hb
      exact absurd (show 0 < Wval G (fun v => (σ v - 1) / G.deg v) K x from hx) (not_lt.2 hb)
  let R : V → V → Prop := fun a b => a ∈ P ∧ b ∈ P ∧ G.Adj a b
  let D : Set V := {y | Relation.ReflTransGen R o y}
  have hoP : o ∈ P := hpos
  have hDP : ∀ y, Relation.ReflTransGen R o y → y ∈ P := by
    intro y hy
    induction hy with
    | refl => exact hoP
    | tail _ hbc _ => exact hbc.2.1
  have hDfin : D.Finite := hK.subset fun y hy => hPK (hDP y hy)
  have hDK : D ⊆ K := fun y hy => hPK (hDP y hy)
  have hDu : D ≠ Set.univ := ne_univ_of_subset hDK hKu
  have hoD : o ∈ D := Relation.ReflTransGen.refl
  have hRD : ∀ y, Relation.ReflTransGen R o y → Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b) o y := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hob hbc ih => exact ih.tail ⟨hob, hob.tail hbc, hbc.2.2⟩
  have hconn : G.IsConnectedSet D := by
    intro u hu w hw
    haveI hs : Std.Symm fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b :=
      ⟨fun a b h => ⟨h.2.1, h.1, (hsym _ _).1 h.2.2⟩⟩
    exact (Std.Symm.symm (r := Relation.ReflTransGen fun a b => a ∈ D ∧ b ∈ D ∧ G.Adj a b) _ _ (hRD u hu)).trans
      (hRD w hw)
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  have hw := le_uA_of_laplacian G hs hsym hc σ hDfin hDu hoD (Wval G (fun v => (σ v - 1) / G.deg v) K)
    (fun v hv => by
      have hb := hP v (hDP v hv)
      have hdv : (0 : ℝ) < G.deg v := by exact_mod_cast hdeg v
      have e : (G.deg v : ℝ) * ((σ v - 1) / G.deg v + (G.deg v : ℝ)⁻¹ *
          ∑ i : Fin (G.deg v), Wval G (fun v => (σ v - 1) / G.deg v) K (G.head v i)) =
          (σ v - 1) + ∑ i : Fin (G.deg v), Wval G (fun v => (σ v - 1) / G.deg v) K (G.head v i) := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_left hb hdv.le
      rw [e] at h2
      rw [Digraph.laplacian_apply_eq]
      linarith)
    (fun v hv ⟨i, hi⟩ => by
      by_contra hne
      have hvP : v ∈ P := lt_of_le_of_ne (hWnn v) (Ne.symm hne)
      obtain ⟨j, hj⟩ := (hsym v (G.head v i)).1 ⟨i, rfl⟩
      exact hv (Relation.ReflTransGen.tail hi ⟨hDP _ hi, hvP, j, hj⟩))
  exact ⟨D, hDfin, hDK, hoD, hconn, hw⟩

end Upper

/-! ### Assembly: `p.finvol` -/

/-- `p.finvol` (`chapter-divisible-sandpile.tex` lines 825-840, proof 842-898): finiteness and `w_K ≥ 0`, `w_K = 0` off
`K` (843-845, `abs_walkExp_le`, `Wval_nonneg`, `Wval_of_notMem`); eq:wK-bounded (846-859, `tendsto_walkExp_trunc`, used in
`bellman`); eq:bellmanvK (861-870, `Wval_le_bellman`); lower bound (872-881, `uA_le_Wval`, DIFFERENCE OF FORM E-076);
reverse inequality (883-898, `exists_component`, `le_uA_of_laplacian`). -/
theorem finvol [DecidableEq V] [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (σ : V → ℝ) (o : V) (K : Set V) (hK : K.Finite) (hKu : K ≠ Set.univ) (_hoK : o ∈ K)
    (w : V → EReal)
    (hw : ∀ x, w x = ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T) (_ : ∀ p, (T p : ℕ∞) ≤ hitTime Kᶜ p),
      ((G.walkExp x (G.payoff σ T) : ℝ) : EReal)) :
    (∀ x, w x < ⊤) ∧
      w o = max 0 (⨆ (A : Set V) (_ : A ⊆ K ∧ o ∈ A ∧ G.IsConnectedSet A),
        ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal)) := by
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ K, |(σ v - 1) / G.deg v| ≤ C :=
    ⟨∑ v ∈ hK.toFinset, |(σ v - 1) / G.deg v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v hv =>
      Finset.single_le_sum (f := fun v => |(σ v - 1) / G.deg v|) (fun _ _ => abs_nonneg _)
        (hK.mem_toFinset.2 hv)⟩
  have hww : ∀ x, w x = ((Wval G (fun v => (σ v - 1) / G.deg v) K x : ℝ) : EReal) := by
    intro x
    rw [hw x]
    apply le_antisymm
    · refine iSup_le fun T => iSup_le fun hT => iSup_le fun hTK => ?_
      exact EReal.coe_le_coe_iff.2 (le_Wval G hc (fun v => (σ v - 1) / G.deg v) hK hKu hC0 hC ⟨hT, hTK⟩ x)
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hr2' : r < Wval G (fun v => (σ v - 1) / G.deg v) K x := EReal.coe_lt_coe_iff.1 hr2
      have hne : Set.Nonempty {r | ∃ T, Admissible K T ∧
          G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) = r} :=
        ⟨0, fun _ => 0, admissible_zero K, walkExp_zero G _ x⟩
      obtain ⟨s, ⟨T, hT, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hne hr2'
      have h1 : ((G.walkExp x (rwRepPayoff (fun v => (σ v - 1) / G.deg v) T) : ℝ) : EReal) ≤
          ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T) (_ : ∀ p, (T p : ℕ∞) ≤ hitTime Kᶜ p),
            ((G.walkExp x (G.payoff σ T) : ℝ) : EReal) :=
        le_iSup_of_le T (le_iSup_of_le hT.1 (le_iSup_of_le hT.2 le_rfl))
      exact absurd (EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt h1 hr1)) (not_lt.2 hs.le)
  have hsumA : ∀ A (hA : A.Finite), ∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) = uA G σ hA o :=
    fun A hA => finsum_mem_eq_finite_toFinset_sum _ hA
  refine ⟨fun x => by rw [hww]; exact EReal.coe_lt_top _, ?_⟩
  rw [hww o]
  apply le_antisymm
  · rcases (Wval_nonneg G hc (fun v => (σ v - 1) / G.deg v) hK hKu hC0 hC o).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact le_max_of_le_left (by norm_num)
    · obtain ⟨A, hA, hAK, hoA, hAc, hle⟩ := exists_component G hs hc hsym σ hK hKu hC0 hC hpos
      refine le_trans ?_ (le_max_right _ _)
      refine le_iSup₂_of_le A ⟨hAK, hoA, hAc⟩ ?_
      rw [hsumA A hA]
      exact EReal.coe_le_coe_iff.2 hle
  · refine max_le (by exact_mod_cast Wval_nonneg G hc (fun v => (σ v - 1) / G.deg v) hK hKu hC0 hC o)
      (iSup₂_le fun A hA => ?_)
    rw [hsumA A (hK.subset hA.1)]
    exact EReal.coe_le_coe_iff.2
      (uA_le_Wval G hc σ hK hKu hC0 hC hA.1 (hK.subset hA.1) (ne_univ_of_subset hA.1 hKu) o)

end FiniteVolume
end LaplacianGrowth
