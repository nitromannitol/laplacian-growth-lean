import LaplacianGrowth.Sandpile.BootstrapFacts
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Large deviations for bootstrap percolation on boxes (`l.lemma:large-deviation-bp`)

`chapter-sandpile.tex`, lines 2183-2300. Generic facts on events depending on finitely many coordinates of an infinite product
of probability laws on `Bool` (measurability, independence of disjoint supports, pushforward along injections), then the
estimate by induction on the dimension.
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth

section Generic

variable {ι : Type*}

/-- The event `E` depends only on the coordinates in `S`. -/
def DepOn (S : Finset ι) (E : Set (ι → Bool)) : Prop :=
  ∀ ω ω' : ι → Bool, (∀ i ∈ S, ω i = ω' i) → ω ∈ E → ω' ∈ E

theorem DepOn.mono {S T : Finset ι} {E : Set (ι → Bool)} (h : DepOn S E) (hST : S ⊆ T) : DepOn T E :=
  fun ω ω' hag hω => h ω ω' (fun i hi => hag i (hST hi)) hω

theorem DepOn.compl {S : Finset ι} {E : Set (ι → Bool)} (h : DepOn S E) : DepOn S Eᶜ :=
  fun ω ω' hag hω hω' => hω (h ω' ω (fun i hi => (hag i hi).symm) hω')

theorem DepOn.biInter {κ : Type*} (s : Finset κ) (S : κ → Finset ι) (E : κ → Set (ι → Bool))
    (h : ∀ k ∈ s, DepOn (S k) (E k)) [DecidableEq ι] : DepOn (s.biUnion S) (⋂ k ∈ s, E k) := by
  intro ω ω' hag hω
  simp only [Set.mem_iInter] at hω ⊢
  intro k hk
  exact h k hk ω ω' (fun i hi => hag i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)) (hω k hk)

theorem DepOn.eq_preimage {S : Finset ι} {E : Set (ι → Bool)} (h : DepOn S E) :
    E = (fun ω (i : S) => ω i) ⁻¹' ((fun ω (i : S) => ω i) '' E) := by
  ext ω
  constructor
  · intro hω
    exact ⟨ω, hω, rfl⟩
  · rintro ⟨ω', hω', he⟩
    exact h ω' ω (fun i hi => congrFun he ⟨i, hi⟩) hω'

theorem DepOn.measurableSet {S : Finset ι} {E : Set (ι → Bool)} (h : DepOn S E) : MeasurableSet E := by
  rw [h.eq_preimage]
  exact (Finset.measurable_restrict S) (Set.toFinite _).measurableSet

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

/-- Events with disjoint finite supports are independent for a product measure. -/
theorem indep_inter [DecidableEq ι] {S T : Finset ι} (hST : Disjoint S T) {E F : Set (ι → Bool)} (hE : DepOn S E)
    (hF : DepOn T F) :
    Measure.infinitePi (fun _ : ι => ν) (E ∩ F) =
      Measure.infinitePi (fun _ : ι => ν) E * Measure.infinitePi (fun _ : ι => ν) F := by
  have hind := iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
  have h2 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  rw [hE.eq_preimage, hF.eq_preimage]
  exact h2.measure_inter_preimage_eq_mul _ _ ((Set.toFinite _).measurableSet) ((Set.toFinite _).measurableSet)

theorem indep_biInter [DecidableEq ι] {κ : Type*} (s : Finset κ) (S : κ → Finset ι) (E : κ → Set (ι → Bool))
    (hS : (s : Set κ).Pairwise fun a b => Disjoint (S a) (S b)) (hE : ∀ k ∈ s, DepOn (S k) (E k)) :
    Measure.infinitePi (fun _ : ι => ν) (⋂ k ∈ s, E k) = ∏ k ∈ s, Measure.infinitePi (fun _ : ι => ν) (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hrest : DepOn (s.biUnion S) (⋂ k ∈ s, E k) :=
      DepOn.biInter s S E fun k hk => hE k (Finset.mem_insert_of_mem hk)
    have hdis : Disjoint (S a) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hS (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hk) (fun h => ha (h ▸ hk))
    rw [indep_inter ν hdis (hE a (Finset.mem_insert_self a s)) hrest,
      ih (hS.mono (by simp)) fun k hk => hE k (Finset.mem_insert_of_mem hk)]

/-- Pushforward along an injective reindexing. -/
theorem measure_comp_preimage {α : Type*} {f : α → ι} (hf : Function.Injective f) {E : Set (α → Bool)}
    (hE : MeasurableSet E) :
    Measure.infinitePi (fun _ : ι => ν) ((fun ω a => ω (f a)) ⁻¹' E) = Measure.infinitePi (fun _ : α => ν) E := by
  have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ν) hf
  rw [← this, Measure.map_apply (by fun_prop) hE]

/-- The probability that all sites of a finite set are infected. -/
theorem measure_all_true (S : Finset ι) :
    Measure.infinitePi (fun _ : ι => ν) {ω | ∀ i ∈ S, ω i = true} = ν {true} ^ S.card := by
  have : {ω : ι → Bool | ∀ i ∈ S, ω i = true} = Set.pi (S : Set ι) (fun _ => {true}) := by
    ext ω
    simp
  rw [this, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  simp

end Generic


/-! ### The bootstrap measure -/

/-- The product measure of i.i.d. `bernoulliLaw p` initial states on `ℤ^d`. -/
noncomputable abbrev bpMeas (d : ℕ) (p : ℝ) : Measure ((Fin d → ℤ) → Bool) :=
  Measure.infinitePi (fun _ : Fin d → ℤ => bernoulliLaw p)

theorem bernoulli_true (p : ℝ) : bernoulliLaw p {true} = ENNReal.ofReal p := by simp [bernoulliLaw]

theorem bernoulli_false (p : ℝ) : bernoulliLaw p {false} = ENNReal.ofReal (1 - p) := by simp [bernoulliLaw]

section BP

/-- The box `bpBox m` as a finite set. -/
noncomputable def boxF {d : ℕ} (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc 1 (m i : ℤ)

theorem mem_boxF {d : ℕ} {m : Fin d → ℕ} {x : Fin d → ℤ} : x ∈ boxF m ↔ x ∈ bpBox m := by
  simp [boxF, Fintype.mem_piFinset, mem_bpBox]

/-- The event that the box `bpBox m` is internally spanned. -/
def spEv (d : ℕ) (m : Fin d → ℕ) : Set ((Fin d → ℤ) → Bool) :=
  {ω | IsInternallySpanned d (bpBox m) {x | ω x = true}}

/-- Spanning of a box composed with an injective-looking reindexing `φ` depends only on the image of the box. -/
theorem depOn_comp_sp {ι : Type*} [DecidableEq ι] {e : ℕ} (φ : (Fin e → ℤ) → ι) (m : Fin e → ℕ) :
    DepOn ((boxF m).image φ) {ω : ι → Bool | IsInternallySpanned e (bpBox m) {y | ω (φ y) = true}} := by
  intro ω ω' hag hω x hx
  refine BI_mono_A (fun y hy hy1 => ?_) (hω x hx)
  have := hag (φ y) (Finset.mem_image_of_mem φ (mem_boxF.2 hy))
  simp only [Set.mem_setOf_eq] at hy1 ⊢
  rw [← this]
  exact hy1

theorem depOn_sp {d : ℕ} (m : Fin d → ℕ) : DepOn (boxF m) (spEv d m) := by
  classical
  have := depOn_comp_sp (ι := Fin d → ℤ) (e := d) id m
  simpa [spEv] using this

theorem measurableSet_spEv {d : ℕ} (m : Fin d → ℕ) : MeasurableSet (spEv d m) := (depOn_sp m).measurableSet

theorem measure_comp_sp {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {e : ℕ} {ι : Type*} [DecidableEq ι] {φ : (Fin e → ℤ) → ι}
    (hφ : Function.Injective φ) (m : Fin e → ℕ) :
    Measure.infinitePi (fun _ : ι => bernoulliLaw p)
        {ω : ι → Bool | ¬ IsInternallySpanned e (bpBox m) {y | ω (φ y) = true}} =
      bpMeas e p (spEv e m)ᶜ := by
  haveI := Percolation.bernoulliLaw_isProb hp hp1
  exact measure_comp_preimage (bernoulliLaw p) hφ (E := (spEv e m)ᶜ) (measurableSet_spEv m).compl

/-- The terms of the series `∑_{k ≥ m₀} e^{-c₀ k}` of `eq:bootstrap-layers`, as a series over all `k ∈ ℕ` with the terms `k < m₀` set to
`0`. -/
noncomputable def geomTail (c0 : ℝ) (m0 k : ℕ) : ℝ := if m0 ≤ k then Real.exp (-c0 * k) else 0

theorem geomTail_nonneg (c0 : ℝ) (m0 k : ℕ) : 0 ≤ geomTail c0 m0 k := by
  unfold geomTail
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem summable_geomTail {c0 : ℝ} (hc : 0 < c0) (m0 : ℕ) : Summable (geomTail c0 m0) := by
  have hr : Real.exp (-c0) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 ≤ Real.exp (-c0) := (Real.exp_pos _).le
  refine (summable_geometric_of_lt_one hr0 hr).of_nonneg_of_le (geomTail_nonneg c0 m0) fun k => ?_
  unfold geomTail
  split_ifs
  · rw [← Real.exp_nat_mul]; ring_nf; exact le_rfl
  · exact pow_nonneg hr0 k

/-- The value of the series in `eq:bootstrap-layers` (`chapter-sandpile.tex` at `65beea4`, lines 2227-2231):
`∑_{k=m₀}^∞ e^{-c₀ k} = e^{-c₀ m₀}/(1 - e^{-c₀})`, the geometric series after the shift `k = m₀ + i`. -/
theorem tsum_geomTail {c0 : ℝ} (hc : 0 < c0) (m0 : ℕ) :
    ∑' k, geomTail c0 m0 k = Real.exp (-c0 * m0) / (1 - Real.exp (-c0)) := by
  have hr : Real.exp (-c0) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 ≤ Real.exp (-c0) := (Real.exp_pos _).le
  have hk : ∀ k : ℕ, Real.exp (-c0 * k) = Real.exp (-c0) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [← (summable_geomTail hc m0).sum_add_tsum_nat_add m0]
  have h1 : ∑ i ∈ Finset.range m0, geomTail c0 m0 i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      unfold geomTail
      rw [if_neg (by omega)]
  have h2 : (fun i => geomTail c0 m0 (i + m0)) = fun i => Real.exp (-c0) ^ m0 * Real.exp (-c0) ^ i := by
    funext i
    unfold geomTail
    rw [if_pos (by omega), hk, ← pow_add, add_comm]
  rw [h1, zero_add, h2, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, hk, div_eq_mul_inv]

/-- The union bound of `eq:bootstrap-layers` (`chapter-sandpile.tex` at `65beea4`, lines 2227-2231): the finite sum over the stages
`m₀ ≤ k ≤ n` is at most the series `∑_{k=m₀}^∞ e^{-c₀ k}` (nonnegative terms, `Summable.sum_le_tsum`), whose value is
`e^{-c₀ m₀}/(1 - e^{-c₀})` (`tsum_geomTail`). -/
theorem geom_bound {c0 : ℝ} (hc : 0 < c0) (m0 n : ℕ) :
    ∑ k ∈ Finset.Icc m0 n, Real.exp (-c0 * k) ≤ Real.exp (-c0 * m0) / (1 - Real.exp (-c0)) := by
  calc ∑ k ∈ Finset.Icc m0 n, Real.exp (-c0 * k) = ∑ k ∈ Finset.Icc m0 n, geomTail c0 m0 k :=
        Finset.sum_congr rfl fun k hk => by
          unfold geomTail
          rw [if_pos (Finset.mem_Icc.1 hk).1]
    _ ≤ ∑' k, geomTail c0 m0 k := (summable_geomTail hc m0).sum_le_tsum _ fun k _ => geomTail_nonneg c0 m0 k
    _ = Real.exp (-c0 * m0) / (1 - Real.exp (-c0)) := tsum_geomTail hc m0

end BP


/-- The large deviation estimate in dimension `d`, with constant `c`. -/
def LD (d : ℕ) (p c : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : Fin d → ℕ, (∀ i, m i = n ∨ m i = n + 1) →
    bpMeas d p {ω | ¬ IsInternallySpanned d (bpBox m) {x | ω x = true}} ≤ ENNReal.ofReal (Real.exp (-c * n))

section Layers2

variable {e : ℕ}

/-- The sites of the layer of `specLayer s i`. -/
noncomputable def layerSupp (s : Fin (e + 1) → ℕ) (i : Fin (e + 1)) : Finset (Fin (e + 1) → ℤ) :=
  (boxF fun j => s (i.succAbove j)).image (ins i ((s i : ℤ) + 1))

theorem depOn_specLayer (s : Fin (e + 1) → ℕ) (i : Fin (e + 1)) : DepOn (layerSupp s i) {ω | specLayer s i ω} :=
  depOn_comp_sp (ι := Fin (e + 1) → ℤ) (ins i ((s i : ℤ) + 1)) _

theorem layerSupp_sub (m s : Fin (e + 1) → ℕ) (i : Fin (e + 1)) (hs : ∀ j, s j ≤ m j) (hi : s i + 1 ≤ m i) (q : ℕ)
    (hq : q ≤ s i) :
    layerSupp s i ⊆ (boxF m).filter fun x => ∃ j, (q : ℤ) < x j := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_filter, mem_boxF, ins_mem]
  rw [mem_boxF] at hy
  refine ⟨⟨⟨by omega, by exact_mod_cast hi⟩, fun j => ?_⟩, i, ?_⟩
  · have h := hy j
    have h2 : (s (i.succAbove j) : ℤ) ≤ m (i.succAbove j) := by exact_mod_cast hs _
    exact ⟨h.1, le_trans h.2 h2⟩
  · rw [ins_same]
    have : (q : ℤ) ≤ s i := by exact_mod_cast hq
    omega

/-- All layers of the chain (and the extra layers) are spanned. -/
def LayersOK (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (ω : (Fin (e + 1) → ℤ) → Bool) : Prop :=
  (∀ k, m0 ≤ k → k < n → ∀ i : Fin (e + 1), specLayer (skN k i.val) i ω) ∧
    (∀ i : Fin (e + 1), m i = n + 1 → specLayer (seN n m i.val) i ω)

theorem skN_apply_self (k : ℕ) (i : Fin (e + 1)) : skN (e := e) k i.val i = k := by simp [skN]

theorem seN_apply_self (n : ℕ) (m : Fin (e + 1) → ℕ) (i : Fin (e + 1)) : seN n m i.val i = n := by simp [seN]

theorem depOn_layersOK (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hmn : m0 ≤ n) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    DepOn ((boxF m).filter fun x => ∃ j, (m0 : ℤ) < x j) {ω | LayersOK m m0 n ω} := by
  have hmj : ∀ j, n ≤ m j := fun j => by rcases hm j with h | h <;> omega
  rintro ω ω' hag ⟨h1, h2⟩
  refine ⟨fun k hk1 hk2 i => ?_, fun i hi => ?_⟩
  · refine depOn_specLayer _ i ω ω' (fun x hx => hag x ?_) (h1 k hk1 hk2 i)
    refine layerSupp_sub m _ i (fun j => ?_) ?_ m0 ?_ hx
    · have := hmj j
      unfold skN
      split_ifs <;> omega
    · rw [skN_apply_self]
      have := hmj i
      omega
    · rw [skN_apply_self]
      exact hk1
  · refine depOn_specLayer _ i ω ω' (fun x hx => hag x ?_) (h2 i hi)
    refine layerSupp_sub m _ i (fun j => ?_) ?_ m0 ?_ hx
    · have := hmj j
      unfold seN
      split_ifs <;> omega
    · rw [seN_apply_self]
      omega
    · rw [seN_apply_self]
      exact hmn

theorem measurableSet_layersOK (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hmn : m0 ≤ n) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    MeasurableSet {ω | LayersOK m m0 n ω} := (depOn_layersOK m m0 n hmn hm).measurableSet

/-- One layer fails with probability at most `exp (-c0 k)` when its projection has sides `k` or `k + 1`. -/
theorem measure_bad_layer {p c0 : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (IH : LD e p c0) (s : Fin (e + 1) → ℕ)
    (i : Fin (e + 1)) (k : ℕ) (hk : 1 ≤ k) (hs : ∀ j, s (i.succAbove j) = k ∨ s (i.succAbove j) = k + 1) :
    bpMeas (e + 1) p {ω | ¬ specLayer s i ω} ≤ ENNReal.ofReal (Real.exp (-c0 * k)) := by
  have h := measure_comp_sp hp hp1 (ι := Fin (e + 1) → ℤ) (ins_injective i ((s i : ℤ) + 1)) (fun j => s (i.succAbove j))
  refine le_trans (le_of_eq h) ?_
  exact IH k hk _ hs

/-- The sides `lay m n k i` of the layers to be spanned at stage `k`. -/
def lay (m : Fin (e + 1) → ℕ) (n k : ℕ) (i : Fin (e + 1)) : Fin (e + 1) → ℕ :=
  if k < n then skN k i.val else seN n m i.val

/-- `eq:bootstrap-layers` (`chapter-sandpile.tex` at `65beea4`, lines 2224-2231): at most `d` layers are added for each `k ≥ m₀`, so by
the union bound the probability that an added layer is not internally spanned is at most `d ∑_{k=m₀}^∞ e^{-c₀ k} = C e^{-c₀ m₀}` with
`C = d/(1 - e^{-c₀})` (here `d = e + 1`; the sum over `k` is `geom_bound`). -/
theorem layers_bound {p c0 : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c0) (IH : LD e p c0) (m : Fin (e + 1) → ℕ)
    (m0 n : ℕ) (hm0 : 1 ≤ m0) (hmn : m0 ≤ n) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    bpMeas (e + 1) p {ω | ¬ LayersOK m m0 n ω} ≤
      ENNReal.ofReal (((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) * Real.exp (-c0 * m0)) := by
  have hsub : {ω | ¬ LayersOK m m0 n ω} ⊆
      ⋃ q ∈ (Finset.Icc m0 n ×ˢ (Finset.univ : Finset (Fin (e + 1)))),
        {ω | ¬ specLayer (lay m n q.1 q.2) q.2 ω} := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hnot
    refine ⟨fun k hk1 hk2 i => ?_, fun i hi => ?_⟩
    · have := hnot (k, i) (by simp [Finset.mem_product, Finset.mem_Icc]; omega)
      simpa [lay, hk2] using this
    · have := hnot (n, i) (by simp [Finset.mem_product, Finset.mem_Icc]; omega)
      simpa [lay] using this
  refine le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _) ?_)
  have hterm : ∀ q ∈ (Finset.Icc m0 n ×ˢ (Finset.univ : Finset (Fin (e + 1)))),
      bpMeas (e + 1) p {ω | ¬ specLayer (lay m n q.1 q.2) q.2 ω} ≤ ENNReal.ofReal (Real.exp (-c0 * q.1)) := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_Icc] at hq
    refine measure_bad_layer hp hp1 IH _ q.2 q.1 (by omega) fun j => ?_
    unfold lay
    by_cases hk : q.1 < n
    · simp only [hk, if_true, skN]
      split_ifs <;> simp
    · simp only [hk, if_false, seN]
      split_ifs
      · have := hm (q.2.succAbove j)
        have hq1 : q.1 = n := by omega
        rw [hq1]
        exact this
      · left; omega
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le), Finset.sum_product]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom_bound hc m0 n) (by positivity)).trans_eq ?_
  push_cast
  ring

end Layers2


section Unif

theorem card_boxF {d : ℕ} (m : Fin d → ℕ) : (boxF m).card = ∏ j, m j := by
  simp [boxF, Fintype.card_piFinset]

theorem all_true_sub {d : ℕ} (m : Fin d → ℕ) : {ω : (Fin d → ℤ) → Bool | ∀ x ∈ boxF m, ω x = true} ⊆ spEv d m := by
  intro ω hω x hx
  exact BootstrapInfected.init hx (hω x (mem_boxF.2 hx))

theorem depOn_all_true {ι : Type*} (S : Finset ι) : DepOn S {ω : ι → Bool | ∀ x ∈ S, ω x = true} :=
  fun _ _ hag hω x hx => (hag x hx).symm.trans (hω x hx)

theorem measure_all_true_box {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (m : Fin d → ℕ) :
    bpMeas d p {ω | ∀ x ∈ boxF m, ω x = true} = ENNReal.ofReal p ^ ∏ j, m j := by
  haveI := Percolation.bernoulliLaw_isProb hp hp1
  rw [measure_all_true, bernoulli_true, card_boxF]

/-- Lower bound `p ^ (K ^ d) / 2` for the probability that a box is spanned, `d = e + 1`, uniformly over the boxes
whose sides are all `n` or `n + 1`, given the induction hypothesis `LD e p c0` and `K` large (`hK`). -/
theorem unif_lower {p c0 : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c0) {e : ℕ} (IH : LD e p c0) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : ((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) * Real.exp (-c0 * K) ≤ 1 / 2) (n : ℕ)
    (m : Fin (e + 1) → ℕ) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    ENNReal.ofReal (p ^ (K ^ (e + 1)) / 2) ≤ bpMeas (e + 1) p (spEv (e + 1) m) := by
  haveI := Percolation.bernoulliLaw_isProb hp.le hp1
  have hmj : ∀ j, n ≤ m j := fun j => by rcases hm j with h | h <;> omega
  have hpK : ENNReal.ofReal (p ^ (K ^ (e + 1)) / 2) =
      ENNReal.ofReal p ^ (K ^ (e + 1)) * ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  by_cases hnK : K ≤ n
  · set S : Finset (Fin (e + 1) → ℤ) := boxF (fun _ => K) with hS
    set T : Finset (Fin (e + 1) → ℤ) := (boxF m).filter fun x => ∃ j, (K : ℤ) < x j with hT
    have hdis : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      rw [hT, Finset.mem_filter] at hxT
      obtain ⟨j, hj⟩ := hxT.2
      have := (mem_bpBox.1 (mem_boxF.1 hxS)) j
      omega
    have hA := depOn_all_true S
    have hL := depOn_layersOK m K n hnK hm
    have hsub : {ω : (Fin (e + 1) → ℤ) → Bool | ∀ x ∈ S, ω x = true} ∩ {ω | LayersOK m K n ω} ⊆ spEv (e + 1) m := by
      rintro ω ⟨hω1, hω2⟩
      refine chain m K n hK1 hnK hm ω ?_ hω2.1 hω2.2
      intro x hx
      refine BootstrapInfected.init (fun j => ?_) (hω1 x (mem_boxF.2 hx))
      have h : 1 ≤ x j ∧ x j ≤ (K : ℤ) := hx j
      have : (n : ℤ) ≤ m j := by exact_mod_cast hmj j
      have : (K : ℤ) ≤ n := by exact_mod_cast hnK
      exact ⟨h.1, by omega⟩
    have hcard : (∏ _j : Fin (e + 1), K) = K ^ (e + 1) := by simp
    have hmeasA : bpMeas (e + 1) p {ω | ∀ x ∈ S, ω x = true} = ENNReal.ofReal p ^ (K ^ (e + 1)) := by
      rw [hS, measure_all_true_box hp.le hp1, hcard]
    have hLc : bpMeas (e + 1) p {ω | LayersOK m K n ω}ᶜ ≤ ENNReal.ofReal (1 / 2) :=
      (layers_bound hp.le hp1 hc IH m K n hK1 hnK hm).trans (ENNReal.ofReal_le_ofReal hK)
    have hLmeas : MeasurableSet {ω | LayersOK m K n ω} := measurableSet_layersOK m K n hnK hm
    have hL12 : ENNReal.ofReal (1 / 2) ≤ bpMeas (e + 1) p {ω | LayersOK m K n ω} := by
      have h1 : bpMeas (e + 1) p {ω | LayersOK m K n ω} = 1 - bpMeas (e + 1) p {ω | LayersOK m K n ω}ᶜ := by
        have := prob_compl_eq_one_sub (μ := bpMeas (e + 1) p) hLmeas.compl
        rwa [compl_compl] at this
      rw [h1]
      calc ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
            congr 1
            norm_num
        _ ≤ _ := tsub_le_tsub_left hLc _
    rw [hpK]
    calc ENNReal.ofReal p ^ (K ^ (e + 1)) * ENNReal.ofReal (1 / 2)
        ≤ bpMeas (e + 1) p {ω | ∀ x ∈ S, ω x = true} * bpMeas (e + 1) p {ω | LayersOK m K n ω} := by
          rw [hmeasA]
          exact mul_le_mul_right hL12 _
      _ = bpMeas (e + 1) p ({ω | ∀ x ∈ S, ω x = true} ∩ {ω | LayersOK m K n ω}) :=
          (indep_inter (bernoulliLaw p) hdis hA (hL.mono (by rfl))).symm
      _ ≤ _ := measure_mono hsub
  · have hnK' : n + 1 ≤ K := by omega
    have hprod : (∏ j, m j) ≤ K ^ (e + 1) := by
      calc (∏ j, m j) ≤ ∏ _j : Fin (e + 1), K :=
            Finset.prod_le_prod' (fun j _ => by rcases hm j with h | h <;> omega)
        _ = K ^ (e + 1) := by simp
    have h1 : ENNReal.ofReal p ^ (K ^ (e + 1)) ≤ ENNReal.ofReal p ^ (∏ j, m j) :=
      pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.2 hp1) hprod
    rw [hpK]
    calc ENNReal.ofReal p ^ (K ^ (e + 1)) * ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal p ^ (K ^ (e + 1)) * 1 :=
          mul_le_mul_right (ENNReal.ofReal_le_one.2 (by norm_num)) _
      _ ≤ ENNReal.ofReal p ^ (∏ j, m j) := by rw [mul_one]; exact h1
      _ = bpMeas (e + 1) p {ω | ∀ x ∈ boxF m, ω x = true} := (measure_all_true_box hp.le hp1 m).symm
      _ ≤ _ := measure_mono (all_true_sub m)

/-- Upper bound `1 - p ^ (K ^ d) / 2` for the probability that a box is not spanned, `d = e + 1`, uniformly over the
boxes whose sides are all `n` or `n + 1`, given the induction hypothesis `LD e p c0` and `K` large (`hK`). -/
theorem unif_upper {p c0 : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hc : 0 < c0) {e : ℕ} (IH : LD e p c0) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : ((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) * Real.exp (-c0 * K) ≤ 1 / 2) (n : ℕ)
    (m : Fin (e + 1) → ℕ) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox m) {x | ω x = true}} ≤
      ENNReal.ofReal (1 - p ^ (K ^ (e + 1)) / 2) := by
  haveI := Percolation.bernoulliLaw_isProb hp.le hp1
  have h := unif_lower hp hp1 hc IH K hK1 hK n m hm
  have hc1 : bpMeas (e + 1) p (spEv (e + 1) m)ᶜ = 1 - bpMeas (e + 1) p (spEv (e + 1) m) :=
    prob_compl_eq_one_sub (measurableSet_spEv m)
  have hpe : p ^ (K ^ (e + 1)) / 2 ≤ 1 := by
    have : p ^ (K ^ (e + 1)) ≤ 1 := pow_le_one₀ hp.le hp1
    linarith
  change bpMeas (e + 1) p (spEv (e + 1) m)ᶜ ≤ _
  rw [hc1, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left h _

end Unif


section Rec

variable {e : ℕ}

/-- The reflection pattern of the corner `ε` (coordinates `0` and `1`). -/
def cornerR (ε : Bool × Bool) : Fin (e + 1) → Bool :=
  fun j => if j.val = 0 then ε.1 else if j.val = 1 then ε.2 else false

theorem refl_ne_of_ne {d : ℕ} (m : Fin d → ℕ) (m0 : ℕ) (r r' : Fin d → Bool) (j : Fin d) (hj : r j ≠ r' j)
    (hm : 2 * m0 ≤ m j) {y y' : Fin d → ℤ} (hy : 1 ≤ y j ∧ y j ≤ m0) (hy' : 1 ≤ y' j ∧ y' j ≤ m0) :
    refl m r y ≠ refl m r' y' := by
  intro h
  have h1 := congrFun h j
  have hm' : (2 * m0 : ℤ) ≤ m j := by exact_mod_cast hm
  unfold refl at h1
  by_cases hr : r j = true <;> by_cases hr' : r' j = true
  · exact hj (hr.trans hr'.symm)
  · simp only [hr, hr', if_true, Bool.false_eq_true, if_false] at h1
    omega
  · simp only [hr, hr', if_true, Bool.false_eq_true, if_false] at h1
    omega
  · exact hj (by simp only [Bool.not_eq_true] at hr hr'; rw [hr, hr'])

theorem cornerR_ne (he : 1 ≤ e) {ε ε' : Bool × Bool} (h : ε ≠ ε') :
    ∃ j : Fin (e + 1), (cornerR ε : Fin (e + 1) → Bool) j ≠ cornerR ε' j := by
  obtain ⟨a, b⟩ := ε
  obtain ⟨a', b'⟩ := ε'
  by_cases ha : a = a'
  · have hb : b ≠ b' := fun hb => h (by rw [ha, hb])
    exact ⟨⟨1, by omega⟩, by simpa [cornerR] using hb⟩
  · exact ⟨⟨0, by omega⟩, by simpa [cornerR] using ha⟩

/-- The sites of the corner cube `ε`. -/
noncomputable def cornerSupp (m : Fin (e + 1) → ℕ) (m0 : ℕ) (ε : Bool × Bool) : Finset (Fin (e + 1) → ℤ) :=
  (boxF fun _ : Fin (e + 1) => m0).image (refl m (cornerR ε))

/-- The corner event: the corner cube `ε` is not spanned. -/
def cornerEv (m : Fin (e + 1) → ℕ) (m0 : ℕ) (ε : Bool × Bool) : Set ((Fin (e + 1) → ℤ) → Bool) :=
  {ω | IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω (refl m (cornerR ε) x) = true}}ᶜ

theorem depOn_cornerEv (m : Fin (e + 1) → ℕ) (m0 : ℕ) (ε : Bool × Bool) :
    DepOn (cornerSupp m m0 ε) (cornerEv m m0 ε) :=
  (depOn_comp_sp (ι := Fin (e + 1) → ℤ) (refl m (cornerR ε)) _).compl

theorem cornerSupp_disjoint (he : 1 ≤ e) (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hmn : 2 * m0 ≤ n)
    (hm : ∀ j, m j = n ∨ m j = n + 1) {ε ε' : Bool × Bool} (h : ε ≠ ε') :
    Disjoint (cornerSupp m m0 ε) (cornerSupp m m0 ε') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y', hy', hyy⟩ := Finset.mem_image.1 hx'
  obtain ⟨j, hj⟩ := cornerR_ne he h
  refine refl_ne_of_ne m m0 _ _ j hj (by rcases hm j with h | h <;> omega) ?_ ?_ hyy.symm
  · exact mem_bpBox.1 (mem_boxF.1 hy) j
  · exact mem_bpBox.1 (mem_boxF.1 hy') j

theorem measure_cornerEv {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin (e + 1) → ℕ) (m0 : ℕ) (ε : Bool × Bool) :
    bpMeas (e + 1) p (cornerEv m m0 ε) =
      bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω x = true}} :=
  measure_comp_sp hp hp1 (refl_injective m (cornerR ε)) _

/-- Deterministic covering: if the box is not spanned, either all four corner cubes are not spanned, or the layers of some
reflected chain fail. -/
theorem notSp_subset (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hm0 : 1 ≤ m0) (hmn : m0 ≤ n)
    (hm : ∀ j, m j = n ∨ m j = n + 1) :
    {ω | ¬ IsInternallySpanned (e + 1) (bpBox m) {x | ω x = true}} ⊆
      (⋂ ε ∈ (Finset.univ : Finset (Bool × Bool)), cornerEv m m0 ε) ∪
        ⋃ ε ∈ (Finset.univ : Finset (Bool × Bool)), {ω | ¬ LayersOK m m0 n (fun x => ω (refl m (cornerR ε) x))} := by
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_forall, not_exists, not_not,
    Finset.mem_univ, true_implies, exists_true_left] at hnot
  obtain ⟨⟨ε, hε⟩, hL⟩ := hnot
  apply hω
  apply sp_refl m (cornerR ε)
  have hε' : IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0)
      {x | ω (refl m (cornerR ε) x) = true} := by
    simpa [cornerEv] using hε
  have hmj : ∀ j, n ≤ m j := fun j => by rcases hm j with h | h <;> omega
  refine chain m m0 n hm0 hmn hm (fun x => ω (refl m (cornerR ε) x)) ?_ (hL ε).1 (hL ε).2
  intro x hx
  refine BI_mono_B (fun y hy j => ?_) (hε' x hx)
  have h : 1 ≤ y j ∧ y j ≤ (m0 : ℤ) := hy j
  have : (n : ℤ) ≤ m j := by exact_mod_cast hmj j
  have : (m0 : ℤ) ≤ n := by exact_mod_cast hmn
  exact ⟨h.1, by omega⟩

/-- The recursion of the book: `f(n) ≤ f(m0) ^ 4 + 4 C e ^ (-c0 m0)`, for `2 m0 ≤ n`. -/
theorem rec_bound {p c0 : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c0) (he : 1 ≤ e) (IH : LD e p c0)
    (m : Fin (e + 1) → ℕ) (m0 n : ℕ) (hm0 : 1 ≤ m0) (hmn : 2 * m0 ≤ n) (hm : ∀ j, m j = n ∨ m j = n + 1) :
    bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox m) {x | ω x = true}} ≤
      (bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω x = true}}) ^ 4 +
        4 * ENNReal.ofReal (((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) * Real.exp (-c0 * m0)) := by
  haveI := Percolation.bernoulliLaw_isProb hp hp1
  have hm0n : m0 ≤ n := by omega
  refine le_trans (measure_mono (notSp_subset m m0 n hm0 hm0n hm)) (le_trans (measure_union_le _ _) ?_)
  refine add_le_add ?_ ?_
  · rw [indep_biInter (bernoulliLaw p) Finset.univ (cornerSupp m m0) (cornerEv m m0)
      (fun a _ b _ hab => cornerSupp_disjoint he m m0 n hmn hm hab) (fun ε _ => depOn_cornerEv m m0 ε)]
    simp only [measure_cornerEv hp hp1, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    exact le_rfl
  · refine le_trans (measure_biUnion_finset_le _ _) ?_
    have hterm : ∀ ε ∈ (Finset.univ : Finset (Bool × Bool)),
        bpMeas (e + 1) p {ω | ¬ LayersOK m m0 n (fun x => ω (refl m (cornerR ε) x))} ≤
          ENNReal.ofReal (((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) * Real.exp (-c0 * m0)) := by
      intro ε _
      have hmeas : MeasurableSet {ω' | LayersOK m m0 n ω'}ᶜ := (measurableSet_layersOK m m0 n hm0n hm).compl
      have := measure_comp_preimage (bernoulliLaw p) (refl_injective m (cornerR ε)) hmeas
      refine le_trans (le_of_eq this) ?_
      exact layers_bound hp hp1 hc IH m m0 n hm0 hm0n hm
    refine le_trans (Finset.sum_le_sum hterm) ?_
    simp [Finset.sum_const]

end Rec


section Base

/-- In dimension one, a box containing an initially infected site is internally spanned. -/
theorem BI_one (m : Fin 1 → ℕ) (A : Set (Fin 1 → ℤ)) (x0 : Fin 1 → ℤ) (hx0 : x0 ∈ bpBox m) (hA : x0 ∈ A) :
    ∀ k : ℕ, ∀ x ∈ bpBox m, |x 0 - x0 0| ≤ k → BootstrapInfected 1 (bpBox m) A x := by
  intro k
  induction k with
  | zero =>
    intro x hx hk
    have : x = x0 := by
      funext i
      rw [Subsingleton.elim i 0]
      have := abs_nonpos_iff.1 (by exact_mod_cast hk : |x 0 - x0 0| ≤ 0)
      omega
    subst this
    exact .init hx hA
  | succ k ih =>
    intro x hx hk
    by_cases hk' : |x 0 - x0 0| ≤ k
    · exact ih x hx hk'
    · set x' : Fin 1 → ℤ := fun _ => if x0 0 < x 0 then x 0 - 1 else x 0 + 1 with hx'
      have hxb := hx 0
      have h0b := hx0 0
      have hx'b : x' ∈ bpBox m := by
        intro j
        rw [Subsingleton.elim j 0]
        simp only [hx']
        split_ifs <;> rcases abs_cases (x 0 - x0 0) with h | h <;> push_cast at hk hk' <;> omega
      have hx'k : |x' 0 - x0 0| ≤ k := by
        simp only [hx']
        split_ifs with h <;> rcases abs_cases (x 0 - x0 0) with h' | h' <;> rw [abs_le] <;> push_cast at hk hk' <;> omega
      refine .step {x'} hx (by simp) ?_ ?_
      · intro y hy
        rw [Finset.mem_singleton] at hy
        subst hy
        have : (zd 1).Adj x x' := by
          rw [zd_adj_iff]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hx']
          split_ifs <;> simp
        exact this
      · intro y hy
        rw [Finset.mem_singleton] at hy
        subst hy
        exact ih _ hx'b hx'k

theorem sp_one_of_site (m : Fin 1 → ℕ) (A : Set (Fin 1 → ℤ)) (x0 : Fin 1 → ℤ) (hx0 : x0 ∈ bpBox m) (hA : x0 ∈ A) :
    IsInternallySpanned 1 (bpBox m) A :=
  fun x hx => BI_one m A x0 hx0 hA (x 0 - x0 0).natAbs x hx (by simp)

theorem measure_all_false_box {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {d : ℕ} (m : Fin d → ℕ) :
    bpMeas d p {ω | ∀ x ∈ boxF m, ω x = false} = ENNReal.ofReal (1 - p) ^ ∏ j, m j := by
  haveI := Percolation.bernoulliLaw_isProb hp hp1
  have : {ω : (Fin d → ℤ) → Bool | ∀ x ∈ boxF m, ω x = false} = Set.pi (boxF m : Set (Fin d → ℤ)) (fun _ => {false}) := by
    ext ω
    simp
  rw [this, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  simp [bernoulli_false, card_boxF]

/-- In bootstrap percolation in a box `B` with no initially infected site of `B`, no site is ever infected (`d ≥ 1`: a `step` needs an
infected neighbour). -/
theorem not_bootstrapInfected_of_disjoint {d : ℕ} (hd : 1 ≤ d) {B A : Set (Fin d → ℤ)} (h : ∀ x ∈ B, x ∉ A)
    {x : Fin d → ℤ} (hx : BootstrapInfected d B A x) : False := by
  induction hx with
  | init hB hA => exact h _ hB hA
  | step S _ hcard _ _ ih =>
    obtain ⟨y, hy⟩ := (Finset.card_pos (s := S)).1 (by omega)
    exact ih y hy

/-- Line 2201 (`65beea4`): "In dimension one, a box is an interval, and it is internally spanned if and only if it contains an initially
infected site" (for a nonempty box). The "if" direction is `sp_one_of_site`, the "only if" direction
`not_bootstrapInfected_of_disjoint`. -/
theorem sp_one_iff (m : Fin 1 → ℕ) (hm : 1 ≤ m 0) (A : Set (Fin 1 → ℤ)) :
    IsInternallySpanned 1 (bpBox m) A ↔ ∃ x ∈ bpBox m, x ∈ A := by
  constructor
  · intro h
    by_contra hno
    simp only [not_exists, not_and] at hno
    have h1 : (fun _ : Fin 1 => (1 : ℤ)) ∈ bpBox m := fun i => by
      rw [Subsingleton.elim i 0]
      exact ⟨le_rfl, show (1 : ℤ) ≤ (m 0 : ℤ) by exact_mod_cast hm⟩
    exact not_bootstrapInfected_of_disjoint le_rfl hno (h _ h1)
  · rintro ⟨x0, hx0, hA⟩
    exact sp_one_of_site m A x0 hx0 hA

/-- Lines 2201-2202 (`65beea4`): the probability that the interval with side `m 0 ≥ 1` is not internally spanned is the probability
that none of its `m 0` sites is initially infected, `(1 - p)^{m 0}` (`sp_one_iff`, `measure_all_false_box`). -/
theorem measure_not_sp_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin 1 → ℕ) (hm : 1 ≤ m 0) :
    bpMeas 1 p {ω | ¬ IsInternallySpanned 1 (bpBox m) {x | ω x = true}} = ENNReal.ofReal (1 - p) ^ m 0 := by
  have hset : {ω : (Fin 1 → ℤ) → Bool | ¬ IsInternallySpanned 1 (bpBox m) {x | ω x = true}} =
      {ω | ∀ x ∈ boxF m, ω x = false} := by
    ext ω
    simp only [Set.mem_setOf_eq, sp_one_iff m hm, not_exists, not_and, mem_boxF, Bool.not_eq_true]
  rw [hset, measure_all_false_box hp hp1]
  simp

/-- Line 2202 (`65beea4`): "Thus `f_1(n) = (1-p)^n`": over the boxes (intervals) with side lengths in `{n, n + 1}`, the largest
probability of not being internally spanned is `(1 - p)^n`, attained by the side `n` (`measure_not_sp_one`; for `0 ≤ p ≤ 1` the
power `(1 - p)^{m 0}` decreases in `m 0`). -/
theorem f_one_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {P | ∃ m : Fin 1 → ℕ, (∀ i, m i = n ∨ m i = n + 1) ∧
        P = bpMeas 1 p {ω | ¬ IsInternallySpanned 1 (bpBox m) {x | ω x = true}}} (ENNReal.ofReal (1 - p) ^ n) := by
  have h2 : ENNReal.ofReal (1 - p) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  refine ⟨⟨fun _ => n, fun _ => Or.inl rfl, (measure_not_sp_one hp hp1 (fun _ => n) hn).symm⟩, ?_⟩
  rintro P ⟨m, hm, rfl⟩
  have hm0 : n ≤ m 0 := by rcases hm 0 with h | h <;> omega
  rw [measure_not_sp_one hp hp1 m (by omega)]
  exact pow_le_pow_right_of_le_one' h2 hm0

/-- The base case `d = 1` (`chapter-sandpile.tex` at `65beea4`, lines 2200-2202): `f_1(n) = (1-p)^n` (`f_one_eq`), which proves the base
case with the printed constant `c = log(1/(1-p))`, since `(1 - p)^n = e^{-cn}`. -/
theorem LD_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : ∃ c : ℝ, 0 < c ∧ LD 1 p c := by
  have hq0 : 0 < 1 - p := by linarith
  refine ⟨Real.log (1 / (1 - p)), ?_, ?_⟩
  · exact Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  intro n hn m hm
  refine ((f_one_eq hp.le hp1.le n hn).2 ⟨m, hm, rfl⟩).trans (le_of_eq ?_)
  have hlog : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by rw [one_div, Real.log_inv]
  rw [hlog, ← ENNReal.ofReal_pow hq0.le]
  congr 1
  rw [show -(-Real.log (1 - p)) * (n : ℝ) = n * Real.log (1 - p) by ring, Real.exp_nat_mul, Real.exp_log hq0]

/-- The case `p = 1` (`chapter-sandpile.tex` at `65beea4`, lines 2194-2195): every site is initially infected, so the probability that a box is not
internally spanned is zero, and the bound holds with every constant `c`. -/
theorem LD_p_one (d : ℕ) (c : ℝ) : LD d 1 c := by
  haveI := Percolation.bernoulliLaw_isProb zero_le_one le_rfl
  intro n _ m _
  have hsub : {ω : (Fin d → ℤ) → Bool | ¬ IsInternallySpanned d (bpBox m) {x | ω x = true}} ⊆
      {ω : (Fin d → ℤ) → Bool | ∀ x ∈ boxF m, ω x = true}ᶜ := fun ω hω hall => hω (all_true_sub m hall)
  have h0 : bpMeas d 1 {ω : (Fin d → ℤ) → Bool | ∀ x ∈ boxF m, ω x = true}ᶜ = 0 := by
    rw [measure_compl (depOn_all_true _).measurableSet (measure_ne_top _ _),
      measure_all_true_box zero_le_one le_rfl]
    simp
  exact (measure_mono hsub).trans (by rw [h0]; exact zero_le)

end Base


section Induction

theorem exists_decay {c : ℝ} (hc : 0 < c) (A δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → A * Real.exp (-c * k) ≤ δ := by
  have h1 : Filter.Tendsto (fun k : ℕ => c * (k : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun k : ℕ => A * Real.exp (-(c * (k : ℝ)))) Filter.atTop (nhds (A * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h2.eventually_le_const hδ)
  exact ⟨N, fun k hk => by simpa [neg_mul] using hN k hk⟩

theorem key_real {c0 Cc ε c : ℝ} (m0 n : ℕ) (hCc : 0 ≤ Cc) (hc : 0 < c) (hc6 : c ≤ c0 / 6)
    (hM : 4 * Cc * Real.exp (-(c0 / 2) * m0) ≤ ε) (hm1 : 1 ≤ m0) (hn : n ≤ 2 * m0 + 1) :
    (1 - ε) * Real.exp (-c * m0) ^ 3 + 4 * (Cc * Real.exp (-c0 * m0)) ≤ Real.exp (-c * n) := by
  have hm0 : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have hm1' : (1 : ℝ) ≤ m0 := by exact_mod_cast hm1
  have hn' : (n : ℝ) ≤ 2 * m0 + 1 := by exact_mod_cast hn
  have hE : Real.exp (-c * m0) ^ 3 = Real.exp (-3 * c * m0) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 : Real.exp (-c0 * m0) ≤ Real.exp (-3 * c * m0) * Real.exp (-(c0 / 2) * m0) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have h2 : 4 * (Cc * Real.exp (-c0 * m0)) ≤ ε * Real.exp (-3 * c * m0) := by
    calc 4 * (Cc * Real.exp (-c0 * m0)) ≤ 4 * (Cc * (Real.exp (-3 * c * m0) * Real.exp (-(c0 / 2) * m0))) := by
          gcongr
      _ = Real.exp (-3 * c * m0) * (4 * Cc * Real.exp (-(c0 / 2) * m0)) := by ring
      _ ≤ Real.exp (-3 * c * m0) * ε := by gcongr
      _ = ε * Real.exp (-3 * c * m0) := by ring
  have h3 : Real.exp (-3 * c * m0) ≤ Real.exp (-c * n) := by
    apply Real.exp_le_exp.2
    nlinarith
  rw [hE]
  nlinarith [h2, h3, Real.exp_pos (-3 * c * m0)]

/-- The inductive step (`chapter-sandpile.tex` at `65beea4`, lines 2204-2299): from dimension `e ≥ 1` to dimension `e + 1`, with `K ≥ 1` and
`ε = p^{K^d}/2` as at lines 2248-2249, the integer `M ≥ 2` with `4Ce^{-c_0M/2} ≤ ε` and
`c = min{c_0/6, log(1/(1-ε))/(2M)}` as at lines 2277-2281, and the strong induction on `n` of lines 2282-2299. -/
theorem LD_succ {p c0 : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hc0 : 0 < c0) {e : ℕ} (he : 1 ≤ e) (IH : LD e p c0) :
    ∃ c : ℝ, 0 < c ∧ LD (e + 1) p c := by
  haveI := Percolation.bernoulliLaw_isProb hp.le hp1
  set Cc : ℝ := ((e + 1 : ℕ) : ℝ) / (1 - Real.exp (-c0)) with hCc
  have hr : Real.exp (-c0) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hCc0 : 0 ≤ Cc := div_nonneg (by positivity) (by linarith)
  obtain ⟨N1, hN1⟩ := exists_decay hc0 Cc (1 / 2) (by norm_num)
  set K : ℕ := max 1 N1 with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : Cc * Real.exp (-c0 * K) ≤ 1 / 2 := hN1 K (le_max_right _ _)
  set ε : ℝ := p ^ (K ^ (e + 1)) / 2 with hε
  have hpK : 0 < p ^ (K ^ (e + 1)) := by positivity
  have hpK1 : p ^ (K ^ (e + 1)) ≤ 1 := pow_le_one₀ hp.le hp1
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨N2, hN2⟩ := exists_decay (c := c0 / 2) (by positivity) (4 * Cc) ε hε0
  set M : ℕ := max 2 N2 with hMdef
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM2
  have hM : ∀ m0 : ℕ, M ≤ m0 → 4 * Cc * Real.exp (-(c0 / 2) * m0) ≤ ε :=
    fun m0 h => hN2 m0 (le_trans (le_max_right _ _) h)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hlog : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
  set c : ℝ := min (c0 / 6) (-Real.log (1 - ε) / (2 * M)) with hcdef
  have hc : 0 < c := lt_min (by positivity) (div_pos (neg_pos.2 hlog) (by positivity))
  have hc6 : c ≤ c0 / 6 := min_le_left _ _
  have hcM : c * (2 * M) ≤ -Real.log (1 - ε) := by
    have := min_le_right (c0 / 6) (-Real.log (1 - ε) / (2 * M))
    rw [← hcdef, le_div_iff₀ (by positivity)] at this
    exact this
  refine ⟨c, hc, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn m hm
  have hup := unif_upper hp hp1 hc0 IH K hK1 hK n m hm
  by_cases hnM : n ≤ 2 * M
  · refine hup.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn' : (n : ℝ) ≤ 2 * M := by exact_mod_cast hnM
    have hl : Real.log (1 - ε) ≤ -c * n := by nlinarith [hcM, hc]
    calc 1 - ε = Real.exp (Real.log (1 - ε)) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 hl
  · rw [not_le] at hnM
    set m0 : ℕ := n / 2 with hm0
    have hm0M : M ≤ m0 := by omega
    have h2 : 2 * m0 ≤ n := by omega
    have h3 : n ≤ 2 * m0 + 1 := by omega
    have hm01 : 1 ≤ m0 := le_trans hM1 hm0M
    have hrec := rec_bound hp.le hp1 hc0 he IH m m0 n hm01 h2 hm
    have ha1 := unif_upper hp hp1 hc0 IH K hK1 hK m0 (fun _ => m0) (fun _ => Or.inl rfl)
    have ha2 := ih m0 (by omega) hm01 (fun _ => m0) (fun _ => Or.inl rfl)
    have ha4 : (bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω x = true}}) ^ 4 ≤
        ENNReal.ofReal (1 - ε) * ENNReal.ofReal (Real.exp (-c * m0)) ^ 3 := by
      calc _ = (bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω x = true}}) *
            (bpMeas (e + 1) p {ω | ¬ IsInternallySpanned (e + 1) (bpBox fun _ : Fin (e + 1) => m0) {x | ω x = true}}) ^ 3 := by
            ring
        _ ≤ _ := mul_le_mul' ha1 (pow_le_pow_left' ha2 3)
    have hfin : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (Real.exp (-c * m0)) ^ 3 +
        4 * ENNReal.ofReal (Cc * Real.exp (-c0 * m0)) =
        ENNReal.ofReal ((1 - ε) * Real.exp (-c * m0) ^ 3 + 4 * (Cc * Real.exp (-c0 * m0))) := by
      have h0 : 0 ≤ 1 - ε := by linarith
      have hx : 0 ≤ Cc * Real.exp (-c0 * m0) := mul_nonneg hCc0 (Real.exp_pos _).le
      rw [ENNReal.ofReal_add (mul_nonneg h0 (pow_nonneg (Real.exp_pos _).le _)) (by positivity),
        ENNReal.ofReal_mul h0, ENNReal.ofReal_pow (Real.exp_pos _).le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_ofNat]
    refine hrec.trans (le_trans (add_le_add_left ha4 _ |>.trans_eq hfin) ?_)
    exact ENNReal.ofReal_le_ofReal (key_real m0 n hCc0 hc hc6 (hM m0 hm0M) hm01 h3)

/-- `l.lemma:large-deviation-bp` for every dimension `d ≥ 1` (`chapter-sandpile.tex` at `65beea4`, proof lines 2193-2300): the case
`p = 1` first (`LD_p_one`, lines 2194-2195), then for `0 < p < 1` the induction on `d` with base `LD_one` (lines 2200-2202) and step
`LD_succ` (lines 2204-2299). -/
theorem LD_all {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (d : ℕ) (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ LD d p c := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · exact ⟨1, one_pos, LD_p_one d 1⟩
  induction d, hd using Nat.le_induction with
  | base => exact LD_one hp hlt
  | succ e he ih =>
    obtain ⟨c0, hc0, hLD⟩ := ih
    exact LD_succ hp hp1 hc0 he hLD

end Induction

end LaplacianGrowth
