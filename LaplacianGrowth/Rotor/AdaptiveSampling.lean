import LaplacianGrowth.Rotor.DirectedLattice
import LaplacianGrowth.Rotor.DegreeThreeWalk

/-!
# Step 1 of `c.degree-three-recurrence`: the exploration is coupled with i.i.d. uniform variables

`chapter-rotor-basic.tex` at `65beea4`, Step 1, lines 1926-1948: "Let `U_1, U_2, …` be independent uniform random variables on `[0,1)`, and let
`Z_i := ⌊3U_i⌋ - 1`, which is uniform on `{-1,0,1}`. Let `v` be the `i`th vertex processed for the first time, and use `U_i` to sample the
rotor at `v`. [...] If `k = 1`, the position `r_v(u)` of the explored edge is uniform, so we may sample it as `⌊deg(v) U_i⌋ + 1`, and the
queue length changes by `⌊deg(v) U_i⌋ - 1 ≤ Z_i`. If `k ≥ 2`, [...] it changes by at most `-1 ≤ Z_i`. [...] Thus after `m` first
processings the queue length is at most `2 + Z_1 + ⋯ + Z_m`, a random walk."

The sample space is `ℕ ⊕ V → ℝ` with the product of the uniform law on `[0, 1)` (`Theta`): the coordinates `inl i` are the `U_i`, the
coordinates `inr v` are fresh uniforms used for the vertices that have not been processed (the rotors the exploration never looks at).
A `RevealSystem` is the abstract exploration of the book (the queue is instantiated in `Rotor/DegreeThreeQueue.lean`): states `s`, the vertex
`nxt s` processed for the first time, the state `upd s r` after its rotor `r` is known, the position-to-rotor bijection `perm s` (the book's
`k = 1` rule is `position = ⌊deg U⌋ + 1`; any fixed rule for `k ≥ 2`), and the queue length `pos`.
`Phi m i s θ` is the rotor configuration built from `θ` by `m` reveals starting at the coordinate `U_i`; at every vertex it does
not depend on `m` for `m` large, and `coupling s θ` is the book's single coupling of the whole configuration with the `U_i`
(lines 1928-1930); `coupling_map` (FILL, the fact the book uses without proof) says its law is `uniformRotorLaw`.

The walk: `walkPos j m θ = j + Z_1 + ⋯ + Z_m`, `ReachEv V j` the event that it reaches `0`, and `reachProb V j` the book's `h_j`
(line 1941). The first-step identity (lines 1942-1943) is proved by conditioning on `U_1` (`indep_inl_tail`) with the shift
`shiftU` (`U_2, U_3, …` has the law of `U_1, U_2, …`, `map_shiftU`); then "affine, bounded, hence constant" (lines 1943-1944,
`Rotor/DegreeThreeWalk.lean`) gives `h_j = 1`, and `theta_never_stop` is "the queue becomes empty almost surely" (lines 1944-1948).
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth

/-! ### The uniform law on `[0,1)` and `⌊δ U⌋` -/

/-- `⌊δ t⌋` as an element of `Fin δ` (clipped, so that it is defined for every real `t`; for `t ∈ [0,1)` it is `⌊δ t⌋`). -/
noncomputable def flr (δ : ℕ) (hδ : 1 ≤ δ) (t : ℝ) : Fin δ := ⟨min ⌊(δ : ℝ) * t⌋₊ (δ - 1), by omega⟩

theorem measurable_flr (δ : ℕ) (hδ : 1 ≤ δ) : Measurable (flr δ hδ) := by
  refine measurable_to_countable' fun a => ?_
  have h1 : Measurable fun t : ℝ => ⌊(δ : ℝ) * t⌋₊ := Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable fun t : ℝ => min ⌊(δ : ℝ) * t⌋₊ (δ - 1) := h1.min measurable_const
  have : flr δ hδ ⁻¹' {a} = (fun t : ℝ => min ⌊(δ : ℝ) * t⌋₊ (δ - 1)) ⁻¹' {a.val} := by
    ext t; simp [flr, Fin.ext_iff]
  rw [this]
  exact h2 (measurableSet_singleton _)

/-- For `t` outside `[0,1)` the clipped value is still at most `⌊3 t⌋` (used for the pathwise bound; `δ ≤ 3`). -/
theorem flr_le_three (δ : ℕ) (hδ : 1 ≤ δ) (hδ3 : δ ≤ 3) (t : ℝ) :
    (flr δ hδ t).val ≤ (flr 3 (by norm_num) t).val := by
  simp only [flr]
  refine le_min ((min_le_left _ _).trans ?_) (by omega)
  rcases le_or_gt 0 t with ht | ht
  · refine Nat.floor_mono ?_
    have : (δ : ℝ) ≤ 3 := by exact_mod_cast hδ3
    push_cast
    nlinarith
  · have : (δ : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht.le
    rw [Nat.floor_of_nonpos this]
    exact Nat.zero_le _

theorem unifMeas_flr (δ : ℕ) (hδ : 1 ≤ δ) (a : Fin δ) : stepLaw {t | flr δ hδ t = a} = (δ : ENNReal)⁻¹ := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have key : {t : ℝ | flr δ hδ t = a} ∩ Set.Ico 0 1 = Set.Ico ((a : ℝ) / δ) (((a : ℝ) + 1) / δ) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · rintro ⟨h, ht0, ht1⟩
      have hlt : ⌊(δ : ℝ) * t⌋₊ < δ := by
        rw [Nat.floor_lt (by positivity)]
        nlinarith
      have h2 : ⌊(δ : ℝ) * t⌋₊ = a.val := by
        have := congrArg Fin.val h
        simp only [flr] at this
        rw [min_eq_left (by omega)] at this
        exact this
      rw [Nat.floor_eq_iff (by positivity)] at h2
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hδ']; linarith [h2.1]
      · rw [lt_div_iff₀ hδ']; linarith [h2.2]
    · rintro ⟨h1, h2⟩
      rw [div_le_iff₀ hδ'] at h1
      rw [lt_div_iff₀ hδ'] at h2
      have ha : (a.val : ℝ) + 1 ≤ δ := by exact_mod_cast a.2
      have ht0 : 0 ≤ t := by
        by_contra hneg
        push Not at hneg
        have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
        nlinarith
      have ht1 : t < 1 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      refine ⟨?_, ht0, ht1⟩
      have hfl : ⌊(δ : ℝ) * t⌋₊ = a.val := by
        rw [Nat.floor_eq_iff (by positivity)]
        exact ⟨by linarith, by linarith⟩
      apply Fin.ext
      simp only [flr]
      rw [hfl]
      exact min_eq_left (by omega)
  unfold stepLaw
  rw [Measure.restrict_apply' measurableSet_Ico, key, Real.volume_Ico]
  have : ((a : ℝ) + 1) / δ - (a : ℝ) / δ = (δ : ℝ)⁻¹ := by field_simp; ring
  rw [this, ENNReal.ofReal_inv_of_pos hδ', ENNReal.ofReal_natCast]

/-- `⌊δ U⌋` is uniform on `Fin δ` when `U` is uniform on `[0,1)`. -/
theorem map_flr (δ : ℕ) (hδ : 1 ≤ δ) : stepLaw.map (flr δ hδ) = uniformLaw δ := by
  refine Measure.ext_iff_singleton.2 fun a => ?_
  rw [Measure.map_apply (measurable_flr δ hδ) (measurableSet_singleton a)]
  have : flr δ hδ ⁻¹' {a} = {t | flr δ hδ t = a} := rfl
  rw [this, unifMeas_flr]
  simp [uniformLaw]

/-! ### The sample space and independence -/

/-- The sample space is `ℕ ⊕ V → ℝ`, with the product of uniform laws on `[0,1)`: the coordinates `inl i` are the book's `U_i`, the
coordinates `inr v` are fresh uniforms for the vertices that are never processed. -/
noncomputable def Theta (V : Type*) : Measure (ℕ ⊕ V → ℝ) := Measure.infinitePi fun _ => stepLaw

instance (V : Type*) : IsProbabilityMeasure (Theta V) := by unfold Theta; infer_instance

section Sample

variable (V : Type*)

/-- The σ-algebra generated by the coordinates in `T`. -/
abbrev sig (T : Set (ℕ ⊕ V)) : MeasurableSpace (ℕ ⊕ V → ℝ) :=
  ⨆ j ∈ T, MeasurableSpace.comap (fun θ : ℕ ⊕ V → ℝ => θ j) inferInstance

variable {V}

theorem sig_le (T : Set (ℕ ⊕ V)) : sig V T ≤ (inferInstance : MeasurableSpace (ℕ ⊕ V → ℝ)) :=
  iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

theorem sig_mono {T T' : Set (ℕ ⊕ V)} (h : T ⊆ T') : sig V T ≤ sig V T' :=
  iSup₂_le fun j hj => le_iSup₂ (f := fun j (_ : j ∈ T') =>
    MeasurableSpace.comap (fun θ : ℕ ⊕ V → ℝ => θ j) inferInstance) j (h hj)

theorem measurableSet_coord {T : Set (ℕ ⊕ V)} {j : ℕ ⊕ V} (hj : j ∈ T) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet[sig V T] ((fun θ : ℕ ⊕ V → ℝ => θ j) ⁻¹' A) :=
  (le_iSup₂ (f := fun j (_ : j ∈ T) => MeasurableSpace.comap (fun θ : ℕ ⊕ V → ℝ => θ j) inferInstance) j hj) _
    ⟨A, hA, rfl⟩

/-- The coordinates not yet used: `U_k` for `k ≥ i`, and all the fresh coordinates. -/
def Tail (V : Type*) (i : ℕ) : Set (ℕ ⊕ V) := {j | ∀ k < i, j ≠ Sum.inl k}

theorem inl_mem_tail (i : ℕ) : (Sum.inl i : ℕ ⊕ V) ∈ Tail V i := fun k hk h => by
  have := Sum.inl.inj h; omega

theorem inr_mem_tail (v : V) (i : ℕ) : (Sum.inr v : ℕ ⊕ V) ∈ Tail V i := fun k _ h => by cases h

theorem tail_succ_subset (i : ℕ) : Tail V (i + 1) ⊆ Tail V i := fun j hj k hk => hj k (by omega)

theorem hindep : iIndepFun (fun (j : ℕ ⊕ V) (θ : ℕ ⊕ V → ℝ) => θ j) (Theta V) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ⊕ V => stepLaw) (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

/-- The coordinate `U_i` is independent of the coordinates `U_k`, `k > i`, and of the fresh coordinates. -/
theorem indep_inl_tail (i : ℕ) {A B : Set (ℕ ⊕ V → ℝ)} (hA : MeasurableSet[sig V {Sum.inl i}] A)
    (hB : MeasurableSet[sig V (Tail V (i + 1))] B) : Theta V (A ∩ B) = Theta V A * Theta V B := by
  have hdisj : Disjoint ({Sum.inl i} : Set (ℕ ⊕ V)) (Tail V (i + 1)) := by
    rw [Set.disjoint_singleton_left]
    intro h
    exact h i (by omega) rfl
  have hI := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) (hindep (V := V)).iIndep hdisj
  exact (Indep_iff _ _ _).1 hI _ _ hA hB

theorem theta_coord (j : ℕ ⊕ V) {A : Set ℝ} (hA : MeasurableSet A) :
    Theta V ((fun θ : ℕ ⊕ V → ℝ => θ j) ⁻¹' A) = stepLaw A := by
  rw [← Measure.map_apply (measurable_pi_apply j) hA]
  unfold Theta
  rw [Measure.infinitePi_map_eval]

end Sample

/-! ### The walk `j + Z_1 + ⋯ + Z_m`, `Z_i = ⌊3 U_i⌋ - 1`, and the probabilities `h_j` -/

section Reach

variable {V : Type*}

/-- The book's `Z = ⌊3U⌋ - 1`, uniform on `{-1, 0, 1}` for `U` uniform on `[0, 1)`. -/
noncomputable def Zv (t : ℝ) : ℤ := ((flr 3 (by norm_num) t).val : ℤ) - 1

theorem measurable_Zv : Measurable Zv := by
  have : Zv = (fun a : Fin 3 => (a.val : ℤ) - 1) ∘ flr 3 (by norm_num) := rfl
  rw [this]
  exact Measurable.of_discrete.comp (measurable_flr 3 _)

/-- The walk `j + Z_1 + ⋯ + Z_m` of book lines 1938-1939, started at `j` (`Z_{k+1}` is `Zv (θ (inl k))`). -/
noncomputable def walkPos (j : ℤ) (m : ℕ) (θ : ℕ ⊕ V → ℝ) : ℤ := j + ∑ k ∈ Finset.range m, Zv (θ (Sum.inl k))

/-- Book line 1941: the event that the walk started at `j` reaches `0`. -/
def ReachEv (V : Type*) (j : ℤ) : Set (ℕ ⊕ V → ℝ) := {θ | ∃ m, walkPos j m θ = 0}

/-- Book line 1941: "For `j ≥ 0` let `h_j` be the probability that this walk started at `j` reaches `0`." -/
noncomputable def reachProb (V : Type*) (j : ℕ) : ℝ := (Theta V).real (ReachEv V j)

theorem measurableSet_reachEv (j : ℤ) : MeasurableSet (ReachEv V j) := by
  have : ReachEv V j = ⋃ m, (fun θ => walkPos j m θ) ⁻¹' {0} := by ext; simp [ReachEv]
  rw [this]
  refine MeasurableSet.iUnion fun m => ?_
  have hm : Measurable fun θ : ℕ ⊕ V → ℝ => walkPos j m θ :=
    measurable_const.add (Finset.measurable_sum _ fun k _ => measurable_Zv.comp (measurable_pi_apply _))
  exact hm (measurableSet_singleton 0)

/-- The coordinates shifted by one step of the walk: `(shiftU θ) (inl k) = θ (inl (k + 1))`, the fresh coordinates kept. -/
def shiftIdx (V : Type*) : ℕ ⊕ V → ℕ ⊕ V := Sum.map Nat.succ id

/-- The sequence `U_2, U_3, …` (with the fresh coordinates): the walk after its first step. -/
def shiftU (θ : ℕ ⊕ V → ℝ) : ℕ ⊕ V → ℝ := fun j => θ (shiftIdx V j)

theorem shiftIdx_injective : Function.Injective (shiftIdx V) :=
  Sum.map_injective.2 ⟨Nat.succ_injective, Function.injective_id⟩

theorem shiftIdx_mem_tail (j : ℕ ⊕ V) : shiftIdx V j ∈ Tail V 1 := by
  rcases j with k | v
  · intro k' hk' h
    simp only [shiftIdx, Sum.map_inl, Sum.inl.injEq] at h
    omega
  · exact inr_mem_tail v 1

theorem measurable_shiftU : Measurable (shiftU (V := V)) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply (shiftIdx V j)

/-- FILL (book line 1942, conditioning on the first step): the shifted sequence `shiftU θ` depends only on the coordinates
`U_k`, `k ≥ 2`, and the fresh ones: it is measurable with respect to the σ-algebra of those coordinates (from which
its independence of `U_1` follows). -/
theorem measurableSet_shiftU_preimage {B : Set (ℕ ⊕ V → ℝ)} (hB : MeasurableSet B) :
    MeasurableSet[sig V (Tail V 1)] (shiftU ⁻¹' B) := by
  have hm : Measurable[sig V (Tail V 1)] (shiftU (V := V)) :=
    (@measurable_pi_iff (ℕ ⊕ V → ℝ) (ℕ ⊕ V) (fun _ => ℝ) (sig V (Tail V 1)) _ shiftU).2 fun j =>
    Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Tail V 1) =>
      MeasurableSpace.comap (fun θ : ℕ ⊕ V → ℝ => θ j) inferInstance) (shiftIdx V j) (shiftIdx_mem_tail j))
  exact hm hB

/-- FILL (book line 1942, conditioning on the first step): the walk after its first step, `U_2, U_3, …`, has the law of the
walk `U_1, U_2, …`: the shift preserves `Theta`. -/
theorem map_shiftU : (Theta V).map shiftU = Theta V := by
  show _ = Measure.infinitePi _
  refine Measure.eq_infinitePi _ fun F t ht => ?_
  rw [Measure.map_apply measurable_shiftU (MeasurableSet.pi F.countable_toSet fun i _ => ht i)]
  have hY : iIndepFun (fun (j : ℕ ⊕ V) (θ : ℕ ⊕ V → ℝ) => θ (shiftIdx V j)) (Theta V) :=
    (hindep (V := V)).precomp shiftIdx_injective
  have e : shiftU ⁻¹' Set.pi (F : Set (ℕ ⊕ V)) t = ⋂ j ∈ F, (fun θ : ℕ ⊕ V → ℝ => θ (shiftIdx V j)) ⁻¹' t j := by
    ext θ; simp [shiftU]
  rw [e, hY.meas_biInter (S := F) (fun j _ => ⟨t j, ht j, rfl⟩)]
  exact Finset.prod_congr rfl fun j _ => theta_coord (V := V) (shiftIdx V j) (ht j)

theorem theta_shiftU_preimage {B : Set (ℕ ⊕ V → ℝ)} (hB : MeasurableSet B) : Theta V (shiftU ⁻¹' B) = Theta V B := by
  rw [← Measure.map_apply measurable_shiftU hB, map_shiftU]

/-- The walk after its first step `Z_1` is the walk of the shifted sequence started at `j + Z_1`. -/
theorem walkPos_succ (j : ℤ) (m : ℕ) (θ : ℕ ⊕ V → ℝ) :
    walkPos j (m + 1) θ = walkPos (j + Zv (θ (Sum.inl 0))) m (shiftU θ) := by
  simp only [walkPos, Finset.sum_range_succ', shiftU, shiftIdx, Sum.map_inl, Nat.succ_eq_add_one]
  ring

/-- Book line 1942, conditioning on the first step: for `j ≠ 0`, the walk from `j` reaches `0` exactly when its first step is
`a - 1` (`⌊3 U_1⌋ = a`) and the walk of `U_2, U_3, …` from `j + a - 1` reaches `0`. -/
theorem reachEv_eq {j : ℤ} (hj : j ≠ 0) :
    ReachEv V j = ⋃ a : Fin 3, ({θ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} ∩
      shiftU ⁻¹' ReachEv V (j + ((a.val : ℤ) - 1))) := by
  ext θ
  simp only [ReachEv, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact absurd (by simpa [walkPos] using hm) hj
    | succ m =>
      rw [walkPos_succ] at hm
      exact ⟨_, rfl, m, hm⟩
  · rintro ⟨a, ha, m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [walkPos_succ]
    have : Zv (θ (Sum.inl 0)) = (a.val : ℤ) - 1 := by simp only [Zv, ha]
    rw [this]
    exact hm

theorem reachProb_zero : reachProb V 0 = 1 := by
  have : ReachEv V (0 : ℤ) = Set.univ := Set.eq_univ_of_forall fun θ => ⟨0, by simp [walkPos]⟩
  simp [reachProb, this]

theorem reachProb_nonneg (j : ℕ) : 0 ≤ reachProb V j := measureReal_nonneg

theorem reachProb_le_one (j : ℕ) : reachProb V j ≤ 1 := measureReal_le_one

/-- One term of the conditioning: `P(⌊3U_1⌋ = a, the walk of U_2, U_3, … from q reaches 0) = (1/3) h_q`. -/
theorem theta_first_step (a : Fin 3) (q : ℤ) :
    (Theta V).real ({θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} ∩ shiftU ⁻¹' ReachEv V q) =
      1 / 3 * (Theta V).real (ReachEv V q) := by
  have hA : MeasurableSet[sig V {Sum.inl 0}] {θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} :=
    measurableSet_coord (Set.mem_singleton _) ((measurable_flr 3 _) (measurableSet_singleton a))
  rw [Measure.real, indep_inl_tail 0 hA (measurableSet_shiftU_preimage (measurableSet_reachEv q)),
    theta_shiftU_preimage (measurableSet_reachEv q), ENNReal.toReal_mul]
  have h1 : (Theta V) {θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} = (3 : ENNReal)⁻¹ := by
    have := theta_coord (V := V) (Sum.inl 0) ((measurable_flr 3 (by norm_num)) (measurableSet_singleton a))
    have e : {θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} =
        (fun θ : ℕ ⊕ V → ℝ => θ (Sum.inl 0)) ⁻¹' (flr 3 (by norm_num) ⁻¹' {a}) := rfl
    rw [e, this]
    have h2 : flr 3 (by norm_num) ⁻¹' {a} = {t | flr 3 (by norm_num) t = a} := rfl
    rw [h2, unifMeas_flr]; norm_num
  rw [h1]
  simp [Measure.real]

/-- Book lines 1942-1943: "conditioning on the first step gives `2h_j = h_{j-1} + h_{j+1}` for `j ≥ 1`" (the three values of
`Z_1` have probability `1/3` each, so `h_j = (h_{j-1} + h_j + h_{j+1}) / 3`). -/
theorem reachProb_harmonic (j : ℕ) (hj : 1 ≤ j) :
    2 * reachProb V j = reachProb V (j - 1) + reachProb V (j + 1) := by
  have hj0 : (j : ℤ) ≠ 0 := by omega
  have hmeas : ∀ a : Fin 3, MeasurableSet ({θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} ∩
      shiftU ⁻¹' ReachEv V ((j : ℤ) + ((a.val : ℤ) - 1))) := fun a =>
    (sig_le _ _ (measurableSet_coord (Set.mem_singleton _) ((measurable_flr 3 _) (measurableSet_singleton a)))).inter
      (measurable_shiftU (measurableSet_reachEv _))
  have hdisj : Pairwise (Function.onFun Disjoint fun a : Fin 3 =>
      {θ : ℕ ⊕ V → ℝ | flr 3 (by norm_num) (θ (Sum.inl 0)) = a} ∩
        shiftU ⁻¹' ReachEv V ((j : ℤ) + ((a.val : ℤ) - 1))) := fun a b hab =>
    Set.disjoint_left.2 fun θ h1 h2 => hab (h1.1.symm.trans h2.1)
  have h3 : reachProb V j = (reachProb V (j - 1) + reachProb V j + reachProb V (j + 1)) / 3 := by
    unfold reachProb
    conv_lhs => rw [reachEv_eq hj0]
    rw [measureReal_iUnion_fintype hdisj hmeas, Fin.sum_univ_three]
    simp only [theta_first_step]
    have c0 : (j : ℤ) + (((0 : Fin 3).val : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by simp; omega
    have c1 : (j : ℤ) + (((1 : Fin 3).val : ℤ) - 1) = (j : ℤ) := by simp
    have c2 : (j : ℤ) + (((2 : Fin 3).val : ℤ) - 1) = ((j + 1 : ℕ) : ℤ) := by rw [show ((2 : Fin 3).val : ℤ) = 2 from rfl]; push_cast; ring
    rw [c0, c1, c2]
    ring
  linarith

/-- Book lines 1943-1944: "So `h_j` is affine in `j`, and being bounded, it is constant, equal to `h_0 = 1`." -/
theorem reachProb_eq_one (j : ℕ) : reachProb V j = 1 :=
  const_of_affine_bounded _ (affine_of_harmonic _ reachProb_harmonic) reachProb_zero reachProb_nonneg reachProb_le_one j

/-- Book lines 1946-1947: the walk started at `j` stays positive forever (never reaches `0`) with probability `0`. -/
theorem theta_reachEv_compl (j : ℕ) : Theta V (ReachEv V j)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub (measurableSet_reachEv _), ← ofReal_measureReal (measure_ne_top _ _)]
  have : (Theta V).real (ReachEv V j) = 1 := reachProb_eq_one j
  rw [this]
  simp

end Reach

/-! ### The exploration, abstractly, and the coupling `Phi` -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Replace the rotor at `w` by `x`. -/
def setRot (ρ : G.RotorConfig (∅ : Set V)) (w : V) (x : Fin (G.deg w)) : G.RotorConfig (∅ : Set V) :=
  Function.update ρ ⟨w, Set.notMem_empty w⟩ x

theorem rotAt_setRot_self (ρ : G.RotorConfig (∅ : Set V)) (w : V) (x : Fin (G.deg w)) :
    rt G (setRot G ρ w x) w = x := by
  simp [setRot, rt]

theorem rotAt_setRot_of_ne (ρ : G.RotorConfig (∅ : Set V)) {w v : V} (h : v ≠ w) (x : Fin (G.deg w)) :
    rt G (setRot G ρ w x) v = rt G ρ v := by
  simp [setRot, rt, Function.update_of_ne (show (⟨v, Set.notMem_empty v⟩ : {v : V // v ∉ (∅ : Set V)}) ≠ ⟨w, Set.notMem_empty w⟩
    from fun hh => h (congrArg Subtype.val hh))]

/-- The exploration of the book, abstractly: states `s`; the vertex `nxt s` processed for the first time; the state `upd s r` once its rotor
`r` is known; the bijection `perm s` from the position `⌊deg(v) U⌋` (`0`-based, the book's `r_v(u) - 1` when `k = 1`) to the rotor; and the
queue length `pos s`. `hchg` is the book's change of the queue length at a first processing: at most `⌊deg(v) U⌋ - 1` (case `k = 1`),
which also covers `k ≥ 2` (at most `-1`). The vertices have degree between `1` and `3`. The exploration goes on while `pos s > 0`. -/
structure RevealSystem (S : Type*) where
  /-- The vertex processed next for the first time. -/
  nxt : S → V
  /-- The new state, once the rotor at `nxt s` is known. -/
  upd : ∀ s, Fin (G.deg (nxt s)) → S
  /-- The rotor at `nxt s` as a function of the position `⌊deg U⌋`. -/
  perm : ∀ s, Equiv.Perm (Fin (G.deg (nxt s)))
  /-- The queue length. -/
  pos : S → ℤ
  /-- Every vertex has an out-edge. -/
  hdeg : ∀ v, 1 ≤ G.deg v
  /-- Maximum degree three. -/
  hdeg3 : ∀ v, G.deg v ≤ 3
  /-- The change of the queue length at a first processing is at most `j - 1`, `j = ⌊deg(v) U⌋`. -/
  hchg : ∀ s, 0 < pos s → ∀ j : Fin (G.deg (nxt s)), pos (upd s (perm s j)) ≤ pos s + (j.val : ℤ) - 1
  /-- The vertices whose rotors have been used. -/
  rev : S → Finset V
  /-- While the queue is nonempty, the vertex processed is new. -/
  hnew : ∀ s, 0 < pos s → nxt s ∉ rev s
  /-- Used vertices stay used. -/
  hsub : ∀ s r, rev s ⊆ rev (upd s r)
  /-- The vertex processed becomes used. -/
  hmem : ∀ s r, nxt s ∈ rev (upd s r)

variable {G} {S : Type*} (R : G.RevealSystem S)

/-- The rotors from the fresh coordinates `inr v`: `⌊deg(v) U_v⌋`. -/
noncomputable def RevealSystem.base (R : G.RevealSystem S) (θ : ℕ ⊕ V → ℝ) : G.RotorConfig (∅ : Set V) :=
  fun v => flr (G.deg v.1) (R.hdeg v.1) (θ (Sum.inr v.1))

/-- The rotor given to `nxt s` by `U_i`: position `⌊deg(v) U_i⌋`, rotor `perm s` of it. -/
noncomputable def RevealSystem.xval (R : G.RevealSystem S) (i : ℕ) (s : S) (θ : ℕ ⊕ V → ℝ) : Fin (G.deg (R.nxt s)) :=
  R.perm s (flr _ (R.hdeg _) (θ (Sum.inl i)))

/-- The rotor configuration built from `θ` by `m` reveals, the first using `U_i`: while the queue is nonempty, the vertex processed for
the first time gets its rotor from the next `U`; every other vertex gets its rotor from its own fresh coordinate. -/
noncomputable def RevealSystem.Phi (R : G.RevealSystem S) : ℕ → ℕ → S → (ℕ ⊕ V → ℝ) → G.RotorConfig (∅ : Set V)
  | 0, _, _, θ => R.base θ
  | m + 1, i, s, θ =>
    if 0 < R.pos s then setRot G (R.Phi m (i + 1) (R.upd s (R.xval i s θ)) θ) (R.nxt s) (R.xval i s θ) else R.base θ

/-- The states after `j` reveals, the first using `U_i`. -/
noncomputable def RevealSystem.st (R : G.RevealSystem S) : ℕ → ℕ → S → (ℕ ⊕ V → ℝ) → S
  | 0, _, s, _ => s
  | j + 1, i, s, θ => R.st j (i + 1) (R.upd s (R.xval i s θ)) θ

theorem RevealSystem.phi_succ_of_pos {m i : ℕ} {s : S} (hp : 0 < R.pos s) (θ : ℕ ⊕ V → ℝ) :
    R.Phi (m + 1) i s θ = setRot G (R.Phi m (i + 1) (R.upd s (R.xval i s θ)) θ) (R.nxt s) (R.xval i s θ) := by
  simp [RevealSystem.Phi, hp]

theorem RevealSystem.phi_succ_of_nonpos {m i : ℕ} {s : S} (hp : ¬ 0 < R.pos s) (θ : ℕ ⊕ V → ℝ) :
    R.Phi (m + 1) i s θ = R.base θ := by
  simp [RevealSystem.Phi, hp]

theorem RevealSystem.phi_split {m i : ℕ} {s : S} (hp : 0 < R.pos s) (P : G.RotorConfig (∅ : Set V) → Prop) :
    {θ | P (R.Phi (m + 1) i s θ)} = ⋃ x : Fin (G.deg (R.nxt s)),
      ({θ | R.xval i s θ = x} ∩ {θ | P (setRot G (R.Phi m (i + 1) (R.upd s x) θ) (R.nxt s) x)}) := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [R.phi_succ_of_pos hp]
  constructor
  · intro h
    exact ⟨R.xval i s θ, rfl, h⟩
  · rintro ⟨x, hx, h⟩
    subst hx
    exact h

omit [DecidableEq V] in
theorem RevealSystem.xval_event (i : ℕ) (s : S) (x : Fin (G.deg (R.nxt s))) :
    {θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} =
      (fun θ : ℕ ⊕ V → ℝ => θ (Sum.inl i)) ⁻¹' (flr _ (R.hdeg (R.nxt s)) ⁻¹' {(R.perm s).symm x}) := by
  ext θ
  simp [RevealSystem.xval, Equiv.apply_eq_iff_eq_symm_apply]

omit [DecidableEq V] in
theorem measurableSet_forall_finset {α : Type*} {m : MeasurableSpace α} (F : Finset V) (Q : V → Set α)
    (h : ∀ v ∈ F, MeasurableSet[m] (Q v)) : MeasurableSet[m] {θ | ∀ v ∈ F, θ ∈ Q v} := by
  have : {θ | ∀ v ∈ F, θ ∈ Q v} = ⋂ v ∈ F, Q v := by ext; simp
  rw [this]
  exact Finset.measurableSet_biInter F h

/-- FILL (measurability, not printed): the event that the rotor at `v` built by `Phi` lies in `t` involves only the coordinates `U_k`, `k ≥ i`, and the fresh ones. -/
theorem RevealSystem.measurableSet_phi (m : ℕ) :
    ∀ (i : ℕ) (s : S) (v : V) (t : Set (Fin (G.deg v))),
      MeasurableSet[sig V (Tail V i)] {θ | rt G (R.Phi m i s θ) v ∈ t} := by
  have hbase : ∀ (i : ℕ) (v : V) (t : Set (Fin (G.deg v))),
      MeasurableSet[sig V (Tail V i)] {θ | rt G (R.base θ) v ∈ t} := by
    intro i v t
    have : {θ : ℕ ⊕ V → ℝ | rt G (R.base θ) v ∈ t} =
        (fun θ : ℕ ⊕ V → ℝ => θ (Sum.inr v)) ⁻¹' (flr (G.deg v) (R.hdeg v) ⁻¹' t) := rfl
    rw [this]
    exact measurableSet_coord (inr_mem_tail v i) ((measurable_flr _ _) (MeasurableSet.of_discrete))
  induction m with
  | zero => intro i s v t; exact hbase i v t
  | succ m ih =>
    intro i s v t
    by_cases hp : 0 < R.pos s
    · have e : {θ | rt G (R.Phi (m + 1) i s θ) v ∈ t} = ⋃ x : Fin (G.deg (R.nxt s)),
          ({θ | R.xval i s θ = x} ∩ {θ | rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) (R.nxt s) x) v ∈ t}) :=
        R.phi_split hp (fun ρ => rt G ρ v ∈ t)
      rw [e]
      refine @MeasurableSet.iUnion _ _ (sig V (Tail V i)) _ _ fun x => ?_
      refine @MeasurableSet.inter _ (sig V (Tail V i)) _ _ ?_ ?_
      · rw [R.xval_event]
        exact measurableSet_coord (inl_mem_tail i) ((measurable_flr _ _) (measurableSet_singleton _))
      · by_cases hv : v = R.nxt s
        · subst hv
          have : {θ : ℕ ⊕ V → ℝ | rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) (R.nxt s) x) (R.nxt s) ∈ t} =
              {_θ | x ∈ t} := by
            ext θ; simp [rotAt_setRot_self]
          rw [this]
          by_cases hx : x ∈ t
          · have : {_θ : ℕ ⊕ V → ℝ | x ∈ t} = Set.univ := by ext; simp [hx]
            rw [this]; exact @MeasurableSet.univ _ (sig V (Tail V i))
          · have : {_θ : ℕ ⊕ V → ℝ | x ∈ t} = ∅ := by ext; simp [hx]
            rw [this]; exact @MeasurableSet.empty _ (sig V (Tail V i))
        · have : {θ : ℕ ⊕ V → ℝ | rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) (R.nxt s) x) v ∈ t} =
              {θ | rt G (R.Phi m (i + 1) (R.upd s x) θ) v ∈ t} := by
            ext θ; simp [rotAt_setRot_of_ne G _ hv]
          rw [this]
          exact sig_mono (tail_succ_subset i) _ (ih _ _ _ _)
    · simp_rw [R.phi_succ_of_nonpos hp]
      exact hbase i v t

/-! ### The law of `Phi` -/

open Classical in
theorem uniformLaw_real (δ : ℕ) (_hδ : 1 ≤ δ) (A : Set (Fin δ)) :
    (uniformLaw δ).real A = ((Finset.univ.filter (· ∈ A)).card : ℝ) / δ := by
  classical
  have hA : A = ↑(Finset.univ.filter (· ∈ A)) := by ext; simp
  have h1 : uniformLaw δ A = ∑ a ∈ Finset.univ.filter (· ∈ A), uniformLaw δ {a} := by
    conv_lhs => rw [hA]
    exact (sum_measure_singleton (μ := uniformLaw δ) (s := Finset.univ.filter (· ∈ A))).symm
  rw [Measure.real, h1]
  have : ∀ a : Fin δ, uniformLaw δ {a} = (δ : ENNReal)⁻¹ := fun a => by simp [uniformLaw]
  simp only [this, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

omit [DecidableEq V] in
theorem theta_flr_event (δ : ℕ) (hδ : 1 ≤ δ) (j : ℕ ⊕ V) (A : Set (Fin δ)) :
    (Theta V).real ((fun θ : ℕ ⊕ V → ℝ => θ j) ⁻¹' (flr δ hδ ⁻¹' A)) = (uniformLaw δ).real A := by
  rw [Measure.real, Measure.real, theta_coord j ((measurable_flr δ hδ) MeasurableSet.of_discrete)]
  rw [← Measure.map_apply (measurable_flr δ hδ) MeasurableSet.of_discrete, map_flr]

omit [DecidableEq V] in
/-- FILL (not printed): the rotors from the fresh coordinates (vertices never processed) are independent and uniform. -/
theorem prob_base (R : G.RevealSystem S) (F : Finset V) (t : ∀ v, Set (Fin (G.deg v))) :
    (Theta V).real {θ | ∀ v ∈ F, rt G (R.base θ) v ∈ t v} = ∏ v ∈ F, (uniformLaw (G.deg v)).real (t v) := by
  have hY : iIndepFun (fun (v : V) (θ : ℕ ⊕ V → ℝ) => flr (G.deg v) (R.hdeg v) (θ (Sum.inr v))) (Theta V) :=
    ((hindep (V := V)).precomp (Sum.inr_injective (α := ℕ) (β := V))).comp
      (fun v (x : ℝ) => flr (G.deg v) (R.hdeg v) x) (fun v => measurable_flr _ _)
  have hmeas : ∀ v ∈ F, MeasurableSet[MeasurableSpace.comap
      (fun θ : ℕ ⊕ V → ℝ => flr (G.deg v) (R.hdeg v) (θ (Sum.inr v))) inferInstance]
      ((fun θ : ℕ ⊕ V → ℝ => flr (G.deg v) (R.hdeg v) (θ (Sum.inr v))) ⁻¹' t v) :=
    fun v _ => ⟨t v, MeasurableSet.of_discrete, rfl⟩
  have h := hY.meas_biInter (S := F) (s := fun v => (fun θ : ℕ ⊕ V → ℝ => flr (G.deg v) (R.hdeg v) (θ (Sum.inr v))) ⁻¹' t v) hmeas
  have e : {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F, rt G (R.base θ) v ∈ t v} =
      ⋂ v ∈ F, (fun θ : ℕ ⊕ V → ℝ => flr (G.deg v) (R.hdeg v) (θ (Sum.inr v))) ⁻¹' t v := by
    ext θ; simp [RevealSystem.base, rt]
  rw [e, Measure.real, h, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact theta_flr_event (V := V) (G.deg v) (R.hdeg v) (Sum.inr v) (t v)

/-- FILL (part of `RevealSystem.prob_phi`, not printed): after the reveal at `w` sets the rotor of `w` to `x`, the event
"every rotor of `F` is in `t`" is "`x ∈ t w` if `w ∈ F`" together with the event for the other vertices of `F`. -/
theorem setOf_rotAt_setRot_eq {G : Digraph V} (ρ : (ℕ ⊕ V → ℝ) → G.RotorConfig (∅ : Set V)) (w : V) (x : Fin (G.deg w))
    (F : Finset V) (t : ∀ v, Set (Fin (G.deg v))) :
    {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F, rt G (setRot G (ρ θ) w x) v ∈ t v} =
      {_θ | w ∈ F → x ∈ t w} ∩ {θ | ∀ v ∈ F.erase w, rt G (ρ θ) v ∈ t v} := by
  ext θ
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun hwF => ?_, fun v hv => ?_⟩
    · have := h w hwF
      rwa [rotAt_setRot_self] at this
    · have := h v (Finset.mem_of_mem_erase hv)
      rwa [rotAt_setRot_of_ne G _ (Finset.ne_of_mem_erase hv)] at this
  · rintro ⟨h1, h2⟩ v hv
    by_cases hvw : v = w
    · subst hvw
      rw [rotAt_setRot_self]
      exact h1 hv
    · rw [rotAt_setRot_of_ne G _ hvw]
      exact h2 v (Finset.mem_erase.2 ⟨hvw, hv⟩)

/-- FILL (book lines 1928-1930, used without proof): the rotors built from the `U_i` by `m` steps of the adaptive exploration are
independent and uniform. For every finite set `F` of vertices and sets `t v` of rotor values, `P(rotor at v ∈ t v for all v ∈ F) = ∏ uniform(t v)`. -/
theorem RevealSystem.prob_phi (m : ℕ) :
    ∀ (i : ℕ) (s : S) (F : Finset V) (t : ∀ v, Set (Fin (G.deg v))),
      (Theta V).real {θ | ∀ v ∈ F, rt G (R.Phi m i s θ) v ∈ t v} =
        ∏ v ∈ F, (uniformLaw (G.deg v)).real (t v) := by
  induction m with
  | zero => intro i s F t; exact prob_base R F t
  | succ m ih =>
    intro i s F t
    by_cases hp : 0 < R.pos s
    · set w := R.nxt s with hw
      have e : {θ | ∀ v ∈ F, rt G (R.Phi (m + 1) i s θ) v ∈ t v} = ⋃ x : Fin (G.deg w),
          ({θ | R.xval i s θ = x} ∩ {θ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v}) :=
        R.phi_split hp (fun ρ => ∀ v ∈ F, rt G ρ v ∈ t v)
      -- the event after fixing `x`
      have hC : ∀ x : Fin (G.deg w), {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v} =
          {_θ | w ∈ F → x ∈ t w} ∩ {θ | ∀ v ∈ F.erase w, rt G (R.Phi m (i + 1) (R.upd s x) θ) v ∈ t v} :=
        fun x => setOf_rotAt_setRot_eq (fun θ => R.Phi m (i + 1) (R.upd s x) θ) w x F t
      have hE' : ∀ x : Fin (G.deg w), MeasurableSet[sig V (Tail V (i + 1))]
          {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F.erase w, rt G (R.Phi m (i + 1) (R.upd s x) θ) v ∈ t v} := fun x =>
        measurableSet_forall_finset (F.erase w) (fun v => {θ | rt G (R.Phi m (i + 1) (R.upd s x) θ) v ∈ t v})
          fun v _ => R.measurableSet_phi m (i + 1) _ v (t v)
      have hCmeas : ∀ x : Fin (G.deg w), MeasurableSet[sig V (Tail V (i + 1))]
          {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v} := by
        intro x
        rw [hC x]
        by_cases hc : w ∈ F → x ∈ t w
        · have : {_θ : ℕ ⊕ V → ℝ | w ∈ F → x ∈ t w} = Set.univ := Set.eq_univ_of_forall fun _ => hc
          rw [this, Set.univ_inter]; exact hE' x
        · have : {_θ : ℕ ⊕ V → ℝ | w ∈ F → x ∈ t w} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ h => hc h
          rw [this, Set.empty_inter]; exact @MeasurableSet.empty _ (sig V (Tail V (i + 1)))
      have hBmeas : ∀ x : Fin (G.deg w), MeasurableSet[sig V {Sum.inl i}] {θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} := by
        intro x
        rw [R.xval_event]
        exact measurableSet_coord (Set.mem_singleton _) ((measurable_flr _ _) (measurableSet_singleton _))
      have hmeas : ∀ x : Fin (G.deg w), MeasurableSet ({θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} ∩
          {θ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v}) := fun x =>
        (sig_le _ _ (hBmeas x)).inter (sig_le _ _ (hCmeas x))
      have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin (G.deg w) => {θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} ∩
          {θ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v}) := by
        intro x y hxy
        exact Set.disjoint_left.2 fun θ h1 h2 => hxy (h1.1.symm.trans h2.1)
      classical
      have hB : ∀ x : Fin (G.deg w), (Theta V).real {θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} = 1 / (G.deg w : ℝ) := by
        intro x
        rw [R.xval_event, theta_flr_event _ (R.hdeg w), uniformLaw_real _ (R.hdeg w)]
        simp [Finset.filter_eq']
      have hCval : ∀ x : Fin (G.deg w), (Theta V).real
          {θ : ℕ ⊕ V → ℝ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v} =
          if (w ∈ F → x ∈ t w) then ∏ v ∈ F.erase w, (uniformLaw (G.deg v)).real (t v) else 0 := by
        intro x
        rw [hC x]
        by_cases hc : w ∈ F → x ∈ t w
        · have : {_θ : ℕ ⊕ V → ℝ | w ∈ F → x ∈ t w} = Set.univ := Set.eq_univ_of_forall fun _ => hc
          rw [this, Set.univ_inter, if_pos hc]
          exact ih (i + 1) (R.upd s x) (F.erase w) t
        · have : {_θ : ℕ ⊕ V → ℝ | w ∈ F → x ∈ t w} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ h => hc h
          rw [this, Set.empty_inter, if_neg hc]; simp
      have hterm : ∀ x : Fin (G.deg w), (Theta V).real ({θ : ℕ ⊕ V → ℝ | R.xval i s θ = x} ∩
          {θ | ∀ v ∈ F, rt G (setRot G (R.Phi m (i + 1) (R.upd s x) θ) w x) v ∈ t v}) =
          1 / (G.deg w : ℝ) * (if (w ∈ F → x ∈ t w) then ∏ v ∈ F.erase w, (uniformLaw (G.deg v)).real (t v) else 0) := by
        intro x
        rw [← hB x, ← hCval x, Measure.real, indep_inl_tail i (hBmeas x) (hCmeas x), ENNReal.toReal_mul]
        rfl
      rw [e, measureReal_iUnion_fintype hdisj hmeas]
      simp_rw [hterm]
      set P' := ∏ v ∈ F.erase w, (uniformLaw (G.deg v)).real (t v) with hP'
      have hδ : (0 : ℝ) < G.deg w := by exact_mod_cast R.hdeg w
      by_cases hwF : w ∈ F
      · rw [← Finset.mul_prod_erase F _ hwF, uniformLaw_real _ (R.hdeg w)]
        have : ∀ x : Fin (G.deg w), 1 / (G.deg w : ℝ) * (if (w ∈ F → x ∈ t w) then P' else 0) =
            if x ∈ t w then 1 / (G.deg w : ℝ) * P' else 0 := by
          intro x
          by_cases hx : x ∈ t w <;> simp [hx, hwF]
        simp_rw [this]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      · have hFe : F.erase w = F := Finset.erase_eq_of_notMem hwF
        have : ∀ x : Fin (G.deg w), 1 / (G.deg w : ℝ) * (if (w ∈ F → x ∈ t w) then P' else 0) = 1 / (G.deg w : ℝ) * P' := by
          intro x
          simp [hwF]
        simp_rw [this]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hP', hFe]
        field_simp
    · simp_rw [R.phi_succ_of_nonpos hp]
      exact prob_base R F t

theorem RevealSystem.measurable_phi (m i : ℕ) (s : S) : Measurable (R.Phi m i s) :=
  measurable_pi_iff.2 fun v => measurable_to_countable' fun a => by
    have : (fun θ => R.Phi m i s θ v) ⁻¹' {a} = {θ | rt G (R.Phi m i s θ) v.1 ∈ ({a} : Set (Fin (G.deg v.1)))} := by
      ext θ; simp [rt]
    rw [this]
    exact sig_le _ _ (R.measurableSet_phi m i s v.1 ({a} : Set (Fin (G.deg v.1))))

/-! ### Pathwise: the queue length is at most the walk -/

omit [DecidableEq V] in
theorem RevealSystem.pos_upd_le (i : ℕ) (s : S) (hp : 0 < R.pos s) (θ : ℕ ⊕ V → ℝ) :
    R.pos (R.upd s (R.xval i s θ)) ≤ R.pos s + Zv (θ (Sum.inl i)) := by
  have h1 := R.hchg s hp (flr _ (R.hdeg _) (θ (Sum.inl i)))
  have h2 := flr_le_three (G.deg (R.nxt s)) (R.hdeg _) (R.hdeg3 _) (θ (Sum.inl i))
  have h3 : ((flr (G.deg (R.nxt s)) (R.hdeg _) (θ (Sum.inl i))).val : ℤ) ≤ ((flr 3 (by norm_num) (θ (Sum.inl i))).val : ℤ) := by
    exact_mod_cast h2
  unfold Zv
  unfold RevealSystem.xval
  omega

omit [DecidableEq V] in
/-- The book's pathwise comparison (lines 1930-1939): while the queue is nonempty, after `j` first processings its length is at most
`pos s + Z_i + ⋯ + Z_{i+j-1}`, `Z_k = ⌊3U_k⌋ - 1`. -/
theorem RevealSystem.pos_st_le (θ : ℕ ⊕ V → ℝ) (j : ℕ) :
    ∀ (i : ℕ) (s : S), (∀ k < j, 0 < R.pos (R.st k i s θ)) →
      R.pos (R.st j i s θ) ≤ R.pos s + ∑ k ∈ Finset.range j, Zv (θ (Sum.inl (i + k))) := by
  induction j with
  | zero => intro i s _; simp [RevealSystem.st]
  | succ j ih =>
    intro i s h
    have hp : 0 < R.pos s := by simpa [RevealSystem.st] using h 0 (by omega)
    have h' : ∀ k < j, 0 < R.pos (R.st k (i + 1) (R.upd s (R.xval i s θ)) θ) := fun k hk => by
      simpa [RevealSystem.st] using h (k + 1) (by omega)
    have h1 := ih (i + 1) (R.upd s (R.xval i s θ)) h'
    have h2 := R.pos_upd_le i s hp θ
    rw [Finset.sum_range_succ']
    have e : ∀ k, i + 1 + k = i + (k + 1) := fun k => by omega
    simp only [e] at h1
    simp only [RevealSystem.st, add_zero]
    linarith

omit [DecidableEq V] in
/-- Book lines 1944-1948: "If the queue never became empty, there would be infinitely many first processings, [...] and the walk
would stay positive forever, which has probability `0`. Hence the queue becomes empty almost surely." While the queue stays
nonempty its length after `j` first processings is at most the walk `pos s + Z_1 + ⋯ + Z_j` (`pos_st_le`), so this walk never
reaches `0`, which has probability `0` (`theta_reachEv_compl`). -/
theorem RevealSystem.theta_never_stop (s : S) : Theta V {θ | ∀ j, 0 < R.pos (R.st j 0 s θ)} = 0 := by
  refine measure_mono_null ?_ (theta_reachEv_compl (V := V) (R.pos s).toNat)
  intro θ hθ hreach
  have h0 : 0 < R.pos s := hθ 0
  obtain ⟨m, hm⟩ := hreach
  have h1 := R.pos_st_le θ m 0 s fun k _ => hθ k
  have h2 := hθ m
  simp only [walkPos, Int.toNat_of_nonneg h0.le, zero_add] at hm h1
  omega

/-! ### The coupling is the exploration: `Phi` gives `nxt s_j` the rotor `U_{i+j}` assigned -/

omit [DecidableEq V] in
theorem RevealSystem.rev_subset_st (θ : ℕ ⊕ V → ℝ) (j : ℕ) : ∀ (i : ℕ) (s : S), R.rev s ⊆ R.rev (R.st j i s θ) := by
  induction j with
  | zero => intro i s; exact subset_rfl
  | succ j ih => intro i s; exact (R.hsub s _).trans (ih (i + 1) _)

/-- FILL (not printed): along the exploration (while the queue is nonempty), the rotor given by `Phi` to the vertex `nxt s_j` processed at the `j`th first
processing is the one assigned from `U_{i+j}`: the later reveals never overwrite it, because the vertices processed are new (`hnew`). -/
theorem RevealSystem.phi_rotAt_nxt (θ : ℕ ⊕ V → ℝ) (j : ℕ) :
    ∀ (m i : ℕ) (s : S), (∀ k ≤ j, 0 < R.pos (R.st k i s θ)) → j < m →
      rt G (R.Phi m i s θ) (R.nxt (R.st j i s θ)) = R.xval (i + j) (R.st j i s θ) θ := by
  induction j with
  | zero =>
    intro m i s h hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hp : 0 < R.pos s := by simpa [RevealSystem.st] using h 0 le_rfl
    rw [R.phi_succ_of_pos hp]
    simp only [RevealSystem.st, add_zero]
    exact rotAt_setRot_self G _ _ _
  | succ j ih =>
    intro m i s h hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hp : 0 < R.pos s := by simpa [RevealSystem.st] using h 0 (by omega)
    have h' : ∀ k ≤ j, 0 < R.pos (R.st k (i + 1) (R.upd s (R.xval i s θ)) θ) := fun k hk => by
      simpa [RevealSystem.st] using h (k + 1) (by omega)
    have hne : R.nxt (R.st j (i + 1) (R.upd s (R.xval i s θ)) θ) ≠ R.nxt s := by
      intro heq
      have h1 := R.hnew _ (h' j le_rfl)
      apply h1
      rw [heq]
      exact R.rev_subset_st θ j (i + 1) _ (R.hmem s _)
    rw [R.phi_succ_of_pos hp]
    have e : R.st (j + 1) i s θ = R.st j (i + 1) (R.upd s (R.xval i s θ)) θ := rfl
    rw [e, rotAt_setRot_of_ne G _ hne, ih m' (i + 1) _ h' (by omega)]
    have : i + (j + 1) = i + 1 + j := by omega
    rw [this]

/-! ### The coupling: one rotor configuration built from all the `U_i` -/

/-- Two sets that agree, at every point, with `E m` for all large `m` are the same set (`⋃ M, ⋂ m ≥ M, E m`). -/
theorem set_eq_of_eventually {α : Type*} {E : Set α} {Em : ℕ → Set α} (h : ∀ x, ∃ M, ∀ m ≥ M, (x ∈ E ↔ x ∈ Em m)) :
    E = ⋃ M, ⋂ m, ⋂ (_ : M ≤ m), Em m := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_iInter]
  obtain ⟨M, hM⟩ := h x
  constructor
  · exact fun hx => ⟨M, fun m hm => (hM m hm).1 hx⟩
  · rintro ⟨M', hM'⟩
    exact (hM (max M M') (le_max_left _ _)).2 (hM' _ (le_max_right _ _))

/-- A set that agrees, at every point, with the sets `E m` for all large `m`, all of the same probability `p`, has probability
`p`. -/
theorem measure_eq_of_eventually {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {E : Set α}
    {Em : ℕ → Set α} (hEm : ∀ m, MeasurableSet (Em m)) {p : ENNReal} (hp : ∀ m, μ (Em m) = p)
    (h : ∀ x, ∃ M, ∀ m ≥ M, (x ∈ E ↔ x ∈ Em m)) : μ E = p := by
  have hmono : ∀ F : ℕ → Set α, Monotone fun M => ⋂ m, ⋂ (_ : M ≤ m), F m := fun F M M' hMM' =>
    Set.iInter₂_mono' fun m hm => ⟨m, hMM'.trans hm, subset_rfl⟩
  have hE := set_eq_of_eventually h
  have hc := set_eq_of_eventually (E := Eᶜ) (Em := fun m => (Em m)ᶜ) fun x => by
    obtain ⟨M, hM⟩ := h x
    exact ⟨M, fun m hm => not_congr (hM m hm)⟩
  have hEmeas : MeasurableSet E := by
    rw [hE]; exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hEm m
  have hle : μ E ≤ p := by
    rw [hE, (hmono Em).measure_iUnion]
    exact iSup_le fun M => (measure_mono (Set.biInter_subset_of_mem (le_refl M))).trans_eq (hp M)
  have hlec : μ Eᶜ ≤ 1 - p := by
    rw [hc, (hmono fun m => (Em m)ᶜ).measure_iUnion]
    refine iSup_le fun M => (measure_mono (Set.biInter_subset_of_mem (le_refl M))).trans_eq ?_
    rw [prob_compl_eq_one_sub (hEm M), hp M]
  have hp1 : p ≤ 1 := (hp 0).symm.trans_le prob_le_one
  rw [prob_compl_eq_one_sub hEmeas] at hlec
  exact le_antisymm hle ((ENNReal.sub_le_sub_iff_left hp1 ENNReal.one_ne_top).1 (by
    simpa using hlec))

/-- Away from the vertices processed for the first time while the queue is nonempty, `Phi` keeps the fresh rotor. -/
theorem RevealSystem.phi_rotAt_base (θ : ℕ ⊕ V → ℝ) (v : V) : ∀ (m i : ℕ) (s : S),
    (∀ k < m, (∀ k' ≤ k, 0 < R.pos (R.st k' i s θ)) → R.nxt (R.st k i s θ) ≠ v) →
      rt G (R.Phi m i s θ) v = rt G (R.base θ) v := by
  intro m
  induction m with
  | zero => intro i s _; rfl
  | succ m ih =>
    intro i s h
    by_cases hp : 0 < R.pos s
    · rw [R.phi_succ_of_pos hp]
      have hne : v ≠ R.nxt s := fun e => h 0 (by omega) (fun k' hk' => by
        obtain rfl : k' = 0 := by omega
        exact hp) e.symm
      rw [rotAt_setRot_of_ne G _ hne]
      refine ih (i + 1) _ fun k hk hpos => h (k + 1) (by omega) fun k' hk' => ?_
      cases k' with
      | zero => exact hp
      | succ k' => exact hpos k' (by omega)
    · rw [R.phi_succ_of_nonpos hp]

/-- At each vertex the rotor of `Phi m` does not depend on `m` for `m` large: it is the rotor sampled from `U_{j+1}` if the vertex
is processed for the first time at the `(j+1)`th first processing, and the fresh rotor if it is never so processed. -/
theorem RevealSystem.phi_eventually (s : S) (θ : ℕ ⊕ V → ℝ) (v : V) :
    ∃ M, ∀ m ≥ M, rt G (R.Phi m 0 s θ) v = rt G (R.Phi M 0 s θ) v := by
  by_cases h : ∃ j, (∀ k ≤ j, 0 < R.pos (R.st k 0 s θ)) ∧ R.nxt (R.st j 0 s θ) = v
  · obtain ⟨j, hj, rfl⟩ := h
    exact ⟨j + 1, fun m hm => by
      rw [R.phi_rotAt_nxt θ j m 0 s hj (by omega), R.phi_rotAt_nxt θ j (j + 1) 0 s hj (by omega)]⟩
  · push Not at h
    refine ⟨0, fun m _ => ?_⟩
    rw [R.phi_rotAt_base θ v m 0 s fun k _ hk => h k hk,
      R.phi_rotAt_base θ v 0 0 s fun k hk => absurd hk (Nat.not_lt_zero _)]

open Classical in
/-- **The coupling** of book lines 1926-1930: one rotor configuration built from `θ`. The vertex processed for the first time at
the `i`th first processing gets the rotor sampled from `U_i` (`⌊deg(v) U_i⌋` through `perm`); a vertex never so processed gets
the rotor of its fresh coordinate. It is the rotor of `Phi m 0 s θ` for every large `m` (`coupling_eq`). -/
noncomputable def RevealSystem.coupling (s : S) (θ : ℕ ⊕ V → ℝ) : G.RotorConfig (∅ : Set V) :=
  fun v => R.Phi (Nat.find (R.phi_eventually s θ v.1)) 0 s θ v

open Classical in
theorem RevealSystem.coupling_eq (s : S) (θ : ℕ ⊕ V → ℝ) (v : V) :
    ∃ M, ∀ m ≥ M, rt G (R.coupling s θ) v = rt G (R.Phi m 0 s θ) v :=
  ⟨_, fun m hm => (Nat.find_spec (R.phi_eventually s θ v) m hm).symm⟩

theorem RevealSystem.coupling_eq_finset (s : S) (θ : ℕ ⊕ V → ℝ) (F : Finset V) :
    ∃ M, ∀ m ≥ M, ∀ v ∈ F, rt G (R.coupling s θ) v = rt G (R.Phi m 0 s θ) v := by
  choose M hM using R.coupling_eq s θ
  exact ⟨F.sup M, fun m hm v hv => hM v m ((Finset.le_sup hv).trans hm)⟩

/-- FILL (book line 1930, not printed): the rotor of the coupling at a vertex is a measurable function of `θ`. -/
theorem RevealSystem.measurableSet_coupling (s : S) (v : V) (t : Set (Fin (G.deg v))) :
    MeasurableSet {θ | rt G (R.coupling s θ) v ∈ t} := by
  rw [set_eq_of_eventually (E := {θ | rt G (R.coupling s θ) v ∈ t}) (Em := fun m => {θ | rt G (R.Phi m 0 s θ) v ∈ t}) fun θ => by
    obtain ⟨M, hM⟩ := R.coupling_eq s θ v
    exact ⟨M, fun m hm => by simp only [Set.mem_setOf_eq, hM m hm]⟩]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    sig_le _ _ (R.measurableSet_phi m 0 s v t)

theorem RevealSystem.measurable_coupling (s : S) : Measurable (R.coupling s) :=
  measurable_pi_iff.2 fun v => measurable_to_countable' fun a => by
    have : (fun θ => R.coupling s θ v) ⁻¹' {a} = {θ | rt G (R.coupling s θ) v.1 ∈ ({a} : Set (Fin (G.deg v.1)))} := by
      ext θ; simp [rt]
    rw [this]
    exact R.measurableSet_coupling s v.1 _

/-- FILL (book lines 1928-1930, used without proof): the rotors of the coupling are independent and uniform. On a finite set of
vertices the coupling agrees with `Phi m` for large `m`, whose law is given by `prob_phi`. -/
theorem RevealSystem.prob_coupling (s : S) (F : Finset V) (t : ∀ v, Set (Fin (G.deg v))) :
    Theta V {θ | ∀ v ∈ F, rt G (R.coupling s θ) v ∈ t v} =
      ENNReal.ofReal (∏ v ∈ F, (uniformLaw (G.deg v)).real (t v)) := by
  refine measure_eq_of_eventually (Em := fun m => {θ | ∀ v ∈ F, rt G (R.Phi m 0 s θ) v ∈ t v})
    (fun m => sig_le _ _ (measurableSet_forall_finset F _ fun v _ => R.measurableSet_phi m 0 s v (t v)))
    (fun m => by rw [← ofReal_measureReal (measure_ne_top _ _), R.prob_phi m 0 s F t]) fun θ => ?_
  obtain ⟨M, hM⟩ := R.coupling_eq_finset s θ F
  refine ⟨M, fun m hm => ?_⟩
  simp only [Set.mem_setOf_eq]
  exact forall₂_congr fun v hv => by rw [hM m hm v hv]

/-- FILL (book lines 1928-1930, used without proof): the coupling has the law `uniformRotorLaw` (independent uniform initial
rotors). -/
theorem RevealSystem.coupling_map (s : S) : (Theta V).map (R.coupling s) = G.uniformRotorLaw := by
  classical
  unfold Digraph.uniformRotorLaw
  haveI : ∀ v : {v : V // v ∉ (∅ : Set V)}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
    fun v => uniformLaw_isProb _ (by have := R.hdeg v.1; omega)
  refine Measure.eq_infinitePi _ fun F t _ => ?_
  have hset : (R.coupling s) ⁻¹' (Set.pi (F : Set {v : V // v ∉ (∅ : Set V)}) t) =
      {θ | ∀ v ∈ F.image Subtype.val, rt G (R.coupling s θ) v ∈ (fun v => t ⟨v, Set.notMem_empty v⟩) v} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_setOf_eq, Finset.mem_image]
    constructor
    · rintro h v ⟨a, ha, rfl⟩
      exact h a ha
    · intro h a ha
      exact h a.1 ⟨a, ha, rfl⟩
  rw [Measure.map_apply (R.measurable_coupling s) (MeasurableSet.pi F.countable_toSet fun _ _ => MeasurableSet.of_discrete),
    hset, R.prob_coupling s]
  have hprod : ∏ v ∈ F.image Subtype.val, (uniformLaw (G.deg v)).real ((fun v => t ⟨v, Set.notMem_empty v⟩) v) =
      ∏ a ∈ F, (uniformLaw (G.deg a.1)).real (t a) :=
    Finset.prod_image fun a _ b _ h => Subtype.ext h
  rw [hprod, ENNReal.ofReal_prod_of_nonneg (fun a _ => measureReal_nonneg)]
  exact Finset.prod_congr rfl fun a _ => ofReal_measureReal (measure_ne_top _ _)

end Digraph

end LaplacianGrowth
