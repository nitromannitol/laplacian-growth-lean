import LaplacianGrowth.Rotor.CycleLemma
import LaplacianGrowth.Rotor.CircuitGrowth
import LaplacianGrowth.Percolation.Basic

/-!
# Directed recurrence (`t.directed-recurrent`)

`chapter-rotor-basic.tex` at `65beea4`, lines 1491-1505. Book proof: by `l.mirror-rotor-coupling` use the first-glance mirror walk; by
`t.layer` and independence in the disjoint annuli `ccube(0, 3 9^j) ∖ ccube(0, 9^j)` there are almost surely infinitely many disjoint closed
cycles around the origin; for `m` of them `l.cycle` shows that the walk completes `m` circuits before it is outside the outermost one.
-/

open MeasureTheory ProbabilityTheory Filter

namespace LaplacianGrowth

/-! ### An incomplete circuit cannot stay in a finite set -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `l.circuit-visit-upper` gives: if the walk stays in the finite set `F` before the time `T(m)`, then `T(m) ≤ m ∑_{x ∈ F} deg x`; in
particular the first `m` circuits are complete (an incomplete circuit cannot stay in a finite set, and each circuit has at most `deg x`
departures from `x`). -/
theorem circuitTime_le_of_stays (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (hdeg : 1 ≤ G.deg o)
    (F : Finset V) (m : ℕ) (hF : ∀ r : ℕ, (r : ℕ∞) < G.circuitTime ρ o m → G.rotorWalk ρ o r ∈ F) :
    G.circuitTime ρ o m ≤ ((m * ∑ x ∈ F, G.deg x : ℕ) : ℕ∞) := by
  set D : ℕ := ∑ x ∈ F, G.deg x with hD
  have key : ∀ k, k ≤ m → G.circuitTime ρ o k ≤ ((k * D : ℕ) : ℕ∞) := by
    intro k
    induction k with
    | zero => intro _; simp [circuitTime_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) h1)
      have htk : t ≤ k * D := by
        rw [← ht] at h1
        exact_mod_cast h1
      have hmono : G.circuitTime ρ o (k + 1) ≤ G.circuitTime ρ o m := G.circuitTime_mono ρ o hk
      have h2 : G.circuitTime ρ o (k + 1) ≤ ((t + D : ℕ) : ℕ∞) := by
        by_contra hcon
        push Not at hcon
        set P : Finset ℕ := Finset.Ico t (t + D + 1) with hP
        have hPF : ∀ r ∈ P, G.rotorWalk ρ o r ∈ F := by
          intro r hr
          have hr' : r < t + D + 1 := (Finset.mem_Ico.1 hr).2
          refine hF r (lt_of_lt_of_le (lt_of_le_of_lt ?_ hcon) hmono)
          exact_mod_cast (by omega : r ≤ t + D)
        have hfib : ∀ x ∈ F, (((P.filter (fun r => G.rotorWalk ρ o r = x)).card : ℕ) : ℕ∞) ≤ G.deg x := by
          intro x _
          refine le_trans ?_ (G.circuitDepartures_le hE ρ o hdeg (k + 1) (by omega) x)
          unfold circuitDepartures
          rw [Nat.add_sub_cancel, ← Set.encard_coe_eq_coe_finsetCard]
          refine Set.encard_le_encard fun r hr => ?_
          simp only [Finset.coe_filter, Set.mem_setOf_eq, hP, Finset.mem_Ico] at hr
          refine ⟨?_, ?_, hr.2⟩
          · rw [← ht]; exact_mod_cast hr.1.1
          · refine lt_of_le_of_lt ?_ hcon
            exact_mod_cast (by omega : r ≤ t + D)
        have hsum : P.card = ∑ x ∈ F, (P.filter (fun r => G.rotorWalk ρ o r = x)).card :=
          Finset.card_eq_sum_card_fiberwise (f := G.rotorWalk ρ o) (s := P) (t := F) hPF
        have hcard : P.card = D + 1 := by simp [hP]; omega
        have : (((D + 1 : ℕ)) : ℕ∞) ≤ ((D : ℕ) : ℕ∞) := by
          rw [← hcard, hsum, Nat.cast_sum]
          calc ∑ x ∈ F, (((P.filter (fun r => G.rotorWalk ρ o r = x)).card : ℕ) : ℕ∞) ≤ ∑ x ∈ F, ((G.deg x : ℕ) : ℕ∞) :=
                Finset.sum_le_sum hfib
            _ = ((D : ℕ) : ℕ∞) := by rw [hD, Nat.cast_sum]
        have := (Nat.cast_le (α := ℕ∞)).1 this
        omega
      refine le_trans h2 ?_
      exact_mod_cast (by nlinarith : t + D ≤ (k + 1) * D)
  exact key m le_rfl

end Digraph

/-! ### Laws of paths are determined by the cylinders -/

section Cylinders

variable {V : Type*} [MeasurableSpace V] [Countable V]

/-- The cylinder of the paths that follow `w` up to time `n`. -/
def cyl (n : ℕ) (w : ℕ → V) : Set (ℕ → V) := {x | ∀ t ≤ n, x t = w t}

/-- The cylinders. -/
def cylSets : Set (Set (ℕ → V)) := {s | ∃ n w, s = cyl n w}

/-- The extension of `u : Fin (n + 1) → V` to a path, constant after time `n`. -/
def ext0 (n : ℕ) (u : Fin (n + 1) → V) : ℕ → V := fun k => u ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

omit [MeasurableSpace V] [Countable V] in
theorem isPiSystem_cylSets : IsPiSystem (cylSets (V := V)) := by
  rintro _ ⟨n, w, rfl⟩ _ ⟨n', w', rfl⟩ ⟨x0, h1, h2⟩
  rcases le_total n n' with h | h
  · refine ⟨n', w', ?_⟩
    ext x
    simp only [cyl, Set.mem_inter_iff, Set.mem_setOf_eq]
    refine ⟨fun hx => hx.2, fun hx => ⟨fun t ht => ?_, hx⟩⟩
    rw [hx t (le_trans ht h), ← h2 t (le_trans ht h), h1 t ht]
  · refine ⟨n, w, ?_⟩
    ext x
    simp only [cyl, Set.mem_inter_iff, Set.mem_setOf_eq]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun t ht => ?_⟩⟩
    rw [hx t (le_trans ht h), ← h1 t (le_trans ht h), h2 t ht]

omit [Countable V] in
theorem measurableSet_cyl (n : ℕ) (w : ℕ → V) [MeasurableSingletonClass V] : MeasurableSet (cyl n w) := by
  have : cyl n w = ⋂ t : ℕ, ⋂ (_ : t ≤ n), (fun x : ℕ → V => x t) ⁻¹' {w t} := by
    ext x; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => (measurable_pi_apply t) (measurableSet_singleton _)

theorem pi_eq_generateFrom_cyl [MeasurableSingletonClass V] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → V)) = MeasurableSpace.generateFrom cylSets := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s ⟨n, w, hs⟩ => hs ▸ measurableSet_cyl n w)
  refine iSup_le fun n => ?_
  refine MeasurableSpace.comap_le_iff_le_map.2 fun A _ => ?_
  have : (fun x : ℕ → V => x n) ⁻¹' A = ⋃ u : Fin (n + 1) → V, ⋃ (_ : ext0 n u n ∈ A), cyl n (ext0 n u) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨fun i => x i, by simpa [ext0] using hx, fun t ht => ?_⟩
      simp [ext0, Nat.min_eq_left ht]
    · rintro ⟨u, hu, hx⟩
      rw [hx n le_rfl]
      exact hu
  show MeasurableSet[MeasurableSpace.generateFrom cylSets] ((fun x : ℕ → V => x n) ⁻¹' A)
  rw [this]
  exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ => MeasurableSpace.measurableSet_generateFrom ⟨n, _, rfl⟩

theorem measurable_of_cyl [MeasurableSingletonClass V] {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → V}
    (h : ∀ n w, MeasurableSet (f ⁻¹' cyl n w)) : Measurable f := by
  rw [pi_eq_generateFrom_cyl]
  exact measurable_generateFrom fun s ⟨n, w, hs⟩ => hs ▸ h n w

theorem measure_preimage_eq_of_cyl [MeasurableSingletonClass V] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω₁ → ℕ → V} {Y : Ω₂ → ℕ → V}
    (hX : Measurable X) (hY : Measurable Y) (h : ∀ n w, μ (X ⁻¹' cyl n w) = ν (Y ⁻¹' cyl n w)) {B : Set (ℕ → V)}
    (hB : MeasurableSet B) : μ (X ⁻¹' B) = ν (Y ⁻¹' B) := by
  have hmap : μ.map X = ν.map Y := by
    haveI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
    haveI : IsProbabilityMeasure (ν.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
    refine ext_of_generate_finite cylSets pi_eq_generateFrom_cyl isPiSystem_cylSets ?_ (by simp)
    rintro s ⟨n, w, rfl⟩
    rw [Measure.map_apply hX (measurableSet_cyl n w), Measure.map_apply hY (measurableSet_cyl n w)]
    exact h n w
  rw [← Measure.map_apply hX hB, hmap, Measure.map_apply hY hB]

/-- The path visits some point infinitely often (`Digraph.IsRecurrentWalk` for the path of a walk). -/
def IsRecurrentPath (x : ℕ → V) : Prop := ∃ v, {n | x n = v}.Infinite

theorem measurableSet_isRecurrentPath [MeasurableSingletonClass V] : MeasurableSet {x : ℕ → V | IsRecurrentPath x} := by
  have : {x : ℕ → V | IsRecurrentPath x} = ⋃ v : V, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), (fun x : ℕ → V => x n) ⁻¹' {v} := by
    ext x
    simp only [IsRecurrentPath, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine exists_congr fun v => ?_
    rw [← Nat.frequently_atTop_iff_infinite (p := fun n => x n = v), Filter.frequently_atTop]
    simp only [exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => (measurable_pi_apply n) (measurableSet_singleton _)

end Cylinders

/-! ### From the mirror walk to the rotor walk -/

section Transfer

variable (L : DirectedLattice)

theorem measurableSet_rotor_cyl (n : ℕ) (w : ℕ → Fin 2 → ℤ) :
    MeasurableSet {ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} := by
  have : {ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) | ∀ t ≤ n, L.digraph.rotorWalk ρ 0 t = w t} =
      {_ρ | McReal L n w} ∩ ⋂ v : Fin 2 → ℤ, ⋂ (_ : v ∈ mcD n w),
        (fun ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) => ρ ⟨v, by simp⟩) ⁻¹' {mcRotor L w ⟨v, by simp⟩} := by
    ext ρ
    simp only [Set.mem_setOf_eq, mc_rotor_event L n w ρ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [this]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply (⟨v, by simp⟩ : {v : Fin 2 → ℤ // v ∉ (∅ : Set (Fin 2 → ℤ))})) (measurableSet_singleton _))

theorem measurableSet_mirror_cyl (n : ℕ) (w : ℕ → Fin 2 → ℤ) :
    MeasurableSet {x : Fin 2 × ((Fin 2 → ℤ) → Bool) | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} := by
  have : {x : Fin 2 × ((Fin 2 → ℤ) → Bool) | ∀ t ≤ n, mirrorPath L x.2 x.1 t = w t} =
      {_x | McReal L n w} ∩ (Prod.fst ⁻¹' {a : Fin 2 | 1 ≤ n → a = L.edgeIndex 0 (w 1)} ∩
        ⋂ v : Fin 2 → ℤ, ⋂ (_ : v ∈ mcD n w), ⋂ (_ : v ≠ 0),
          (fun x : Fin 2 × ((Fin 2 → ℤ) → Bool) => x.2 v) ⁻¹' {mcBsel L w v}) := by
    ext x
    simp only [Set.mem_setOf_eq, mc_mirror_event L n w x.1 x.2, McConstr, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [this]
  refine (MeasurableSet.const _).inter ((measurable_fst MeasurableSet.of_discrete).inter ?_)
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply v).comp measurable_snd) (measurableSet_singleton _)

theorem measurable_rotorPath :
    Measurable fun ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) => fun n => L.digraph.rotorWalk ρ 0 n :=
  measurable_of_cyl fun n w => measurableSet_rotor_cyl L n w

theorem measurable_mirrorPath :
    Measurable fun x : Fin 2 × ((Fin 2 → ℤ) → Bool) => fun n => mirrorPath L x.2 x.1 n :=
  measurable_of_cyl fun n w => measurableSet_mirror_cyl L n w

theorem isProb_uniformRotorLaw : IsProbabilityMeasure L.digraph.uniformRotorLaw := by
  haveI : ∀ v : {v : Fin 2 → ℤ // v ∉ (∅ : Set (Fin 2 → ℤ))}, IsProbabilityMeasure (uniformLaw (L.digraph.deg v.1)) :=
    fun _ => uniformLaw_isProb _ (by simp [DirectedLattice.digraph_deg])
  unfold Digraph.uniformRotorLaw
  infer_instance

/-- `t.directed-recurrent`, `chapter-rotor-basic.tex` lines 1498-1499: if the first-glance mirror walk is almost surely recurrent, so is uniform rotor walk
(`l.mirror-rotor-coupling`, via the laws of the paths on the cylinders). -/
theorem rotor_recurrent_of_mirror
    (h : ∀ᵐ ω ∂percHalf, ∀ e : Fin 2, IsRecurrentPath (mirrorPath L ω e)) :
    ∀ᵐ ρ ∂L.digraph.uniformRotorLaw, L.digraph.IsRecurrentWalk ρ 0 := by
  haveI := isProb_uniformRotorLaw L
  haveI : IsProbabilityMeasure (uniformLaw 2) := uniformLaw_isProb 2 (by norm_num)
  haveI : IsProbabilityMeasure percHalf := inferInstance
  have key := measure_preimage_eq_of_cyl L.digraph.uniformRotorLaw
    ((uniformLaw 2).prod percHalf)
    (measurable_rotorPath L) (measurable_mirrorPath L) (fun n w => mirror_rotor_coupling L n w)
    (measurableSet_isRecurrentPath (V := Fin 2 → ℤ)).compl
  rw [ae_iff]
  have e1 : {ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) | ¬ L.digraph.IsRecurrentWalk ρ 0} =
      (fun ρ : L.digraph.RotorConfig (∅ : Set (Fin 2 → ℤ)) => fun n => L.digraph.rotorWalk ρ 0 n) ⁻¹'
        {x : ℕ → Fin 2 → ℤ | IsRecurrentPath x}ᶜ := rfl
  rw [e1, key]
  refine measure_mono_null (t := (Set.univ : Set (Fin 2)) ×ˢ {ω | ¬ ∀ e : Fin 2, IsRecurrentPath (mirrorPath L ω e)}) ?_ ?_
  · rintro ⟨e, ω⟩ hx
    exact ⟨Set.mem_univ _, fun hall => hx (hall e)⟩
  · rw [Measure.prod_prod, ae_iff.1 h, mul_zero]

end Transfer

/-! ### Geometry of the annuli -/

section Geometry

/-- The annulus `ccube(0, 3 ℓ) ∖ ccube(0, ℓ)`. -/
def annul (ℓ : ℝ) : Set (ℝ × ℝ) := ccube (3 * ℓ) \ ccube ℓ

theorem convex_ccube (r : ℝ) : Convex ℝ (ccube r) := (convex_Icc _ _).prod (convex_Icc _ _)

theorem zero_mem_ccube {r : ℝ} (hr : 0 ≤ r) : ((0 : ℝ), (0 : ℝ)) ∈ ccube r := ⟨⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩

theorem ccube_mono {r r' : ℝ} (h : r ≤ r') : ccube r ⊆ ccube r' := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem not_isBounded_component_of_ray {S : Set (ℝ × ℝ)} {z d : ℝ × ℝ} (hd : ‖d‖ = 1)
    (h : ∀ s : ℝ, 0 ≤ s → z + s • d ∈ S) : ¬ Bornology.IsBounded (connectedComponentIn S z) := by
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).1 hb
  have hsub : (fun s : ℝ => z + s • d) '' Set.Ici 0 ⊆ connectedComponentIn S z := by
    refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Ici.image _ (by fun_prop)) ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have hs0 : (0 : ℝ) ≤ |r| + ‖z‖ + 1 := by positivity
  have hmem := hr (hsub ⟨|r| + ‖z‖ + 1, hs0, rfl⟩)
  rw [mem_closedBall_zero_iff] at hmem
  have h1 : ‖(|r| + ‖z‖ + 1) • d‖ = |r| + ‖z‖ + 1 := by rw [norm_smul, hd, mul_one, Real.norm_of_nonneg hs0]
  have h2 : ‖(|r| + ‖z‖ + 1) • d‖ ≤ ‖z + (|r| + ‖z‖ + 1) • d‖ + ‖z‖ := by
    calc ‖(|r| + ‖z‖ + 1) • d‖ = ‖(z + (|r| + ‖z‖ + 1) • d) - z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖z + (|r| + ‖z‖ + 1) • d‖ + ‖z‖ := norm_sub_le _ _
  have h3 := le_abs_self r
  linarith

theorem HalfCycle.inUnbounded_of_far (Λ : HalfCycle) {R : ℝ} (hΛ : Λ.curve ⊆ ccube R) {z : ℝ × ℝ} (hz : z ∉ ccube R) :
    Λ.InUnboundedComponent z := by
  refine ⟨fun h => hz (hΛ h), ?_⟩
  have key : ∀ p : ℝ × ℝ, p ∉ ccube R → p ∈ Λ.curveᶜ := fun p hp hc => hp (hΛ hc)
  have hz' : ¬ ((-R ≤ z.1 ∧ z.1 ≤ R) ∧ (-R ≤ z.2 ∧ z.2 ≤ R)) := hz
  by_cases h1 : R < z.1
  · refine not_isBounded_component_of_ray (d := (1, 0)) (by simp [Prod.norm_def]) fun s hs => key _ fun hc => ?_
    simp only [Prod.smul_mk, smul_eq_mul] at hc
    have := hc.1.2
    simp at this
    linarith
  by_cases h2 : z.1 < -R
  · refine not_isBounded_component_of_ray (d := (-1, 0)) (by simp [Prod.norm_def]) fun s hs => key _ fun hc => ?_
    have := hc.1.1
    simp at this
    linarith
  by_cases h3 : R < z.2
  · refine not_isBounded_component_of_ray (d := (0, 1)) (by simp [Prod.norm_def]) fun s hs => key _ fun hc => ?_
    have := hc.2.2
    simp at this
    linarith
  by_cases h4 : z.2 < -R
  · refine not_isBounded_component_of_ray (d := (0, -1)) (by simp [Prod.norm_def]) fun s hs => key _ fun hc => ?_
    have := hc.2.1
    simp at this
    linarith
  exact absurd ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ hz'

theorem HalfCycle.enclosedBy_of_cube (Λ' Λ : HalfCycle) {R : ℝ} (hR : 0 ≤ R) (h1 : Λ'.curve ⊆ ccube R)
    (h2 : Disjoint Λ.curve (ccube R)) (hs : Λ.Surrounds) : Λ'.EnclosedBy Λ := by
  have hsub : ccube R ⊆ connectedComponentIn Λ.curveᶜ ((0 : ℝ), (0 : ℝ)) :=
    ((convex_ccube R).isPreconnected).subset_connectedComponentIn (zero_mem_ccube hR) fun z hz hc =>
      Set.disjoint_left.1 h2 hc hz
  intro z hz
  have hzc := h1 hz
  refine ⟨fun hc => Set.disjoint_left.1 h2 hc hzc, ?_⟩
  rw [← connectedComponentIn_eq (hsub hzc)]
  exact hs.2

instance : Countable HalfCycle := by
  have : Function.Injective (fun Λ : HalfCycle => (⟨Λ.len, Λ.vtx⟩ : Σ n : ℕ, Fin n → ℤ × ℤ)) := by
    rintro ⟨l1, v1, a1, b1, c1⟩ ⟨l2, v2, a2, b2, c2⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    rfl
  exact this.countable

theorem HalfCycle.ptR_cen_mem_curve (Λ : HalfCycle) (i : Fin Λ.len) : ptR (Λ.cen i) ∈ Λ.curve := by
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  show ptR (halfMid (Λ.vtx i) (Λ.vtx (finRotate Λ.len i))) ∈
    segment ℝ (halfPt (Λ.vtx i)) (halfPt (Λ.vtx (finRotate Λ.len i)))
  have hadj := Λ.adj i
  obtain ⟨-, -, h3, h4⟩ := hadj
  generalize Λ.vtx i = p at *
  generalize Λ.vtx (finRotate Λ.len i) = q at *
  have ha : p.1 - q.1 = 1 ∨ p.1 - q.1 = -1 := (abs_eq (by norm_num)).1 h3
  have hb : p.2 - q.2 = 1 ∨ p.2 - q.2 = -1 := (abs_eq (by norm_num)).1 h4
  have e1 : (p.1 + q.1 + 1) / 2 * 2 = p.1 + q.1 + 1 := by omega
  have e2 : (p.2 + q.2 + 1) / 2 * 2 = p.2 + q.2 + 1 := by omega
  have f1 : ((((p.1 + q.1 + 1) / 2 : ℤ)) : ℝ) * 2 = (p.1 : ℝ) + q.1 + 1 := by exact_mod_cast e1
  have f2 : ((((p.2 + q.2 + 1) / 2 : ℤ)) : ℝ) * 2 = (p.2 : ℝ) + q.2 + 1 := by exact_mod_cast e2
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [ptR, halfMid, halfPt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.mk.injEq]
  constructor <;> linarith

end Geometry

/-! ### Independence of the layer events -/

section Events

/-- The σ-algebra of the percolation configurations generated by the edges `e_v`, `v ∈ S`. -/
abbrev Msig (S : Set (Fin 2 → ℤ)) : MeasurableSpace ((Fin 2 → ℤ) → Bool) :=
  ⨆ v ∈ S, MeasurableSpace.comap (fun ω : (Fin 2 → ℤ) → Bool => ω v) inferInstance

theorem Msig_mono {S S' : Set (Fin 2 → ℤ)} (h : S ⊆ S') : Msig S ≤ Msig S' :=
  iSup₂_le fun v hv => le_iSup₂ (f := fun v (_ : v ∈ S') =>
    MeasurableSpace.comap (fun ω : (Fin 2 → ℤ) → Bool => ω v) inferInstance) v (h hv)

theorem Msig_le (S : Set (Fin 2 → ℤ)) : Msig S ≤ (inferInstance : MeasurableSpace ((Fin 2 → ℤ) → Bool)) :=
  iSup₂_le fun v _ => (measurable_pi_apply v).comap_le

theorem iIndep_coords :
    iIndep (fun v : Fin 2 → ℤ => MeasurableSpace.comap (fun ω : (Fin 2 → ℤ) → Bool => ω v) inferInstance) percHalf := by
  have := iIndepFun_infinitePi (P := fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2)) (X := fun _ (b : Bool) => b)
    (fun _ => measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).1 this

theorem iIndepSet_of_disjoint {ι : Type*} (E : ι → Set ((Fin 2 → ℤ) → Bool)) (T : ι → Set (Fin 2 → ℤ))
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hE : ∀ j, MeasurableSet[Msig (T j)] (E j)) : iIndepSet E percHalf := by
  classical
  have hmeas : ∀ j, MeasurableSet (E j) := fun j => Msig_le _ _ (hE j)
  rw [iIndepSet_iff_meas_biInter hmeas]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hind := indep_iSup_of_disjoint (fun v => (measurable_pi_apply v).comap_le) iIndep_coords
      (S := T a) (T := ⋃ i ∈ s, T i) (Set.disjoint_iUnion₂_right.2 fun i hi => hT a i (fun h => ha (h ▸ hi)))
    rw [Indep_iff] at hind
    have hF : MeasurableSet[Msig (⋃ i ∈ s, T i)] (⋂ i ∈ s, E i) :=
      Finset.measurableSet_biInter s fun i hi => Msig_mono (Set.subset_biUnion_of_mem (Finset.mem_coe.2 hi)) _ (hE i)
    rw [hind (E a) _ (hE a) hF, ih]

/-- The half-dual edges whose midpoint lies in the annulus `ccube(0, 3ℓ) ∖ ccube(0, ℓ)`. -/
def Tset (ℓ : ℝ) : Set (Fin 2 → ℤ) := {v | ptR v ∈ annul ℓ}

/-- The layer event: a closed cycle around the origin in the annulus `ccube(0, 3ℓ) ∖ ccube(0, ℓ)`. -/
def Ev (ℓ : ℝ) : Set ((Fin 2 → ℤ) → Bool) :=
  {ω | ∃ Λ : HalfCycle, Λ.IsClosedFor ω ∧ Λ.Surrounds ∧ Λ.curve ⊆ annul ℓ}

theorem measurableSet_Ev (ℓ : ℝ) : MeasurableSet[Msig (Tset ℓ)] (Ev ℓ) := by
  have : Ev ℓ = ⋃ Λ : {Λ : HalfCycle // Λ.Surrounds ∧ Λ.curve ⊆ annul ℓ},
      ⋂ i : Fin Λ.1.len, {ω : (Fin 2 → ℤ) → Bool | ω (Λ.1.cen i) = true} := by
    ext ω
    simp only [Ev, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists, HalfCycle.IsClosedFor, HalfCycle.cen]
    constructor
    · rintro ⟨Λ, h1, h2, h3⟩
      exact ⟨Λ, ⟨h2, h3⟩, h1⟩
    · rintro ⟨Λ, ⟨h2, h3⟩, h1⟩
      exact ⟨Λ, h1, h2, h3⟩
  rw [this]
  refine @MeasurableSet.iUnion _ _ (Msig (Tset ℓ)) _ _ fun Λ => @MeasurableSet.iInter _ _ (Msig (Tset ℓ)) _ _ fun i => ?_
  have hv : Λ.1.cen i ∈ Tset ℓ := Λ.2.2 (Λ.1.ptR_cen_mem_curve i)
  have h1 : MeasurableSet[MeasurableSpace.comap (fun ω : (Fin 2 → ℤ) → Bool => ω (Λ.1.cen i)) inferInstance]
      {ω : (Fin 2 → ℤ) → Bool | ω (Λ.1.cen i) = true} :=
    (comap_measurable (fun ω : (Fin 2 → ℤ) → Bool => ω (Λ.1.cen i))) (MeasurableSet.of_discrete (s := {b : Bool | b = true}))
  exact (le_iSup₂ (f := fun v (_ : v ∈ Tset ℓ) =>
    MeasurableSpace.comap (fun ω : (Fin 2 → ℤ) → Bool => ω v) inferInstance) _ hv) _ h1

/-- The scales `9^j`. -/
noncomputable def scale (j : ℕ) : ℝ := (9 : ℝ) ^ j

theorem three_scale_le {j j' : ℕ} (h : j < j') : 3 * scale j ≤ scale j' := by
  unfold scale
  have h1 : (9 : ℝ) ^ (j + 1) ≤ 9 ^ j' := pow_le_pow_right₀ (by norm_num) h
  have h2 : (9 : ℝ) ^ (j + 1) = 9 * 9 ^ j := by ring
  have h3 : (0 : ℝ) < 9 ^ j := by positivity
  linarith

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem disjoint_Tset {j j' : ℕ} (h : j ≠ j') : Disjoint (Tset (scale j)) (Tset (scale j')) := by
  wlog hlt : j < j' generalizing j j'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]
  intro v hv hv'
  exact hv'.2 (ccube_mono (three_scale_le hlt) hv.1)

theorem measurableSet_Ev' (ℓ : ℝ) : MeasurableSet (Ev ℓ) := Msig_le _ _ (measurableSet_Ev ℓ)

theorem iIndepSet_Ev : iIndepSet (fun j : ℕ => Ev (scale j)) percHalf :=
  iIndepSet_of_disjoint _ (fun j => Tset (scale j)) (fun _ _ h => disjoint_Tset h) fun j => measurableSet_Ev (scale j)

theorem ae_frequently_Ev (hL : Percolation.LayerEstimate) : ∀ᵐ ω ∂percHalf, ∃ᶠ j in atTop, ω ∈ Ev (scale j) := by
  unfold Percolation.LayerEstimate at hL
  obtain ⟨δ, hδ, hlay⟩ := hL
  have hbound : ∀ j, ENNReal.ofReal δ ≤ percHalf (Ev (scale j)) := by
    intro j
    have := hlay (9 ^ j) (Nat.one_le_pow _ _ (by norm_num))
    have h9 : (((9 ^ j : ℕ)) : ℝ) = scale j := by simp [scale]
    rw [h9] at this
    exact this
  have hsum : ∑' j, percHalf (Ev (scale j)) = ⊤ := by
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne']
    exact ENNReal.tsum_le_tsum hbound
  have hlim := measure_limsup_eq_one (fun j => measurableSet_Ev' (scale j)) iIndepSet_Ev hsum
  have hset : {ω : (Fin 2 → ℤ) → Bool | ∃ᶠ j in atTop, ω ∈ Ev (scale j)} = limsup (fun j => Ev (scale j)) atTop := by
    ext ω
    exact Filter.mem_limsup_iff_frequently_mem.symm
  have hset2 : {ω : (Fin 2 → ℤ) → Bool | ∃ᶠ j in atTop, ω ∈ Ev (scale j)} =
      ⋂ N : ℕ, ⋃ j : ℕ, ⋃ (_ : N ≤ j), Ev (scale j) := by
    ext ω
    simp [Filter.frequently_atTop]
  have hmeas : MeasurableSet (limsup (fun j => Ev (scale j)) atTop) := by
    rw [← hset, hset2]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ev' _
  rw [ae_iff]
  have : {ω : (Fin 2 → ℤ) → Bool | ¬ ∃ᶠ j in atTop, ω ∈ Ev (scale j)} = (limsup (fun j => Ev (scale j)) atTop)ᶜ := by
    rw [← hset]; rfl
  rw [this, prob_compl_eq_zero_iff hmeas, hlim]

end Events

/-! ### Infinitely many cycles force recurrence -/

section Deterministic

theorem disjoint_annul {j j' : ℕ} (h : j ≠ j') : Disjoint (annul (scale j)) (annul (scale j')) := by
  wlog hlt : j < j' generalizing j j'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]
  intro z hz hz'
  exact hz'.2 (ccube_mono (three_scale_le hlt) hz.1)

theorem finite_ptR_ccube (R : ℝ) : {v : Fin 2 → ℤ | ptR v ∈ ccube R}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-⌈R⌉) ⌈R⌉) fun _ => Set.finite_Icc _ _).subset ?_
  intro v hv i _
  have h0 := hv.1
  have h1 := hv.2
  have hR : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  fin_cases i
  · simp only [ptR, Set.mem_Icc] at h0 ⊢
    constructor
    · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ ((v 0 : ℤ) : ℝ) := by push_cast; linarith [h0.1]
      exact_mod_cast this
    · have : ((v 0 : ℤ) : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith [h0.2]
      exact_mod_cast this
  · simp only [ptR, Set.mem_Icc] at h1 ⊢
    constructor
    · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ ((v 1 : ℤ) : ℝ) := by push_cast; linarith [h1.1]
      exact_mod_cast this
    · have : ((v 1 : ℤ) : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith [h1.2]
      exact_mod_cast this

variable (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (e : Fin 2)

/-- `t.directed-recurrent` lines 1501-1505 and `t.quant-recurrence` lines 1540-1548: if the closed cycles `Λ 1, …, Λ m` surround the origin and lie in the annuli of the strictly increasing
scales `jj 1 < … < jj m`, and `F` contains the lattice points of `ccube(0, 3 9^{jj m})`, then the first `m` circuits of the mirror walk are
complete and `T(m) ≤ m ∑_{x ∈ F} deg x = 2 m |F|`. By `l.cycle` the walk stays inside the outermost cycle until `T(m)`, and an incomplete circuit
cannot stay in a finite set (`l.circuit-visit-upper`). -/
theorem circuitTime_le_of_cycles (m : ℕ) (hm : 1 ≤ m) (jj : ℕ → ℕ) (hjj : ∀ i j, 1 ≤ i → i < j → j ≤ m → jj i < jj j) (Λ : ℕ → HalfCycle)
    (hΛc : ∀ k, 1 ≤ k → k ≤ m → (Λ k).IsClosedFor ω) (hΛs : ∀ k, 1 ≤ k → k ≤ m → (Λ k).Surrounds)
    (hΛa : ∀ k, 1 ≤ k → k ≤ m → (Λ k).curve ⊆ annul (scale (jj k)))
    (F : Finset (Fin 2 → ℤ)) (hF : ∀ v, ptR v ∈ ccube (3 * scale (jj m)) → v ∈ F) :
    pathCircuitTime 2 (mirrorPath L ω e) 0 m ≤ ((m * (2 * F.card) : ℕ) : ℕ∞) := by
  have hcurve : (Λ m).curve ⊆ ccube (3 * scale (jj m)) := fun z hz => (hΛa m hm le_rfl hz).1
  have hcyc : ∀ t, ptR (mirrorPath L ω e t) ∉ ccube (3 * scale (jj m)) → pathCircuitTime 2 (mirrorPath L ω e) 0 m < t :=
    fun t ht => l_cycle_lib L ω e m Λ hm (fun j h1 h2 => ⟨hΛc j h1 h2, hΛs j h1 h2⟩)
      (fun i j h1 h2 h3 h4 hij => Set.disjoint_of_subset (hΛa i h1 h2) (hΛa j h3 h4)
        (disjoint_annul fun h => by
          rcases lt_trichotomy i j with h5 | h5 | h5
          · exact absurd h (hjj i j h1 h5 h4).ne
          · exact hij h5
          · exact absurd h.symm (hjj j i h3 h5 h2).ne))
      (fun j h1 h2 => HalfCycle.enclosedBy_of_cube (Λ j) (Λ (j + 1)) (R := scale (jj (j + 1))) (scale_pos _).le
        (fun z hz => ccube_mono (three_scale_le (hjj j (j + 1) h1 (Nat.lt_succ_self j) h2)) (hΛa j h1 (by omega) hz).1)
        (Set.disjoint_left.2 fun z hz hz' => (hΛa (j + 1) (by omega) (by omega) hz).2 hz')
        (hΛs (j + 1) (by omega) (by omega)))
      t ((Λ m).inUnbounded_of_far hcurve ht)
  have hrot : L.digraph.rotorWalk (mcRotor L (mirrorPath L ω e)) 0 = mirrorPath L ω e := funext (mp_rotorWalk L ω e)
  have hct : L.digraph.circuitTime (mcRotor L (mirrorPath L ω e)) 0 m = pathCircuitTime 2 (mirrorPath L ω e) 0 m := by
    unfold Digraph.circuitTime pathCircuitTime Digraph.IsCircuitEnd Digraph.rotorOdometer
    rw [hrot, show L.digraph.deg 0 = 2 from rfl]
    convert rfl
  have := L.digraph.circuitTime_le_of_stays L.isEulerianLF (mcRotor L (mirrorPath L ω e)) 0 (by simp [DirectedLattice.digraph_deg]) F m
    (fun r hr => by
      by_contra hrF
      have h1 : ptR (mirrorPath L ω e r) ∉ ccube (3 * scale (jj m)) := fun h => hrF (by rw [hrot]; exact hF _ h)
      rw [hct] at hr
      exact absurd (hcyc r h1) (not_lt.2 hr.le))
  have hs : ∑ x ∈ F, L.digraph.deg x = 2 * F.card := by simp [DirectedLattice.digraph_deg, mul_comm]
  rwa [hct, hs] at this

/-- `t.directed-recurrent` lines 1499-1505: if `ω` has closed cycles around the origin in infinitely many of the annuli `ccube(0, 3 9^j) ∖ ccube(0, 9^j)`,
then the first-glance mirror walk is recurrent: for every `m`, `m` of the cycles complete `m` circuits, so the origin is visited at least `2m` times. -/
theorem isRecurrentPath_of_frequently (hω : ∃ᶠ j in atTop, ω ∈ Ev (scale j)) : IsRecurrentPath (mirrorPath L ω e) := by
  have hJ : {j | ω ∈ Ev (scale j)}.Infinite := Nat.frequently_atTop_iff_infinite.1 hω
  set jj : ℕ → ℕ := Nat.nth (fun j => ω ∈ Ev (scale j)) with hjj
  have hjmem : ∀ k, ω ∈ Ev (scale (jj k)) := fun k => Nat.nth_mem_of_infinite hJ k
  have hjmono : StrictMono jj := Nat.nth_strictMono hJ
  have hspec : ∀ k, ∃ Λ : HalfCycle, Λ.IsClosedFor ω ∧ Λ.Surrounds ∧ Λ.curve ⊆ annul (scale (jj k)) := hjmem
  choose Λ hΛc hΛs hΛa using hspec
  refine ⟨0, ?_⟩
  by_contra hfin
  have hfin' : {n | mirrorPath L ω e n = 0}.Finite := Set.not_infinite.1 hfin
  set c : ℕ := hfin'.toFinset.card with hc
  have hT := circuitTime_le_of_cycles L ω e (c + 1) (by omega) jj (fun i j _ h _ => hjmono h) Λ (fun k _ _ => hΛc k) (fun k _ _ => hΛs k)
    (fun k _ _ => hΛa k) (finite_ptR_ccube (3 * scale (jj (c + 1)))).toFinset
    (fun v hv => (Set.Finite.mem_toFinset _).2 hv)
  unfold pathCircuitTime at hT
  split_ifs at hT with hex
  swap
  · exact absurd hT (not_le.2 (ENat.coe_lt_top _))
  obtain ⟨T, -, hT⟩ := hex
  have hcnt : Nat.count (fun r => mirrorPath L ω e r = 0) T ≤ c := by
    rw [Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_filter] at hr
    simpa using hr.2
  omega

end Deterministic

/-! ### The theorem -/

/-- `t.directed-recurrent` (`chapter-rotor-basic.tex` line 1491), given `t.layer`: uniform rotor walk on the Manhattan lattice and on the
`F`-lattice is recurrent almost surely. -/
theorem t_directed_recurrent_lib (hL : Percolation.LayerEstimate) (L : DirectedLattice) :
    ∀ᵐ ρ ∂L.digraph.uniformRotorLaw, L.digraph.IsRecurrentWalk ρ 0 :=
  rotor_recurrent_of_mirror L <| (ae_frequently_Ev hL).mono fun ω hω e => isRecurrentPath_of_frequently L ω e hω

end LaplacianGrowth
