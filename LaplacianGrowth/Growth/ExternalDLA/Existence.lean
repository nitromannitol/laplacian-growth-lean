import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# External DLA exists, with unique finite-dimensional laws (`d.external-dla`)

`chapter-external-dla.tex` (book pin `65beea4`), `d.external-dla`, lines 132-145, read as follows:
an external DLA process exists, and any two have the same finite-dimensional laws. The book defines the process by its
transition law (line 136: `X_{n+1} = X_n ∪ {Z_{n+1}}`; lines 139-142: `Z_{n+1} ∈ ∂X_n` and
`P{Z_{n+1} = z | 𝓕_n} = H_{X_n}(z)` for `z ∈ ∂X_n`) and does not construct it; existence and uniqueness are FILL.

* Existence (FILL): the Ionescu-Tulcea theorem (Mathlib `ProbabilityTheory.Kernel.traj`). The coordinates of the path
  space are proposed sites; the kernel at time `n` is the law `H_{X_n} = ℋ_{∂X_n}` on `∂X_n` of the next site, `X_n`
  being computed from the proposals up to time `n`. A proposal off `∂X_n` (a null event) is replaced by a fixed site of
  `∂X_n`, so that `X_0 = {0}`, `Z_{n+1} ∈ ∂X_n` and `X_{n+1} = X_n ∪ {Z_{n+1}}` hold for every outcome, as
  `IsGrowthProcess` asks. The conditional law is `condExp_traj` (given the proposals up to time `n`), followed by the
  tower property down to `𝓕_n`, the σ-algebra of `X_0, …, X_n`.
* Uniqueness (FILL): by induction on `n`, `P{X_0 = a_0, …, X_{n+1} = a_{n+1}} = H_{a_n}(z) P{X_0 = a_0, …, X_n = a_n}`
  when `a_{n+1} = a_n ∪ {z}` with `z ∈ ∂a_n` (and `0` otherwise), from the conditional law clause integrated over the
  event `{X_0 = a_0, …, X_n = a_n} ∈ 𝓕_n`.

The construction is for `ℤ^d`, `d ≥ 1`, and a harmonic measure `H` that is a probability measure on every finite
nonempty set (for `d = 2` and `H = extHarmonicMeasure` this is `l.external-harmonic-measure-exists` (a),
`chapter-discrete-potential-theory.tex` lines 2469-2475). The path space is built in any universe `u`, as the statement
`d_external_dla` quantifies over probability spaces in `Type u`.
-/

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

/-! ### Lattice facts (FILL) -/

/-- The outer boundary of a finite set of sites is finite. -/
theorem finite_outerBoundary (A : Finset (Fin d → ℤ)) :
    ((zd d).outerBoundary (A : Set (Fin d → ℤ))).Finite :=
  BallExit.outerBoundary_finite _ A.finite_toSet

/-- For `d ≥ 1`, a finite nonempty set of sites has a nonempty outer boundary: if `u ∈ A` has the largest first
coordinate, then `u + 𝐞_1 ∈ ∂A`. -/
theorem outerBoundary_nonempty (hd : 1 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) :
    ((zd d).outerBoundary (A : Set (Fin d → ℤ))).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := A.exists_max_image (fun v => v ⟨0, hd⟩) hA
  have hk : (⟨0, hd⟩ : Fin d).val < (zd d).deg u := by show 0 < 2 * d; omega
  refine ⟨(zd d).head u ⟨(⟨0, hd⟩ : Fin d).val, hk⟩, fun h => ?_, u, Finset.mem_coe.2 hu, ⟨_, rfl⟩⟩
  have h1 : (zd d).head u ⟨(⟨0, hd⟩ : Fin d).val, hk⟩ ⟨0, hd⟩ ≤ u ⟨0, hd⟩ := hmax _ (Finset.mem_coe.1 h)
  rw [zdAux_head_castAdd u ⟨0, hd⟩, Pi.add_apply, Pi.single_eq_same] at h1
  omega

/-! ### The construction -/

section Construction

/-- Singletons of `ULift α` are measurable when those of `α` are (used to build the path space in any universe). -/
theorem measurableSingletonClass_ulift {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ULift α) :=
  ⟨fun x => by
    have : ({x} : Set (ULift α)) = ULift.down ⁻¹' {x.down} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => ULift.ext _ _ h⟩
    rw [this]
    exact measurable_down (measurableSet_singleton _)⟩

attribute [local instance] measurableSingletonClass_ulift

open scoped Classical in
/-- A site of `∂A` (a fixed choice; any site when `∂A = ∅`). -/
noncomputable def someBoundarySite (A : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  if h : ((zd d).outerBoundary (A : Set (Fin d → ℤ))).Nonempty then h.some else 0

theorem someBoundarySite_mem (hd : 1 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) :
    someBoundarySite A ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)) := by
  unfold someBoundarySite
  rw [dif_pos (outerBoundary_nonempty hd hA)]
  exact Set.Nonempty.some_mem _

open scoped Classical in
/-- The site added to `A` for the proposal `v`: `v` itself if `v ∈ ∂A`, otherwise `someBoundarySite A`. -/
noncomputable def addedSite (A : Finset (Fin d → ℤ)) (v : Fin d → ℤ) : Fin d → ℤ :=
  if v ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)) then v else someBoundarySite A

theorem addedSite_of_mem {A : Finset (Fin d → ℤ)} {v : Fin d → ℤ}
    (hv : v ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))) : addedSite A v = v := by
  unfold addedSite
  rw [if_pos hv]

theorem addedSite_mem (hd : 1 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (v : Fin d → ℤ) :
    addedSite A v ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)) := by
  unfold addedSite
  split_ifs with h
  · exact h
  · exact someBoundarySite_mem hd hA

/-- The cluster grown from a sequence of proposals `ω`: `X_0 = {0}`, `X_{n+1} = X_n ∪ {Z_{n+1}}` with
`Z_{n+1} = addedSite X_n (ω (n+1))`. -/
noncomputable def pathCluster (ω : ℕ → ULift.{u} (Fin d → ℤ)) : ℕ → Finset (Fin d → ℤ)
  | 0 => {0}
  | n + 1 => insert (addedSite (pathCluster ω n) (ω (n + 1)).down) (pathCluster ω n)

/-- The added sites `Z_{n+1} = addedSite X_n (ω (n+1))` (`Z_0 = 0` is not used). -/
noncomputable def pathSite (ω : ℕ → ULift.{u} (Fin d → ℤ)) : ℕ → Fin d → ℤ
  | 0 => 0
  | n + 1 => addedSite (pathCluster ω n) (ω (n + 1)).down

theorem zero_mem_pathCluster (ω : ℕ → ULift.{u} (Fin d → ℤ)) (n : ℕ) : (0 : Fin d → ℤ) ∈ pathCluster ω n := by
  induction n with
  | zero => simp [pathCluster]
  | succ n ih => exact Finset.mem_insert_of_mem ih

/-- `X_n` depends only on the proposals up to time `n`. -/
theorem pathCluster_congr {ω ω' : ℕ → ULift.{u} (Fin d → ℤ)} {n : ℕ} (h : ∀ k ≤ n, ω k = ω' k) :
    pathCluster ω n = pathCluster ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathCluster]
    rw [ih fun k hk => h k (by omega), h (n + 1) le_rfl]

/-- A tuple indexed by `Iic n`, extended by the origin after time `n`. -/
noncomputable def extendIic (n : ℕ) (x : (i : Iic n) → ULift.{u} (Fin d → ℤ)) : ℕ → ULift.{u} (Fin d → ℤ) :=
  fun k => if h : k ≤ n then x ⟨k, Finset.mem_Iic.2 h⟩ else ⟨0⟩

theorem extendIic_frestrictLe (n : ℕ) (ω : ℕ → ULift.{u} (Fin d → ℤ)) {k : ℕ} (hk : k ≤ n) :
    extendIic n (frestrictLe n ω) k = ω k := by
  simp [extendIic, hk, frestrictLe_apply]

/-- `X_k` for `k ≤ n` is a function of the proposals up to time `n`. -/
theorem pathCluster_eq_frestrictLe {k n : ℕ} (hkn : k ≤ n) (ω : ℕ → ULift.{u} (Fin d → ℤ)) :
    pathCluster ω k = pathCluster (extendIic n (frestrictLe n ω)) k :=
  pathCluster_congr fun _ hj => (extendIic_frestrictLe n ω (hj.trans hkn)).symm

/-- The law of the added site: `ℋ_{∂A}` on `∂A` (`H_A(z) = ℋ_{∂A}(z)`, lines 104-105, the law of line 141), as a
law on proposals. -/
noncomputable def attachLaw (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) :
    Measure (ULift.{u} (Fin d → ℤ)) :=
  Measure.sum fun z : Fin d → ℤ =>
    ENNReal.ofReal (((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
      (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z) • Measure.dirac (ULift.up z)

theorem attachLaw_apply (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ))
    (s : Set (ULift.{u} (Fin d → ℤ))) :
    attachLaw H A s = ∑' z : Fin d → ℤ, ENNReal.ofReal (((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
      (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z) * s.indicator 1 (ULift.up z) := by
  rw [attachLaw, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]

/-- The hypothesis on the harmonic measure: a probability measure on every finite nonempty set. -/
def IsHarmonicMeasureLaw (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop :=
  ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    (∀ z ∈ K, 0 ≤ H (K : Set (Fin d → ℤ)) z) ∧ ∑ z ∈ K, H (K : Set (Fin d → ℤ)) z = 1

theorem IsHarmonicMeasureLaw.nonneg {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H)
    (hd : 1 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) (z : Fin d → ℤ) :
    0 ≤ ((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
      (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z := by
  by_cases hz : z ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))
  · rw [Set.indicator_of_mem hz]
    have hK := (finite_outerBoundary A).coe_toFinset
    have hne : (finite_outerBoundary A).toFinset.Nonempty :=
      (Set.Finite.toFinset_nonempty _).2 (outerBoundary_nonempty hd hA)
    have := (hH _ hne).1 z ((Set.Finite.mem_toFinset _).2 hz)
    rwa [hK] at this
  · rw [Set.indicator_of_notMem hz]

theorem isProbabilityMeasure_attachLaw {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H)
    (hd : 1 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) : IsProbabilityMeasure (attachLaw.{u} H A) := by
  constructor
  rw [attachLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  set K := (finite_outerBoundary A).toFinset with hKdef
  have hK : (K : Set (Fin d → ℤ)) = (zd d).outerBoundary (A : Set (Fin d → ℤ)) := (finite_outerBoundary A).coe_toFinset
  have hne : K.Nonempty := (Set.Finite.toFinset_nonempty _).2 (outerBoundary_nonempty hd hA)
  obtain ⟨h0, h1⟩ := hH K hne
  rw [tsum_eq_sum (s := K) fun z hz => by
    rw [Set.indicator_of_notMem (by rwa [← hK, Finset.mem_coe]), ENNReal.ofReal_zero]]
  rw [Finset.sum_congr rfl fun z hz => by
    rw [Set.indicator_of_mem (by rw [← hK]; exact Finset.mem_coe.2 hz), ← hK]]
  rw [← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]

/-- The proposal kernel at time `n`: given the proposals up to time `n`, the law `attachLaw H X_n`. -/
noncomputable def attachKernel (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (n : ℕ) :
    Kernel ((i : Iic n) → ULift.{u} (Fin d → ℤ)) (ULift.{u} (Fin d → ℤ)) where
  toFun x := attachLaw H (pathCluster (extendIic n x) n)
  measurable' := measurable_of_countable _

theorem attachKernel_apply (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (n : ℕ)
    (x : (i : Iic n) → ULift.{u} (Fin d → ℤ)) :
    attachKernel H n x = attachLaw H (pathCluster (extendIic n x) n) := rfl

theorem isMarkovKernel_attachKernel {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H)
    (hd : 1 ≤ d) (n : ℕ) : IsMarkovKernel (attachKernel.{u} H n) :=
  ⟨fun _ => isProbabilityMeasure_attachLaw hH hd ⟨0, zero_mem_pathCluster _ n⟩⟩

/-- The law of the proposals: the Ionescu-Tulcea measure of the kernels `attachKernel H n`, from the origin. -/
noncomputable def dlaMeasure {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H) (hd : 1 ≤ d) :
    Measure (ℕ → ULift.{u} (Fin d → ℤ)) :=
  haveI := fun n => isMarkovKernel_attachKernel.{u} hH hd n
  Kernel.traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (attachKernel H) 0 fun _ => ⟨0⟩

theorem measurable_pathCluster (n : ℕ) : Measurable fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathCluster ω n := by
  have : (fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathCluster ω n) =
      (fun x => pathCluster (extendIic n x) n) ∘ frestrictLe n := by
    funext ω
    exact pathCluster_eq_frestrictLe le_rfl ω
  rw [this]
  exact (measurable_of_countable _).comp (measurable_frestrictLe n)

theorem measurable_pathSite (n : ℕ) : Measurable fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathSite ω (n + 1) := by
  have : (fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathSite ω (n + 1)) =
      (fun p : Finset (Fin d → ℤ) × ULift.{u} (Fin d → ℤ) => addedSite p.1 p.2.down) ∘
        fun ω => (pathCluster ω n, ω (n + 1)) := rfl
  rw [this]
  exact (measurable_of_countable _).comp ((measurable_pathCluster n).prodMk (measurable_pi_apply (n + 1)))

/-- `𝓕_n ≤` the σ-algebra of the proposals up to time `n`. -/
theorem growthSigma_le_piLE (n : ℕ) :
    growthSigma (fun k (ω : ℕ → ULift.{u} (Fin d → ℤ)) => pathCluster ω k) n ≤
      Filtration.piLE (X := fun _ => ULift.{u} (Fin d → ℤ)) n := by
  refine iSup₂_le fun k hk => ?_
  have hmeas : Measurable[Filtration.piLE (X := fun _ => ULift.{u} (Fin d → ℤ)) n]
      fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathCluster ω k := by
    have : (fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathCluster ω k) =
        (fun x => pathCluster (extendIic n x) k) ∘ frestrictLe n := by
      funext ω
      exact pathCluster_eq_frestrictLe hk ω
    rw [this, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_of_countable _).comp (comap_measurable _)
  exact hmeas.comap_le

/-- The added site has law `attachLaw` restricted to its value: `attachLaw H A {v : addedSite A v = z} = H_A(z)` for
`z ∈ ∂A`, and `0` for `z ∉ ∂A`. -/
theorem attachLaw_addedSite (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) (z : Fin d → ℤ) :
    attachLaw.{u} H A {v | addedSite A v.down = z} =
      ENNReal.ofReal (((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
        (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z) := by
  rw [attachLaw_apply]
  have hterm : ∀ w : Fin d → ℤ, ENNReal.ofReal (((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
      (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) w) *
        {v : ULift.{u} (Fin d → ℤ) | addedSite A v.down = z}.indicator 1 (ULift.up w) =
      if w = z then ENNReal.ofReal (((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator
        (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z) else 0 := by
    intro w
    by_cases hw : w ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))
    · have hmem : ULift.up w ∈ {v : ULift.{u} (Fin d → ℤ) | addedSite A v.down = z} ↔ w = z := by
        simp [addedSite_of_mem hw]
      by_cases hwz : w = z
      · rw [if_pos hwz, Set.indicator_of_mem (hmem.2 hwz), Pi.one_apply, mul_one, hwz]
      · rw [if_neg hwz, Set.indicator_of_notMem (fun h => hwz (hmem.1 h)), mul_zero]
    · rw [Set.indicator_of_notMem hw, ENNReal.ofReal_zero, zero_mul]
      split_ifs with hwz
      · rw [← hwz, Set.indicator_of_notMem hw, ENNReal.ofReal_zero]
      · rfl
  simp_rw [hterm]
  exact tsum_ite_eq z _

/-- The constructed process is external DLA (`d.external-dla`, lines 132-145): the growth identities hold for every
outcome, and the conditional law clause (lines 139-142) holds almost surely. FILL (the book does not construct the
process). -/
theorem isExternalDLA_dlaMeasure {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H)
    (hd : 1 ≤ d) :
    IsExternalDLA H (dlaMeasure.{u} hH hd) (fun n ω => pathCluster ω n) (fun n ω => pathSite ω n) := by
  haveI := fun n => isMarkovKernel_attachKernel.{u} hH hd n
  haveI : IsProbabilityMeasure (dlaMeasure.{u} hH hd) := by unfold dlaMeasure; infer_instance
  refine
    { isProbabilityMeasure := inferInstance
      measurable_X := measurable_pathCluster
      measurable_Z := measurable_pathSite
      X_zero := fun _ => rfl
      Z_mem_outerBoundary := fun n ω => addedSite_mem hd ⟨0, zero_mem_pathCluster ω n⟩ _
      X_succ := fun _ _ => rfl
      condProb_eq := ?_ }
  intro n
  set μ := dlaMeasure.{u} hH hd with hμ
  set X : ℕ → (ℕ → ULift.{u} (Fin d → ℤ)) → Finset (Fin d → ℤ) := fun n ω => pathCluster ω n with hX
  -- the value of the conditional law: `g A = 1_{∂A}(z) H_A(z)`
  let g : (Fin d → ℤ) → Finset (Fin d → ℤ) → ℝ := fun z A =>
    ((zd d).outerBoundary (A : Set (Fin d → ℤ))).indicator (H ((zd d).outerBoundary (A : Set (Fin d → ℤ)))) z
  have hmX : ∀ k, Measurable (X k) := measurable_pathCluster
  have key : ∀ z : Fin d → ℤ, μ⟦(fun ω => pathSite ω (n + 1)) ⁻¹' {z} | growthSigma X n⟧ =ᵐ[μ]
      fun ω => g z (X n ω) := by
    intro z
    set S := (fun ω : ℕ → ULift.{u} (Fin d → ℤ) => pathSite ω (n + 1)) ⁻¹' {z} with hS
    have hSm : MeasurableSet S := measurable_pathSite n (measurableSet_singleton z)
    have hfi : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hSm
    -- the conditional law given the proposals up to time `n` (`condExp_traj`)
    have hcond : μ[S.indicator fun _ => (1 : ℝ) | Filtration.piLE n] =ᵐ[μ]
        fun ω => ∫ y, S.indicator (fun _ => (1 : ℝ)) y
          ∂(Kernel.traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (attachKernel H) n (frestrictLe n ω)) :=
      Kernel.condExp_traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (κ := attachKernel H) (Nat.zero_le n)
        (x₀ := fun _ => ⟨0⟩) hfi
    -- the integral against `traj` from time `n` only sees the proposal at time `n + 1`, of law `attachLaw H X_n`
    have hint : ∀ x : (i : Iic n) → ULift.{u} (Fin d → ℤ),
        ∫ y, S.indicator (fun _ => (1 : ℝ)) y
            ∂(Kernel.traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (attachKernel H) n x) =
          g z (pathCluster (extendIic n x) n) := by
      intro x
      have hfm : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hSm
      rw [Kernel.integral_traj x hfm.aestronglyMeasurable]
      set T := {v : ULift.{u} (Fin d → ℤ) | addedSite (pathCluster (extendIic n x) n) v.down = z} with hT
      have hTm : MeasurableSet T := MeasurableSet.of_discrete
      have heq : (fun y => S.indicator (fun _ => (1 : ℝ)) (Function.updateFinset y (Iic n) x)) =
          fun y => T.indicator (fun _ => (1 : ℝ)) (y (n + 1)) := by
        funext y
        have h1 : pathCluster (Function.updateFinset y (Iic n) x) n = pathCluster (extendIic n x) n :=
          pathCluster_congr fun k hk => by simp [Function.updateFinset, extendIic, hk]
        have h2 : Function.updateFinset y (Iic n) x (n + 1) = y (n + 1) := by simp [Function.updateFinset]
        simp only [hS, hT, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_setOf_eq, pathSite, h1, h2]
      have hmap : ∫ v, T.indicator (fun _ => (1 : ℝ)) v
            ∂((Kernel.traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (attachKernel H) n x).map fun y => y (n + 1)) =
          ∫ y, T.indicator (fun _ => (1 : ℝ)) (y (n + 1))
            ∂(Kernel.traj (X := fun _ => ULift.{u} (Fin d → ℤ)) (attachKernel H) n x) :=
        integral_map (measurable_pi_apply (n + 1)).aemeasurable
          (measurable_const.indicator hTm).aestronglyMeasurable
      rw [heq, ← hmap, ← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self,
        attachKernel_apply,
        integral_indicator_const _ hTm, smul_eq_mul, mul_one, measureReal_def, attachLaw_addedSite,
        ENNReal.toReal_ofReal (hH.nonneg hd ⟨0, zero_mem_pathCluster _ n⟩ z)]
    have hcond' : μ[S.indicator fun _ => (1 : ℝ) | Filtration.piLE n] =ᵐ[μ] fun ω => g z (X n ω) := by
      filter_upwards [hcond] with ω hω
      rw [hω, hint, ← pathCluster_eq_frestrictLe le_rfl]
    -- the tower property down to `𝓕_n`, where `g z (X n)` is measurable
    have hle := growthSigma_le_piLE.{u} (d := d) n
    have hpi : Filtration.piLE (X := fun _ => ULift.{u} (Fin d → ℤ)) n ≤ MeasurableSpace.pi :=
      Filtration.le _ n
    have hgm : StronglyMeasurable[growthSigma X n] fun ω => g z (X n ω) :=
      ((measurable_of_countable (g z)).comp (measurable_growthSigma X le_rfl)).stronglyMeasurable
    have hgi : Integrable (fun ω => g z (X n ω)) μ := integrable_condExp.congr hcond'
    exact (condExp_condExp_of_le hle hpi).symm.trans ((condExp_congr_ae hcond').trans
      (condExp_of_stronglyMeasurable (growthSigma_le hmX n) hgm hgi).eventuallyEq)
  filter_upwards [ae_all_iff.2 key] with ω hω z hz
  rw [hω z]
  exact Set.indicator_of_mem hz _

/-- `d.external-dla` (lines 132-145), existence (FILL, by the Ionescu-Tulcea theorem): for `d ≥ 1` and a harmonic
measure `H` that is a probability measure on every finite nonempty set, an external DLA process driven by `H` exists,
on a probability space in any universe. -/
theorem exists_isExternalDLA (hd : 1 ≤ d) {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hH : IsHarmonicMeasureLaw H) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
      (Z : ℕ → Ω → Fin d → ℤ), IsExternalDLA H μ X Z :=
  ⟨ℕ → ULift.{u} (Fin d → ℤ), inferInstance, dlaMeasure hH hd, _, _, isExternalDLA_dlaMeasure hH hd⟩

end Construction

/-- In the plane, `ℋ_K` is a probability measure on every finite nonempty `K`: `l.external-harmonic-measure-exists` (a)
(`chapter-discrete-potential-theory.tex` lines 2469-2475), library form
`ExternalHarmonicMeasure.external_harmonic_measure_exists`. -/
theorem isHarmonicMeasureLaw_extHarmonicMeasure : IsHarmonicMeasureLaw (d := 2) extHarmonicMeasure := fun K hK =>
  ⟨(ExternalHarmonicMeasure.external_harmonic_measure_exists K hK).1.2.1,
    (ExternalHarmonicMeasure.external_harmonic_measure_exists K hK).1.2.2.1⟩

/-- `d.external-dla` (lines 132-145), existence in the plane: external DLA on `ℤ²` exists, on a probability space in
any universe (the first conjunct of `d_external_dla`). -/
theorem exists_isExternalDLA_plane :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
      (Z : ℕ → Ω → Fin 2 → ℤ), IsExternalDLA extHarmonicMeasure μ X Z :=
  exists_isExternalDLA (by norm_num) isHarmonicMeasureLaw_extHarmonicMeasure

/-! ### Uniqueness of the finite-dimensional laws (FILL) -/

section Uniqueness

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
  {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)} {Z : ℕ → Ω → Fin d → ℤ}
  {μ' : Measure Ω'} {X' : ℕ → Ω' → Finset (Fin d → ℤ)} {Z' : ℕ → Ω' → Fin d → ℤ}

/-- One step of the law: for an event `F ∈ 𝓕_n` on which `X_n = A`, and `z ∈ ∂A`,
`P(F ∩ {Z_{n+1} = z}) = H_A(z) P(F)`, the conditional law clause (lines 139-142) integrated over `F`. -/
theorem IsExternalDLA.measureReal_inter_site (h : IsExternalDLA H μ X Z) (n : ℕ) {A : Finset (Fin d → ℤ)}
    {F : Set Ω} (hF : MeasurableSet[growthSigma X n] F) (hFA : ∀ ω ∈ F, X n ω = A) {z : Fin d → ℤ}
    (hz : z ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))) :
    μ.real (F ∩ Z (n + 1) ⁻¹' {z}) = H ((zd d).outerBoundary (A : Set (Fin d → ℤ))) z * μ.real F := by
  haveI := h.isProbabilityMeasure
  have hm := growthSigma_le h.measurable_X n
  have hS : MeasurableSet (Z (n + 1) ⁻¹' {z}) := h.measurable_Z n (measurableSet_singleton z)
  have hint : Integrable ((Z (n + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  calc μ.real (F ∩ Z (n + 1) ⁻¹' {z})
      = ∫ ω in F, (Z (n + 1) ⁻¹' {z}).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_restrict_apply hS, Set.inter_comm]
    _ = ∫ ω in F, (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω ∂μ := (setIntegral_condExp hm hint hF).symm
    _ = ∫ _ in F, H ((zd d).outerBoundary (A : Set (Fin d → ℤ))) z ∂μ := by
        refine setIntegral_congr_ae (hm F hF) ?_
        filter_upwards [h.condProb_eq n] with ω hω hωF
        rw [hω z (by rw [hFA ω hωF]; exact hz), hFA ω hωF]
    _ = H ((zd d).outerBoundary (A : Set (Fin d → ℤ))) z * μ.real F := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

omit [MeasurableSpace Ω] in
/-- The event `{X_0 = a_0, …, X_n = a_n}` is in `𝓕_n`. -/
theorem measurableSet_fdd (X : ℕ → Ω → Finset (Fin d → ℤ)) (n : ℕ) (a : Fin (n + 1) → Finset (Fin d → ℤ)) :
    MeasurableSet[growthSigma X n] {ω | ∀ k : Fin (n + 1), X k ω = a k} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun k =>
    measurable_growthSigma X (Nat.lt_succ_iff.1 k.isLt) (measurableSet_singleton (a k))

omit [MeasurableSpace Ω] in
/-- `{X_0 = a_0, …, X_{n+1} = a_{n+1}} = {X_0 = a_0, …, X_n = a_n} ∩ {X_{n+1} = a_{n+1}}`. -/
theorem setOf_fdd_succ (X : ℕ → Ω → Finset (Fin d → ℤ)) (n : ℕ) (a : Fin (n + 2) → Finset (Fin d → ℤ)) :
    {ω | ∀ k : Fin (n + 2), X k ω = a k} =
      {ω | ∀ k : Fin (n + 1), X k ω = a k.castSucc} ∩ {ω | X (n + 1) ω = a (Fin.last (n + 1))} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]

open scoped Classical in
/-- The transition probability of external DLA from `A` to `B`: `H_A(z) = ℋ_{∂A}(z)` if `B = A ∪ {z}` with `z ∈ ∂A`
(the conditional law of lines 139-142), and `0` otherwise. -/
noncomputable def transitionProb (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (A B : Finset (Fin d → ℤ)) : ℝ :=
  if h : ∃ z ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ)), B = insert z A then
    H ((zd d).outerBoundary (A : Set (Fin d → ℤ))) h.choose
  else 0

/-- The finite-dimensional laws of external DLA satisfy
`P{X_0 = a_0, …, X_{n+1} = a_{n+1}} = p(a_n, a_{n+1}) P{X_0 = a_0, …, X_n = a_n}` with `p = transitionProb H`. -/
theorem IsExternalDLA.measureReal_fdd_succ (h : IsExternalDLA H μ X Z) (n : ℕ)
    (a : Fin (n + 2) → Finset (Fin d → ℤ)) :
    μ.real {ω | ∀ k : Fin (n + 2), X k ω = a k} =
      transitionProb H (a (Fin.last n).castSucc) (a (Fin.last (n + 1))) *
        μ.real {ω | ∀ k : Fin (n + 1), X k ω = a k.castSucc} := by
  have hFA : ∀ ω ∈ {ω | ∀ k : Fin (n + 1), X k ω = a k.castSucc}, X n ω = a (Fin.last n).castSucc :=
    fun ω hω => by
      have := hω (Fin.last n)
      simpa only [Fin.val_castSucc, Fin.val_last] using this
  rw [setOf_fdd_succ X n a]
  unfold transitionProb
  split_ifs with hB
  · obtain ⟨hz, hBz⟩ := hB.choose_spec
    generalize hB.choose = z at hz hBz ⊢
    rw [← IsExternalDLA.measureReal_inter_site h n (measurableSet_fdd X n _) hFA hz]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_right fun hω => ?_
    have hZ := h.Z_mem_outerBoundary n ω
    rw [hFA ω hω] at hZ
    rw [h.X_succ, hFA ω hω, hBz]
    exact Finset.insert_inj hZ.1
  · rw [zero_mul]
    convert measureReal_empty (μ := μ)
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hω hXB
    have hA := hFA ω hω
    refine hB ⟨Z (n + 1) ω, ?_, ?_⟩
    · rw [← hA]
      exact h.Z_mem_outerBoundary n ω
    · rw [← hXB, h.X_succ, hA]

/-- Any two external DLA processes give the same probabilities to the events `{X_0 = a_0, …, X_n = a_n}`. -/
theorem IsExternalDLA.measureReal_fdd_eq (h : IsExternalDLA H μ X Z) (h' : IsExternalDLA H μ' X' Z') :
    ∀ (n : ℕ) (a : Fin (n + 1) → Finset (Fin d → ℤ)),
      μ.real {ω | ∀ k : Fin (n + 1), X k ω = a k} = μ'.real {ω | ∀ k : Fin (n + 1), X' k ω = a k}
  | 0, a => by
    haveI := h.isProbabilityMeasure
    haveI := h'.isProbabilityMeasure
    have e1 : {ω | ∀ k : Fin 1, X k ω = a k} = {_ω | {0} = a 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Fin.forall_fin_one, Fin.val_zero, h.X_zero]
    have e2 : {ω | ∀ k : Fin 1, X' k ω = a k} = {_ω | {0} = a 0} := by
      ext ω
      simp only [Set.mem_setOf_eq, Fin.forall_fin_one, Fin.val_zero, h'.X_zero]
    rw [e1, e2]
    by_cases ha : {0} = a 0
    · simp only [ha, Set.setOf_true, probReal_univ]
    · simp only [ha, Set.setOf_false, measureReal_empty]
  | n + 1, a => by
    rw [IsExternalDLA.measureReal_fdd_succ h n a, IsExternalDLA.measureReal_fdd_succ h' n a,
      IsExternalDLA.measureReal_fdd_eq h h' n]

/-- `d.external-dla` (lines 132-145), uniqueness (FILL): any two external DLA processes driven by the same `H`, on any
probability spaces, have the same finite-dimensional laws, the joint laws of `(X_0, …, X_n)` (the second conjunct of
`d_external_dla`). -/
theorem IsExternalDLA.map_fdd_eq (h : IsExternalDLA H μ X Z) (h' : IsExternalDLA H μ' X' Z') (n : ℕ) :
    μ.map (fun ω (k : Fin (n + 1)) => X k ω) = μ'.map (fun ω (k : Fin (n + 1)) => X' k ω) := by
  haveI := h.isProbabilityMeasure
  haveI := h'.isProbabilityMeasure
  have hV : Measurable fun ω (k : Fin (n + 1)) => X k ω := measurable_pi_lambda _ fun k => h.measurable_X k
  have hV' : Measurable fun ω (k : Fin (n + 1)) => X' k ω := measurable_pi_lambda _ fun k => h'.measurable_X k
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply hV (measurableSet_singleton a), Measure.map_apply hV' (measurableSet_singleton a)]
  have e1 : (fun ω (k : Fin (n + 1)) => X k ω) ⁻¹' {a} = {ω | ∀ k : Fin (n + 1), X k ω = a k} := by
    ext ω
    simp [funext_iff]
  have e2 : (fun ω (k : Fin (n + 1)) => X' k ω) ⁻¹' {a} = {ω | ∀ k : Fin (n + 1), X' k ω = a k} := by
    ext ω
    simp [funext_iff]
  have := IsExternalDLA.measureReal_fdd_eq h h' n a
  rwa [e1, e2, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]

end Uniqueness

/-- `d.external-dla` (lines 132-145), read as in the file header, in the form of the statement
`Statement.d_external_dla` (stated here with its exact body, as the library does not import the book layer): external
DLA on `ℤ²` exists, and any two external DLA processes on probability spaces in `Type u` have the same
finite-dimensional laws. FILL (the book defines the process by its transition law and does not construct it). -/
theorem external_dla_exists_unique :
    (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
        (Z : ℕ → Ω → Fin 2 → ℤ), IsExternalDLA extHarmonicMeasure μ X Z) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
        (Z : ℕ → Ω → Fin 2 → ℤ) (Ω' : Type u) [MeasurableSpace Ω'] (μ' : Measure Ω')
        (X' : ℕ → Ω' → Finset (Fin 2 → ℤ)) (Z' : ℕ → Ω' → Fin 2 → ℤ),
        IsExternalDLA extHarmonicMeasure μ X Z → IsExternalDLA extHarmonicMeasure μ' X' Z' → ∀ n : ℕ,
          μ.map (fun ω (k : Fin (n + 1)) => X k ω) = μ'.map (fun ω (k : Fin (n + 1)) => X' k ω) :=
  ⟨exists_isExternalDLA_plane, fun _ _ _ _ _ _ _ _ _ _ h h' n => IsExternalDLA.map_fdd_eq h h' n⟩

end LaplacianGrowth.ExternalDLA
