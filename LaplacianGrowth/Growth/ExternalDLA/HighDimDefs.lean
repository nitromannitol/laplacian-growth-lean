import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Rotor.LatticeRecurrence
import LaplacianGrowth.Walk.HitTime
import Mathlib.Probability.Process.Stopping

/-!
# External DLA in dimension `d ≥ 3`: definitions (`chapter-external-dla.tex`, book pin `65beea4`)

The notions used by the statements of the starred section `s.external-dla-highdim` (lines 669-1224,
`LaplacianGrowth/Book/Statements/ExternalDLAHighDim.lean`), with sanity lemmas. Line numbers are lines of
`chapter-external-dla.tex` at `65beea4`. The growth process, `𝓕_n`, `IsExternalDLA`, `rad` and `diam` are those of
`LaplacianGrowth/Growth/ExternalDLA/Defs.lean`, used unchanged.

* `Digraph.returnTime`: the return time `τ_E^+ = inf {n ≥ 1 : X_n ∈ E}` (line 674).
* `zdHitFiniteProb`: `P_y{τ_K < ∞}` (line 731), `τ_K` the hitting time `Digraph.hitTime` (line 673).
* `zdEsc`, `zdCap`: the escape probability `esc_K(x) = P_x{τ_K^+ = ∞}`, `0` off `K`, and the capacity
  `cap(K) = ∑_{x ∈ K} esc_K(x)` (lines 716-719).
* `zdHarmonicMeasureInf`: the harmonic measure from infinity `ℋ_K(x)`, "the limit in part (b)" of `p.hd-harmonic`
  (lines 737 and 785-786). External DLA on `ℤ^d` (line 787) is `IsExternalDLA (zdHarmonicMeasureInf d)`.
* `maxNormTime`: `T_r`, the first time at which the cluster contains a site of maximum norm `r` (lines 872-874); the
  maximum norm `|x|_∞` is the library's `Digraph.supNormZ`.
* `IsZdSkeleton`, `zdSkeleton`, `skeletonPotential`: the sites `x_0, …, x_r` of `𝒳_{T_r}` chosen by a fixed rule, and
  the potential `Ψ_m` (lines 921-933).
* `IsGrowthProcess.filtration`, `IsGrowthProcess.isStoppingTime_maxNormTime`: `(𝓕_n)` as a Mathlib filtration and `T_r`
  as a stopping time, so that `𝓕_{T_r}` (line 951) is Mathlib's `IsStoppingTime.measurableSpace`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth

variable {d : ℕ}

/-! ### Return time, escape probability, capacity, harmonic measure from infinity -/

namespace Digraph

/-- The return time `τ_E^+ = inf {n ≥ 1 : p n ∈ E}` of a path `p` (line 674), `⊤` if the path never returns to `E`:
one plus the hitting time of `E` by the shifted path `n ↦ p (n + 1)`. -/
noncomputable def returnTime {V : Type*} (E : Set V) (p : ℕ → V) : ℕ∞ := hitTime E (fun n => p (n + 1)) + 1

/-- Sanity: the return time is at most every time `n ≥ 1` at which the path is in `E`. -/
theorem returnTime_le_of_mem {V : Type*} {E : Set V} {p : ℕ → V} {n : ℕ} (hn : 1 ≤ n) (h : p n ∈ E) :
    returnTime E p ≤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : hitTime E (fun n => p (n + 1)) ≤ k := hitT_le_of_mem E _ k h
  unfold returnTime
  push_cast
  exact add_le_add hk le_rfl

/-- Sanity: the return time is infinite exactly when the path is outside `E` at every time `n ≥ 1`. -/
theorem returnTime_eq_top_iff {V : Type*} {E : Set V} {p : ℕ → V} :
    returnTime E p = ⊤ ↔ ∀ n, 1 ≤ n → p n ∉ E := by
  unfold returnTime
  rw [ENat.add_eq_top, or_iff_left ENat.one_ne_top]
  constructor
  · intro h n hn hmem
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk := hitT_le_of_mem E (fun n => p (n + 1)) k hmem
    rw [h, top_le_iff] at hk
    exact ENat.coe_ne_top k hk
  · intro h
    by_contra hne
    obtain ⟨j, hj, -⟩ := hitT_attain E (fun n => p (n + 1)) hne
    exact h (j + 1) (by omega) hj

end Digraph

/-- The hitting probability `P_y{τ_K < ∞}` of simple random walk on `ℤ^d` from `y` (line 731), `τ_K` the hitting time
of `eq:hitting-time-def` (line 673), which is `Digraph.hitTime`. -/
noncomputable def zdHitFiniteProb (d : ℕ) (K : Set (Fin d → ℤ)) (y : Fin d → ℤ) : ℝ :=
  (driverLaw {ω | Digraph.hitTime K ((zd d).walkPath y ω) ≠ ⊤}).toReal

/-- Sanity: a walk started in `K` hits `K` (at time `0`), so `P_y{τ_K < ∞} = 1` for `y ∈ K` (used at line 750). -/
theorem zdHitFiniteProb_of_mem {K : Set (Fin d → ℤ)} {y : Fin d → ℤ} (hy : y ∈ K) : zdHitFiniteProb d K y = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h : {ω | Digraph.hitTime K ((zd d).walkPath y ω) ≠ ⊤} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [Digraph.hitTime_of_mem K _ (show (zd d).walkPath y ω 0 ∈ K from hy)]
    simp
  rw [zdHitFiniteProb, h, measure_univ, ENNReal.toReal_one]

/-- The escape probability `esc_K(x) = P_x{τ_K^+ = ∞}` of a site `x ∈ K` (lines 716-717), set to `0` for `x ∉ K`
(line 719), for simple random walk on `ℤ^d`. -/
noncomputable def zdEsc (d : ℕ) (K : Set (Fin d → ℤ)) : (Fin d → ℤ) → ℝ :=
  K.indicator fun x => (driverLaw {ω | Digraph.returnTime K ((zd d).walkPath x ω) = ⊤}).toReal

/-- Sanity: on `K`, `esc_K(x)` is the probability of never returning to `K`. -/
theorem zdEsc_of_mem {K : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ K) :
    zdEsc d K x = (driverLaw {ω | Digraph.returnTime K ((zd d).walkPath x ω) = ⊤}).toReal :=
  Set.indicator_of_mem hx _

/-- Sanity: `esc_K(x) = 0` for `x ∉ K` (line 719). -/
theorem zdEsc_of_notMem {K : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∉ K) : zdEsc d K x = 0 :=
  Set.indicator_of_notMem hx _

/-- Sanity: `0 ≤ esc_K(x)`. -/
theorem zdEsc_nonneg (K : Set (Fin d → ℤ)) (x : Fin d → ℤ) : 0 ≤ zdEsc d K x :=
  Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x

/-- Sanity: `esc_K(x) ≤ 1` (used at line 941). -/
theorem zdEsc_le_one (K : Set (Fin d → ℤ)) (x : Fin d → ℤ) : zdEsc d K x ≤ 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Set.indicator_le' (g := fun _ => (1 : ℝ)) (fun y _ => ?_) (fun _ _ => zero_le_one) x
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- The capacity `cap(K) = ∑_{x ∈ K} esc_K(x)` of a finite set `K ⊂ ℤ^d` (line 718), a `finsum` over `K` (the value at
an infinite set, where the book leaves `cap` undefined, is `finsum`'s junk value). -/
noncomputable def zdCap (d : ℕ) (K : Set (Fin d → ℤ)) : ℝ := ∑ᶠ x ∈ K, zdEsc d K x

/-- Sanity: for a finite set given as a `Finset`, `cap(K)` is the finite sum `∑_{x ∈ K} esc_K(x)`. -/
theorem zdCap_coe_finset (K : Finset (Fin d → ℤ)) :
    zdCap d (K : Set (Fin d → ℤ)) = ∑ x ∈ K, zdEsc d (K : Set (Fin d → ℤ)) x :=
  finsum_mem_coe_finset _ _

/-- Sanity: `0 ≤ cap(K)`. -/
theorem zdCap_nonneg (K : Set (Fin d → ℤ)) : 0 ≤ zdCap d K :=
  finsum_nonneg fun x => finsum_nonneg fun _ => zdEsc_nonneg K x

/-- The harmonic measure of `K` from infinity in `ℤ^d`, `ℋ_K(x) = lim_{|y|→∞} P_y{X_{τ_K} = x | τ_K < ∞}`: "the limit
`ℋ_K(x)` in part (b)" of `p.hd-harmonic` (lines 737 and 785-786). The conditional probability is
`P_y{τ_K < ∞, X_{τ_K} = x} / P_y{τ_K < ∞}` (`zdHitProb` over `zdHitFiniteProb`); `|y| → ∞` is the cofinite filter of
`ℤ^d`, as in `extHarmonicMeasure`; `limUnder` is a junk value where the limit does not exist (its existence for finite
nonempty `K` and `d ≥ 3` is `p.hd-harmonic`(b)). `H_A(z) = ℋ_{∂A}(z)` (line 787) is
`zdHarmonicMeasureInf d ((zd d).outerBoundary A) z`, and external DLA on `ℤ^d` (line 787) is
`IsExternalDLA (zdHarmonicMeasureInf d)`. -/
noncomputable def zdHarmonicMeasureInf (d : ℕ) (K : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ :=
  limUnder cofinite fun y => zdHitProb d K y x / zdHitFiniteProb d K y

/-- Sanity: a walk first enters `K` at a site of `K`, so `P_y{X_{τ_K} = x, τ_K < ∞} = 0` for `x ∉ K`. -/
theorem zdHitProb_of_notMem {K : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∉ K) (y : Fin d → ℤ) :
    zdHitProb d K y x = 0 := by
  have h : {ω | Digraph.hitTime K ((zd d).walkPath y ω) ≠ ⊤ ∧
      (zd d).walkPath y ω (Digraph.hitTime K ((zd d).walkPath y ω)).toNat = x} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hne heq
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain K _ hne
    rw [hjeq, ENat.toNat_coe] at heq
    exact hx (heq ▸ hj)
  rw [zdHitProb, h, measure_empty, ENNReal.toReal_zero]

/-- Sanity: `ℋ_K(x) = 0` for `x ∉ K` (in every dimension `d ≥ 1`, where `|y| → ∞` is a proper filter). -/
theorem zdHarmonicMeasureInf_of_notMem (hd : 1 ≤ d) {K : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∉ K) :
    zdHarmonicMeasureInf d K x = 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h : (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) = fun _ => 0 := by
    funext y
    rw [zdHitProb_of_notMem hx y, zero_div]
  rw [zdHarmonicMeasureInf, h]
  exact tendsto_const_nhds.limUnder_eq

/-! ### The times `T_r`, the skeleton and the potential `Ψ` -/

/-- `T_r`, the first time `n` at which the cluster `𝒳_n` contains a site of maximum norm `r` (lines 873-874), for a
sequence of finite sets `X`; `|x|_∞ = max_i |x_i|` (line 873) is `Digraph.supNormZ`. It is the hitting time, in
`ℕ∞`, of the sets containing a site of maximum norm `r` by the sequence `X`, so `⊤` if there is none (for a growth
process `T_r` is finite, line 877). -/
noncomputable def maxNormTime (X : ℕ → Finset (Fin d → ℤ)) (r : ℕ) : ℕ∞ :=
  Digraph.hitTime {A | ∃ x ∈ A, Digraph.supNormZ x = r} X

/-- Sanity: `T_r ≤ n` when `𝒳_n` contains a site of maximum norm `r`. -/
theorem maxNormTime_le {X : ℕ → Finset (Fin d → ℤ)} {r n : ℕ} (h : ∃ x ∈ X n, Digraph.supNormZ x = r) :
    maxNormTime X r ≤ n :=
  Digraph.hitT_le_of_mem _ X n h

/-- Sanity: when `T_r` is finite, `𝒳_{T_r}` contains a site of maximum norm `r`, and no earlier cluster does. -/
theorem exists_supNormZ_eq_maxNormTime {X : ℕ → Finset (Fin d → ℤ)} {r : ℕ} (h : maxNormTime X r ≠ ⊤) :
    (∃ x ∈ X (maxNormTime X r).toNat, Digraph.supNormZ x = r) ∧
      ∀ n < (maxNormTime X r).toNat, ∀ x ∈ X n, Digraph.supNormZ x ≠ r := by
  obtain ⟨j, -, hj⟩ := Digraph.hitT_attain {A | ∃ x ∈ A, Digraph.supNormZ x = r} X h
  have h' := (Digraph.hitT_eq_nat_iff _ X j).1 hj
  rw [maxNormTime, hj, ENat.toNat_coe]
  exact ⟨h'.1, fun n hn x hx hxr => h'.2 n hn ⟨x, hx, hxr⟩⟩

/-- Sites `x_0, …, x_r ∈ A` with `(x_i)_k = ±i` for one coordinate `k` and one sign (lines 923-924): `x i ∈ A` and
`x i k = s * i` for `0 ≤ i ≤ r`, with `s = 1` or `s = -1`. Only the values `x 0, …, x r` matter. -/
def IsZdSkeleton (A : Set (Fin d → ℤ)) (r : ℕ) (x : ℕ → Fin d → ℤ) : Prop :=
  (∀ i ≤ r, x i ∈ A) ∧ ∃ k : Fin d, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i ≤ r, x i k = s * i

/-- The sites `x_0, …, x_r` of `A = 𝒳_{T_r}` "chosen by a fixed rule, so that they are determined by `𝒳_{T_r}`"
(lines 924-926): the fixed rule is `Classical.epsilon`, which picks sites as in `IsZdSkeleton` whenever such sites
exist (for `A = 𝒳_{T_r}` they exist, lines 921-924), and a junk value otherwise. -/
noncomputable def zdSkeleton (A : Set (Fin d → ℤ)) (r : ℕ) : ℕ → Fin d → ℤ :=
  Classical.epsilon (IsZdSkeleton A r)

/-- Sanity: if `A` has sites as in `IsZdSkeleton`, the fixed rule picks such sites. -/
theorem zdSkeleton_spec {A : Set (Fin d → ℤ)} {r : ℕ} (h : ∃ x, IsZdSkeleton A r x) :
    IsZdSkeleton A r (zdSkeleton A r) :=
  Classical.epsilon_spec h

/-- `Ψ_m = 2d ∑_{i=0}^r ∑_{y ∈ 𝒳_m ∖ 𝒳_{T_r}} 𝒢(x_i - y)`, the potential at the sites `x_0, …, x_r` of `𝒳_{T_r}` of the
sites added after time `T_r` (lines 927-933), for a sequence of finite sets `X`; `𝒢` is `zdGreen d`, the sites are
`zdSkeleton`, and `T_r` is read as the natural number `(maxNormTime X r).toNat` (junk `0` if `T_r = ⊤`, which does
not happen for a growth process). The book defines `Ψ_m` for `m ≥ T_r` and sets it to `0` for `m < T_r`
(lines 999-1000); for an increasing sequence the formula gives `0` there (`skeletonPotential_eq_zero`). -/
noncomputable def skeletonPotential (X : ℕ → Finset (Fin d → ℤ)) (r m : ℕ) : ℝ :=
  2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ X m \ X (maxNormTime X r).toNat,
    zdGreen d (zdSkeleton (X (maxNormTime X r).toNat : Set (Fin d → ℤ)) r i - y)

/-- Sanity: for an increasing sequence of sets, `Ψ_m = 0` for `m ≤ T_r` (the convention of lines 999-1000). -/
theorem skeletonPotential_eq_zero {X : ℕ → Finset (Fin d → ℤ)} (hX : Monotone X) {r m : ℕ}
    (hm : m ≤ (maxNormTime X r).toNat) : skeletonPotential X r m = 0 := by
  rw [skeletonPotential, Finset.sdiff_eq_empty_iff_subset.2 (hX hm)]
  simp

/-! ### `(𝓕_n)` as a filtration, `T_r` as a stopping time -/

section Growth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

namespace IsGrowthProcess

/-- Sanity: the clusters of a growth process increase. -/
theorem monotone_X (h : IsGrowthProcess μ X Z) (ω : Ω) : Monotone fun n => X n ω :=
  monotone_nat_of_le_succ fun n => by
    show X n ω ⊆ X (n + 1) ω
    rw [h.X_succ n ω]
    exact Finset.subset_insert _ _

/-- The σ-algebras `𝓕_n` generated by `𝒳_0, …, 𝒳_n` (lines 134 and 787) of a growth process, as a Mathlib
filtration. -/
noncomputable def filtration (h : IsGrowthProcess μ X Z) : Filtration ℕ (‹MeasurableSpace Ω›) where
  seq := growthSigma X
  mono' := growthSigma_mono X
  le' := growthSigma_le h.measurable_X

/-- `T_r` is a stopping time for `(𝓕_n)` (lines 876-878): `{T_r ≤ n}` is the event that one of `𝒳_0, …, 𝒳_n` contains a
site of maximum norm `r`. -/
theorem isStoppingTime_maxNormTime (h : IsGrowthProcess μ X Z) (r : ℕ) :
    IsStoppingTime h.filtration fun ω => maxNormTime (fun n => X n ω) r := by
  intro i
  show MeasurableSet[growthSigma X i] {ω | maxNormTime (fun n => X n ω) r ≤ (i : ℕ∞)}
  have hS : MeasurableSet {A : Finset (Fin d → ℤ) | ∃ x ∈ A, Digraph.supNormZ x = r} :=
    (Set.to_countable _).measurableSet
  have hset : {ω | maxNormTime (fun n => X n ω) r ≤ (i : ℕ∞)} =
      ⋃ k, ⋃ (_ : k ≤ i), X k ⁻¹' {A | ∃ x ∈ A, Digraph.supNormZ x = r} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · intro hle
      have hne : maxNormTime (fun n => X n ω) r ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top i) hle
      obtain ⟨j, hj, hjeq⟩ :=
        Digraph.hitT_attain {A | ∃ x ∈ A, Digraph.supNormZ x = r} (fun n => X n ω) hne
      refine ⟨j, ?_, hj⟩
      have : (j : ℕ∞) ≤ i := by rw [← hjeq]; exact hle
      exact_mod_cast this
    · rintro ⟨k, hk, hmem⟩
      exact (maxNormTime_le (X := fun n => X n ω) hmem).trans (by exact_mod_cast hk)
  rw [hset]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => measurable_growthSigma X hk hS

/-- Sanity (the event of `p.hd-skeleton-potential`, line 951, is an event): for a growth process,
`{Ψ_{T_{2r}} < a}` is measurable, so its conditional probability is not a junk value. -/
theorem measurableSet_skeletonPotential_lt (h : IsGrowthProcess μ X Z) (r : ℕ) (a : ℝ) :
    MeasurableSet {ω | skeletonPotential (fun n => X n ω) r (maxNormTime (fun n => X n ω) (2 * r)).toNat < a} := by
  have hΦ : Measurable fun ω (n : ℕ) => X n ω := measurable_pi_lambda _ h.measurable_X
  have hT : ∀ s : ℕ, Measurable fun ω => (maxNormTime (fun n => X n ω) s).toNat := fun s =>
    (measurable_of_countable ENat.toNat).comp
      ((Digraph.measurable_hitTime {A : Finset (Fin d → ℤ) | ∃ x ∈ A, Digraph.supNormZ x = s}).comp hΦ)
  have hXT : ∀ s : ℕ, Measurable fun ω => X (maxNormTime (fun n => X n ω) s).toNat ω := fun s =>
    (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => X p.2 p.1) fun n => h.measurable_X n).comp
      (measurable_id.prodMk (hT s))
  let g : Finset (Fin d → ℤ) × Finset (Fin d → ℤ) → ℝ := fun p =>
    2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ p.2 \ p.1, zdGreen d (zdSkeleton (p.1 : Set (Fin d → ℤ)) r i - y)
  have hg : Measurable fun ω => g (X (maxNormTime (fun n => X n ω) r).toNat ω,
      X (maxNormTime (fun n => X n ω) (2 * r)).toNat ω) :=
    (measurable_of_countable g).comp ((hXT r).prodMk (hXT (2 * r)))
  exact measurableSet_lt hg measurable_const

end IsGrowthProcess

end Growth

/-! ### A finite connected set with two sites -/

/-- Sanity (the hypotheses of `p.hd-capacity-diameter`, lines 818-819, can hold): `{0, 𝐞_1}` is a connected set of
two sites of `ℤ^d`, `d ≥ 1`. -/
theorem isZdConnected_zero_single (hd : 1 ≤ d) :
    IsZdConnected (({0, Pi.single ⟨0, hd⟩ 1} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ∧
      ({0, Pi.single ⟨0, hd⟩ 1} : Finset (Fin d → ℤ)).card = 2 := by
  have hadj : (zd d).Adj 0 (Pi.single ⟨0, hd⟩ 1) := by
    rw [zd_adj_iff]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hne : (0 : Fin d → ℤ) ≠ Pi.single ⟨0, hd⟩ 1 := by
    intro h
    have := congrFun h ⟨0, hd⟩
    simp at this
  refine ⟨?_, Finset.card_pair hne⟩
  have h := (isZdConnected_singleton (0 : Fin d → ℤ)).insert (Set.mem_singleton 0) hadj
  rw [Finset.coe_pair, Set.pair_comm]
  exact h

end LaplacianGrowth
