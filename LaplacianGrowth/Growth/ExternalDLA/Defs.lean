import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Sandpile.GrowthInfinite
import Mathlib.Probability.Notation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# External DLA in the plane: definitions (`chapter-external-dla.tex`, book pin `65beea4`)

The notions used by the frozen statements of the two-dimensional part of the chapter (lines 1-668,
`LaplacianGrowth/Book/Statements/ExternalDLA.lean`), with sanity lemmas. Line numbers are lines of
`chapter-external-dla.tex` at `65beea4`.

* `zdRad`, `zdDiam`: the radius `rad(A)` (line 130) and the diameter `diam(K)` (line 268) of a finite set of sites.
* `IsZdConnected`: a connected set of sites (used at lines 458-460 and 474-475: a connected set contains a
  nearest-neighbour path between any two of its sites), through the induced subgraph of `zdGraph d`.
* `horizontalSegment n`: the segment `𝒥_n = {0, 𝐞_1, …, (n-1)𝐞_1}` of `p.horizontal-beurling-sharpness` (line 496).
* `growthSigma`, `IsGrowthProcess`, `HasAttachmentBound`: the σ-algebras `𝓕_n`, the nearest-neighbour growth processes
  and the hypothesis of `p.dla-diameter-from-boundary-bound` (lines 153-165).
* `IsExternalDLA H`: `d.external-dla` (lines 132-145) on `ℤ^d`, as a property of a process on an arbitrary probability
  space, for a harmonic measure from infinity `H` (`extHarmonicMeasure` in the plane; the `d ≥ 3` one, lines 785-786, is
  defined with the `d ≥ 3` statements, which reuse `growthSigma`, `IsGrowthProcess` and `IsExternalDLA`).
* `DLAAttachmentBound C`: the bound `eq:dla-attachment-bound` (lines 613-627) with the constant `C`, a library statement
  (derived in the text, not a frozen label).

The conditional probability `P{Z_{n+1} = z | 𝓕_n}` is Mathlib's `μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧`, the
conditional expectation of the indicator, defined up to a null set; so the clauses that use it hold almost surely.
-/

open MeasureTheory
open scoped NNReal ProbabilityTheory

namespace LaplacianGrowth

variable {d : ℕ}

/-! ### Radius, diameter, connected sets -/

/-- The radius `rad(A) = max {|u| : u ∈ A}` of a finite nonempty set of sites (line 130). The value at the empty set,
where the book leaves `rad` undefined, is `0`. -/
noncomputable def zdRad (A : Finset (Fin d → ℤ)) : ℝ :=
  ((A.sup fun u => (zdNorm u).toNNReal : ℝ≥0) : ℝ)

/-- Sanity: every site of `A` has norm at most `rad(A)`. -/
theorem zdNorm_le_zdRad {A : Finset (Fin d → ℤ)} {u : Fin d → ℤ} (hu : u ∈ A) : zdNorm u ≤ zdRad A := by
  have h : (zdNorm u).toNNReal ≤ A.sup fun u => (zdNorm u).toNNReal :=
    Finset.le_sup (f := fun u => (zdNorm u).toNNReal) hu
  calc zdNorm u = ((zdNorm u).toNNReal : ℝ) := (Real.coe_toNNReal _ (Real.sqrt_nonneg _)).symm
    _ ≤ zdRad A := by unfold zdRad; exact_mod_cast h

/-- Sanity: the maximum in `rad(A)` is attained. -/
theorem exists_zdNorm_eq_zdRad {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) : ∃ u ∈ A, zdNorm u = zdRad A := by
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_sup A hA fun u => (zdNorm u).toNNReal
  exact ⟨u, hu, by unfold zdRad; rw [h, Real.coe_toNNReal (zdNorm u) (Real.sqrt_nonneg _)]⟩

/-- The diameter `diam(K) = max {|y - z| : y, z ∈ K}` of a finite nonempty set of sites (line 268). The value at the
empty set is `0`. -/
noncomputable def zdDiam (K : Finset (Fin d → ℤ)) : ℝ :=
  (((K ×ˢ K).sup fun p => (zdNorm (p.1 - p.2)).toNNReal : ℝ≥0) : ℝ)

/-- Sanity: any two sites of `K` are at distance at most `diam(K)`. -/
theorem zdNorm_sub_le_zdDiam {K : Finset (Fin d → ℤ)} {y z : Fin d → ℤ} (hy : y ∈ K) (hz : z ∈ K) :
    zdNorm (y - z) ≤ zdDiam K := by
  have h := Finset.le_sup (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) => (zdNorm (p.1 - p.2)).toNNReal)
    (b := (y, z)) (Finset.mem_product.2 ⟨hy, hz⟩)
  unfold zdDiam
  rw [← Real.coe_toNNReal (zdNorm (y - z)) (Real.sqrt_nonneg _)]
  exact NNReal.coe_le_coe.2 h

/-- Sanity: the maximum in `diam(K)` is attained. -/
theorem exists_zdNorm_sub_eq_zdDiam {K : Finset (Fin d → ℤ)} (hK : K.Nonempty) :
    ∃ y ∈ K, ∃ z ∈ K, zdNorm (y - z) = zdDiam K := by
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup (K ×ˢ K) (hK.product hK) fun p => (zdNorm (p.1 - p.2)).toNNReal
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  exact ⟨p.1, hp1, p.2, hp2, by unfold zdDiam; rw [h, Real.coe_toNNReal (zdNorm (p.1 - p.2)) (Real.sqrt_nonneg _)]⟩

/-- A set `K` of sites of `ℤ^d` is connected: the subgraph of `ℤ^d` induced on `K` is connected, that is, `K` is nonempty
and any two of its sites are joined by a nearest-neighbour path in `K` (the property used at lines 474-475). -/
def IsZdConnected (K : Set (Fin d → ℤ)) : Prop := ((zdGraph d).induce K).Connected

/-- Sanity: a single site is connected. -/
theorem isZdConnected_singleton (x : Fin d → ℤ) : IsZdConnected ({x} : Set (Fin d → ℤ)) := by
  unfold IsZdConnected
  rw [SimpleGraph.induce_singleton_eq_top]
  exact SimpleGraph.connected_top

/-- Sanity: adding a neighbour of a connected set keeps it connected. -/
theorem IsZdConnected.insert {K : Set (Fin d → ℤ)} (hK : IsZdConnected K) {x z : Fin d → ℤ} (hx : x ∈ K)
    (hxz : (zd d).Adj x z) : IsZdConnected (insert z K) := by
  have h := SimpleGraph.connected_induce_union (G := zdGraph d) (s := K) (t := {z}) hK.preconnected
    (isZdConnected_singleton z).preconnected hx rfl hxz
  rwa [Set.union_singleton] at h

/-- The horizontal segment `𝒥_n = {0, 𝐞_1, …, (n-1)𝐞_1} ⊂ ℤ²` of `p.horizontal-beurling-sharpness` (line 496). -/
def horizontalSegment (n : ℕ) : Finset (Fin 2 → ℤ) := (Finset.range n).image fun k : ℕ => ![(k : ℤ), 0]

/-- Sanity: the sites of `𝒥_n` are the `k 𝐞_1` with `0 ≤ k < n`. -/
theorem mem_horizontalSegment {n : ℕ} {x : Fin 2 → ℤ} : x ∈ horizontalSegment n ↔ ∃ k < n, ![(k : ℤ), 0] = x := by
  simp [horizontalSegment]

/-! ### Growth processes -/

section Growth

variable {Ω : Type*}

/-- The σ-algebra `𝓕_n` generated by `X_0, …, X_n` (lines 134 and 162). -/
@[reducible] noncomputable def growthSigma (X : ℕ → Ω → Finset (Fin d → ℤ)) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance

/-- Sanity: `𝓕_n` is a sub-σ-algebra when the `X_k` are random variables. -/
theorem growthSigma_le [m : MeasurableSpace Ω] {X : ℕ → Ω → Finset (Fin d → ℤ)} (hX : ∀ n, Measurable (X n))
    (n : ℕ) : growthSigma X n ≤ m :=
  iSup₂_le fun k _ => (hX k).comap_le

/-- Sanity: `𝓕_n` increases with `n`. -/
theorem growthSigma_mono (X : ℕ → Ω → Finset (Fin d → ℤ)) : Monotone (growthSigma X) := fun _ n hmn =>
  iSup₂_le fun k hk =>
    le_iSup₂ (f := fun k (_ : k ≤ n) => MeasurableSpace.comap (X k) inferInstance) k (hk.trans hmn)

/-- Sanity: `X_k` is `𝓕_n`-measurable for `k ≤ n`. -/
theorem measurable_growthSigma (X : ℕ → Ω → Finset (Fin d → ℤ)) {k n : ℕ} (hkn : k ≤ n) :
    Measurable[growthSigma X n] (X k) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun k (_ : k ≤ n) => MeasurableSpace.comap (X k) inferInstance) k hkn)

/-- A nearest-neighbour growth process in `ℤ^d` (lines 153-160): a probability measure `μ`, random finite sets `X_n` and
random sites `Z_{n+1}` (`n ≥ 0`) with `X_0 = {0}`, `Z_{n+1} ∈ ∂X_n` and `X_{n+1} = X_n ∪ {Z_{n+1}}`, `∂` the outer
boundary in `ℤ^d`. The identities hold for every outcome; `Z 0` is not used. -/
structure IsGrowthProcess [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
    (Z : ℕ → Ω → Fin d → ℤ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable_X : ∀ n, Measurable (X n)
  measurable_Z : ∀ n, Measurable (Z (n + 1))
  X_zero : ∀ ω, X 0 ω = {0}
  Z_mem_outerBoundary : ∀ n ω, Z (n + 1) ω ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))
  X_succ : ∀ n ω, X (n + 1) ω = insert (Z (n + 1) ω) (X n ω)

namespace IsGrowthProcess

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)} {Z : ℕ → Ω → Fin d → ℤ}

/-- Sanity: a growth process has `n + 1` sites at time `n` (the new site is never in the cluster). -/
theorem card (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) : (X n ω).card = n + 1 := by
  induction n with
  | zero => simp [h.X_zero]
  | succ n ih =>
    rw [h.X_succ, Finset.card_insert_of_notMem (h.Z_mem_outerBoundary n ω).1, ih]

/-- Sanity: the clusters of a growth process contain the origin. -/
theorem zero_mem (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) : (0 : Fin d → ℤ) ∈ X n ω := by
  induction n with
  | zero => simp [h.X_zero]
  | succ n ih => rw [h.X_succ]; exact Finset.mem_insert_of_mem ih

/-- Sanity: the clusters of a growth process are connected (each new site is adjacent to an earlier one,
lines 644-645). -/
theorem isZdConnected (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) : IsZdConnected (X n ω : Set (Fin d → ℤ)) := by
  induction n with
  | zero => rw [h.X_zero, Finset.coe_singleton]; exact isZdConnected_singleton 0
  | succ n ih =>
    obtain ⟨-, x, hx, hxz⟩ := h.Z_mem_outerBoundary n ω
    rw [h.X_succ, Finset.coe_insert]
    exact ih.insert hx hxz

end IsGrowthProcess

/-- The hypothesis of `p.dla-diameter-from-boundary-bound` (lines 162-165): for every `n ≥ 0` and every
`z ∈ ∂X_n`, `P{Z_{n+1} = z | 𝓕_n} ≤ J (1 + rad(X_n))^{-β}` (almost surely, the conditional probability being defined up
to a null set). -/
def HasAttachmentBound [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
    (Z : ℕ → Ω → Fin d → ℤ) (β J : ℝ) : Prop :=
  ∀ n, ∀ᵐ ω ∂μ, ∀ z ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)),
    (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω ≤ J * (1 + zdRad (X n ω)) ^ (-β)

/-! ### External DLA -/

/-- External DLA on `ℤ^d` (`d.external-dla`, lines 132-145; for `d ≥ 3`, line 787: the same process "with `ℤ^d`
in place of `ℤ²`"), driven by the harmonic measure from infinity `H`, where `H K z` stands for `ℋ_K(z)`: a growth process
(`X_0 = {0}`, `X_{n+1} = X_n ∪ {Z_{n+1}}`, `Z_{n+1} ∈ ∂X_n`) such that, for every `n ≥ 0` and every `z ∈ ∂X_n`,
`P{Z_{n+1} = z | 𝓕_n} = H_{X_n}(z) = ℋ_{∂X_n}(z)`. In the plane `H` is `extHarmonicMeasure`
(`d.external-harmonic-measure`, `chapter-discrete-potential-theory.tex` line 2403), and the planar statements take
`H = extHarmonicMeasure`; for `d ≥ 3`, `H` is the limit of `p.hd-harmonic`(b) (lines 785-786), defined with the `d ≥ 3`
statements. The probability space is arbitrary; the conditional law clause holds almost surely. -/
structure IsExternalDLA [MeasurableSpace Ω] (H : Set (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (μ : Measure Ω)
    (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ) : Prop extends IsGrowthProcess μ X Z where
  condProb_eq : ∀ n, ∀ᵐ ω ∂μ, ∀ z ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)),
    (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω = H ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) z

/-- `eq:dla-attachment-bound` (lines 613-627) with the constant `C`: for every finite connected `A ⊂ ℤ²` with `0 ∈ A`
and every `z ∈ ∂A`, `H_A(z) ≤ ℋ_{A ∪ {z}}(z) ≤ C (1 + rad(A))^{-1/2}`. The book derives it in the text (lines 613-618)
from `c.beurling-connected`; it is a library statement (`∃ C, DLAAttachmentBound C`), not a frozen label. -/
def DLAAttachmentBound (C : ℝ) : Prop :=
  ∀ A : Finset (Fin 2 → ℤ), IsZdConnected (A : Set (Fin 2 → ℤ)) → (0 : Fin 2 → ℤ) ∈ A →
    ∀ z ∈ (zd 2).outerBoundary (A : Set (Fin 2 → ℤ)),
      extHarmonicMeasure ((zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) z ≤
          extHarmonicMeasure (insert z (A : Set (Fin 2 → ℤ))) z ∧
        extHarmonicMeasure (insert z (A : Set (Fin 2 → ℤ))) z ≤ C * (1 + zdRad A) ^ (-(1 / 2 : ℝ))

/-- Sanity (the definitions fit together, lines 644-659): planar external DLA satisfies the hypothesis of
`p.dla-diameter-from-boundary-bound` with `β = 1/2` and `J = C` whenever `eq:dla-attachment-bound` holds with the
constant `C`, because its clusters are connected and contain the origin. -/
theorem IsExternalDLA.hasAttachmentBound [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin 2 → ℤ)}
    {Z : ℕ → Ω → Fin 2 → ℤ} (h : IsExternalDLA extHarmonicMeasure μ X Z) {C : ℝ} (hC : DLAAttachmentBound C) :
    HasAttachmentBound μ X Z (1 / 2) C := by
  intro n
  filter_upwards [h.condProb_eq n] with ω hω z hz
  obtain ⟨h1, h2⟩ := hC (X n ω) (h.isZdConnected n ω) (h.zero_mem n ω) z hz
  rw [hω z hz]
  exact h1.trans h2

end Growth

end LaplacianGrowth
