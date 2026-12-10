import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Potential.ExternalHarmonicMeasure

/-!
# The radius of planar external DLA (`eq:dla-attachment-bound`, `t.external-dla-radius`)

`chapter-external-dla.tex` (book pin `65beea4`), lines 613-660. Line numbers are lines of that file.

* `eq:dla-attachment-bound` (display lines 619-627): for `A ⊂ ℤ²` finite and connected with `0 ∈ A` and `z ∈ ∂A`,
  `H_A(z) ≤ ℋ_{A∪{z}}(z) ≤ C (1 + rad(A))^{-1/2}`.
  - The first inequality (lines 614-617): a walk from far away visits `∂A` before it enters `A`, so a walk whose first
    visit to `∂A` is at `z` first hits `A ∪ {z}` at `z` (`hitTime_insert_eq_of_hitTime_outerBoundary`,
    `zdHitProb_outerBoundary_le_insert`); letting the starting point go to infinity gives the inequality of the limits
    (`extHarmonicMeasure_outerBoundary_le_insert`).
  - The second inequality (lines 617-618): `diam(A ∪ {z}) ≥ rad(A)` and `c.beurling-connected` (lines 458-468), taken as
    a hypothesis in its stated form (`dlaAttachmentBound_of_beurling`, `exists_dlaAttachmentBound`).
* `t.external-dla-radius` (statement lines 631-641, proof lines 643-660): `external_dla_radius`, from
  `eq:dla-attachment-bound` and `p.dla-diameter-from-boundary-bound` (lines 151-172), taken as a hypothesis in its stated
  form, with `d = 2`, `β = 1/2` and `J = C`. The first display of the proof (lines 644-655) is the sanity lemma
  `IsExternalDLA.hasAttachmentBound` of `Defs.lean`.

The two hypotheses are stated with the exact bodies of the statements `Statement.c_beurling_connected` and
`Statement.p_dla_diameter_from_boundary_bound` (the library does not import the book layer).
-/

open MeasureTheory Filter Topology

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

/-! ### The first inequality of `eq:dla-attachment-bound` -/

/-- Lines 614-617: a nearest-neighbour path started outside `A` visits `∂A` before it enters `A`; so if its first visit
to `∂A` is at time `t`, then its first visit to `A ∪ {X_t}` is at time `t` too. -/
theorem hitTime_insert_eq_of_hitTime_outerBoundary {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (h0 : p 0 ∉ A)
    (hstep : ∀ j, (zd d).Adj (p j) (p (j + 1))) {t : ℕ}
    (ht : Digraph.hitTime ((zd d).outerBoundary A) p = t) : Digraph.hitTime (insert (p t) A) p = t := by
  rw [Digraph.hitT_eq_nat_iff] at ht ⊢
  -- the path avoids `A` before time `t`: a first entrance into `A` would come from a site of `∂A`
  have hA : ∀ j < t, p j ∉ A := by
    intro j
    induction j with
    | zero => exact fun _ => h0
    | succ j ih =>
      intro hj hjA
      exact ht.2 j (by omega) ⟨ih (by omega), p (j + 1), hjA, ((zd_isSymmetric d) _ _).1 (hstep j)⟩
  refine ⟨Set.mem_insert _ _, fun j hj hmem => ?_⟩
  rcases hmem with heq | hjA
  · exact ht.2 j hj (by rw [heq]; exact ht.1)
  · exact hA j hj hjA

/-- Lines 614-617, for the walk: for `y ∉ A`, `P_y{X_{τ_{∂A}} = z} ≤ P_y{X_{τ_{A∪{z}}} = z}`. -/
theorem zdHitProb_outerBoundary_le_insert {A : Set (Fin 2 → ℤ)} {y : Fin 2 → ℤ} (hy : y ∉ A) (z : Fin 2 → ℤ) :
    zdHitProb 2 ((zd 2).outerBoundary A) y z ≤ zdHitProb 2 (insert z A) y z := by
  unfold zdHitProb
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  obtain ⟨hne, hz⟩ := hω
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 hne
  have ht' : Digraph.hitTime ((zd 2).outerBoundary A) ((zd 2).walkPath y ω) = t := ht.symm
  rw [ht', ENat.toNat_coe] at hz
  have hstep : ∀ j, (zd 2).Adj ((zd 2).walkPath y ω j) ((zd 2).walkPath y ω (j + 1)) := fun j => by
    rw [BallExit.walkPath_succ_zd (by norm_num)]
    exact ⟨_, rfl⟩
  have key := hitTime_insert_eq_of_hitTime_outerBoundary (p := (zd 2).walkPath y ω) hy hstep ht'
  rw [hz] at key
  exact ⟨by rw [key]; exact ENat.coe_ne_top t, by rw [key, ENat.toNat_coe]; exact hz⟩

/-- The first inequality of `eq:dla-attachment-bound` (display lines 619-627, argument lines 614-617): for finite `A`
and `z ∈ ∂A`, `H_A(z) = ℋ_{∂A}(z) ≤ ℋ_{A∪{z}}(z)`. Both sides are limits as `|y| → ∞` of the hitting probabilities
compared in `zdHitProb_outerBoundary_le_insert` (the limits exist by `l.external-harmonic-measure-exists` (a),
`chapter-discrete-potential-theory.tex` lines 2472-2473), and the comparison holds for all `y ∉ A`. -/
theorem extHarmonicMeasure_outerBoundary_le_insert (A : Finset (Fin 2 → ℤ)) {z : Fin 2 → ℤ}
    (hz : z ∈ (zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) :
    extHarmonicMeasure ((zd 2).outerBoundary (A : Set (Fin 2 → ℤ))) z ≤
      extHarmonicMeasure (insert z (A : Set (Fin 2 → ℤ))) z := by
  haveI := zd_infinite 2 (by norm_num)
  have hfin := BallExit.outerBoundary_finite (d := 2) _ A.finite_toSet
  have hK₁ : (hfin.toFinset : Set (Fin 2 → ℤ)) = (zd 2).outerBoundary (A : Set (Fin 2 → ℤ)) :=
    Set.Finite.coe_toFinset _
  have hzK₁ : z ∈ hfin.toFinset := (Set.Finite.mem_toFinset _).2 hz
  have h1 := (ExternalHarmonicMeasure.external_harmonic_measure_exists hfin.toFinset ⟨z, hzK₁⟩).1.1 z hzK₁
  have h2 := (ExternalHarmonicMeasure.external_harmonic_measure_exists (insert z A)
    ⟨z, Finset.mem_insert_self z A⟩).1.1 z (Finset.mem_insert_self z A)
  rw [hK₁] at h1
  rw [Finset.coe_insert] at h2
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_cofinite.2 (A.finite_toSet.subset fun y hy => ?_))
  by_contra hyA
  exact hy (zdHitProb_outerBoundary_le_insert hyA z)

/-! ### `eq:dla-attachment-bound` -/

/-- `eq:dla-attachment-bound` (display lines 619-627) with the constant `C` of `c.beurling-connected`
(lines 458-468): for every finite connected `A ⊂ ℤ²` with `0 ∈ A` and every `z ∈ ∂A`,
`H_A(z) ≤ ℋ_{A∪{z}}(z) ≤ C (1 + rad(A))^{-1/2}`. The first inequality is
`extHarmonicMeasure_outerBoundary_le_insert` (lines 614-617). For the second (lines 617-618), `A ∪ {z}` is connected
(`z` is a neighbour of a site of `A`), `diam(A ∪ {z}) ≥ rad(A)` (as `0 ∈ A`), and `c.beurling-connected` is applied to
`A ∪ {z}` and `z`; `C ≥ 0` because `ℋ ≥ 0` (FILL, the book's constants are positive). -/
theorem dlaAttachmentBound_of_beurling {C : ℝ}
    (hC : ∀ K : Finset (Fin 2 → ℤ), IsZdConnected (K : Set (Fin 2 → ℤ)) → ∀ x ∈ K,
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-(1 / 2 : ℝ))) :
    DLAAttachmentBound C := by
  intro A hA h0 z hz
  refine ⟨extHarmonicMeasure_outerBoundary_le_insert A hz, ?_⟩
  -- `A ∪ {z}` is connected
  have hconn : IsZdConnected ((insert z A : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) := by
    obtain ⟨-, x, hx, hxz⟩ := hz
    rw [Finset.coe_insert]
    exact hA.insert hx hxz
  have h1 := hC (insert z A) hconn z (Finset.mem_insert_self z A)
  rw [Finset.coe_insert] at h1
  -- `diam(A ∪ {z}) ≥ rad(A)`, as `0 ∈ A`
  have hrad : zdRad A ≤ zdDiam (insert z A) := by
    obtain ⟨u, hu, hu'⟩ := exists_zdNorm_eq_zdRad ⟨0, h0⟩
    rw [← hu']
    simpa using zdNorm_sub_le_zdDiam (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem h0)
  have hrad0 : 0 ≤ zdRad A := NNReal.coe_nonneg _
  have hpos : 0 < (1 + zdDiam (insert z A)) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  -- `C ≥ 0`, as `ℋ_{A∪{z}}(z) ≥ 0`
  have hC0 : 0 ≤ C := by
    have hnn := (ExternalHarmonicMeasure.external_harmonic_measure_exists (insert z A)
      ⟨z, Finset.mem_insert_self z A⟩).1.2.1 z (Finset.mem_insert_self z A)
    rw [Finset.coe_insert] at hnn
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact hnn.trans h1) hpos
  calc extHarmonicMeasure (insert z (A : Set (Fin 2 → ℤ))) z
      ≤ C * (1 + zdDiam (insert z A)) ^ (-(1 / 2 : ℝ)) := h1
    _ ≤ C * (1 + zdRad A) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) hC0

/-- `eq:dla-attachment-bound` (lines 613-627) from `c.beurling-connected` in its stated form: there is a constant `C`
with `DLAAttachmentBound C`. -/
theorem exists_dlaAttachmentBound
    (hB : ∃ C : ℝ, ∀ K : Finset (Fin 2 → ℤ), IsZdConnected (K : Set (Fin 2 → ℤ)) → ∀ x ∈ K,
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-(1 / 2 : ℝ))) :
    ∃ C, DLAAttachmentBound C :=
  let ⟨C, hC⟩ := hB
  ⟨C, dlaAttachmentBound_of_beurling hC⟩

/-- The constant of `c.beurling-connected` is at least `1`: for `K = {0}`, `ℋ_{{0}}(0) = 1` and `diam({0}) = 0`.
FILL: `p.dla-diameter-from-boundary-bound` asks for `J > 0`, and the proof of `t.external-dla-radius` takes `J = C`
(lines 656-658). -/
theorem one_le_of_beurling {C : ℝ}
    (hC : ∀ K : Finset (Fin 2 → ℤ), IsZdConnected (K : Set (Fin 2 → ℤ)) → ∀ x ∈ K,
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-(1 / 2 : ℝ))) : 1 ≤ C := by
  have h := hC {0} (by rw [Finset.coe_singleton]; exact isZdConnected_singleton 0) 0 (Finset.mem_singleton_self 0)
  have h1 : extHarmonicMeasure (({0} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 = 1 := by
    have := (ExternalHarmonicMeasure.external_harmonic_measure_exists {0} ⟨0, Finset.mem_singleton_self 0⟩).1.2.2.1
    rwa [Finset.sum_singleton] at this
  have hd0 : zdDiam ({0} : Finset (Fin 2 → ℤ)) = 0 := by simp [zdDiam, zdNorm]
  rw [h1, hd0, add_zero, Real.one_rpow, mul_one] at h
  exact h

/-! ### `t.external-dla-radius` -/

/-- `t.external-dla-radius` (statement lines 631-641, proof lines 643-660), in the form of the statement
`Statement.t_external_dla_radius` (constants before the process, reading 5), from `c.beurling-connected` and
`p.dla-diameter-from-boundary-bound` in their stated forms. Proof: the cluster `X_n` is connected and contains `0`
(lines 644-645), so by `d.external-dla` and `eq:dla-attachment-bound` the attachment probabilities are at most
`C (1 + rad(X_n))^{-1/2}` (lines 646-655, `IsExternalDLA.hasAttachmentBound`); this is the hypothesis of
`p.dla-diameter-from-boundary-bound` with `d = 2`, `β = 1/2` and `J = C` (lines 656-658), and its conclusion is
the statement, since `1/(1+β) = 2/3` (lines 658-659). -/
theorem external_dla_radius
    (hB : ∃ C : ℝ, ∀ K : Finset (Fin 2 → ℤ), IsZdConnected (K : Set (Fin 2 → ℤ)) → ∀ x ∈ K,
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ d : ℕ, 1 ≤ d → ∀ β : ℝ, 0 < β → ∀ J : ℝ, 0 < J →
      ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
          (Z : ℕ → Ω → Fin d → ℤ),
          IsGrowthProcess μ X Z → HasAttachmentBound μ X Z β J →
            ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (1 / (1 + β)) ≤ R →
              (μ {ω | ¬ ((X n ω : Set (Fin d → ℤ)) ⊆ zdBall d R)}).toReal ≤ C * Real.exp (-(c * R))) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 2 → ℤ))
        (Z : ℕ → Ω → Fin 2 → ℤ),
        IsExternalDLA extHarmonicMeasure μ X Z → ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, C₀ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ R →
          (μ {ω | ¬ ((X n ω : Set (Fin 2 → ℤ)) ⊆ zdBall 2 R)}).toReal ≤ C * Real.exp (-(c * R)) := by
  obtain ⟨C, hC⟩ := hB
  have hatt := dlaAttachmentBound_of_beurling hC
  obtain ⟨C₀, C', c, hC₀, hC', hc, hbound⟩ :=
    hP 2 (by norm_num) (1 / 2) (by norm_num) C (by linarith [one_le_of_beurling hC])
  refine ⟨C₀, C', c, hC₀, hC', hc, fun Ω _ μ X Z h n hn R hR => ?_⟩
  have hexp : (1 / (1 + 1 / 2) : ℝ) = 2 / 3 := by norm_num
  exact hbound Ω μ X Z h.toIsGrowthProcess (h.hasAttachmentBound hatt) n hn R (by rwa [hexp])

end LaplacianGrowth.ExternalDLA
