import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.DiscreteHarnackBalls
import LaplacianGrowth.Potential.FirstDifferences
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# The growth lemma `l.ms-growth`

`chapter-multiple-sources.tex` (pin `65beea4`), statement lines 519-531, proof lines 533-553. Let `z ∈ ℤ²`, `r ≥ 1`,
`λ ≥ 0`, let `e` be a function on ordered pairs of neighbouring sites with `|e| ≤ λ` and `∑_{w∼v} e(v, w) = 0`, and let
`f(z) > C₀ λ r` and `Δf(v) = 1 - ∑_{w∼v} e(w, v)` at every `v ∈ 𝔹^∙(z, r)` with `f(v) > 0`. Then `f(y) > r²/4` at some
`y ∈ ∂𝔹^∙(z, r)`.

The proof follows the book's, step by step:

* `laplacian_sqDist`: `|v - z|²/4` has Laplacian one (line 534).
* `S` is the set of sites of `𝔹^∙(z, r)` where `f > 0`, and `φ = 𝒢_S(z, ·)` (lines 535-536).
  `laplacian_green_of_mem`: `Δφ = -δ_z` on `S` (line 537). `laplacian_green_of_not_mem`, `laplacian_green_nonneg`: on
  `∂S`, `Δφ(v) = ∑_{w∼v} φ(w) ≥ 0` (lines 537-538). `finsum_bdry_laplacian_green`: these values have sum one, since
  `∑_v Δφ(v) = 0` (lines 538-539).
* `bdry_sum_sub_eq`: the first equality of the display (lines 542-547), `∑_{v ∈ ∂S} h(v) Δφ(v) - h(z) = ∑_v φ(v) Δh(v)`,
  by summation by parts (`Digraph.finsum_laplacian_mul_eq`).
* `finsum_green_mul_laplacian_eq`: the second equality of the display, from `Δh = -∑_{w∼v} e(w, v)` on `S`
  (lines 539-540) and `∑_{w∼v} e(v, w) = 0` (line 541).
* `abs_edge_sum_le`: every edge with an endpoint in `S` has `v ∈ 𝔹^∙(z, r + 1)` (line 548), so the right side is at
  most `λ` times the sum of `l.greengradient-local` over `𝔹^∙(z, r + 1)` (lines 548-550).
* `exists_ge_finsum_mul`: some `y ∈ ∂S` carries a value of `h` at least its average against the weights `Δφ` on `∂S`
  (lines 551-552: "Hence some `y ∈ ∂S` has `h(y) ≥ f(z) - C₀ λ r`").
* `ms_growth`: the lemma, with `C₀ = max {1, 2C}` (line 551), and the last sentence of the proof (line 552): `y` lies
  outside `𝔹^∙(z, r)` and next to it, and `f(y) > |y - z|²/4 ≥ r²/4`.

`l.greengradient-local` (`chapter-rotor-router-single-source.tex` lines 198-210, `eq:local-green-gradient` lines 203-209)
is the hypothesis `hgrad` of `ms_growth`, at `d = 2`, in the form of the statement `l_greengradient_local`. It is
applied with `A = S`, `x = z`, `p = z` and `s = r + 1`.

Readings (those of `Statement.l_ms_growth`): `∑_{w∼v}` is the sum over the four out-edges of `v` in `zd 2`,
`Δ = (zd 2).laplacian`, `𝔹^∙(z, r) = zdBallAt 2 z r`, `∂ = (zd 2).outerBoundary`, `𝒢_S(z, v)` is
`(zdKilledGreen 2 S z v).toReal`, and the book's sums `∑_v` over `ℤ²` are `finsum`s (each has finite support).

FILL (steps the book leaves to the reader): `zdNorm_sub_le_of_adj` and `BallExit.outerBoundary_finite` (elementary facts on
`ℤ²`); `laplacian_green_eq_zero` (`Δφ = 0` at the sites off `S ∪ ∂S`, which the book uses when it reduces `∑_v Δφ(v)`
and the left side of the display to `∂S` and `z`); `finsum_sum_head_swap` (reversing the ordered pairs of neighbours,
the exchange of sums behind the second equality of the display); that `z ∈ S`; that `∂S` is nonempty (inside
`exists_ge_finsum_mul`); and the case `C < 0` of `C λ (r + 1) ≤ C₀ λ r`.
-/

open scoped ENNReal

namespace LaplacianGrowth.MultipleSources.GrowthLemma

open LaplacianGrowth KilledGreen KilledGreenFacts

/-! ### Elementary facts on `ℤ^d` -/

/-- `|z - z| = 0`. -/
theorem zdNorm_sub_self {d : ℕ} (z : Fin d → ℤ) : zdNorm (z - z) = 0 := by
  simp [zdNorm]

/-- The centre lies in the discrete ball `𝔹^∙(z, r)` for `r > 0`. -/
theorem mem_zdBallAt_self {d : ℕ} (z : Fin d → ℤ) {r : ℝ} (hr : 0 < r) : z ∈ zdBallAt d z r := by
  show zdNorm (z - z) < r
  rw [zdNorm_sub_self]
  exact hr

/-- FILL: a neighbour `w` of `v` has `|w - z| ≤ |v - z| + 1`. -/
theorem zdNorm_sub_le_of_adj {d : ℕ} {v w : Fin d → ℤ} (h : (zd d).Adj v w) (z : Fin d → ℤ) :
    zdNorm (w - z) ≤ zdNorm (v - z) + 1 := by
  have h' : (zd d).Adj (v - z) (w - z) := by
    have := (DiscreteHarnack.adj_add_right_iff (v - z) (w - z) z).1
    simp only [sub_add_cancel] at this
    exact this h
  exact DiscreteHarnack.zdNorm_le_of_adj h'

/-- `|v - z|²/4` has Laplacian one on `ℤ²` (line 534: "`|v - z|²/4`, whose Laplacian is one"). -/
theorem laplacian_sqDist (z v : Fin 2 → ℤ) : (zd 2).laplacian (fun w => zdNorm (w - z) ^ 2 / 4) v = 1 := by
  have e : (fun w : Fin 2 → ℤ => zdNorm (w - z) ^ 2 / 4) = fun w => (1 / 4 : ℝ) * BallExit.nsq (w - z) := by
    funext w
    rw [BallExit.zdNorm_sq]
    ring
  rw [e, laplacian_const_mul, PolynomialGrowth.laplacian_nsq_shift]
  norm_num

/-! ### The Green function `φ = 𝒢_S(z, ·)` (lines 535-539) -/

section Green

variable {S : Set (Fin 2 → ℤ)} {z : Fin 2 → ℤ} {φ : (Fin 2 → ℤ) → ℝ}

/-- `𝒢_S(z, v) = 0` for `v ∉ S` (`chapter-discrete-potential-theory.tex` line 837). -/
theorem green_eq_zero (S : Set (Fin 2 → ℤ)) (z v : Fin 2 → ℤ) (hv : v ∉ S) : (zdKilledGreen 2 S z v).toReal = 0 := by
  rw [killedGreen_of_not_mem_right S z v hv, ENNReal.toReal_zero]

/-- `φ = 𝒢_S(z, ·)` vanishes off `S`, so its support is finite when `S` is. -/
theorem support_green_subset (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) : Function.support φ ⊆ S :=
  fun v hv => by
    by_contra h
    exact hv (by rw [hφ]; exact green_eq_zero S z v h)

/-- `Δφ = -δ_z` on `S` (line 537; `eq:discrete-killed-green-laplacian`, `chapter-discrete-potential-theory.tex`
lines 843-848, library `killedGreen_poisson`). -/
theorem laplacian_green_of_mem (hS : S.Finite) (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) {v : Fin 2 → ℤ}
    (hv : v ∈ S) : (zd 2).laplacian φ v = -(if v = z then 1 else 0) := by
  subst hφ
  exact killedGreen_poisson (by norm_num) S hS z v hv

/-- At a site `v ∉ S` (in particular on `∂S`), `Δφ(v) = ∑_{w∼v} φ(w)`, since `φ(v) = 0` (lines 537-538). -/
theorem laplacian_green_of_not_mem (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) {v : Fin 2 → ℤ} (hv : v ∉ S) :
    (zd 2).laplacian φ v = ∑ i : Fin ((zd 2).deg v), φ ((zd 2).head v i) := by
  have h0 : φ v = 0 := by rw [hφ]; exact green_eq_zero S z v hv
  unfold Digraph.laplacian
  simp only [h0, sub_zero]

/-- On `∂S` (indeed off `S`) the values `Δφ(v) = ∑_{w∼v} φ(w)` are nonnegative (lines 537-538). -/
theorem laplacian_green_nonneg (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) {v : Fin 2 → ℤ} (hv : v ∉ S) :
    0 ≤ (zd 2).laplacian φ v := by
  rw [laplacian_green_of_not_mem hφ hv]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [hφ]
  exact ENNReal.toReal_nonneg

/-- FILL: `Δφ = 0` at the sites off `S ∪ ∂S`, none of whose neighbours lies in `S`. -/
theorem laplacian_green_eq_zero (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) {v : Fin 2 → ℤ} (hv : v ∉ S)
    (hv' : v ∉ (zd 2).outerBoundary S) : (zd 2).laplacian φ v = 0 := by
  rw [laplacian_green_of_not_mem hφ hv]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (zd 2).head v i ∉ S := fun hi => hv' ⟨hv, _, hi, ((zd_isSymmetric 2) v _).1 ⟨i, rfl⟩⟩
  rw [hφ]
  exact green_eq_zero S z _ hi

/-- `∑_v Δφ(v) h(v) = ∑_{v ∈ ∂S} Δφ(v) h(v) - h(z)` for every `h`: `Δφ = -δ_z` on `S` and `Δφ = 0` off `S ∪ ∂S`
(lines 537-539; this is how the left side of the display, line 543, arises). -/
theorem finsum_laplacian_green_mul (hS : S.Finite) (hz : z ∈ S) (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal)
    (h : (Fin 2 → ℤ) → ℝ) :
    ∑ᶠ v, (zd 2).laplacian φ v * h v = ∑ᶠ v ∈ (zd 2).outerBoundary S, (zd 2).laplacian φ v * h v - h z := by
  have key : ∀ v, (zd 2).laplacian φ v * h v =
      ((zd 2).outerBoundary S).indicator (fun v => (zd 2).laplacian φ v * h v) v - (if v = z then h z else 0) := by
    intro v
    by_cases hvS : v ∈ S
    · have hvB : v ∉ (zd 2).outerBoundary S := fun hB => hB.1 hvS
      rw [Set.indicator_of_notMem hvB, laplacian_green_of_mem hS hφ hvS]
      by_cases hvz : v = z
      · subst hvz
        simp
      · simp [hvz]
    · have hvz : v ≠ z := fun h' => hvS (h' ▸ hz)
      by_cases hvB : v ∈ (zd 2).outerBoundary S
      · rw [Set.indicator_of_mem hvB]
        simp [hvz]
      · rw [Set.indicator_of_notMem hvB, laplacian_green_eq_zero hφ hvS hvB]
        simp [hvz]
  rw [finsum_congr key, finsum_sub_distrib, finsum_mem_def, finsum_eq_single _ z (fun v hv => if_neg hv), if_pos rfl]
  · exact (BallExit.outerBoundary_finite _ hS).subset Set.support_indicator_subset
  · refine (Set.finite_singleton z).subset fun v hv => ?_
    by_contra h'
    exact hv (if_neg h')

/-- On `∂S` the values `Δφ(v)` have sum one, since `∑_v Δφ(v) = 0` (lines 538-539; the vanishing of `∑_v Δφ(v)` is
summation by parts against the constant one, `Digraph.finsum_laplacian_mul_eq`). -/
theorem finsum_bdry_laplacian_green (hS : S.Finite) (hz : z ∈ S)
    (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal) :
    ∑ᶠ v ∈ (zd 2).outerBoundary S, (zd 2).laplacian φ v = 1 := by
  have h0 : ∑ᶠ v, (zd 2).laplacian φ v * (fun _ => (1 : ℝ)) v = 0 := by
    rw [Digraph.finsum_laplacian_mul_eq (zd 2) (zd_isSimple 2) (zd_isSymmetric 2) φ (fun _ => (1 : ℝ))
      (hS.subset (support_green_subset hφ))]
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    simp [Digraph.laplacian]
  rw [finsum_laplacian_green_mul hS hz hφ (fun _ => (1 : ℝ))] at h0
  simp only [mul_one] at h0
  linarith

/-- The first equality of the display (lines 542-547): `∑_{v ∈ ∂S} h(v) Δφ(v) - h(z) = ∑_v φ(v) Δh(v)`, by summation
by parts (`Digraph.finsum_laplacian_mul_eq`) and `finsum_laplacian_green_mul`. -/
theorem bdry_sum_sub_eq (hS : S.Finite) (hz : z ∈ S) (hφ : φ = fun v => (zdKilledGreen 2 S z v).toReal)
    (h : (Fin 2 → ℤ) → ℝ) :
    ∑ᶠ v ∈ (zd 2).outerBoundary S, h v * (zd 2).laplacian φ v - h z = ∑ᶠ v, φ v * (zd 2).laplacian h v := by
  rw [← Digraph.finsum_laplacian_mul_eq (zd 2) (zd_isSimple 2) (zd_isSymmetric 2) φ h
    (hS.subset (support_green_subset hφ)), finsum_laplacian_green_mul hS hz hφ h]
  congr 1
  exact finsum_mem_congr rfl fun v _ => mul_comm _ _

end Green

/-! ### The edge function `e` (lines 539-550) -/

/-- FILL: reversing the ordered pairs of neighbours. For `φ` of finite support and every `E`,
`∑_v ∑_{w∼v} E(v, w) φ(w) = ∑_v ∑_{w∼v} E(w, v) φ(v)` (the exchange of sums behind the second equality of the display,
lines 544-545): the neighbour `v ± 𝐞_j` of `v` is the neighbour `v` of `v ± 𝐞_j` read the other way. -/
theorem finsum_sum_head_swap {d : ℕ} (E : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (φ : (Fin d → ℤ) → ℝ)
    (hφ : (Function.support φ).Finite) :
    ∑ᶠ v, ∑ i : Fin ((zd d).deg v), E v ((zd d).head v i) * φ ((zd d).head v i) =
      ∑ᶠ v, ∑ i : Fin ((zd d).deg v), E ((zd d).head v i) v * φ v := by
  have hL : ∀ v, ∑ i : Fin ((zd d).deg v), E v ((zd d).head v i) * φ ((zd d).head v i) =
      ∑ j : Fin d, (E v (v + Pi.single j 1) * φ (v + Pi.single j 1) +
        E v (v - Pi.single j 1) * φ (v - Pi.single j 1)) :=
    fun v => zd_sum_head (fun w => E v w * φ w) v
  have hR : ∀ v, ∑ i : Fin ((zd d).deg v), E ((zd d).head v i) v * φ v =
      ∑ j : Fin d, (E (v + Pi.single j 1) v * φ v + E (v - Pi.single j 1) v * φ v) :=
    fun v => zd_sum_head (fun w => E w v * φ v) v
  have hadd : ∀ c : Fin d → ℤ, (Function.support fun v => φ (v + c)).Finite := fun c =>
    hφ.preimage fun a _ b _ hab => add_right_cancel hab
  have hsub : ∀ c : Fin d → ℤ, (Function.support fun v => φ (v - c)).Finite := fun c =>
    hφ.preimage fun a _ b _ hab => sub_left_injective hab
  have hA : ∀ j : Fin d, (Function.support fun v => E v (v + Pi.single j 1) * φ (v + Pi.single j 1)).Finite :=
    fun j => (hadd _).subset (Function.support_mul_subset_right _ _)
  have hB : ∀ j : Fin d, (Function.support fun v => E v (v - Pi.single j 1) * φ (v - Pi.single j 1)).Finite :=
    fun j => (hsub _).subset (Function.support_mul_subset_right _ _)
  have hA' : ∀ j : Fin d, (Function.support fun v => E (v + Pi.single j 1) v * φ v).Finite :=
    fun j => hφ.subset (Function.support_mul_subset_right _ _)
  have hB' : ∀ j : Fin d, (Function.support fun v => E (v - Pi.single j 1) v * φ v).Finite :=
    fun j => hφ.subset (Function.support_mul_subset_right _ _)
  rw [finsum_congr hL, finsum_congr hR, finsum_sum_comm _ _ fun j _ => ((hA j).union (hB j)).subset
      (Function.support_add _ _),
    finsum_sum_comm _ _ fun j _ => ((hA' j).union (hB' j)).subset (Function.support_add _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsum_add_distrib (hA j) (hB j), finsum_add_distrib (hA' j) (hB' j), add_comm]
  congr 1
  · have := finsum_comp_equiv (Equiv.subRight (Pi.single j (1 : ℤ)))
      (f := fun u => E (u + Pi.single j 1) u * φ u)
    simpa using this
  · have := finsum_comp_equiv (Equiv.addRight (Pi.single j (1 : ℤ)))
      (f := fun u => E (u - Pi.single j 1) u * φ u)
    simpa using this

/-- The second equality of the display (lines 544-545): if `φ` vanishes off the finite set `S`,
`Δh(v) = -∑_{w∼v} e(w, v)` on `S` (lines 539-540) and `∑_{w∼v} e(v, w) = 0` at every site (line 541), then
`∑_v φ(v) Δh(v) = ∑_v ∑_{w∼v} e(v, w) (φ(v) - φ(w))`. -/
theorem finsum_green_mul_laplacian_eq {S : Set (Fin 2 → ℤ)} (hS : S.Finite) (φ : (Fin 2 → ℤ) → ℝ)
    (hφ : ∀ v ∉ S, φ v = 0) (e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ) (h : (Fin 2 → ℤ) → ℝ)
    (he0 : ∀ v : Fin 2 → ℤ, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) = 0)
    (hh : ∀ v ∈ S, (zd 2).laplacian h v = -∑ i : Fin ((zd 2).deg v), e ((zd 2).head v i) v) :
    ∑ᶠ v, φ v * (zd 2).laplacian h v =
      ∑ᶠ v, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) * (φ v - φ ((zd 2).head v i)) := by
  have hsupp : (Function.support φ).Finite := hS.subset fun v hv => by
    by_contra h'
    exact hv (hφ v h')
  have hL : ∀ v, φ v * (zd 2).laplacian h v = -∑ i : Fin ((zd 2).deg v), e ((zd 2).head v i) v * φ v := by
    intro v
    by_cases hv : v ∈ S
    · rw [hh v hv, ← Finset.sum_mul]
      ring
    · simp [hφ v hv]
  have hR : ∀ v, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) * (φ v - φ ((zd 2).head v i)) =
      -∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) * φ ((zd 2).head v i) := by
    intro v
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he0 v, zero_mul, zero_sub]
  rw [finsum_congr hL, finsum_congr hR, finsum_neg_distrib, finsum_neg_distrib, finsum_sum_head_swap e φ hsupp]

/-- Every edge with an endpoint in `S ⊆ 𝔹^∙(z, r)` has `v ∈ 𝔹^∙(z, r + 1)` (line 548), so for `φ` vanishing off `S`
and `|e| ≤ λ` on ordered pairs of neighbours,
`|∑_v ∑_{w∼v} e(v, w) (φ(v) - φ(w))| ≤ λ ∑_{v ∈ 𝔹^∙(z, r + 1)} ∑_{w∼v} |φ(v) - φ(w)|`, the sum bounded by
`l.greengradient-local` (lines 548-550). -/
theorem abs_edge_sum_le {S : Set (Fin 2 → ℤ)} {z : Fin 2 → ℤ} {r lam : ℝ} (hSr : S ⊆ zdBallAt 2 z r)
    (φ : (Fin 2 → ℤ) → ℝ) (hφ : ∀ v ∉ S, φ v = 0) (e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ)
    (he : ∀ v : Fin 2 → ℤ, ∀ i : Fin ((zd 2).deg v), |e v ((zd 2).head v i)| ≤ lam) :
    |∑ᶠ v, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) * (φ v - φ ((zd 2).head v i))| ≤
      lam * ∑ᶠ y ∈ zdBallAt 2 z (r + 1), ∑ w ∈ zdNbrs 2 y, |φ y - φ w| := by
  have hB := PolynomialGrowth.finite_zdBallAt z (r + 1)
  have hsupp : Function.support (fun v => ∑ i : Fin ((zd 2).deg v),
      e v ((zd 2).head v i) * (φ v - φ ((zd 2).head v i))) ⊆ hB.toFinset := by
    intro v hv
    rw [Set.Finite.coe_toFinset]
    by_contra hvB
    apply hv
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : v ∉ S := fun hvS => hvB (by
      have hv' : zdNorm (v - z) < r := hSr hvS
      show zdNorm (v - z) < r + 1
      linarith)
    have h2 : (zd 2).head v i ∉ S := fun hwS => hvB (by
      have hw : zdNorm ((zd 2).head v i - z) < r := hSr hwS
      have hadj := zdNorm_sub_le_of_adj (((zd_isSymmetric 2) v _).1 ⟨i, rfl⟩) z
      show zdNorm (v - z) < r + 1
      linarith)
    rw [hφ v h1, hφ _ h2]
    ring
  rw [finsum_eq_sum_of_support_subset _ hsupp, finsum_mem_eq_finite_toFinset_sum _ hB, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← zd_sum_head_nbrs (fun w => |φ v - φ w|) v, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he v i) (abs_nonneg _)

/-! ### The averaging step and the lemma (lines 551-552) -/

/-- Some site of a finite set `T` carries a value of `h` at least the average of `h` against weights `w ≥ 0` of sum
one on `T` (lines 551-552, "Hence some `y ∈ ∂S` has ...", with `T = ∂S` and `w = Δφ`). FILL: `T` is nonempty, as the
weights have sum one. -/
theorem exists_ge_finsum_mul {V : Type*} {T : Set V} (hT : T.Finite) (w h : V → ℝ) (hw : ∀ v ∈ T, 0 ≤ w v)
    (hsum : ∑ᶠ v ∈ T, w v = 1) : ∃ y ∈ T, ∑ᶠ v ∈ T, h v * w v ≤ h y := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hT] at hsum ⊢
  have hne : hT.toFinset.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨y, hy, hmax⟩ := hT.toFinset.exists_max_image h hne
  refine ⟨y, hT.mem_toFinset.1 hy, ?_⟩
  calc ∑ v ∈ hT.toFinset, h v * w v ≤ ∑ v ∈ hT.toFinset, h y * w v :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hmax v hv) (hw v (hT.mem_toFinset.1 hv))
    _ = h y := by rw [← Finset.mul_sum, hsum, mul_one]

/-- `l.ms-growth` (`chapter-multiple-sources.tex` line 519, statement lines 519-531, proof lines 533-553), with
`l.greengradient-local` at `d = 2` (`chapter-rotor-router-single-source.tex` lines 198-210) as the hypothesis `hgrad`.
The conclusion is the body of `Statement.l_ms_growth`. The constant is `C₀ = max {1, 2C}` (line 551). -/
theorem ms_growth (hgrad : ∃ C : ℝ, ∀ A : Set (Fin 2 → ℤ), A.Finite → ∀ x ∈ A, ∀ p : Fin 2 → ℤ, ∀ s : ℝ, 1 ≤ s →
    ∑ᶠ y ∈ zdBallAt 2 p s, ∑ z ∈ zdNbrs 2 y,
        |(zdKilledGreen 2 A x y).toReal - (zdKilledGreen 2 A x z).toReal| ≤ C * s) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ (z : Fin 2 → ℤ) (r lam : ℝ), 1 ≤ r → 0 ≤ lam →
        ∀ e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ,
          (∀ v : Fin 2 → ℤ, ∀ i : Fin ((zd 2).deg v), |e v ((zd 2).head v i)| ≤ lam) →
          (∀ v : Fin 2 → ℤ, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) = 0) →
          ∀ f : (Fin 2 → ℤ) → ℝ, C₀ * lam * r < f z →
            (∀ v ∈ zdBallAt 2 z r, 0 < f v →
              (zd 2).laplacian f v = 1 - ∑ i : Fin ((zd 2).deg v), e ((zd 2).head v i) v) →
            ∃ y ∈ (zd 2).outerBoundary (zdBallAt 2 z r), r ^ 2 / 4 < f y := by
  obtain ⟨C, hC⟩ := hgrad
  refine ⟨max 1 (2 * C), le_max_left _ _, ?_⟩
  intro z r lam hr hlam e he he0 f hfz hlap
  have hC₀ : 1 ≤ max 1 (2 * C) := le_max_left _ _
  have hC₀r : 0 ≤ max 1 (2 * C) * lam * r := mul_nonneg (mul_nonneg (by linarith) hlam) (by linarith)
  -- `C λ (r + 1) ≤ C₀ λ r` with `C₀ = max {1, 2C}` (lines 550-551; the case `C < 0` is a FILL)
  have hCr : C * (r + 1) ≤ max 1 (2 * C) * r := by
    rcases le_or_gt 0 C with hC0 | hC0
    · have h2 : 2 * C ≤ max 1 (2 * C) := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ r - 1)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ max 1 (2 * C)) (by linarith : (0 : ℝ) ≤ r),
        mul_neg_of_neg_of_pos hC0 (by linarith : (0 : ℝ) < r + 1)]
  -- the set `S` of sites of `𝔹^∙(z, r)` where `f > 0` (line 535); `z ∈ S` (FILL)
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Fin 2 → ℤ), S = {v | v ∈ zdBallAt 2 z r ∧ 0 < f v} := ⟨_, rfl⟩
  have hmemS : ∀ v, v ∈ S ↔ v ∈ zdBallAt 2 z r ∧ 0 < f v := fun v => by rw [hSdef]; rfl
  have hSr : S ⊆ zdBallAt 2 z r := fun v hv => ((hmemS v).1 hv).1
  have hS : S.Finite := (PolynomialGrowth.finite_zdBallAt z r).subset hSr
  have hzS : z ∈ S := (hmemS z).2 ⟨mem_zdBallAt_self z (by linarith), by linarith⟩
  -- `φ = 𝒢_S(z, ·)` (line 536) and `h(v) = f(v) - |v - z|²/4` (line 539)
  obtain ⟨φ, hφdef⟩ : ∃ φ : (Fin 2 → ℤ) → ℝ, φ = fun v => (zdKilledGreen 2 S z v).toReal := ⟨_, rfl⟩
  have hφ0 : ∀ v ∉ S, φ v = 0 := fun v hv => by rw [hφdef]; exact green_eq_zero S z v hv
  obtain ⟨h, hhdef⟩ : ∃ h : (Fin 2 → ℤ) → ℝ, h = fun v => f v - zdNorm (v - z) ^ 2 / 4 := ⟨_, rfl⟩
  have hhv : ∀ v, h v = f v - zdNorm (v - z) ^ 2 / 4 := fun v => by rw [hhdef]
  -- `Δh(v) = -∑_{w∼v} e(w, v)` on `S` (lines 539-540)
  have hh : ∀ v ∈ S, (zd 2).laplacian h v = -∑ i : Fin ((zd 2).deg v), e ((zd 2).head v i) v := by
    intro v hv
    have e1 : h = f - fun v => zdNorm (v - z) ^ 2 / 4 := by rw [hhdef]; rfl
    have hv' := (hmemS v).1 hv
    rw [e1, Digraph.divHM_laplacian_sub, hlap v hv'.1 hv'.2, laplacian_sqDist]
    ring
  -- the display (lines 542-547) and the bound on its right side (lines 548-551)
  have hdisp : ∑ᶠ v ∈ (zd 2).outerBoundary S, h v * (zd 2).laplacian φ v - h z =
      ∑ᶠ v, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) * (φ v - φ ((zd 2).head v i)) := by
    rw [bdry_sum_sub_eq hS hzS hφdef h]
    exact finsum_green_mul_laplacian_eq hS φ hφ0 e h he0 hh
  have hgr : ∑ᶠ y ∈ zdBallAt 2 z (r + 1), ∑ w ∈ zdNbrs 2 y, |φ y - φ w| ≤ C * (r + 1) := by
    rw [hφdef]
    exact hC S hS z hzS z (r + 1) (by linarith)
  have hbound := (abs_edge_sum_le hSr φ hφ0 e he).trans (mul_le_mul_of_nonneg_left hgr hlam)
  have hlow := (abs_le.1 hbound).1
  have hhz : h z = f z := by rw [hhv, zdNorm_sub_self]; ring
  -- some `y ∈ ∂S` has `h(y) ≥ f(z) - C₀ λ r > 0` (lines 551-552)
  obtain ⟨y, hyB, hy⟩ := exists_ge_finsum_mul (BallExit.outerBoundary_finite _ hS) ((zd 2).laplacian φ) h
    (fun v hv => laplacian_green_nonneg hφdef hv.1) (finsum_bdry_laplacian_green hS hzS hφdef)
  have hhy : f z - max 1 (2 * C) * lam * r ≤ h y := by
    have : lam * (C * (r + 1)) ≤ lam * (max 1 (2 * C) * r) := mul_le_mul_of_nonneg_left hCr hlam
    linarith
  -- `f(y) > 0` and `y ∉ S`: `y` lies outside `𝔹^∙(z, r)` and next to it, and `f(y) > |y - z|²/4 ≥ r²/4` (line 552)
  have hfy : zdNorm (y - z) ^ 2 / 4 < f y := by
    rw [hhv] at hhy
    linarith
  have hfy0 : 0 < f y := lt_of_le_of_lt (by positivity) hfy
  obtain ⟨hyS, x, hxS, hxy⟩ := hyB
  have hyball : y ∉ zdBallAt 2 z r := fun hyb => hyS ((hmemS y).2 ⟨hyb, hfy0⟩)
  refine ⟨y, ⟨hyball, x, hSr hxS, hxy⟩, ?_⟩
  have hry : r ≤ zdNorm (y - z) := by
    by_contra hc
    exact hyball (show zdNorm (y - z) < r by linarith)
  have : r ^ 2 ≤ zdNorm (y - z) ^ 2 := pow_le_pow_left₀ (by linarith) hry 2
  linarith

end LaplacianGrowth.MultipleSources.GrowthLemma
