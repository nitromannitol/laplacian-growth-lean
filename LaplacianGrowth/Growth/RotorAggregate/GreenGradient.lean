import Mathlib.Data.Real.Sign
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.PolynomialGrowth
import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# The local gradient bound of the killed Green function: `l.greengradient-local`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the lemma `l.greengradient-local` (label line
199, statement lines 200-209, `eq:local-green-gradient` lines 203-209) and its proof (lines 213-284), on
`ℤ^d = Fin d → ℤ` with the lattice digraph `zd d`. As in the book, `f(v) = 𝒢_A(x, v)` is
`(zdKilledGreen d A x v).toReal` (`eq:thegreenkernel`, recalled at RR 193-194) and `ν = -Δf` (RR 218-219), so
`|ν| = |Δf|`.

* Step 1 (RR 217-227), `∑_v |ν(v)| = 2`: `finsum_abs_laplacian_killedGreen`, from `ν = δ_x` on `A`
  (`eq:discrete-killed-green-laplacian`, library `KilledGreen.killedGreen_poisson`), `ν ≤ 0` off `A`
  (`laplacian_killedGreen_nonneg_of_not_mem`) and `∑_v ν(v) = 0` (`finsum_laplacian_killedGreen`, summation by parts
  `Digraph.finsum_laplacian_mul_eq`).
* Step 2 (RR 229-260), `eq:green-plane-flux` (RR 230-233): the reflection `𝓡` (`planeReflection`, RR 234-235), which
  commutes with `Δ` (`laplacian_comp_planeReflection`, RR 237); the edges at a site of the half-space `Y = {v_i ≤ k}`
  (`neg_laplacian_eq_of_antisymm`, RR 240-250); the edges with both endpoints in `Y` (`sum_sign_mul_adj_nonneg`,
  RR 240-247); `Y` and its reflection partition `ℤ^d` (`sum_halfSpace_add_reflect`, RR 258); the chain of RR 251-257
  for a finitely supported `f` (`two_mul_finsum_plane_le`); and the flux bound itself, `killedGreen_plane_flux`
  (RR 259-260). `killedGreen_plane_flux_sub` is the same bound for the differences `f(v) - f(v - 𝐞_i)` (the
  substitution `v ↦ v - 𝐞_i` of RR 280), the form `eq:green-plane-flux` takes for `e = -𝐞_i` in `l.greengradbound`.
* Step 3 (RR 274-283): a ball meets at most `2s + 1` planes (`finsum_ball_le_of_plane`, RR 274-279), the substitution
  `v ↦ v - 𝐞_i`, `p ↦ p - 𝐞_i` (`finsum_ball_sub_eq`, RR 280-281), and the sum over the `2d` neighbours
  (`finsum_ball_sum_zdNbrs_le`, RR 281-283). The lemma with `C = 6d` is `killedGreen_local_gradient_le`; the book form
  (`∃ C` after `d ≥ 2`) is `greengradient_local`.

The signs are `Real.sign` (`sgn 0 = 0`, RR 239). The sums over the half-space `Y` "have finitely many nonzero terms"
(RR 240): in Lean they are finite sums over a finite set `N ∩ Y`, where `N` contains the supports of `φ` and `ν` and is
invariant under `𝓡`.
-/

namespace LaplacianGrowth.RotorAggregate

variable {d : ℕ}

/-! ### The sign function, with `sgn 0 = 0` (RR 239) -/

theorem real_sign_cases (a : ℝ) :
    (a < 0 ∧ Real.sign a = -1) ∨ (a = 0 ∧ Real.sign a = 0) ∨ (0 < a ∧ Real.sign a = 1) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inl ⟨h, Real.sign_of_neg h⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h, Real.sign_zero]⟩)
  · exact Or.inr (Or.inr ⟨h, Real.sign_of_pos h⟩)

/-- `sgn a · a = |a|` (used at RR 250). -/
theorem real_sign_mul_self (a : ℝ) : Real.sign a * a = |a| := by
  rcases real_sign_cases a with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, abs_of_neg h]; ring
  · rw [e, h]; simp
  · rw [e, abs_of_pos h]; ring

/-- `sgn a · b ≤ |b|` (used at RR 254). -/
theorem real_sign_mul_le_abs (a b : ℝ) : Real.sign a * b ≤ |b| := by
  rcases real_sign_cases a with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · linarith [neg_abs_le b]
  · simp
  · linarith [le_abs_self b]

/-- `(a - b)(sgn a - sgn b) ≥ 0` (RR 241-247). -/
theorem real_sign_sub_mul_sub_nonneg (a b : ℝ) : 0 ≤ (a - b) * (Real.sign a - Real.sign b) := by
  rcases real_sign_cases a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ea⟩ <;>
  rcases real_sign_cases b with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, eb⟩ <;> rw [ea, eb] <;> nlinarith

/-! ### The Laplacian through the neighbour finset, and supports -/

/-- `Δf(v) = ∑_{w∼v} (f(w) - f(v))` (RR 153), with the neighbours of `v` as the finset `zdNbrs d v`. -/
theorem laplacian_eq_sum_zdNbrs (f : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    (zd d).laplacian f v = ∑ w ∈ zdNbrs d v, (f w - f v) :=
  zd_sum_head_nbrs (fun w => f w - f v) v

/-- If `f` vanishes off the finite set `F`, then `Δf` vanishes off `F` and the neighbours of its sites. -/
theorem laplacian_eq_zero_of_not_mem (f : (Fin d → ℤ) → ℝ) (F : Finset (Fin d → ℤ))
    (hF : ∀ v, f v ≠ 0 → v ∈ F) (v : Fin d → ℤ) (hv : v ∉ F ∪ F.biUnion (zdNbrs d)) :
    (zd d).laplacian f v = 0 := by
  rw [laplacian_eq_sum_zdNbrs]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hv0 : f v = 0 := by
    by_contra h
    exact hv (Finset.mem_union_left _ (hF v h))
  have hw0 : f w = 0 := by
    by_contra h
    exact hv (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨w, hF w h, mem_zdNbrs.2 ((zd_isSymmetric d v w).1 (mem_zdNbrs.1 hw))⟩))
  rw [hv0, hw0, sub_zero]

/-- The site `v + 𝐞_i` is a neighbour of `v`. -/
theorem add_single_mem_zdNbrs (v : Fin d → ℤ) (i : Fin d) : v + Pi.single i 1 ∈ zdNbrs d v :=
  mem_zdNbrs.2 ⟨_, zdAux_head_castAdd v i⟩

/-! ### Step 1 (RR 217-227): `∑_v |ν(v)| = 2` -/

section Step1

variable (A : Set (Fin d → ℤ)) (x : Fin d → ℤ)

/-- Outside `A` we have `f = 0` (RR 220), for `f = 𝒢_A(x, ·)`. -/
theorem killedGreen_toReal_eq_zero_of_not_mem {v : Fin d → ℤ} (hv : v ∉ A) :
    (zdKilledGreen d A x v).toReal = 0 := by
  rw [KilledGreenFacts.killedGreen_of_not_mem_right A x v hv, ENNReal.toReal_zero]

/-- `f = 𝒢_A(x, ·)` has finite support when `A` is finite (RR 221-222). -/
theorem killedGreen_support_finite (hA : A.Finite) :
    (Function.support fun v => (zdKilledGreen d A x v).toReal).Finite :=
  hA.subset fun v hv => by
    by_contra h
    exact hv (killedGreen_toReal_eq_zero_of_not_mem A x h)

/-- Outside `A`, `ν(v) = -∑_{w∼v} f(w) ≤ 0` (RR 220-221), since `f = 0` off `A` and `f ≥ 0`: in terms of `Δf = -ν`,
`Δf(v) ≥ 0`. -/
theorem laplacian_killedGreen_nonneg_of_not_mem {v : Fin d → ℤ} (hv : v ∉ A) :
    0 ≤ (zd d).laplacian (fun w => (zdKilledGreen d A x w).toReal) v := by
  rw [laplacian_eq_sum_zdNbrs, killedGreen_toReal_eq_zero_of_not_mem A x hv]
  exact Finset.sum_nonneg fun w _ => by rw [sub_zero]; exact ENNReal.toReal_nonneg

/-- `∑_v ν(v) = 0` (RR 221-223): since `f` has finite support, summation by parts (`Digraph.finsum_laplacian_mul_eq`)
against the constant `1`, whose Laplacian vanishes, gives `∑_v Δf(v) = 0`; this is the book's "each edge contributes two
terms of opposite signs". -/
theorem finsum_laplacian_killedGreen (hA : A.Finite) :
    ∑ᶠ v, (zd d).laplacian (fun w => (zdKilledGreen d A x w).toReal) v = 0 := by
  have h := Digraph.finsum_laplacian_mul_eq (zd d) (zd_isSimple d) (zd_isSymmetric d) _ (fun _ => (1 : ℝ))
    (killedGreen_support_finite A x hA)
  have h1 : ∀ v, (zd d).laplacian (fun _ => (1 : ℝ)) v = 0 := fun v => by simp [Digraph.laplacian]
  simpa [h1] using h

/-- Step 1 (RR 217-227): `∑_{v ∈ ℤ^d} |ν(v)| = 2` for `ν = -Δf`, `f = 𝒢_A(x, ·)`, `A` finite and `x ∈ A`. By
`eq:discrete-killed-green-laplacian` `ν = δ_x` on `A` (RR 219), and `ν ≤ 0` off `A` (RR 220-221), so
`|ν| = 2δ_x - ν`; summing, with `∑_v ν(v) = 0` (RR 221-223), gives `2` ("Hence", RR 223). -/
theorem finsum_abs_laplacian_killedGreen (hd : 1 ≤ d) (hA : A.Finite) (hx : x ∈ A) :
    ∑ᶠ v, |(zd d).laplacian (fun w => (zdKilledGreen d A x w).toReal) v| = 2 := by
  classical
  obtain ⟨f, hfdef⟩ : ∃ f : (Fin d → ℤ) → ℝ, f = fun w => (zdKilledGreen d A x w).toReal := ⟨_, rfl⟩
  rw [← hfdef]
  have hpois : ∀ v ∈ A, (zd d).laplacian f v = -(if v = x then 1 else 0) := fun v hv => by
    rw [hfdef]
    exact KilledGreen.killedGreen_poisson hd A hA x v hv
  have hout : ∀ v, v ∉ A → 0 ≤ (zd d).laplacian f v := fun v hv => by
    rw [hfdef]
    exact laplacian_killedGreen_nonneg_of_not_mem A x hv
  have hsum : ∑ᶠ v, (zd d).laplacian f v = 0 := by
    rw [hfdef]
    exact finsum_laplacian_killedGreen A x hA
  have hF : ∀ v, f v ≠ 0 → v ∈ hA.toFinset := fun v hv => by
    rw [Set.Finite.mem_toFinset]
    by_contra h
    rw [hfdef] at hv
    exact hv (killedGreen_toReal_eq_zero_of_not_mem A x h)
  -- `|ν| = 2 δ_x - ν`
  have hpt : ∀ v, |(zd d).laplacian f v| = (zd d).laplacian f v + 2 * (if v = x then 1 else 0) := by
    intro v
    by_cases hv : v ∈ A
    · rw [hpois v hv]
      split_ifs <;> norm_num
    · have hvx : v ≠ x := fun h => hv (h ▸ hx)
      rw [if_neg hvx, abs_of_nonneg (hout v hv)]
      ring
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin d → ℤ), T = hA.toFinset ∪ hA.toFinset.biUnion (zdNbrs d) := ⟨_, rfl⟩
  have hsuppT : Function.support ((zd d).laplacian f) ⊆ ↑T := fun v hv => by
    by_contra h
    rw [hT] at h
    exact hv (laplacian_eq_zero_of_not_mem f _ hF v h)
  have hsuppT' : Function.support (fun v => |(zd d).laplacian f v|) ⊆ ↑T := fun v hv =>
    hsuppT fun h => hv (by simp [h])
  have hxT : x ∈ T := by
    rw [hT]
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset hA).2 hx)
  rw [finsum_eq_sum_of_support_subset _ hsuppT', Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_add_distrib,
    ← finsum_eq_sum_of_support_subset _ hsuppT, hsum, ← Finset.mul_sum, Finset.sum_ite_eq' T x, if_pos hxT]
  norm_num

end Step1

/-! ### The reflection `𝓡` in the plane `{v_i = k + 1/2}` (RR 234-235) -/

section Reflection

variable (i : Fin d) (k : ℤ)

/-- The map `v ↦ v + (2k + 1 - 2v_i) 𝐞_i` (RR 234), written with `Pi.single i c = c 𝐞_i`. -/
def planeReflectionFun (v : Fin d → ℤ) : Fin d → ℤ := v + Pi.single i (2 * k + 1 - 2 * v i)

theorem planeReflectionFun_apply_self (v : Fin d → ℤ) : planeReflectionFun i k v i = 2 * k + 1 - v i := by
  simp only [planeReflectionFun, Pi.add_apply, Pi.single_eq_same]
  ring

theorem planeReflectionFun_apply_of_ne {j : Fin d} (h : j ≠ i) (v : Fin d → ℤ) :
    planeReflectionFun i k v j = v j := by
  simp only [planeReflectionFun, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem planeReflectionFun_involutive : Function.Involutive (planeReflectionFun i k) := by
  intro v
  funext j
  by_cases hj : j = i
  · subst hj
    rw [planeReflectionFun_apply_self, planeReflectionFun_apply_self]
    ring
  · rw [planeReflectionFun_apply_of_ne i k hj, planeReflectionFun_apply_of_ne i k hj]

/-- The reflection `𝓡v = v + (2k + 1 - 2v_i) 𝐞_i` of `v` in the plane `{v_i = k + 1/2}` (RR 234-235), as a permutation
of `ℤ^d` (an involution). -/
def planeReflection : Equiv.Perm (Fin d → ℤ) :=
  Function.Involutive.toPerm (planeReflectionFun i k) (planeReflectionFun_involutive i k)

theorem planeReflection_apply (v : Fin d → ℤ) :
    planeReflection i k v = v + Pi.single i (2 * k + 1 - 2 * v i) := rfl

theorem planeReflection_apply_self (v : Fin d → ℤ) : planeReflection i k v i = 2 * k + 1 - v i :=
  planeReflectionFun_apply_self i k v

theorem planeReflection_apply_of_ne {j : Fin d} (h : j ≠ i) (v : Fin d → ℤ) : planeReflection i k v j = v j :=
  planeReflectionFun_apply_of_ne i k h v

theorem planeReflection_planeReflection (v : Fin d → ℤ) : planeReflection i k (planeReflection i k v) = v :=
  planeReflectionFun_involutive i k v

/-- `𝓡` exchanges `Y = {v_i ≤ k}` and its complement (RR 258). -/
theorem planeReflection_le_iff (v : Fin d → ℤ) : planeReflection i k v i ≤ k ↔ ¬ v i ≤ k := by
  rw [planeReflection_apply_self]
  omega

/-- `𝓡v = v + 𝐞_i` when `v_i = k` (RR 249). -/
theorem planeReflection_of_eq {v : Fin d → ℤ} (hv : v i = k) : planeReflection i k v = v + Pi.single i 1 := by
  rw [planeReflection_apply, hv, show 2 * k + 1 - 2 * k = (1 : ℤ) by ring]

/-- `𝓡` is an automorphism of the lattice `ℤ^d`: it preserves `∑_j |x_j - y_j|`. -/
theorem planeReflection_isAutomorphism : (zd d).IsAutomorphism (planeReflection i k) := by
  refine zd_aut_of_sum_abs _ fun x y => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [planeReflection_apply_self, planeReflection_apply_self,
      show 2 * k + 1 - x j - (2 * k + 1 - y j) = -(x j - y j) by ring, abs_neg]
  · rw [planeReflection_apply_of_ne i k hj, planeReflection_apply_of_ne i k hj]

/-- Reflection commutes with `Δ` (RR 237): `Δ(f ∘ 𝓡)(v) = Δf(𝓡v)`. -/
theorem laplacian_comp_planeReflection (f : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    (zd d).laplacian (fun w => f (planeReflection i k w)) v = (zd d).laplacian f (planeReflection i k v) := by
  rw [laplacian_eq_sum_zdNbrs, laplacian_eq_sum_zdNbrs, zdNbrs_aut _ (planeReflection_isAutomorphism i k),
    Finset.sum_image fun a _ b _ h => (planeReflection i k).injective h]

end Reflection

/-! ### Step 2 (RR 229-260): the flux through a plane, `eq:green-plane-flux` -/

section Step2

variable (i : Fin d) (k : ℤ)

/-- An edge at a site `v ∈ Y = {v_i ≤ k}` that leaves `Y` joins `v`, with `v_i = k`, to `v + 𝐞_i` (RR 248-249). -/
theorem eq_add_single_of_mem_zdNbrs {v w : Fin d → ℤ} (hw : w ∈ zdNbrs d v) (hv : v i ≤ k) (hwk : ¬ w i ≤ k) :
    v i = k ∧ w = v + Pi.single i 1 := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := mem_zdNbrs.1 hw
  have hm' : m < 2 * d := hm
  by_cases hmd : m < d
  · rw [zdAux_head_lt v m hm' hmd] at hwk ⊢
    by_cases hij : i = ⟨m, hmd⟩
    · subst hij
      simp only [Pi.add_apply, Pi.single_eq_same] at hwk
      exact ⟨by omega, rfl⟩
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at hwk
      exact absurd hv hwk
  · rw [zdAux_head_ge v m hm' hmd] at hwk
    exfalso
    apply hwk
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> omega

/-- The edges at a site `v ∈ Y = {v_i ≤ k}` (RR 240-250), for `φ` with `φ ∘ 𝓡 = -φ` (RR 238). Let `M ⊆ Y` be a finite
set containing the neighbours of `v` in `Y`. Then
`-Δφ(v) = ∑_{w ∈ M, w ∼ v} (φ(v) - φ(w)) + [v_i = k] 2φ(v)`:
the edges from `v` to `w ∈ Y` give the first sum, and the only other edge at `v` joins `v`, with `v_i = k`, to
`v + 𝐞_i = 𝓡v`, where `φ(v) - φ(𝓡v) = 2φ(v)` (RR 248-250). -/
theorem neg_laplacian_eq_of_antisymm (φ : (Fin d → ℤ) → ℝ) (hφ : ∀ v, φ (planeReflection i k v) = -φ v)
    (M : Finset (Fin d → ℤ)) (hMY : ∀ w ∈ M, w i ≤ k) {v : Fin d → ℤ} (hv : v i ≤ k)
    (hvM : ∀ w ∈ zdNbrs d v, w i ≤ k → w ∈ M) :
    -(zd d).laplacian φ v =
      (∑ w ∈ M, if w ∈ zdNbrs d v then φ v - φ w else 0) + if v i = k then 2 * φ v else 0 := by
  classical
  rw [laplacian_eq_sum_zdNbrs, ← Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not (zdNbrs d v) (fun w => w i ≤ k)]
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun w _ => by ring
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hw, hwk⟩ => ⟨hvM w hw hwk, hw⟩, fun ⟨hwM, hw⟩ => ⟨hw, hMY w hwM⟩⟩
  · split_ifs with hvk
    · rw [Finset.sum_eq_single_of_mem (v + Pi.single i 1)]
      · rw [← planeReflection_of_eq i k hvk, hφ]
        ring
      · rw [Finset.mem_filter]
        refine ⟨add_single_mem_zdNbrs v i, ?_⟩
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · intro w hw hne
        rw [Finset.mem_filter] at hw
        exact absurd (eq_add_single_of_mem_zdNbrs i k hw.1 hv hw.2).2 hne
    · refine Finset.sum_eq_zero fun w hw => ?_
      rw [Finset.mem_filter] at hw
      exact absurd (eq_add_single_of_mem_zdNbrs i k hw.1 hv hw.2).1 hvk

/-- The edges with both endpoints in a finite set `M` (RR 240-247): each edge `{v, w}` is counted from both of its
endpoints, and together they contribute `(φ(v) - φ(w))(sgn φ(v) - sgn φ(w)) ≥ 0`, so
`∑_{v ∈ M} ∑_{w ∈ M, w ∼ v} sgn φ(v) (φ(v) - φ(w)) ≥ 0`. -/
theorem sum_sign_mul_adj_nonneg (φ : (Fin d → ℤ) → ℝ) (M : Finset (Fin d → ℤ)) :
    0 ≤ ∑ v ∈ M, ∑ w ∈ M, if w ∈ zdNbrs d v then Real.sign (φ v) * (φ v - φ w) else 0 := by
  have hswap : (∑ v ∈ M, ∑ w ∈ M, if w ∈ zdNbrs d v then Real.sign (φ v) * (φ v - φ w) else 0) =
      ∑ v ∈ M, ∑ w ∈ M, if w ∈ zdNbrs d v then Real.sign (φ w) * (φ w - φ v) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    have h : v ∈ zdNbrs d w ↔ w ∈ zdNbrs d v := by
      rw [mem_zdNbrs, mem_zdNbrs]
      exact zd_isSymmetric d w v
    exact if_congr h rfl rfl
  have hsum : 0 ≤ ∑ v ∈ M, ∑ w ∈ M, ((if w ∈ zdNbrs d v then Real.sign (φ v) * (φ v - φ w) else 0) +
      (if w ∈ zdNbrs d v then Real.sign (φ w) * (φ w - φ v) else 0)) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · have e : Real.sign (φ v) * (φ v - φ w) + Real.sign (φ w) * (φ w - φ v) =
          (φ v - φ w) * (Real.sign (φ v) - Real.sign (φ w)) := by ring
      rw [e]
      exact real_sign_sub_mul_sub_nonneg _ _
    · simp
  simp only [Finset.sum_add_distrib] at hsum
  rw [← hswap] at hsum
  linarith

/-- `Y = {v_i ≤ k}` and its reflection partition `ℤ^d` (RR 258): for a finite set `N` with `𝓡(N) ⊆ N`,
`∑_{v ∈ N ∩ Y} (h(v) + h(𝓡v)) = ∑_{v ∈ N} h(v)`. -/
theorem sum_halfSpace_add_reflect (N : Finset (Fin d → ℤ)) (hN : ∀ v ∈ N, planeReflection i k v ∈ N)
    (h : (Fin d → ℤ) → ℝ) :
    ∑ v ∈ N.filter (fun v => v i ≤ k), (h v + h (planeReflection i k v)) = ∑ v ∈ N, h v := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not N (fun v => v i ≤ k) h]
  congr 1
  refine Finset.sum_nbij' (planeReflection i k) (planeReflection i k) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hN v hv.1, fun h' => (planeReflection_le_iff i k v).1 h' hv.2⟩
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hN v hv.1, (planeReflection_le_iff i k v).2 hv.2⟩
  · intro v _
    exact planeReflection_planeReflection i k v
  · intro v _
    exact planeReflection_planeReflection i k v
  · intro v _
    rfl

/-- RR 240, "all these sums have finitely many nonzero terms": for a finitely supported `f` there is a finite set `N`,
invariant under `𝓡`, containing the support of `φ = f - f ∘ 𝓡` with its neighbours, and the support of `ν = -Δf`. -/
theorem exists_finset_plane_support (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) :
    ∃ N : Finset (Fin d → ℤ),
      (∀ v, f v - f (planeReflection i k v) ≠ 0 → v ∈ N ∧ ∀ w ∈ zdNbrs d v, w ∈ N) ∧
      (∀ v ∈ N, planeReflection i k v ∈ N) ∧ (∀ v, (zd d).laplacian f v ≠ 0 → v ∈ N) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin d → ℤ), F = hf.toFinset := ⟨_, rfl⟩
  have hfF : ∀ v, f v ≠ 0 → v ∈ F := fun v hv => by
    rw [hF]
    exact hf.mem_toFinset.2 hv
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin d → ℤ), Q = F ∪ F.image (planeReflection i k) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin d → ℤ), N = Q ∪ Q.biUnion (zdNbrs d) := ⟨_, rfl⟩
  have hφQ : ∀ v, f v - f (planeReflection i k v) ≠ 0 → v ∈ Q := by
    intro v hv
    rw [hQ]
    by_cases h0 : f v = 0
    · have h1 : f (planeReflection i k v) ≠ 0 := by
        intro h1
        apply hv
        rw [h0, h1, sub_zero]
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hfF _ h1, planeReflection_planeReflection i k v⟩)
    · exact Finset.mem_union_left _ (hfF v h0)
  have hQN : ∀ v ∈ Q, v ∈ N := fun v hv => by
    rw [hN]
    exact Finset.mem_union_left _ hv
  have hQnbrs : ∀ v ∈ Q, ∀ w ∈ zdNbrs d v, w ∈ N := fun v hv w hw => by
    rw [hN]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, hw⟩)
  have hQR : ∀ v ∈ Q, planeReflection i k v ∈ Q := by
    intro v hv
    rw [hQ] at hv ⊢
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      rw [planeReflection_planeReflection]
      exact Finset.mem_union_left _ hu
  refine ⟨N, fun v hv => ⟨hQN v (hφQ v hv), hQnbrs v (hφQ v hv)⟩, ?_, ?_⟩
  · intro v hv
    rw [hN] at hv
    rcases Finset.mem_union.1 hv with h | h
    · exact hQN _ (hQR v h)
    · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.1 h
      refine hQnbrs _ (hQR u hu) _ ?_
      rw [zdNbrs_aut _ (planeReflection_isAutomorphism i k)]
      exact Finset.mem_image_of_mem _ hvu
  · intro v hv
    by_contra h
    apply hv
    refine laplacian_eq_zero_of_not_mem f F hfF v fun h' => h ?_
    rcases Finset.mem_union.1 h' with h' | h'
    · exact hQN _ (by rw [hQ]; exact Finset.mem_union_left _ h')
    · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.1 h'
      exact hQnbrs u (by rw [hQ]; exact Finset.mem_union_left _ hu) v hvu

/-- Step 2 for a finitely supported `f` (RR 234-258). Let `φ = f - f ∘ 𝓡` and `ν = -Δf`. Then
`-Δφ = ν - ν ∘ 𝓡` and `φ ∘ 𝓡 = -φ` (RR 237-238), and the sum of `sgn φ(v) (-Δφ(v))` over `v ∈ Y` gives (RR 251-257)
`2 ∑_{v_i = k} |φ(v)| ≤ ∑_{v ∈ Y} sgn φ(v) (ν(v) - ν(𝓡v)) ≤ ∑_{v ∈ Y} (|ν(v)| + |ν(𝓡v)|) = ∑_v |ν(v)|`,
the equality because `Y` and its reflection partition `ℤ^d` (RR 258). Since `φ(v) = f(v) - f(v + 𝐞_i)` when `v_i = k`
(RR 259), the left side is `2 ∑_{v_i = k} |f(v) - f(v + 𝐞_i)|`. The sums over `Y` are taken over `N ∩ Y`, where the
finite set `N` contains the supports of `φ` and `ν`, the neighbours of the support of `φ`, and is invariant under `𝓡`
(RR 240: "all these sums have finitely many nonzero terms", `exists_finset_plane_support`). -/
theorem two_mul_finsum_plane_le (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) :
    2 * ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k}, |f v - f (v + Pi.single i 1)| ≤
      ∑ᶠ v, |(zd d).laplacian f v| := by
  classical
  -- `φ = f - f ∘ 𝓡` (RR 237)
  obtain ⟨φ, hφdef⟩ : ∃ φ : (Fin d → ℤ) → ℝ, φ = fun v => f v - f (planeReflection i k v) := ⟨_, rfl⟩
  have hφ : ∀ v, φ v = f v - f (planeReflection i k v) := fun v => by rw [hφdef]
  -- `φ ∘ 𝓡 = -φ` (RR 238)
  have hφR : ∀ v, φ (planeReflection i k v) = -φ v := fun v => by
    rw [hφ, hφ, planeReflection_planeReflection]
    ring
  -- `-Δφ = ν - ν ∘ 𝓡` (RR 237-238)
  have hlap : ∀ v, -(zd d).laplacian φ v =
      -(zd d).laplacian f v - -(zd d).laplacian f (planeReflection i k v) := fun v => by
    rw [hφdef, KilledGreen.laplacian_sub_apply f (fun w => f (planeReflection i k w)),
      laplacian_comp_planeReflection]
    ring
  -- finite sets carrying the nonzero terms (RR 240)
  obtain ⟨N, hφN, hNR, hνN⟩ := exists_finset_plane_support i k f hf
  have hφQN : ∀ v, φ v ≠ 0 → v ∈ N ∧ ∀ w ∈ zdNbrs d v, w ∈ N := fun v hv => hφN v (by rw [← hφ]; exact hv)
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin d → ℤ), M = N.filter (fun v => v i ≤ k) := ⟨_, rfl⟩
  have hMY : ∀ w ∈ M, w i ≤ k := fun w hw => by
    rw [hM, Finset.mem_filter] at hw
    exact hw.2
  -- each site of `Y` (RR 240-250): `sgn φ(v) (-Δφ(v)) = ∑_{w ∈ Y, w ∼ v} sgn φ(v) (φ(v) - φ(w)) + [v_i = k] 2|φ(v)|`
  have hsite : ∀ v ∈ M, Real.sign (φ v) * -(zd d).laplacian φ v =
      (∑ w ∈ M, if w ∈ zdNbrs d v then Real.sign (φ v) * (φ v - φ w) else 0) +
        if v i = k then 2 * |φ v| else 0 := by
    intro v hv
    have hvk : v i ≤ k := hMY v hv
    by_cases h0 : φ v = 0
    · simp [h0, Real.sign_zero]
    · have hvM : ∀ w ∈ zdNbrs d v, w i ≤ k → w ∈ M := fun w hw hwk => by
        rw [hM, Finset.mem_filter]
        exact ⟨(hφQN v h0).2 w hw, hwk⟩
      rw [neg_laplacian_eq_of_antisymm i k φ hφR M hMY hvk hvM, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      · split_ifs
        · rw [← real_sign_mul_self]
          ring
        · ring
  -- the sum over `Y` (RR 250-253)
  have hY : ∑ v ∈ M, Real.sign (φ v) * -(zd d).laplacian φ v =
      (∑ v ∈ M, ∑ w ∈ M, if w ∈ zdNbrs d v then Real.sign (φ v) * (φ v - φ w) else 0) +
        2 * ∑ v ∈ M.filter (fun v => v i = k), |φ v| := by
    rw [Finset.sum_congr rfl hsite, Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  -- the edges with both endpoints in `Y` (RR 240-247)
  have hE := sum_sign_mul_adj_nonneg φ M
  -- `sgn φ(v) (ν(v) - ν(𝓡v)) ≤ |ν(v)| + |ν(𝓡v)|` (RR 254)
  have hH : ∑ v ∈ M, Real.sign (φ v) * -(zd d).laplacian φ v ≤
      ∑ v ∈ M, (|(zd d).laplacian f v| + |(zd d).laplacian f (planeReflection i k v)|) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hlap v]
    have h1 := real_sign_mul_le_abs (φ v)
      (-(zd d).laplacian f v - -(zd d).laplacian f (planeReflection i k v))
    have h2 : |-(zd d).laplacian f v - -(zd d).laplacian f (planeReflection i k v)| ≤
        |(zd d).laplacian f v| + |(zd d).laplacian f (planeReflection i k v)| := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [neg_abs_le ((zd d).laplacian f v), le_abs_self ((zd d).laplacian f v),
        neg_abs_le ((zd d).laplacian f (planeReflection i k v)),
        le_abs_self ((zd d).laplacian f (planeReflection i k v))]
    linarith
  -- `Y` and its reflection partition `ℤ^d` (RR 258)
  have hI : ∑ v ∈ M, (|(zd d).laplacian f v| + |(zd d).laplacian f (planeReflection i k v)|) =
      ∑ v ∈ N, |(zd d).laplacian f v| := by
    rw [hM]
    exact sum_halfSpace_add_reflect i k N hNR fun v => |(zd d).laplacian f v|
  have hJ : ∑ᶠ v, |(zd d).laplacian f v| = ∑ v ∈ N, |(zd d).laplacian f v| :=
    finsum_eq_sum_of_support_subset _ fun v hv => Finset.mem_coe.2 (hνN v fun h => hv (by simp [h]))
  -- `φ(v) = f(v) - f(v + 𝐞_i)` when `v_i = k` (RR 259)
  have hK : ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k}, |f v - f (v + Pi.single i 1)| =
      ∑ v ∈ M.filter (fun v => v i = k), |φ v| := by
    rw [finsum_mem_congr (s := {v : Fin d → ℤ | v i = k}) (g := fun v => |φ v|) rfl fun v hv => by
      rw [hφ, planeReflection_of_eq i k hv]]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext v
    constructor
    · rintro ⟨hv, h0⟩
      have hv' : v i = k := hv
      refine ⟨?_, h0⟩
      have hφ0 : φ v ≠ 0 := fun h => h0 (by simp [h])
      rw [Finset.mem_coe, Finset.mem_filter, hM, Finset.mem_filter]
      exact ⟨⟨(hφQN v hφ0).1, le_of_eq hv'⟩, hv'⟩
    · rintro ⟨hv, h0⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact ⟨hv.2, h0⟩
  rw [hK, hJ, ← hI]
  linarith

/-- `eq:green-plane-flux` (RR 229-233, proof 234-260): for `A` finite, `x ∈ A`, `1 ≤ i ≤ d` and an integer `k`,
`∑_{v_i = k} |𝒢_A(x, v) - 𝒢_A(x, v + 𝐞_i)| ≤ 1`: Step 2 (`two_mul_finsum_plane_le`) with Step 1
(`finsum_abs_laplacian_killedGreen`). -/
theorem killedGreen_plane_flux (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ) (hx : x ∈ A) :
    ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k},
        |(zdKilledGreen d A x v).toReal - (zdKilledGreen d A x (v + Pi.single i 1)).toReal| ≤ 1 := by
  have h := two_mul_finsum_plane_le i k (fun v => (zdKilledGreen d A x v).toReal)
    (killedGreen_support_finite A x hA)
  rw [finsum_abs_laplacian_killedGreen A x hd hA hx] at h
  linarith

/-- `eq:green-plane-flux` for the differences `f(v) - f(v - 𝐞_i)`: `∑_{v_i = k} |𝒢_A(x, v) - 𝒢_A(x, v - 𝐞_i)| ≤ 1`.
The substitution `v ↦ v - 𝐞_i` of RR 280 turns it into `eq:green-plane-flux` for the plane `{v_i = k - 1}`; this is the
form of `eq:green-plane-flux` for the direction `e = -𝐞_i` in `l.greengradbound` (RR 328-330). -/
theorem killedGreen_plane_flux_sub (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ)
    (hx : x ∈ A) :
    ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k},
        |(zdKilledGreen d A x v).toReal - (zdKilledGreen d A x (v - Pi.single i 1)).toReal| ≤ 1 := by
  rw [finsum_mem_eq_of_bijOn (fun v : Fin d → ℤ => v - Pi.single i 1)
    (g := fun u => |(zdKilledGreen d A x u).toReal - (zdKilledGreen d A x (u + Pi.single i 1)).toReal|)
    (t := {u : Fin d → ℤ | u i = k - 1}) ⟨?_, ?_, ?_⟩ ?_]
  · exact killedGreen_plane_flux i (k - 1) hd A hA x hx
  · intro v (hv : v i = k)
    show (v - Pi.single i 1 : Fin d → ℤ) i = k - 1
    simp only [Pi.sub_apply, Pi.single_eq_same, hv]
  · intro a _ b _ h
    exact sub_left_injective h
  · intro u (hu : u i = k - 1)
    refine ⟨u + Pi.single i 1, ?_, add_sub_cancel_right u _⟩
    show (u + Pi.single i 1 : Fin d → ℤ) i = k
    simp only [Pi.add_apply, Pi.single_eq_same, hu]
    ring
  · intro v _
    simp only [sub_add_cancel]
    exact abs_sub_comm _ _

end Step2

/-! ### Step 3 (RR 274-283): the sum over a ball -/

section Step3

/-- Step 3, first display (RR 274-279): the ball `𝔹^∙(p, s)` meets at most `2s + 1` of the planes `{v_i = k}`, so a
nonnegative finitely supported `h` whose sum over each plane is at most `1` (as `|f(v) - f(v + 𝐞_i)|` is, by
`eq:green-plane-flux`) has `∑_{v ∈ 𝔹^∙(p, s)} h(v) ≤ 2s + 1`. -/
theorem finsum_ball_le_of_plane (h : (Fin d → ℤ) → ℝ) (hnn : ∀ v, 0 ≤ h v) (hfin : (Function.support h).Finite)
    (i : Fin d) (hflux : ∀ k : ℤ, ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k}, h v ≤ 1) (p : Fin d → ℤ) {s : ℝ}
    (hs : 0 ≤ s) :
    ∑ᶠ v ∈ zdBallAt d p s, h v ≤ 2 * s + 1 := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin d → ℤ), ∀ v, v ∈ H ↔ h v ≠ 0 :=
    ⟨hfin.toFinset, fun v => by rw [Set.Finite.mem_toFinset, Function.mem_support]⟩
  have hsum : ∀ S : Set (Fin d → ℤ), ∑ᶠ v ∈ S, h v = ∑ v ∈ H.filter (· ∈ S), h v := by
    intro S
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext v
    simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_setOf_eq, Function.mem_support, hH]
    tauto
  -- the planes `{v_i = c}` that meet the ball have `⌈p_i - s⌉ ≤ c ≤ ⌊p_i + s⌋`
  have hmaps : ∀ v ∈ H.filter (· ∈ zdBallAt d p s), v i ∈ Finset.Icc ⌈(p i : ℝ) - s⌉ ⌊(p i : ℝ) + s⌋ := by
    intro v hv
    have hv' : zdNorm (v - p) < s := (Finset.mem_filter.1 hv).2
    have hc : |(((v - p) i : ℤ) : ℝ)| < s := lt_of_le_of_lt (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (v - p) i) hv'
    have hc' : |(v i : ℝ) - p i| < s := by simpa using hc
    rw [abs_lt] at hc'
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ c ∈ Finset.Icc ⌈(p i : ℝ) - s⌉ ⌊(p i : ℝ) + s⌋,
          ∑ v ∈ (H.filter (· ∈ zdBallAt d p s)).filter (fun v => v i = c), h v
      ≤ ∑ _c ∈ Finset.Icc ⌈(p i : ℝ) - s⌉ ⌊(p i : ℝ) + s⌋, (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ => le_trans ?_ (hflux c)
        rw [hsum]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
    _ = ((Finset.Icc ⌈(p i : ℝ) - s⌉ ⌊(p i : ℝ) + s⌋).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 * s + 1 := by
        have hb := Int.floor_le ((p i : ℝ) + s)
        have ha := Int.le_ceil ((p i : ℝ) - s)
        by_cases hab : ⌈(p i : ℝ) - s⌉ ≤ ⌊(p i : ℝ) + s⌋ + 1
        · have h1 := Int.card_Icc_of_le _ _ hab
          have h2 : ((Finset.Icc ⌈(p i : ℝ) - s⌉ ⌊(p i : ℝ) + s⌋).card : ℝ) =
              ((⌊(p i : ℝ) + s⌋ + 1 - ⌈(p i : ℝ) - s⌉ : ℤ) : ℝ) := by
            exact_mod_cast h1
          rw [h2]
          push_cast
          linarith
        · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.card_empty, Nat.cast_zero]
          linarith

/-- Step 3, the substitution of RR 280: replacing `v` by `v - 𝐞_i` and `p` by `p - 𝐞_i`,
`∑_{v ∈ 𝔹^∙(p, s)} |f(v) - f(v - 𝐞_i)| = ∑_{u ∈ 𝔹^∙(p - 𝐞_i, s)} |f(u) - f(u + 𝐞_i)|`. -/
theorem finsum_ball_sub_eq (f : (Fin d → ℤ) → ℝ) (i : Fin d) (p : Fin d → ℤ) (s : ℝ) :
    ∑ᶠ v ∈ zdBallAt d p s, |f v - f (v - Pi.single i 1)| =
      ∑ᶠ u ∈ zdBallAt d (p - Pi.single i 1) s, |f u - f (u + Pi.single i 1)| := by
  refine finsum_mem_eq_of_bijOn (fun v => v - Pi.single i 1) ⟨?_, ?_, ?_⟩ ?_
  · intro v (hv : zdNorm (v - p) < s)
    show zdNorm (v - Pi.single i 1 - (p - Pi.single i 1)) < s
    rw [sub_sub_sub_cancel_right]
    exact hv
  · intro a _ b _ h
    exact sub_left_injective h
  · intro u (hu : zdNorm (u - (p - Pi.single i 1)) < s)
    refine ⟨u + Pi.single i 1, ?_, add_sub_cancel_right u _⟩
    show zdNorm (u + Pi.single i 1 - p) < s
    rw [show u + Pi.single i 1 - p = u - (p - Pi.single i 1) by abel]
    exact hu
  · intro v _
    simp only [sub_add_cancel]
    exact abs_sub_comm _ _

/-- Step 3 (RR 274-283) for a finitely supported `f` satisfying `eq:green-plane-flux` in every direction: summing the
bounds `2s + 1` for the differences `f(v) - f(v + 𝐞_i)` and `f(v) - f(v - 𝐞_i)` over the `2d` neighbours of `v`,
`∑_{y ∈ 𝔹^∙(p, s)} ∑_{z∼y} |f(y) - f(z)| ≤ 2d(2s + 1) ≤ 6ds` for `s ≥ 1`. -/
theorem finsum_ball_sum_zdNbrs_le (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite)
    (hflux : ∀ (i : Fin d) (k : ℤ), ∑ᶠ v ∈ {v : Fin d → ℤ | v i = k}, |f v - f (v + Pi.single i 1)| ≤ 1)
    (p : Fin d → ℤ) {s : ℝ} (hs : 1 ≤ s) :
    ∑ᶠ y ∈ zdBallAt d p s, ∑ z ∈ zdNbrs d y, |f y - f z| ≤ 6 * d * s := by
  classical
  have hball : (zdBallAt d p s).Finite :=
    Set.Finite.preimage (f := fun y => y - p) (fun a _ b _ h => sub_left_injective h)
      (PolynomialGrowth.finite_zdBall s)
  have hsupp : ∀ j : Fin d, (Function.support fun v => |f v - f (v + Pi.single j 1)|).Finite := by
    intro j
    refine (hf.union (hf.image fun v => v - Pi.single j 1)).subset fun v hv => ?_
    by_cases h0 : f v = 0
    · refine Or.inr ⟨v + Pi.single j 1, fun h1 => hv ?_, add_sub_cancel_right v _⟩
      simp [h0, h1]
    · exact Or.inl h0
  have hplus : ∀ (q : Fin d → ℤ) (j : Fin d), ∑ᶠ v ∈ zdBallAt d q s, |f v - f (v + Pi.single j 1)| ≤ 2 * s + 1 :=
    fun q j => finsum_ball_le_of_plane _ (fun _ => abs_nonneg _) (hsupp j) j (hflux j) q (by linarith)
  have hminus : ∀ j : Fin d, ∑ᶠ v ∈ zdBallAt d p s, |f v - f (v - Pi.single j 1)| ≤ 2 * s + 1 := fun j => by
    rw [finsum_ball_sub_eq]
    exact hplus _ j
  have e1 : ∀ y, ∑ z ∈ zdNbrs d y, |f y - f z| =
      ∑ j : Fin d, (|f y - f (y + Pi.single j 1)| + |f y - f (y - Pi.single j 1)|) := fun y =>
    (zd_sum_head_nbrs (fun z => |f y - f z|) y).symm.trans (zd_sum_head (fun z => |f y - f z|) y)
  rw [finsum_mem_eq_finite_toFinset_sum _ hball, Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_comm]
  calc ∑ j : Fin d, ∑ y ∈ hball.toFinset, (|f y - f (y + Pi.single j 1)| + |f y - f (y - Pi.single j 1)|)
      = ∑ j : Fin d, ((∑ᶠ y ∈ zdBallAt d p s, |f y - f (y + Pi.single j 1)|) +
          ∑ᶠ y ∈ zdBallAt d p s, |f y - f (y - Pi.single j 1)|) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, finsum_mem_eq_finite_toFinset_sum _ hball,
          finsum_mem_eq_finite_toFinset_sum _ hball]
    _ ≤ ∑ _j : Fin d, ((2 * s + 1) + (2 * s + 1)) :=
        Finset.sum_le_sum fun j _ => add_le_add (hplus p j) (hminus j)
    _ = 2 * d * (2 * s + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 6 * d * s := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith [mul_nonneg hd0 (sub_nonneg.2 hs)]

/-- `l.greengradient-local` with `C = 6d` (RR 198-210, proof 213-284; "This proves the lemma with `C = 6d`", RR 283):
for `A ⊂ ℤ^d` finite, `x ∈ A`, `p ∈ ℤ^d` and real `s ≥ 1`,
`∑_{y ∈ 𝔹^∙(p, s)} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ 6ds` (`eq:local-green-gradient`, RR 203-209). The argument uses
`d ≥ 1` only (through the Poisson equation `KilledGreen.killedGreen_poisson`). -/
theorem killedGreen_local_gradient_le (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ)
    (hx : x ∈ A) (p : Fin d → ℤ) (s : ℝ) (hs : 1 ≤ s) :
    ∑ᶠ y ∈ zdBallAt d p s, ∑ z ∈ zdNbrs d y,
        |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal| ≤ 6 * d * s :=
  finsum_ball_sum_zdNbrs_le (fun v => (zdKilledGreen d A x v).toReal) (killedGreen_support_finite A x hA)
    (fun i k => killedGreen_plane_flux i k hd A hA x hx) p hs

/-- `l.greengradient-local` (RR 199, statement 200-209) in the book's form: for each `d ≥ 2` there is a constant
`C = C(d)` (here `C = 6d`, RR 283) such that for every finite `A ⊂ ℤ^d`, `x ∈ A`, `p ∈ ℤ^d` and real `s ≥ 1`,
`∑_{y ∈ 𝔹^∙(p, s)} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s` (`eq:local-green-gradient`). -/
theorem greengradient_local (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ A : Set (Fin d → ℤ), A.Finite → ∀ x ∈ A, ∀ p : Fin d → ℤ, ∀ s : ℝ, 1 ≤ s →
      ∑ᶠ y ∈ zdBallAt d p s, ∑ z ∈ zdNbrs d y,
          |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal| ≤ C * s :=
  ⟨6 * d, fun A hA x hx p s hs => killedGreen_local_gradient_le (by omega) A hA x hx p s hs⟩

end Step3

end LaplacianGrowth.RotorAggregate
