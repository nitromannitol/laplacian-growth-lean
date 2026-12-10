import LaplacianGrowth.Growth.IDLA.TrenchesSymmetry

/-!
# The trenches lemma for internal DLA (`l.thetrenches`)

Book `chapter-idla-single-source.tex` at pin `65beea4`: `l.thetrenches`, statement lines 540-553, proof lines 566-603.
The main theorem is `IDLA.thetrenches`; its hypothesis `hbox` is `l.boxshells` (statement lines 440-450), the body of
`Statement.l_boxshells` verbatim, and its conclusion is the body of `Statement.l_thetrenches`.

Book-line map (lines of `chapter-idla-single-source.tex`):

* lines 548-549, the event `τ_{𝒬(0,ρ)} < ∞` and `τ_{𝒬(0,ρ)} ≤ τ_{ℤ^d∖O}`: `trenchEvent`;
* line 570, `w = ⌊h/4⌋` with `h/8 ≤ w ≤ h/4`: the hypotheses `hw`, `hh` of `trench_face`;
* lines 570-574, the walk that never enters `𝒬(0, ρ + 2w)` or reaches `ℤ^d ∖ O` by its first entrance, and the site
  `ŷ` of first entrance: `trenches_of_boxshells` (the inclusion `hsub`), with `exists_abs_eq_of_hitTime`;
* lines 574-576, the permutations of the coordinates and the reflections in the coordinate hyperplanes: `permReflect`,
  `trench_symm`, with the law of the walk under these symmetries (`driverLaw_walkPath_symm`);
* lines 576-592, the sets `S_t`, their position, disjointness and size, the choice of `t` and the sites outside `O`:
  `trench_face`;
* lines 594-597, `l.boxshells` after a translation: `zdHitProb_add` and the step `hhit` of `trench_face`;
* lines 597-600, the walk passes through the hyperplane on its way to `𝒬(0, ρ)`: `exists_coord_eq_of_le` and the
  step `hdisjE` of `trench_face`;
* lines 600-602, the strong Markov property at the first entrance time and `p = 1 - c/(2·4^{d-1})`:
  `trenches_of_boxshells` (with `Digraph.driverLaw_strongMarkov`, `Walk/StrongMarkov.lean`) and `IDLA.thetrenches`.

FILLs (steps the book leaves out): each step of the walk changes each coordinate by at most one, so the walk passes
through the hyperplane (`exists_coord_eq_of_le`) and the site of first entrance has a coordinate `±(ρ + 2w)`
(`exists_abs_eq_of_hitTime`); the law of the walk is invariant under the symmetries (`driverLaw_walkPath_symm`) and the
translations (`zdHitProb_add`); after the first entrance time the hitting times are those of the path after it
(`hitTime_eq_add_shift`); the sites of `S_t ∖ O` carry probability at least `(1/2)(h/4)^{d-1} c h^{1-d} = c/(2·4^{d-1})`
outside the event (the last step of `trench_face`); `c ≤ 1`, so that `p > 0` (`boxshells_const_le_one`).

Reading: at lines 595-596 the book applies `l.boxshells` "after a translation and a reflection". With `ŷ_1 = ρ + 2w` the
site `ŷ` lies on the side `x_1 > ρ + t` of the hyperplane `{x_1 = ρ + t}`, which is the side of `y` in `l.boxshells`
(`y_1 = h > 0`), so the translation by `-(ρ + t) 𝐞₁` alone brings the hyperplane to `Π = {x_1 = 0}`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.Trenches
variable {d : ℕ}

/-! ### The walk from the site of first entrance, in the face `ŷ_1 = ρ + 2w` (lines 576-602) -/

namespace TrenchFace

/-- The sets `S_t = {x : x_1 = ρ + t, |x_i - ŷ_i| ≤ w for 2 ≤ i ≤ d}` of the proof of `l.thetrenches`
(`chapter-idla-single-source.tex` at pin `65beea4`, lines 576-581); `i0` is the first coordinate. -/
noncomputable def S (i0 : Fin d) (ρ w : ℕ) (y : Fin d → ℤ) (t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => if i = i0 then {(ρ : ℤ) + t} else Finset.Icc (y i - w) (y i + w)

/-- Membership in the set `S_t` of the proof of `l.thetrenches` (the display of lines 577-581). -/
theorem mem_S (i0 : Fin d) (ρ w : ℕ) (y : Fin d → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    x ∈ S i0 ρ w y t ↔ x i0 = (ρ : ℤ) + t ∧ ∀ i, i ≠ i0 → |x i - y i| ≤ w := by
  simp only [S, Fintype.mem_piFinset]
  constructor
  · intro hx
    refine ⟨by simpa using hx i0, fun i hi => ?_⟩
    have := hx i
    rw [if_neg hi, Finset.mem_Icc] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h0, hrest⟩ i
    by_cases hi : i = i0
    · rw [hi, if_pos rfl, Finset.mem_singleton]
      exact h0
    · rw [if_neg hi, Finset.mem_Icc]
      have := abs_le.1 (hrest i hi)
      constructor <;> linarith [this.1, this.2]

/-- Proof of `l.thetrenches`, line 583: each `S_t` contains `(2w + 1)^{d-1}` sites. -/
theorem card_S (i0 : Fin d) (ρ w : ℕ) (y : Fin d → ℤ) (t : ℕ) : (S i0 ρ w y t).card = (2 * w + 1) ^ (d - 1) := by
  have hf : ∀ i, (if i = i0 then ({(ρ : ℤ) + t} : Finset ℤ) else Finset.Icc (y i - w) (y i + w)).card =
      if i = i0 then 1 else 2 * w + 1 := by
    intro i
    split_ifs
    · simp
    · rw [Int.card_Icc, show y i + w + 1 - (y i - w) = ((2 * w + 1 : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
  simp only [S, Fintype.card_piFinset, hf]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), if_pos rfl, one_mul,
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Proof of `l.thetrenches`, line 582: for `t ≤ w` the set `S_t` lies in `𝒬(0, ρ + 3w) ⊂ 𝒬(0, ρ + h)`, where
`ŷ ∈ 𝒬(0, ρ + 2w)` and `4w ≤ h` (line 570). -/
theorem S_subset_zdCube (i0 : Fin d) {h ρ w : ℕ} (hwh : 4 * w ≤ h) {y : Fin d → ℤ}
    (hyb : ∀ i, |y i| ≤ (ρ : ℤ) + 2 * w) {t : ℕ} (htw : t ≤ w) : S i0 ρ w y t ⊆ zdCube d 0 (ρ + h) := by
  intro x hx
  rw [mem_S] at hx
  rw [mem_zdCube]
  intro i
  simp only [Pi.zero_apply, sub_zero]
  push_cast
  by_cases hi : i = i0
  · rw [hi, hx.1, abs_le]
    constructor <;> omega
  · have h1 := abs_le.1 (hx.2 i hi)
    have h2 := abs_le.1 (hyb i)
    rw [abs_le]
    constructor <;> omega

/-- Proof of `l.thetrenches`, lines 582-583: the sets `S_t` are pairwise disjoint. -/
theorem S_disjoint (i0 : Fin d) (ρ w : ℕ) (y : Fin d → ℤ) {t t' : ℕ} (htt' : t ≠ t') :
    Disjoint (S i0 ρ w y t) (S i0 ρ w y t') := by
  refine Finset.disjoint_left.2 fun x hx hx' => htt' ?_
  have := ((mem_S i0 ρ w y t x).1 hx).1.symm.trans ((mem_S i0 ρ w y t' x).1 hx').1
  omega

open scoped Classical in
/-- Proof of `l.thetrenches`, lines 584-590: since `O` has at most `2^{-2d-4} h^d` sites in `𝒬(0, ρ + h)` and
`w ≥ h/8`, there is a `t` with `1 ≤ t ≤ w` and `#(S_t ∩ O) ≤ 2^{-2d-4} h^d / w ≤ (1/2)(h/4)^{d-1}`. Here `d = n + 1`,
`w = ⌊h/4⌋ ≥ 4` (line 570) and `ŷ ∈ 𝒬(0, ρ + 2w)`. -/
theorem exists_card_filter_S_le (i0 : Fin d) {n : ℕ} (hn : d = n + 1) {h ρ w : ℕ} (hw4 : 4 ≤ w) (hwh : 4 * w ≤ h)
    (hwh' : h ≤ 4 * w + 3) {O : Set (Fin d → ℤ)}
    (hO : ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4))
    {y : Fin d → ℤ} (hyb : ∀ i, |y i| ≤ (ρ : ℤ) + 2 * w) :
    ∃ t, 1 ≤ t ∧ t ≤ w ∧ (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) ≤ (1 / 2) * ((h : ℝ) / 4) ^ n := by
  have hSsub : ∀ t, t ≤ w → S i0 ρ w y t ⊆ zdCube d 0 (ρ + h) := fun t htw => S_subset_zdCube i0 hwh hyb htw
  have hSdisj : ∀ t t', t ≠ t' → Disjoint (S i0 ρ w y t) (S i0 ρ w y t') := fun t t' htt' =>
    S_disjoint i0 ρ w y htt'
  -- some `S_t` has at most `2^{-2d-4} h^d / w` sites of `O` (lines 585-590)
  have hsum : ∑ t ∈ Finset.Icc 1 w, (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) := by
    have hU : ((Finset.Icc 1 w).biUnion fun t => (S i0 ρ w y t).filter (· ∈ O)) ⊆ (zdCube d 0 (ρ + h)).filter (· ∈ O) := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hxS, hxO⟩ := Finset.mem_filter.1 hxt
      exact Finset.mem_filter.2 ⟨hSsub t (Finset.mem_Icc.1 ht).2 hxS, hxO⟩
    have hcard : ((Finset.Icc 1 w).biUnion fun t => (S i0 ρ w y t).filter (· ∈ O)).card =
        ∑ t ∈ Finset.Icc 1 w, ((S i0 ρ w y t).filter (· ∈ O)).card :=
      Finset.card_biUnion fun t _ t' _ htt' => Finset.disjoint_filter_filter (hSdisj t t' htt')
    have hnc : ((zdCube d 0 (ρ + h)).filter (· ∈ O)).card = (O ∩ ↑(zdCube d 0 (ρ + h))).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [and_comm]
    have hle : ∑ t ∈ Finset.Icc 1 w, ((S i0 ρ w y t).filter (· ∈ O)).card ≤ (O ∩ ↑(zdCube d 0 (ρ + h))).ncard :=
      hcard ▸ hnc ▸ Finset.card_le_card hU
    calc ∑ t ∈ Finset.Icc 1 w, (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ)
        = ((∑ t ∈ Finset.Icc 1 w, ((S i0 ρ w y t).filter (· ∈ O)).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) := by exact_mod_cast hle
      _ ≤ _ := hO
  obtain ⟨t, ht, hmin⟩ : ∃ t ∈ Finset.Icc 1 w, ∀ t' ∈ Finset.Icc 1 w,
      ((S i0 ρ w y t).filter (· ∈ O)).card ≤ ((S i0 ρ w y t').filter (· ∈ O)).card :=
    Finset.exists_min_image _ _ ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨ht1, htw⟩ := Finset.mem_Icc.1 ht
  have hwt : (w : ℝ) * ((S i0 ρ w y t).filter (· ∈ O)).card ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) := by
    calc (w : ℝ) * ((S i0 ρ w y t).filter (· ∈ O)).card
        = ∑ _t' ∈ Finset.Icc 1 w, (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
      _ ≤ ∑ t' ∈ Finset.Icc 1 w, (((S i0 ρ w y t').filter (· ∈ O)).card : ℝ) :=
          Finset.sum_le_sum fun t' ht' => by exact_mod_cast hmin t' ht'
      _ ≤ _ := hsum
  -- `2^{-2d-4} h^d / w ≤ (1/2)(h/4)^{d-1}` since `w ≥ h/8` (lines 585-589)
  have hcount : (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) ≤ (1 / 2) * ((h : ℝ) / 4) ^ n := by
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    have h8 : (h : ℝ) ≤ 8 * w := by exact_mod_cast (by omega : h ≤ 8 * w)
    have hpow1 : (h : ℝ) ^ d = h * h ^ n := by rw [hn, pow_succ, mul_comm]
    have hpow2 : (2 : ℝ) ^ (2 * d + 4) = 64 * 4 ^ n := by
      rw [hn, show 2 * (n + 1) + 4 = 2 * n + 6 by ring, pow_add, pow_mul]
      norm_num
      ring
    have h4n : (0 : ℝ) < 4 ^ n := by positivity
    have hA : (h : ℝ) ^ d / 2 ^ (2 * d + 4) ≤ w * ((h : ℝ) ^ n / (8 * 4 ^ n)) := by
      rw [hpow1, hpow2]
      calc (h : ℝ) * h ^ n / (64 * 4 ^ n) ≤ (8 * w) * h ^ n / (64 * 4 ^ n) := by gcongr
        _ = w * ((h : ℝ) ^ n / (8 * 4 ^ n)) := by field_simp; ring
    have hB : (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) ≤ (h : ℝ) ^ n / (8 * 4 ^ n) :=
      le_of_mul_le_mul_left (hwt.trans hA) hw0
    calc (((S i0 ρ w y t).filter (· ∈ O)).card : ℝ) ≤ (h : ℝ) ^ n / (8 * 4 ^ n) := hB
      _ ≤ (1 / 2) * ((h : ℝ) / 4) ^ n := by
        rw [div_pow]
        have : (0 : ℝ) ≤ (h : ℝ) ^ n / 4 ^ n := by positivity
        calc (h : ℝ) ^ n / (8 * 4 ^ n) = (1 / 8) * ((h : ℝ) ^ n / 4 ^ n) := by field_simp
          _ ≤ (1 / 2) * ((h : ℝ) ^ n / 4 ^ n) := by gcongr; norm_num
  exact ⟨t, ht1, htw, hcount⟩

/-- Proof of `l.thetrenches`, lines 594-597: the hyperplane `{x_1 = ρ + t}` containing `S_t` lies at distance
`2w - t ∈ [w, h]` from `ŷ` (`ŷ_1 = ρ + 2w`, `1 ≤ t ≤ w`, `4w ≤ h`), so by `l.boxshells` (the hypothesis `hbox`) after a
translation (`zdHitProb_add`), the walk from `ŷ` first hits it at each site of `S_t` with probability at least
`c (2w - t)^{1-d} ≥ c h^{1-d}`. -/
theorem le_zdHitProb_of_mem_S (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (hbox : ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z)
    {h ρ w : ℕ} (hw4 : 4 ≤ w) (hwh : 4 * w ≤ h) {y : Fin d → ℤ} (hy0 : y ⟨0, by omega⟩ = (ρ : ℤ) + 2 * w) {t : ℕ}
    (ht1 : 1 ≤ t) (htw : t ≤ w) {z : Fin d → ℤ} (hz : z ∈ S ⟨0, by omega⟩ ρ w y t) :
    c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = (ρ : ℤ) + t} y z := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set plane : Set (Fin d → ℤ) := {x | x i0 = (ρ : ℤ) + t} with hplane_def
  rw [mem_S] at hz
  set e : Fin d → ℤ := Pi.single i0 ((ρ : ℤ) + t) with he
  have hplane : {v : Fin d → ℤ | v + e ∈ plane} = {x | x i0 = 0} := by
    ext v
    simp [hplane_def, he]
  have hyz : zdHitProb d plane y z = zdHitProb d {x | x i0 = 0} (y - e) (z - e) := by
    rw [← hplane, ← zdHitProb_add, sub_add_cancel, sub_add_cancel]
  rw [hyz]
  have hk1 : 1 ≤ 2 * w - t := by omega
  have hyk : (y - e) i0 = ((2 * w - t : ℕ) : ℤ) := by
    rw [Pi.sub_apply, hy0, he, Pi.single_eq_same, Nat.cast_sub (by omega : t ≤ 2 * w)]
    push_cast
    ring
  have hzk : (z - e) i0 = 0 := by
    rw [Pi.sub_apply, hz.1, he, Pi.single_eq_same, sub_self]
  have hzc : z - e ∈ zdCube d (y - e) (2 * w - t) := by
    rw [mem_zdCube]
    intro i
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, Nat.cast_sub (by omega : t ≤ 2 * w)]
    push_cast
    by_cases hi : i = i0
    · rw [hi, hz.1, hy0, abs_le]
      constructor <;> omega
    · have := abs_le.1 (hz.2 i hi)
      rw [abs_le]
      constructor <;> omega
  have hb := hbox (2 * w - t) hk1 (y - e) hyk (z - e) hzk hzc
  have hmono : (h : ℝ) ^ (1 - (d : ℝ)) ≤ ((2 * w - t : ℕ) : ℝ) ^ (1 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < 2 * w - t))
      (by exact_mod_cast (by omega : 2 * w - t ≤ h))
      (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith)
  exact (mul_le_mul_of_nonneg_left hmono hc.le).trans hb

/-- Proof of `l.thetrenches`, lines 597-600: on its way from `ŷ` (`ŷ_1 = ρ + 2w`) to `𝒬(0, ρ)` the walk passes
through the hyperplane `{x_1 = ρ + t}`, `1 ≤ t ≤ w` (FILL: `exists_coord_eq_of_le`, each step changes the first
coordinate by at most one), so a walk that first hits the hyperplane at a site `z` outside `O` does not visit
`𝒬(0, ρ)` by time `τ_{ℤ^d∖O}`. -/
theorem notMem_trenchEvent_of_hitTime (i0 : Fin d) {ρ w t : ℕ} (ht1 : 1 ≤ t) (htw : t ≤ w) {O : Set (Fin d → ℤ)}
    {y : Fin d → ℤ} (hy0 : y i0 = (ρ : ℤ) + 2 * w) {z : Fin d → ℤ} (hzO : z ∉ O) {ω : ℕ → ℝ}
    (hTpl : Digraph.hitTime {x | x i0 = (ρ : ℤ) + t} ((zd d).walkPath y ω) ≠ ⊤)
    (hz : (zd d).walkPath y ω (Digraph.hitTime {x | x i0 = (ρ : ℤ) + t} ((zd d).walkPath y ω)).toNat = z) :
    (zd d).walkPath y ω ∉ trenchEvent d ρ O := by
  intro hω
  set plane : Set (Fin d → ℤ) := {x | x i0 = (ρ : ℤ) + t} with hplane_def
  obtain ⟨hQ, hQO⟩ := hω
  obtain ⟨m, hmpl, hmT⟩ := Digraph.hitT_attain plane _ hTpl
  rw [hmT, ENat.toNat_coe] at hz
  obtain ⟨k, hkQ, hkT⟩ := Digraph.hitT_attain _ _ hQ
  have hOm : Digraph.hitTime Oᶜ ((zd d).walkPath y ω) ≤ m :=
    Digraph.hitT_le_of_mem _ _ m (by rw [Set.mem_compl_iff, hz]; exact hzO)
  have hkm : k ≤ m := by
    have : (k : ℕ∞) ≤ m := hkT ▸ (hQO.trans hOm)
    exact_mod_cast this
  have hpk : (zd d).walkPath y ω k i0 ≤ ρ := by
    have := (mem_zdCube.1 (Finset.mem_coe.1 hkQ)) i0
    simp only [Pi.zero_apply, sub_zero] at this
    exact (abs_le.1 this).2
  have hp0 : (ρ : ℤ) + t ≤ (zd d).walkPath y ω 0 i0 := by
    show (ρ : ℤ) + t ≤ y i0
    rw [hy0]
    omega
  obtain ⟨j, hjk, hj⟩ := exists_coord_eq_of_le ((zd d).walkPath y ω) i0
    (fun n => abs_walkPath_succ_sub_le y ω n i0) _ hp0 k (by omega)
  have hmj : (m : ℕ∞) ≤ j := hmT ▸ Digraph.hitT_le_of_mem plane _ j hj
  have : m ≤ j := by exact_mod_cast hmj
  have hjk' : j = k := by omega
  rw [hjk'] at hj
  omega

end TrenchFace

/-- Lines 576-602 for a site `ŷ` of `𝒬(0, ρ + 2w)` with `ŷ_1 = ρ + 2w`, `w = ⌊h/4⌋` (line 570): the walk from `ŷ`
visits `𝒬(0, ρ)` by the time it first reaches `ℤ^d ∖ O` with probability at most `1 - c/(2·4^{d-1})`, where `c` is the
constant of `l.boxshells` (the hypothesis `hbox`, the body of `Statement.l_boxshells` for this `d`).

Lines 576-581: the sets `S_t = {x : x_1 = ρ + t, |x_i - ŷ_i| ≤ w for 2 ≤ i ≤ d}`, `1 ≤ t ≤ w`. Lines 582-583: they lie
in `𝒬(0, ρ + 3w) ⊂ 𝒬(0, ρ + h)`, are pairwise disjoint, and have `(2w + 1)^{d-1} ≥ (h/4)^{d-1}` sites. Lines
584-591: some `t` has `#(S_t ∩ O) ≤ 2^{-2d-4} h^d / w ≤ (1/2)(h/4)^{d-1}`; line 592: at least half of the sites of
`S_t` lie outside `O`. Lines 594-597: the hyperplane `{x_1 = ρ + t}` lies at distance `2w - t ∈ [w, h]` from `ŷ`; by
`l.boxshells` after a translation (`zdHitProb_add`), the walk from `ŷ` first hits it at each site of `S_t` with
probability at least `c (2w - t)^{1-d} ≥ c h^{1-d}`. Lines 597-600: on its way to `𝒬(0, ρ)` the walk passes through
the hyperplane (FILL: `exists_coord_eq_of_le`, each step changes the first coordinate by at most one), so it visits
`𝒬(0, ρ)` by time `τ_{ℤ^d∖O}` only if it first hits the hyperplane at a site of `O`. FILL (the arithmetic behind
line 602): the first hits of the hyperplane at the sites of `S_t` outside `O` are disjoint events outside the event
of the lemma, of total probability at least `(1/2)(h/4)^{d-1} c h^{1-d} = c/(2·4^{d-1})`. -/
theorem trench_face (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c)
    (hbox : ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z)
    {h ρ w : ℕ} (hh : 16 ≤ h) (hw : w = h / 4) {O : Set (Fin d → ℤ)}
    (hO : ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4))
    {y : Fin d → ℤ} (hy : y ∈ zdCube d 0 (ρ + 2 * w)) (hy0 : y ⟨0, by omega⟩ = (ρ : ℤ) + 2 * w) :
    (driverLaw {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O}).toReal ≤ 1 - c / (2 * 4 ^ (d - 1)) := by
  classical
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  have hw4 : 4 ≤ w := by omega
  have hwh : 4 * w ≤ h := by omega
  have hwh' : h ≤ 4 * w + 3 := by omega
  obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hdn : d - 1 = n := by omega
  rw [hdn]
  have hyb : ∀ i, |y i| ≤ (ρ : ℤ) + 2 * w := fun i => by
    have := (mem_zdCube.1 hy) i
    simpa using this
  -- the sets `S_t` (lines 576-583, `TrenchFace.S`); some `S_t` has at most `(1/2)(h/4)^{d-1}` sites of `O`
  -- (lines 584-590)
  obtain ⟨t, ht1, htw, hcount⟩ := TrenchFace.exists_card_filter_S_le i0 hn hw4 hwh hwh' hO hyb
  -- at least half of the sites of `S_t` lie outside `O` (line 592)
  set F := (TrenchFace.S i0 ρ w y t).filter (· ∉ O) with hF
  have hhalf : (1 / 2 : ℝ) * ((h : ℝ) / 4) ^ n ≤ (F.card : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := TrenchFace.S i0 ρ w y t) (fun x => x ∈ O)
    have hcS : ((h : ℝ) / 4) ^ n ≤ ((TrenchFace.S i0 ρ w y t).card : ℝ) := by
      rw [TrenchFace.card_S, hdn]
      push_cast
      have : (h : ℝ) ≤ 4 * w + 3 := by exact_mod_cast hwh'
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have : ((TrenchFace.S i0 ρ w y t).card : ℝ) = ((TrenchFace.S i0 ρ w y t).filter (· ∈ O)).card + F.card := by exact_mod_cast hsplit.symm
    linarith
  -- the hyperplane `{x_1 = ρ + t}` is hit at each site of `S_t` with probability at least `c h^{1-d}` (lines 594-597)
  set plane : Set (Fin d → ℤ) := {x | x i0 = (ρ : ℤ) + t} with hplane_def
  have hhit : ∀ z ∈ TrenchFace.S i0 ρ w y t, c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d plane y z := fun z hz =>
    TrenchFace.le_zdHitProb_of_mem_S hd hc hbox hw4 hwh hy0 ht1 htw hz
  -- the events of first hitting the hyperplane at a site `z` of `S_t` outside `O`
  let H : (Fin d → ℤ) → Set (ℕ → ℝ) := fun z => {ω | Digraph.hitTime plane ((zd d).walkPath y ω) ≠ ⊤ ∧
    (zd d).walkPath y ω (Digraph.hitTime plane ((zd d).walkPath y ω)).toNat = z}
  have hTm : Measurable fun ω => Digraph.hitTime plane ((zd d).walkPath y ω) :=
    (zd d).walkSM_measurable_stop y (Digraph.isPathStoppingTimeENat_hitTime plane)
  have hXm : Measurable fun ω => (zd d).walkPath y ω (Digraph.hitTime plane ((zd d).walkPath y ω)).toNat :=
    (zd d).walkSM_measurable_stopped y (Digraph.isPathStoppingTimeENat_hitTime plane) 0
  have hHm : ∀ z, MeasurableSet (H z) := fun z =>
    (hTm (measurableSet_singleton ⊤).compl).inter (hXm (measurableSet_singleton z))
  have hHdisj : (↑F : Set (Fin d → ℤ)).PairwiseDisjoint H := fun z _ z' _ hzz' =>
    Set.disjoint_left.2 fun _ hω hω' => hzz' (hω.2.symm.trans hω'.2)
  -- a walk that first hits the hyperplane outside `O` does not visit `𝒬(0, ρ)` by time `τ_{ℤ^d∖O}` (lines 597-600)
  have hdisjE : Disjoint {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O} (⋃ z ∈ F, H z) := by
    refine Set.disjoint_left.2 fun ω hω hH => ?_
    simp only [Set.mem_iUnion] at hH
    obtain ⟨z, hzF, hTpl, hz⟩ := hH
    exact TrenchFace.notMem_trenchEvent_of_hitTime i0 ht1 htw hy0 (Finset.mem_filter.1 hzF).2 hTpl hz hω
  -- probabilities: `P_ŷ{event} + ∑_{z ∈ S_t ∖ O} P_ŷ{X_{τ} = z} ≤ 1`
  have hU : driverLaw ({ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O} ∪ ⋃ z ∈ F, H z) =
      driverLaw {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O} + ∑ z ∈ F, driverLaw (H z) := by
    rw [measure_union hdisjE (MeasurableSet.biUnion (Finset.countable_toSet F) fun z _ => hHm z),
      measure_biUnion_finset hHdisj fun z _ => hHm z]
  have h1 : driverLaw {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O} + ∑ z ∈ F, driverLaw (H z) ≤ 1 :=
    hU ▸ prob_le_one
  have h2 : (driverLaw {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O}).toReal +
      ∑ z ∈ F, zdHitProb d plane y z ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.2 fun z _ => measure_ne_top _ _),
      ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), ENNReal.toReal_one] at this
  -- `∑_{z ∈ S_t ∖ O} P_ŷ{X_τ = z} ≥ (1/2)(h/4)^{d-1} c h^{1-d} = c/(2·4^{d-1})` (lines 600-602)
  have hPH : c / (2 * 4 ^ n) ≤ ∑ z ∈ F, zdHitProb d plane y z := by
    have hsum_ge : (F.card : ℝ) * (c * (h : ℝ) ^ (1 - (d : ℝ))) ≤ ∑ z ∈ F, zdHitProb d plane y z := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz => hhit z (Finset.mem_filter.1 hz).1
    have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hpow : ((h : ℝ) / 4) ^ n * (h : ℝ) ^ (1 - (d : ℝ)) = 1 / 4 ^ n := by
      rw [show (1 - (d : ℝ)) = -(n : ℝ) by rw [hn]; push_cast; ring, Real.rpow_neg hh0.le, Real.rpow_natCast,
        div_pow]
      field_simp
    have hnn : 0 ≤ c * (h : ℝ) ^ (1 - (d : ℝ)) := mul_nonneg hc.le (Real.rpow_nonneg hh0.le _)
    calc c / (2 * 4 ^ n) = (1 / 2) * ((h : ℝ) / 4) ^ n * (c * (h : ℝ) ^ (1 - (d : ℝ))) := by
          rw [mul_comm c, ← mul_assoc, mul_assoc (1 / 2 : ℝ), hpow]
          field_simp
      _ ≤ (F.card : ℝ) * (c * (h : ℝ) ^ (1 - (d : ℝ))) := mul_le_mul_of_nonneg_right hhalf hnn
      _ ≤ _ := hsum_ge
  linarith

/-! ### Reduction to the face `ŷ_1 = ρ + 2w` (lines 574-576) -/

/-- An injective map preserving the cubes `𝒬(0, k)` keeps the number of sites of `O` in each cube. -/
theorem ncard_image_inter_zdCube {σ : (Fin d → ℤ) → Fin d → ℤ} (hσ : Function.Injective σ)
    (hQ : ∀ x k, σ x ∈ zdCube d 0 k ↔ x ∈ zdCube d 0 k) (O : Set (Fin d → ℤ)) (k : ℕ) :
    ((σ '' O) ∩ ↑(zdCube d 0 k)).ncard = (O ∩ ↑(zdCube d 0 k)).ncard := by
  have hset : (σ '' O) ∩ ↑(zdCube d 0 k) = σ '' (O ∩ ↑(zdCube d 0 k)) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hQ x k).1 hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hQ x k).2 hxQ⟩
  rw [hset, Set.ncard_image_of_injective _ hσ]

/-- Lines 574-576: "the permutations of the coordinates and the reflections in the coordinate hyperplanes preserve the
cubes and the hypothesis on `O`, so we may assume that `ŷ_1 = ρ + 2w`". For a site `y` with `|y_i| = R`, the
symmetry `σ` that exchanges the coordinates `1` and `i` and then reflects the first coordinate if needed has
`(σ y)_1 = R`, preserves the cubes `𝒬(0, k)` (hence the hypothesis on `O`, `ncard_image_inter_zdCube`), and the
probability of the event of the lemma from `y` with `O` is that from `σ y` with `σ O` (FILL: the law of the walk is
invariant, `driverLaw_walkPath_symm`). -/
theorem trench_symm (hd : 2 ≤ d) (ρ R : ℕ) (hR : 0 < R) (O : Set (Fin d → ℤ)) (y : Fin d → ℤ) (i : Fin d)
    (hyi : |y i| = R) :
    ∃ σ : (Fin d → ℤ) → Fin d → ℤ, Function.Injective σ ∧ (∀ x k, σ x ∈ zdCube d 0 k ↔ x ∈ zdCube d 0 k) ∧
      σ y ⟨0, by omega⟩ = R ∧
      driverLaw {ω | (zd d).walkPath y ω ∈ trenchEvent d ρ O} =
        driverLaw {ω | (zd d).walkPath (σ y) ω ∈ trenchEvent d ρ (σ '' O)} := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  let ε : ℤ := if y i = R then 1 else -1
  let s : Fin d → ℤ := fun j => if j = i0 then ε else 1
  have hs : ∀ j, |s j| = 1 := by
    intro j
    simp only [s, ε]
    split_ifs <;> simp
  let π : Equiv.Perm (Fin d) := Equiv.swap i0 i
  have hinj := permReflect_injective hs π
  have hQ := permReflect_mem_zdCube_iff hs π
  refine ⟨permReflect s π, hinj, hQ, ?_, ?_⟩
  · show s i0 * y (π i0) = R
    simp only [s, π, if_pos rfl, Equiv.swap_apply_left, ε]
    rcases (abs_eq (by positivity : (0 : ℤ) ≤ R)).1 hyi with h | h
    · rw [if_pos h, h, one_mul]
    · rw [if_neg (by omega), h]
      ring
  · rw [driverLaw_walkPath_symm (by omega) (permReflect s π) (edgeEquiv hs π) (permReflect_head hs π) y _
      (measurableSet_trenchEvent d ρ _)]
    congr 1
    ext ω
    simp only [Set.mem_setOf_eq, trenchEvent]
    rw [hitTime_comp (↑(zdCube d 0 ρ)) (↑(zdCube d 0 ρ)) (permReflect s π)
        (fun x => by rw [Finset.mem_coe, Finset.mem_coe, hQ]),
      hitTime_comp (permReflect s π '' O)ᶜ Oᶜ (permReflect s π)
        (fun x => by rw [Set.mem_compl_iff, Set.mem_compl_iff, hinj.mem_set_image])]

/-! ### The constant and the strong Markov property at the first entrance (lines 570-574, 600-602) -/

/-- FILL (line 602 defines `p = 1 - c/(2·4^{d-1})`; the statement asks `p ∈ (0, 1)`): the constant `c` of
`l.boxshells` is at most `1`, since for `h = 1`, `y = 𝐞₁`, `z = 0` the bound `c · 1^{1-d}` is at most a probability.
Hence `c/(2·4^{d-1}) ≤ 1/2` and `p ≥ 1/2 > 0`. -/
theorem boxshells_const_le_one (hd : 2 ≤ d) {c : ℝ}
    (hbox : ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z) : c ≤ 1 := by
  have hz : (0 : Fin d → ℤ) ∈ zdCube d (Pi.single ⟨0, by omega⟩ 1) 1 := by
    rw [mem_zdCube]
    intro i
    by_cases hi : i = ⟨0, by omega⟩ <;> simp [hi]
  have h1 := hbox 1 le_rfl (Pi.single ⟨0, by omega⟩ 1) (by simp) 0 rfl hz
  rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
  refine h1.trans ?_
  unfold zdHitProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- Lines 570-574: with `T` the first entrance time into `𝒬(0, R)` (`ρ < R`, the first entrance at a site with a coordinate
`±R`, `hface`), a walk from `x` that visits `𝒬(0, ρ)` by time `τ_{ℤ^d∖O}` enters `𝒬(0, R)` (`T < ∞`), stays in `O` up to
time `T`, and the path after `T` visits `𝒬(0, ρ)` by its own exit time from `O` (FILL: `hitTime_eq_add_shift`). -/
theorem trenchEvent_subset_entrance {ρ R : ℕ} (hρR : ρ < R) {O : Set (Fin d → ℤ)} {x : Fin d → ℤ}
    (hQρ : ∀ v, v ∈ zdCube d 0 ρ → v ∈ zdCube d 0 R)
    (hface : ∀ ω (m : ℕ), Digraph.hitTime ↑(zdCube d 0 R) ((zd d).walkPath x ω) = m →
      (zd d).walkPath x ω m ∈ zdCube d 0 R ∧ ∃ i, |(zd d).walkPath x ω m i| = (R : ℕ)) :
    {ω | (zd d).walkPath x ω ∈ trenchEvent d ρ O} ⊆
    {ω | (fun n => (zd d).walkPath x ω
        ((Digraph.hitTime ↑(zdCube d 0 R) ((zd d).walkPath x ω)).toNat + n)) ∈ trenchEvent d ρ O ∧
      (zd d).walkPath x ω ∈
        {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 R) q → q j ∈ O} ∧
      Digraph.hitTime ↑(zdCube d 0 R) ((zd d).walkPath x ω) < ⊤} := by
  intro ω hω
  obtain ⟨hQ, hQO⟩ := hω
  set p := (zd d).walkPath x ω with hp
  obtain ⟨n, hnQ, hnT⟩ := Digraph.hitT_attain _ p hQ
  have hTn : Digraph.hitTime ↑(zdCube d 0 R) p ≤ n :=
    Digraph.hitT_le_of_mem _ p n (Finset.mem_coe.2 (hQρ _ (Finset.mem_coe.1 hnQ)))
  have hTtop : Digraph.hitTime ↑(zdCube d 0 R) p ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) hTn
  obtain ⟨m, -, hmT⟩ := Digraph.hitT_attain _ p hTtop
  obtain ⟨-, i, hi⟩ := hface ω m hmT
  rw [← hp] at hi
  have hmn : m < n := by
    have hle : m ≤ n := by
      have : (m : ℕ∞) ≤ n := hmT ▸ hTn
      exact_mod_cast this
    refine lt_of_le_of_ne hle fun hmn => ?_
    have := (mem_zdCube.1 (Finset.mem_coe.1 hnQ)) i
    rw [← hmn] at this
    simp only [Pi.zero_apply, sub_zero] at this
    omega
  have hOgt : (m : ℕ∞) < Digraph.hitTime Oᶜ p :=
    lt_of_lt_of_le (show (m : ℕ∞) < n by exact_mod_cast hmn) (by rw [← hnT]; exact hQO)
  have hEp : ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 R) p → p j ∈ O := by
    intro j hj
    rw [hmT] at hj
    by_contra hjO
    have h1 : Digraph.hitTime Oᶜ p ≤ j := Digraph.hitT_le_of_mem Oᶜ p j hjO
    exact absurd (h1.trans hj) (not_le.2 hOgt)
  refine ⟨?_, hEp, hmT ▸ ENat.coe_lt_top m⟩
  rw [hmT, ENat.toNat_coe]
  have hQshift := hitTime_eq_add_shift (↑(zdCube d 0 ρ)) p m fun j hj hjQ =>
    ((Digraph.hitT_eq_nat_iff _ _ _).1 hmT).2 j hj (Finset.mem_coe.2 (hQρ _ (Finset.mem_coe.1 hjQ)))
  have hOshift := hitTime_eq_add_shift Oᶜ p m fun j hj hjO =>
    hjO (hEp j (by rw [hmT]; exact_mod_cast hj.le))
  rw [hQshift] at hQ hQO
  rw [hOshift] at hQO
  exact ⟨fun htop => hQ (by rw [htop, add_top]), (ENat.add_le_add_iff_left (ENat.coe_ne_top m)).1 hQO⟩

/-- `l.thetrenches` for one dimension `d`, from the constant `c ≤ 1` of `l.boxshells` (the hypothesis `hbox`, the body
of `Statement.l_boxshells` for this `d`), with `p = 1 - c/(2·4^{d-1})` (line 602).

Lines 570-574: with `w = ⌊h/4⌋`, if the walk from `x ∉ 𝒬(0, ρ + h)` never enters `𝒬(0, ρ + 2w)`, or reaches `ℤ^d ∖ O`
before or at its first entrance, then it does not visit `𝒬(0, ρ)` by time `τ_{ℤ^d∖O}`; otherwise `ŷ` is the site
where it first enters, a site with `|ŷ_i| = ρ + 2w` for some `i` (FILL: `exists_abs_eq_of_hitTime`;
`trenchEvent_subset_entrance`). Lines
600-602: the strong Markov property at the first entrance time (`Digraph.driverLaw_strongMarkov`) and the bound from
`ŷ` (`trench_symm`, `trench_face`) give the probability at most `p`. -/
theorem trenches_of_boxshells (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hbox : ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z)
    {h ρ : ℕ} (hh : 16 ≤ h) {O : Set (Fin d → ℤ)}
    (hO : ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4))
    {x : Fin d → ℤ} (hx : x ∉ zdCube d 0 (ρ + h)) :
    (driverLaw {ω | (zd d).walkPath x ω ∈ trenchEvent d ρ O}).toReal ≤ 1 - c / (2 * 4 ^ (d - 1)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = h / 4 := ⟨_, rfl⟩
  have hw4 : 4 ≤ w := by omega
  have hp0 : 0 ≤ 1 - c / (2 * 4 ^ (d - 1)) := by
    have h4 : (1 : ℝ) ≤ 4 ^ (d - 1) := one_le_pow₀ (by norm_num)
    have : c / (2 * 4 ^ (d - 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  -- `𝒬(0, ρ) ⊂ 𝒬(0, ρ + 2w) ⊂ 𝒬(0, ρ + h)`
  have hQρ : ∀ v, v ∈ zdCube d 0 ρ → v ∈ zdCube d 0 (ρ + 2 * w) := fun v hv => by
    rw [mem_zdCube] at hv ⊢
    intro i
    have := hv i
    push_cast at this ⊢
    omega
  have hQR : ∀ v, v ∈ zdCube d 0 (ρ + 2 * w) → v ∈ zdCube d 0 (ρ + h) := fun v hv => by
    rw [mem_zdCube] at hv ⊢
    intro i
    have := hv i
    push_cast at this ⊢
    omega
  -- the first entrance time `T` into `𝒬(0, ρ + 2w)` and the event `E` "in `O` up to time `T`"
  have hT : IsPathStoppingTimeENat (Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) : (ℕ → Fin d → ℤ) → ℕ∞) :=
    Digraph.isPathStoppingTimeENat_hitTime _
  have hE : ∀ (p p' : ℕ → Fin d → ℤ) (k : ℕ), Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) p = k →
      (∀ j ≤ k, p j = p' j) →
      p ∈ {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} →
      p' ∈ {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} := by
    intro p p' k hTk hpp' hp j hj
    have hT' : Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) p' = k := hT p p' k hTk hpp'
    rw [hT'] at hj
    have hjk : j ≤ k := by exact_mod_cast hj
    rw [← hpp' j hjk]
    exact hp j (by rw [hTk]; exact hj)
  -- the site of first entrance lies in `𝒬(0, ρ + 2w)` and has a coordinate `±(ρ + 2w)`
  have hface : ∀ ω (m : ℕ), Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) = m →
      (zd d).walkPath x ω m ∈ zdCube d 0 (ρ + 2 * w) ∧ ∃ i, |(zd d).walkPath x ω m i| = (ρ + 2 * w : ℕ) := by
    intro ω m hm
    refine ⟨Finset.mem_coe.1 ((Digraph.hitT_eq_nat_iff _ _ _).1 hm).1, ?_⟩
    exact exists_abs_eq_of_hitTime _ (fun n j => abs_walkPath_succ_sub_le x ω n j) _
      (fun h0 => hx (hQR _ h0)) m hm
  -- lines 570-574: the event lies in `{T < ∞, in O up to T, the path after T in the event}`
  have hsub := trenchEvent_subset_entrance (O := O) (show ρ < ρ + 2 * w by omega) hQρ hface
  -- the bound from the site of first entrance (lines 576-598)
  have hbound : ∀ ω ∈ {ω | (zd d).walkPath x ω ∈
        {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} ∧
        Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) < ⊤},
      driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω
          (Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω)).toNat) ω' ∈ trenchEvent d ρ O} ≤
        ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) := by
    intro ω hω
    obtain ⟨m, hmT⟩ : ∃ m : ℕ, Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) = m :=
      ⟨_, (ENat.coe_toNat hω.2.ne).symm⟩
    rw [hmT, ENat.toNat_coe]
    obtain ⟨hmQ, i, hi⟩ := hface ω m hmT
    obtain ⟨σ, hσinj, hσQ, hσ0, hσP⟩ := trench_symm hd ρ (ρ + 2 * w) (by omega) O _ i hi
    rw [hσP, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp0]
    exact trench_face hd hc hbox hh hw (O := σ '' O)
      (by rw [ncard_image_inter_zdCube hσinj hσQ]; exact hO) ((hσQ _ _).2 hmQ) (by rw [hσ0]; push_cast; ring)
  -- lines 600-602: the strong Markov property at the first entrance time
  have hle : driverLaw {ω | (zd d).walkPath x ω ∈ trenchEvent d ρ O} ≤
      ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) := by
    calc driverLaw {ω | (zd d).walkPath x ω ∈ trenchEvent d ρ O}
        ≤ driverLaw {ω | (fun n => (zd d).walkPath x ω
            ((Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω)).toNat + n)) ∈ trenchEvent d ρ O ∧
          (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} ∧
          Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) < ⊤} := measure_mono hsub
      _ = ∫⁻ ω in {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} ∧
            Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) < ⊤},
          driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω
            (Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω)).toNat) ω' ∈ trenchEvent d ρ O}
            ∂driverLaw :=
        (zd d).driverLaw_strongMarkov x hT _ hE (trenchEvent d ρ O) (measurableSet_trenchEvent d ρ O)
      _ ≤ ∫⁻ _ in {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} ∧
            Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) < ⊤},
          ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) ∂driverLaw := setLIntegral_mono measurable_const hbound
      _ = ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) * driverLaw {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | ∀ j : ℕ, (j : ℕ∞) ≤ Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) q → q j ∈ O} ∧
            Digraph.hitTime ↑(zdCube d 0 (ρ + 2 * w)) ((zd d).walkPath x ω) < ⊤} := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) * 1 := by
        gcongr
        exact prob_le_one
      _ = ENNReal.ofReal (1 - c / (2 * 4 ^ (d - 1))) := mul_one _
  exact ENNReal.toReal_le_of_le_ofReal hp0 hle

end LaplacianGrowth.IDLA.Trenches

namespace LaplacianGrowth.IDLA

/-- `l.thetrenches` (`chapter-idla-single-source.tex` at `65beea4`, statement lines 540-553, proof lines 566-603):
let `d ≥ 2`. There is a constant `p = p(d) ∈ (0, 1)` such that for positive integers `h ≥ 16` and `ρ`, every
`O ⊂ ℤ^d` with `#(O ∩ 𝒬(0, ρ + h)) ≤ 2^{-2d-4} h^d` and every `x ∉ 𝒬(0, ρ + h)`,
`P_x{τ_{𝒬(0,ρ)} < ∞ and τ_{𝒬(0,ρ)} ≤ τ_{ℤ^d∖O}} ≤ p`.

The input `l.boxshells` (statement lines 440-450) is the hypothesis `hbox`, the body of `Statement.l_boxshells`
verbatim; the conclusion is the body of `Statement.l_thetrenches`, so `Statement.l_boxshells → Statement.l_thetrenches`
is this theorem. The constant is `p = 1 - c/(2·4^{d-1})` (line 602) with `c` the constant of `l.boxshells`; the proof is
`Trenches.trenches_of_boxshells` (lines 570-574, 600-602), `Trenches.trench_symm` (lines 574-576) and
`Trenches.trench_face` (lines 576-602). -/
theorem thetrenches
    (hbox : ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c : ℝ, 0 < c ∧
      ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
        ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
          c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z) :
    ∀ d : ℕ, 2 ≤ d → ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ h ρ : ℕ, 1 ≤ ρ → 16 ≤ h → ∀ O : Set (Fin d → ℤ),
        ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) →
        ∀ x : Fin d → ℤ, x ∉ zdCube d 0 (ρ + h) →
          (driverLaw {ω | Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≠ ⊤ ∧
              Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≤
                Digraph.hitTime Oᶜ ((zd d).walkPath x ω)}).toReal ≤ p := by
  intro d hd
  obtain ⟨c, hc, hboxd⟩ := hbox d hd
  have hc1 := Trenches.boxshells_const_le_one hd hboxd
  have h4 : (1 : ℝ) ≤ 4 ^ (d - 1) := one_le_pow₀ (by norm_num)
  refine ⟨1 - c / (2 * 4 ^ (d - 1)), ?_, ?_, fun h ρ _ hh O hO x hx =>
    Trenches.trenches_of_boxshells hd hc hc1 hboxd hh hO hx⟩
  · have : c / (2 * 4 ^ (d - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · have : 0 < c / (2 * 4 ^ (d - 1)) := div_pos hc (by positivity)
    linarith

end LaplacianGrowth.IDLA
