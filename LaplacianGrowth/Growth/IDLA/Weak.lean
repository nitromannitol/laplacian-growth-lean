import LaplacianGrowth.Growth.IDLA.StackWalkRestart
import LaplacianGrowth.Growth.IDLA.Measurable
import LaplacianGrowth.Growth.IDLA.WeakCount
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.ExitDistribution

/-!
# `t.idlaweak`: the pointwise facts and `l.cubedeath` at a centre `z` (`chapter-idla-single-source.tex`, pin `65beea4`)

The parts of the proof of `t.idlaweak` (lines 757-817) that concern one realization of the walks, and the translate of
`l.cubedeath` (lines 608-621) to a centre `z` (line 800: "By that lemma, translated to the center `z`"):

* `zdNorm_pausedRunExit_lt` (lines 793-794): "every paused particle is at a site of norm less than `r - 1`";
* `releaseRun_subset_or_exists_mem_outerBoundary` (lines 805-807, FILL): a cluster built by releasing particles from
  sites of `𝔹_R` onto a subset of `𝔹_R` either stays in `𝔹_R` or contains a site of `∂𝔹_R` ("The cluster `A_n` is
  connected and contains the origin. Hence, if `A_n ⊄ 𝔹_{r+m}`, then it contains a site of `∂𝔹_{r+m}`");
* `exists_walkPath_eq_of_mem_releaseRun`: a site added by the release is visited by a released particle by its
  settling time (the link between "`z ∈ A_n`", line 802, and the event of `l.cubedeath`);
* `cubedeath_at` (line 800): `l.cubedeath` with the cubes centred at `z`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.Weak

open LaplacianGrowth.PolynomialGrowth

variable {d : ℕ}

/-! ### Exit sites of a walk -/

/-- The site where a walk from `x` first leaves `A` is `x` itself or a neighbour of a site of `A` (the walk is in `A`
before its exit time). -/
theorem exitSite_walkPath_eq_or_adj (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (v : ℕ → ℝ) :
    exitSite A ((zd d).walkPath x v) = x ∨ ∃ y ∈ A, (zd d).Adj y (exitSite A ((zd d).walkPath x v)) := by
  unfold exitSite
  set T := Digraph.hitTime Aᶜ ((zd d).walkPath x v) with hTdef
  rcases Nat.eq_zero_or_pos T.toNat with h | h
  · left
    rw [h]
    rfl
  · right
    obtain ⟨j, hj⟩ : ∃ j, T.toNat = j + 1 := ⟨T.toNat - 1, by omega⟩
    have hne : T ≠ ⊤ := by
      intro h'
      rw [h'] at hj
      simp at hj
    have hT : T = ((j + 1 : ℕ) : ℕ∞) := by
      rw [← hj]
      exact (ENat.coe_toNat hne).symm
    refine ⟨(zd d).walkPath x v j, mem_of_lt_hitTime ?_, ?_⟩
    · rw [← hTdef, hT]
      exact_mod_cast Nat.lt_succ_self j
    · rw [hj]
      exact ExitDistribution.walkPath_adj hd x v j

/-- `t.idlaweak`, proof lines 793-794: "every paused particle is at a site of norm less than `r - 1`", for `B = 𝔹_R`
(the book has `R = r - 2`). The site `Y_k` where particle `k` settles or is paused is the origin or a neighbour of a
site of `I_k ⊂ B`. -/
theorem zdNorm_pausedRunExit_lt (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (ω : ℕ → ℕ → ℝ) (k : ℕ) :
    zdNorm (pausedRunExit d (zdBall d R) (fun _ => 0) ω k) < R + 1 := by
  unfold pausedRunExit
  rcases exitSite_walkPath_eq_or_adj hd (pausedRun d (zdBall d R) (fun _ => 0) ω k : Set (Fin d → ℤ)) 0 (ω k) with
    h | ⟨y, hy, hadj⟩
  · rw [h]
    have h0 : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    linarith
  · have hy' : zdNorm y < R := pausedRun_subset (zdBall d R) (fun _ => 0) ω k hy
    have := DiscreteHarnack.zdNorm_le_of_adj hadj
    linarith

/-! ### The cluster and the outer boundary of a ball -/

/-- `t.idlaweak`, proof lines 805-807 (FILL): "The cluster `A_n` is connected and contains the origin. Hence, if
`A_n ⊄ 𝔹_{r+m}`, then it contains a site of `∂𝔹_{r+m}`". Stated for the release of particles from sites of `𝔹_R` onto
an occupied set `O ⊂ 𝔹_R` (for `A_n`: `O = ∅`, every start at the origin; for the restart: `O = I_n` and the starts are
the sites of the paused particles): each new site is the start of its particle or a neighbour of an occupied site, so
the first site added outside `𝔹_R` is a site of `∂𝔹_R`. -/
theorem releaseRun_subset_or_exists_mem_outerBoundary (hd : 1 ≤ d) {R : ℝ} (O : Set (Fin d → ℤ))
    (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (k : ℕ) (hO : O ⊆ zdBall d R) (hs : ∀ j < k, s j ∈ zdBall d R) :
    releaseRun d O s ω k ⊆ zdBall d R ∨
      ∃ z ∈ (zd d).outerBoundary (zdBall d R), z ∈ releaseRun d O s ω k := by
  induction k with
  | zero => exact Or.inl hO
  | succ k ih =>
    rcases ih (fun j hj => hs j (by omega)) with h | ⟨z, hz, hzk⟩
    · by_cases he : exitSite (releaseRun d O s ω k) ((zd d).walkPath (s k) (ω k)) ∈ zdBall d R
      · exact Or.inl (Set.insert_subset he h)
      · refine Or.inr ⟨_, ⟨he, ?_⟩, Set.mem_insert _ _⟩
        rcases exitSite_walkPath_eq_or_adj hd (releaseRun d O s ω k) (s k) (ω k) with h' | ⟨y, hy, hadj⟩
        · rw [h'] at he
          exact absurd (hs k (by omega)) he
        · exact ⟨y, h hy, hadj⟩
    · exact Or.inr ⟨z, hz, releaseRun_subset_succ O s ω k hzk⟩

/-- A site that the release adds to the occupied set `O` is the site where one of the released particles settles: the
walk of that particle is at the site at its settling time (the link between "`z ∈ A_n`", `t.idlaweak`, proof line 802,
and the event of `l.cubedeath`, lines 618-620). -/
theorem exists_walkPath_eq_of_mem_releaseRun {O : Set (Fin d → ℤ)} {s : ℕ → Fin d → ℤ} {ω : ℕ → ℕ → ℝ} {k : ℕ}
    {z : Fin d → ℤ} (hz : z ∈ releaseRun d O s ω k) (hzO : z ∉ O) :
    ∃ j < k, ∃ t : ℕ, (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
      (zd d).walkPath (s j) (ω j) t = z := by
  induction k with
  | zero => exact absurd hz hzO
  | succ k ih =>
    by_cases h : z ∈ releaseRun d O s ω k
    · obtain ⟨j, hj, t, ht⟩ := ih h
      exact ⟨j, by omega, t, ht⟩
    · have hze : z = exitSite (releaseRun d O s ω k) ((zd d).walkPath (s k) (ω k)) :=
        (Set.mem_insert_iff.1 hz).resolve_right h
      have hT : Digraph.hitTime (releaseRun d O s ω k)ᶜ ((zd d).walkPath (s k) (ω k)) ≠ ⊤ := by
        intro hT
        exact h (hze ▸ exitSite_mem_of_hitTime_eq_top hT)
      exact ⟨k, by omega, _, le_of_eq (ENat.coe_toNat hT), hze.symm⟩

/-! ### `l.cubedeath` at a centre `z` -/

/-- The walk from `x - z` is the walk from `x`, translated by `-z`. -/
theorem walkPath_sub_fun (x z : Fin d → ℤ) (v : ℕ → ℝ) :
    (zd d).walkPath (x - z) v = fun n => (zd d).walkPath x v n - z := by
  funext n
  simpa [sub_eq_add_neg] using KilledGreenFacts.walkPath_add x (-z) v n

/-- The time at which the translated path leaves the translated set. -/
theorem hitTime_compl_translate (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) :
    Digraph.hitTime {w | w + z ∈ A}ᶜ (fun n => p n - z) = Digraph.hitTime Aᶜ p := by
  unfold Digraph.hitTime
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, sub_add_cancel]

/-- The exit site of the translated path from the translated set. -/
theorem exitSite_translate (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) :
    exitSite {w | w + z ∈ A} (fun n => p n - z) = exitSite A p - z := by
  unfold exitSite
  rw [hitTime_compl_translate]

/-- The release of particles commutes with translation: the release from the sites `s j - z` onto `O - z` is the
release from the sites `s j` onto `O`, translated by `-z`, with the same walk drivers. -/
theorem releaseRun_translate (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (z : Fin d → ℤ) (i : ℕ) :
    releaseRun d {w | w + z ∈ O} (fun j => s j - z) ω i = {w | w + z ∈ releaseRun d O s ω i} := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show insert (exitSite (releaseRun d {w | w + z ∈ O} (fun j => s j - z) ω i)
        ((zd d).walkPath (s i - z) (ω i))) (releaseRun d {w | w + z ∈ O} (fun j => s j - z) ω i) =
      {w | w + z ∈ insert (exitSite (releaseRun d O s ω i) ((zd d).walkPath (s i) (ω i))) (releaseRun d O s ω i)}
    rw [ih, walkPath_sub_fun, exitSite_translate]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, eq_sub_iff_add_eq]

/-- The event of `l.cubedeath` (lines 618-620) with the cube centred at `z`: "at least one additional particle visits
`𝒬(z, ρ)`" by its settling time, for `k` particles released from the sites `s j` onto the occupied set `O`. -/
def visitsCube (d : ℕ) (z : Fin d → ℤ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k ρ : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {ω | ∃ j < k, ∃ t : ℕ, (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
    (zd d).walkPath (s j) (ω j) t ∈ zdCube d z ρ}

/-- The event of `l.cubedeath` centred at `z` is the event centred at the origin for the translated occupied set and
the translated starting sites (`t.idlaweak`, proof line 800: "translated to the center `z`"). -/
theorem visitsCube_eq_translate (z : Fin d → ℤ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k ρ : ℕ) :
    visitsCube d z O s k ρ = visitsCube d 0 {w | w + z ∈ O} (fun j => s j - z) k ρ := by
  ext ω
  simp only [visitsCube, Set.mem_setOf_eq, releaseRun_translate, walkPath_sub_fun, hitTime_compl_translate,
    mem_zdCube, Pi.sub_apply, Pi.zero_apply, sub_zero]

/-- The event of `l.cubedeath` centred at `z` is measurable (`measurableSet_cubedeath_event`). -/
theorem measurableSet_visitsCube (z : Fin d → ℤ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k ρ : ℕ) :
    MeasurableSet (visitsCube d z O s k ρ) := by
  rw [visitsCube_eq_translate]
  exact measurableSet_cubedeath_event _ _ k ρ

/-- `l.cubedeath` (lines 608-621) "translated to the center `z`" (`t.idlaweak`, proof line 800): if the occupied set
`O` and the starting sites of the `k ≤ b ρ^d` additional particles lie outside `𝒬(z, 3ρ)`, then the probability that
an additional particle visits `𝒬(z, ρ)` is at most `c₀ e^{-c₁ρ}`. The hypothesis `H` is the conclusion of
`l.cubedeath` for the dimension `d` and its constants `b, c₀, c₁`; `k = 0` is allowed (no additional particle). -/
theorem cubedeath_at {b c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (H : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
      ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
      ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
              (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    (z : Fin d → ℤ) {ρ k : ℕ} (hρ : 1 ≤ ρ) (hk : (k : ℝ) ≤ b * (ρ : ℝ) ^ d)
    (O : Set (Fin d → ℤ)) (hO : ∀ y ∈ O, y ∉ zdCube d z (3 * ρ))
    (s : ℕ → Fin d → ℤ) (hs : ∀ j < k, s j ∉ zdCube d z (3 * ρ)) :
    (walksLaw (visitsCube d z O s k ρ)).toReal ≤ c₀ * Real.exp (-c₁ * ρ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : visitsCube d z O s 0 ρ = ∅ := by
      ext ω
      simp [visitsCube]
    rw [this, measure_empty, ENNReal.toReal_zero]
    positivity
  · have hcube : ∀ w : Fin d → ℤ, w ∈ zdCube d 0 (3 * ρ) ↔ w + z ∈ zdCube d z (3 * ρ) := fun w => by
      simp only [mem_zdCube, Pi.add_apply, Pi.zero_apply, sub_zero, add_sub_cancel_right]
    rw [visitsCube_eq_translate]
    refine H ρ k hρ hk1 hk _ (fun y hy hc => hO (y + z) hy ((hcube y).1 hc)) _ fun j hj hc => hs j hj ?_
    have := (hcube (s j - z)).1 hc
    rwa [sub_add_cancel] at this

/-! ### Step 2: the geometry (`t.idlaweak`, proof lines 787-795) -/

/-- A site whose coordinates are at most `h` in absolute value has norm at most `√d h`. -/
theorem zdNorm_le_sqrt_mul {x : Fin d → ℤ} {h : ℝ} (hh : 0 ≤ h) (hx : ∀ i, |(x i : ℝ)| ≤ h) :
    zdNorm x ≤ Real.sqrt d * h := by
  have e : Real.sqrt d * h = Real.sqrt (d * h ^ 2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hh]
  rw [e]
  unfold zdNorm
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin d, h ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = d * h ^ 2 := by simp

/-- `t.idlaweak`, proof lines 792-795: "The cube `𝒬(z, 3s)` is disjoint from `B` and contains no paused particle,
since every paused particle is at a site of norm less than `r - 1`, while `|z| ≥ r + m` and every point of `𝒬(z, 3s)`
lies within distance `m - 1` of `z`" (`3s√d ≤ m - 1`). -/
theorem notMem_zdCube_of_zdNorm_lt {r m : ℝ} {s₀ : ℕ} (hm : 3 * (s₀ : ℝ) * Real.sqrt d ≤ m - 1) {z y : Fin d → ℤ}
    (hz : r + m ≤ zdNorm z) (hy : zdNorm y < r - 1) : y ∉ zdCube d z (3 * s₀) := by
  intro hc
  have h1 : zdNorm (y - z) ≤ Real.sqrt d * (3 * s₀) := by
    refine zdNorm_le_sqrt_mul (by positivity) fun i => ?_
    have := mem_zdCube.1 hc i
    have h' : |((y i - z i : ℤ) : ℝ)| ≤ ((3 * s₀ : ℕ) : ℝ) := by exact_mod_cast this
    simpa using h'
  have h2 := zdNorm_sub_le' y (y - z)
  rw [sub_sub_cancel] at h2
  nlinarith

/-- `t.idlaweak`, proof lines 787-792: for `s = ⌊(m - 1)/(3√d)⌋` and `m ≥ 12√d` we have `s ≥ 1`, `3s√d ≤ m - 1` and
"`s ≥ m/(6√d)`" (`q` stands for `√d`). -/
theorem floor_facts {q m : ℝ} (hq : 1 ≤ q) (hm : 12 * q ≤ m) :
    1 ≤ ⌊(m - 1) / (3 * q)⌋₊ ∧ 3 * (⌊(m - 1) / (3 * q)⌋₊ : ℝ) * q ≤ m - 1 ∧
      m / (6 * q) ≤ (⌊(m - 1) / (3 * q)⌋₊ : ℝ) := by
  have hq0 : 0 < q := by linarith
  set x := (m - 1) / (3 * q) with hx
  have hx1 : 0 ≤ x - (m / (6 * q) + 1) := by
    have e : x - (m / (6 * q) + 1) = (m - 2 - 6 * q) / (6 * q) := by
      rw [hx]
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  have hm0 : 0 ≤ m / (6 * q) := div_nonneg (by linarith) (by positivity)
  have hx0 : 0 ≤ x := by linarith
  have h1 := Nat.floor_le hx0
  have h2 := Nat.lt_floor_add_one x
  refine ⟨Nat.le_floor (by push_cast; linarith), ?_, by linarith⟩
  have h3 : (⌊x⌋₊ : ℝ) * (3 * q) ≤ m - 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact h1
  linarith

/-! ### Step 2: the conditional bound and the averaging (`t.idlaweak`, proof lines 795-803) -/

/-- `t.idlaweak`, proof lines 795-803, with the averaging of lines 807-808: for a site `z` with `|z| ≥ r + m`, the
probability that `𝔹_a ⊂ I_n` and `z ∈ A_n` (the cluster after the restart, `restartRun`) is at most `c₀ e^{-c₁s}`.
"By the strong Markov property, conditional on `I_n` and the positions of the paused particles, the restarted
particles perform independent walks from these positions" is `walksLaw_restartWalks_mem_le`; "By that lemma,
translated to the center `z` and applied with the initially occupied set `I_n`" is `cubedeath_at`, whose hypothesis
`H` is the conclusion of `l.cubedeath`. The hypothesis `hcount` is "`n - #I_n ≤ b s^d`" (line 799) when `𝔹_a ⊂ I_n`. -/
theorem walksLaw_subset_and_mem_restartRun_le (hd : 1 ≤ d) {b c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (H : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
      ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
      ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
              (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    {r m a : ℝ} (hr : 2 < r) {n s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hm : 3 * (s₀ : ℝ) * Real.sqrt d ≤ m - 1)
    (hcount : (n : ℝ) - ((zdBall d a).ncard : ℝ) ≤ b * (s₀ : ℝ) ^ d) {z : Fin d → ℤ} (hz : r + m ≤ zdNorm z) :
    walksLaw {ω | zdBall d a ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n) ∧
        z ∈ restartRun d (zdBall d (r - 2)) (fun _ => 0) ω n} ≤
      ENNReal.ofReal (c₀ * Real.exp (-c₁ * s₀)) := by
  have hm0 : 0 ≤ m - 1 := le_trans (by positivity) hm
  set B := zdBall d (r - 2) with hB
  set s : ℕ → Fin d → ℤ := fun _ => 0 with hs
  let G : Finset (Fin d → ℤ) → (ℕ → Fin d → ℤ) → Prop := fun I y =>
    zdBall d a ⊆ ↑I ∧ (↑I : Set (Fin d → ℤ)) ⊆ B ∧ pausedCount B n y + I.card ≤ n ∧ ∀ k < n, zdNorm (y k) < r - 1
  let E : Finset (Fin d → ℤ) → (ℕ → Fin d → ℤ) → Set (ℕ → ℕ → ℝ) := fun I y =>
    visitsCube d z ↑I (pausedSites B n y) (pausedCount B n y) s₀
  have hE : ∀ I y, MeasurableSet (E I y) := fun I y => measurableSet_visitsCube _ _ _ _ _
  have hc : ∀ I y, G I y → walksLaw (E I y) ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * s₀)) := by
    rintro I y ⟨h1, h2, h3, h4⟩
    have hk : ((pausedCount B n y : ℕ) : ℝ) ≤ b * (s₀ : ℝ) ^ d := by
      have h5 : (zdBall d a).ncard ≤ I.card := by
        rw [← Set.ncard_coe_finset I]
        exact Set.ncard_le_ncard h1 I.finite_toSet
      have h3' : ((pausedCount B n y : ℕ) : ℝ) + (I.card : ℝ) ≤ n := by exact_mod_cast h3
      have h5' : ((zdBall d a).ncard : ℝ) ≤ I.card := by exact_mod_cast h5
      linarith
    have key := cubedeath_at hc₀ H z hs₀ hk (↑I)
      (fun y' hy' => notMem_zdCube_of_zdNorm_lt hm hz (by
        have : zdNorm y' < r - 2 := h2 hy'
        linarith))
      (pausedSites B n y) (fun j hj => notMem_zdCube_of_zdNorm_lt hm hz (h4 _ (pausedIdx_of_lt hj).1))
    rw [← ENNReal.ofReal_toReal (measure_ne_top walksLaw (E I y))]
    exact ENNReal.ofReal_le_ofReal key
  have key := walksLaw_restartWalks_mem_le hd B s n G E hE _ hc
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro ω ⟨hω1, hω2⟩
    have hy : ∀ k < n, pausedRunExit d B s ω k = pausedExits d B s n ω k := fun k hk =>
      (pausedExits_of_lt B s hk ω).symm
    have hG : G (pausedRun d B s ω n) (pausedExits d B s n ω) :=
      ⟨hω1, pausedRun_subset B s ω n, pausedCount_add_card_le B s n ω _ hy, fun k hk => by
        rw [← hy k hk]
        have := zdNorm_pausedRunExit_lt hd (show 0 < r - 2 by linarith) ω k
        linarith⟩
    refine ⟨hG, ?_⟩
    have hzI : z ∉ (↑(pausedRun d B s ω n) : Set (Fin d → ℤ)) := fun h => by
      have : zdNorm z < r - 2 := pausedRun_subset B s ω n h
      linarith
    have hzR : z ∈ (↑(restartRun d B s ω n) : Set (Fin d → ℤ)) := hω2
    rw [coe_restartRun_eq_releaseRun B s n ω _ hy] at hzR
    obtain ⟨j, hj, t, ht, htz⟩ := exists_walkPath_eq_of_mem_releaseRun hzR hzI
    exact ⟨j, hj, t, ht, by
      rw [htz]
      exact mem_zdCube.2 fun i => by simp⟩
  · calc ENNReal.ofReal (c₀ * Real.exp (-c₁ * s₀)) *
          walksLaw {ω | G (pausedRun d B s ω n) (pausedExits d B s n ω)}
        ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * s₀)) * 1 := mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (c₀ * Real.exp (-c₁ * s₀)) := mul_one _

/-! ### Step 2: the union bound (`t.idlaweak`, proof lines 805-813) -/

/-- `t.idlaweak`, proof lines 805-813: "if `A_n ⊄ 𝔹_{r+m}`, then it contains a site of `∂𝔹_{r+m}` … A union bound"
over the sites of `∂𝔹_R`, for the cluster after the restart (`restartRun`) and `R ≥ r - 1`: the probability that
`𝔹_a ⊂ I_n` and `A_n ⊄ 𝔹_R` is at most `#∂𝔹_R` times a bound `c` valid for each site of `∂𝔹_R`. -/
theorem walksLaw_subset_and_not_subset_le (hd : 1 ≤ d) {r a R : ℝ} (hr : 2 < r) (hR : r - 1 ≤ R) (n : ℕ)
    {c : ℝ≥0∞}
    (hc : ∀ z ∈ (zd d).outerBoundary (zdBall d R),
      walksLaw {ω | zdBall d a ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n) ∧
        z ∈ restartRun d (zdBall d (r - 2)) (fun _ => 0) ω n} ≤ c) :
    walksLaw {ω | zdBall d a ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n) ∧
        ¬ (↑(restartRun d (zdBall d (r - 2)) (fun _ => 0) ω n) : Set (Fin d → ℤ)) ⊆ zdBall d R} ≤
      ((zd d).outerBoundary (zdBall d R)).ncard * c := by
  have hR0 : 0 < R := by linarith
  set B := zdBall d (r - 2) with hB
  set s : ℕ → Fin d → ℤ := fun _ => 0 with hs
  have hfin := finite_outerBoundary_zdBall (d := d) hR0
  have hsub : {ω | zdBall d a ⊆ ↑(pausedRun d B s ω n) ∧
        ¬ (↑(restartRun d B s ω n) : Set (Fin d → ℤ)) ⊆ zdBall d R} ⊆
      ⋃ z ∈ hfin.toFinset, {ω | zdBall d a ⊆ ↑(pausedRun d B s ω n) ∧ z ∈ restartRun d B s ω n} := by
    rintro ω ⟨h1, h2⟩
    have hy : ∀ k < n, pausedRunExit d B s ω k = pausedExits d B s n ω k := fun k hk =>
      (pausedExits_of_lt B s hk ω).symm
    have hrel := coe_restartRun_eq_releaseRun B s n ω _ hy
    rw [hrel] at h2
    have hO : (↑(pausedRun d B s ω n) : Set (Fin d → ℤ)) ⊆ zdBall d R := fun y hy' => by
      have : zdNorm y < r - 2 := pausedRun_subset B s ω n hy'
      show zdNorm y < R
      linarith
    have hsites : ∀ j < pausedCount B n (pausedExits d B s n ω),
        pausedSites B n (pausedExits d B s n ω) j ∈ zdBall d R := fun j hj => by
      have hlt := (pausedIdx_of_lt hj).1
      have := zdNorm_pausedRunExit_lt hd (show 0 < r - 2 by linarith) ω
        (pausedIdx B n (pausedExits d B s n ω) j)
      show zdNorm (pausedExits d B s n ω (pausedIdx B n (pausedExits d B s n ω) j)) < R
      rw [← hy _ hlt]
      linarith
    rcases releaseRun_subset_or_exists_mem_outerBoundary hd _ _
        (restartWalks d B s n (pausedExits d B s n ω) ω) _ hO hsites with h | ⟨z, hz, hzr⟩
    · exact absurd h h2
    · refine Set.mem_iUnion₂.2 ⟨z, hfin.mem_toFinset.2 hz, h1, ?_⟩
      show z ∈ (↑(restartRun d B s ω n) : Set (Fin d → ℤ))
      rw [hrel]
      exact hzr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le hfin.toFinset _).trans ?_)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc ∑ z ∈ hfin.toFinset, walksLaw {ω | zdBall d a ⊆ ↑(pausedRun d B s ω n) ∧ z ∈ restartRun d B s ω n}
      ≤ ∑ _z ∈ hfin.toFinset, c := Finset.sum_le_sum fun z hz => hc z (hfin.mem_toFinset.1 hz)
    _ = hfin.toFinset.card * c := by simp

/-! ### The coupling (`t.idlaweak`, proof lines 774-775 and 814) -/

/-- `t.idlaweak`, proof lines 774-775: "In the coupling of Step 1 of the proof of `t.IDLAinner`, restarting the paused
particles produces `A_n`": an event of the cluster `A_N` has the same probability for the cluster after the restart
(`walksLaw_map_restartRun`). -/
theorem walksLaw_idlaCluster_mem_eq (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (S : Set (Finset (Fin d → ℤ))) :
    walksLaw {ω | idlaCluster d s ω N ∈ S} = walksLaw {ω | restartRun d B s ω N ∈ S} := by
  have h := walksLaw_map_restartRun hd B s N
  have hae : AEMeasurable (fun ω => restartRun d B s ω N) walksLaw := by
    by_contra hcon
    rw [Measure.map_of_not_aemeasurable hcon] at h
    exact (IsProbabilityMeasure.ne_zero (idlaLaw d s N)) h.symm
  have hS : MeasurableSet S := .of_discrete
  calc walksLaw {ω | idlaCluster d s ω N ∈ S} = idlaLaw d s N S :=
        (Measure.map_apply (measurable_idlaCluster s N) hS).symm
    _ = walksLaw {ω | restartRun d B s ω N ∈ S} := by
        rw [← h]
        exact Measure.map_apply_of_aemeasurable hae hS

/-- `t.idlaweak`, proof line 814: "Since `I_n ⊂ A_n`, combining this with Step 1 proves the theorem": the event
`(U ⊂ A_N ⊂ V)^c` is covered by `{U ⊄ I_N}` (Step 1) and `{U ⊂ I_N, A_N ⊄ V}` (Step 2), with `A_N` the cluster
after the restart in the second event. -/
theorem walksLaw_not_and_le (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (U V : Set (Fin d → ℤ)) :
    walksLaw {ω | ¬ (U ⊆ ↑(idlaCluster d s ω N) ∧ (↑(idlaCluster d s ω N) : Set (Fin d → ℤ)) ⊆ V)} ≤
      walksLaw {ω | ¬ U ⊆ ↑(pausedRun d B s ω N)} +
        walksLaw {ω | U ⊆ ↑(pausedRun d B s ω N) ∧ ¬ (↑(restartRun d B s ω N) : Set (Fin d → ℤ)) ⊆ V} := by
  have h := walksLaw_idlaCluster_mem_eq hd B s N {F | ¬ (U ⊆ ↑F ∧ (↑F : Set (Fin d → ℤ)) ⊆ V)}
  calc walksLaw {ω | ¬ (U ⊆ ↑(idlaCluster d s ω N) ∧ (↑(idlaCluster d s ω N) : Set (Fin d → ℤ)) ⊆ V)}
      = walksLaw {ω | ¬ (U ⊆ ↑(restartRun d B s ω N) ∧ (↑(restartRun d B s ω N) : Set (Fin d → ℤ)) ⊆ V)} := h
    _ ≤ walksLaw ({ω | ¬ U ⊆ ↑(pausedRun d B s ω N)} ∪
          {ω | U ⊆ ↑(pausedRun d B s ω N) ∧ ¬ (↑(restartRun d B s ω N) : Set (Fin d → ℤ)) ⊆ V}) := by
        refine measure_mono fun ω hω => ?_
        by_cases hU : U ⊆ ↑(pausedRun d B s ω N)
        · exact Or.inr ⟨hU, fun hV =>
            hω ⟨hU.trans (Finset.coe_subset.2 (pausedRun_subset_restartRun B s ω N)), hV⟩⟩
        · exact Or.inl hU
    _ ≤ _ := measure_union_le _ _

/-! ### Step 1 and the constants (`t.idlaweak`, proof lines 762-772, 797-799) -/

/-- `t.idlaweak`, proof lines 769-772: "If the constant in the hypothesis `ρ³ ≥ C r ℓ(r) log(e + r)` is large, then
the factor in front of the exponential is at most `exp(c ρ³/(2rℓ(r)))`, so this probability is at most
`exp(-c ρ³/(2rℓ(r)))`"; here `X = ρ³/(rℓ(r))`, and "large" is `2(d + log max(C', 1)) ≤ cK` for the hypothesis
`K log(e + r) ≤ X`, `C'` being the constant of `t.IDLAinner`. -/
theorem step1_factor (d : ℕ) {c Cin K r X : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hK : 2 * (d + Real.log (max Cin 1)) ≤ c * K) (hX : K * Real.log (Real.exp 1 + r) ≤ X) :
    Cin * r ^ d * Real.exp (-c * X) ≤ Real.exp (-(c / 2) * X) := by
  have he : 0 < Real.exp 1 + r := by positivity
  have hL1 : 1 ≤ Real.log (Real.exp 1 + r) := by
    rw [Real.le_log_iff_exp_le he]
    linarith
  have hC1 : 1 ≤ max Cin 1 := le_max_right _ _
  have hlog : 0 ≤ Real.log (max Cin 1) := Real.log_nonneg hC1
  have h1 : (d + Real.log (max Cin 1)) * Real.log (Real.exp 1 + r) ≤ c * X / 2 := by
    have a1 := mul_le_mul_of_nonneg_left hX hc.le
    have a2 : 2 * (d + Real.log (max Cin 1)) * Real.log (Real.exp 1 + r) ≤
        c * K * Real.log (Real.exp 1 + r) := mul_le_mul_of_nonneg_right hK (by linarith)
    nlinarith
  have h2 : max Cin 1 * r ^ d ≤ Real.exp (c * X / 2) := by
    calc max Cin 1 * r ^ d
        ≤ Real.exp (Real.log (max Cin 1) * Real.log (Real.exp 1 + r)) *
            Real.exp (d * Real.log (Real.exp 1 + r)) := by
          refine mul_le_mul ?_ ?_ (pow_nonneg hr d) (Real.exp_pos _).le
          · calc max Cin 1 = Real.exp (Real.log (max Cin 1)) := (Real.exp_log (by linarith)).symm
              _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right hlog hL1)
          · rw [← Real.log_pow, Real.exp_log (pow_pos he d)]
            exact pow_le_pow_left₀ hr (by linarith [Real.exp_pos 1]) d
      _ = Real.exp ((d + Real.log (max Cin 1)) * Real.log (Real.exp 1 + r)) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.2 h1
  calc Cin * r ^ d * Real.exp (-c * X) ≤ max Cin 1 * r ^ d * Real.exp (-c * X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr d))
          (Real.exp_pos _).le
    _ ≤ Real.exp (c * X / 2) * Real.exp (-c * X) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(c / 2) * X) := by
        rw [← Real.exp_add]
        ring_nf

/-- `t.idlaweak`, proof lines 764-766: "We take the constant `C` in the hypotheses large enough that they force
`ρ ≥ 2`, hence `r ≥ 2ρ ≥ 4`, and `m ≥ 12√d`": `C ≥ 4` and `C ≥ (12√d)^d` suffice. -/
theorem forced_bounds (hd1 : 1 ≤ d) {C r : ℝ} {ρ m : ℕ} (hC4 : 4 ≤ C) (hC12 : (12 * Real.sqrt d) ^ d ≤ C)
    (hρ : 1 ≤ ρ) (h1 : C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3)
    (h2 : (ρ : ℝ) ≤ r / 2) (h3 : C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d) :
    2 ≤ ρ ∧ 4 ≤ r ∧ 12 * Real.sqrt d ≤ m := by
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hr2 : 2 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hℓ := one_le_idlaLogFactor d hr0
  have hL : 1 ≤ Real.log (Real.exp 1 + r) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hCr : C * r ≤ (ρ : ℝ) ^ 3 := by
    have a1 : C * r ≤ C * r * idlaLogFactor d r := le_mul_of_one_le_right (mul_nonneg hC0 hr0) hℓ
    have a2 : C * r * idlaLogFactor d r ≤ C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC0 hr0) (by linarith)) hL
    linarith
  have hρ2 : 2 ≤ ρ := by
    by_contra hcon
    have h1' : ρ = 1 := by omega
    rw [h1'] at hCr
    norm_num at hCr
    have : 4 * 2 ≤ C * r := mul_le_mul hC4 hr2 (by norm_num) hC0
    linarith
  have hρ2' : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
  refine ⟨hρ2, by linarith, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hlt : (m : ℝ) ^ d < (12 * Real.sqrt d) ^ d := pow_lt_pow_left₀ hcon (Nat.cast_nonneg m) (by omega)
  have b1 : C ≤ C * ρ := le_mul_of_one_le_right hC0 hρ1
  have b2 : C * ρ ≤ C * ρ * r ^ (d - 1) :=
    le_mul_of_one_le_right (mul_nonneg hC0 (by linarith)) (one_le_pow₀ (by linarith))
  linarith

/-- `t.idlaweak`, proof lines 797-799: "Since `s^d ≥ m^d/(6√d)^d`, after increasing the constant in the hypothesis
on `m` we have `n - #I_n ≤ b s^d`": if `C' W` bounds the number of paused particles (`W = ρ r^{d-1}`), `C W ≤ M^d`,
`s ≥ M/(6q)` and `C ≥ C' (6q)^d / b`, then `C' W ≤ b s^d`. -/
theorem paused_le_cube_count (d : ℕ) {b Cp C q W M s : ℝ} (hb : 0 < b) (hq : 0 < q) (hW : 0 ≤ W)
    (hC : Cp * (6 * q) ^ d / b ≤ C) (h3 : C * W ≤ M ^ d) (hM : 0 ≤ M) (hs : M / (6 * q) ≤ s) :
    Cp * W ≤ b * s ^ d := by
  have hQ : 0 < (6 * q) ^ d := by positivity
  have h : Cp * (6 * q) ^ d ≤ C * b := (div_le_iff₀ hb).1 hC
  have hMs : M ^ d ≤ s ^ d * (6 * q) ^ d := by
    have := pow_le_pow_left₀ (div_nonneg hM (by positivity)) hs d
    rwa [div_pow, div_le_iff₀ hQ] at this
  have e1 : Cp * W * (6 * q) ^ d ≤ b * s ^ d * (6 * q) ^ d := by
    calc Cp * W * (6 * q) ^ d = Cp * (6 * q) ^ d * W := by ring
      _ ≤ C * b * W := mul_le_mul_of_nonneg_right h hW
      _ = b * (C * W) := by ring
      _ ≤ b * M ^ d := mul_le_mul_of_nonneg_left h3 hb.le
      _ ≤ b * (s ^ d * (6 * q) ^ d) := mul_le_mul_of_nonneg_left hMs hb.le
      _ = b * s ^ d * (6 * q) ^ d := by ring
  exact le_of_mul_le_mul_right e1 hQ

/-- `t.idlaweak`, proof Step 1 (lines 762-772): "the probability that `𝔹_{r-ρ} ⊄ I_n` is at most
`exp(-c ρ³/(2rℓ(r)))`", from `t.IDLAinner` (the hypothesis `hin`, its conclusion for the dimension `d`) and
`step1_factor`. -/
theorem inner_inclusion_fails_le {cin Cin K : ℝ} (hcin : 0 < cin)
    (hin : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 4 ≤ r →
      ∀ ρ : ℕ, 2 ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
          Cin * r ^ d * Real.exp (-cin * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))))
    (hK : 2 * (d + Real.log (max Cin 1)) ≤ cin * K) {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r = pointSourceRadius d n) (hr4 : 4 ≤ r) {ρ : ℕ} (hρ : 2 ≤ ρ) (hρr : (ρ : ℝ) ≤ r / 2)
    (hX : K * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3) :
    (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
      Real.exp (-(cin / 2) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) := by
  have hr0 : 0 < r := by linarith
  have hℓ := one_le_idlaLogFactor d hr0.le
  have hpos : 0 < r * idlaLogFactor d r := mul_pos hr0 (by linarith)
  refine (hin n hn r hr hr4 ρ hρ hρr).trans (step1_factor d hcin hr0.le hK ?_)
  rw [le_div_iff₀ hpos]
  calc K * Real.log (Real.exp 1 + r) * (r * idlaLogFactor d r)
      = K * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) := by ring
    _ ≤ _ := hX

/-- `t.idlaweak`, proof Step 2 (lines 774-813): the probability that `𝔹_a ⊂ I_n` and the cluster after the restart
is not contained in `𝔹_{r+m}` is at most `C (r + m)^{d-1} c₀ e^{-c₁s}`: the bound of
`walksLaw_subset_and_mem_restartRun_le` at each site of `∂𝔹_{r+m}`, the union bound
`walksLaw_subset_and_not_subset_le`, and the count `hbd` of `∂𝔹_{r+m}` (`ncard_outerBoundary_zdBall_le`). -/
theorem outer_inclusion_fails_le (hd : 1 ≤ d) {b c₀ c₁ Cb : ℝ} (hc₀ : 0 < c₀)
    (H : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
      ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
      ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
              (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    (hbd : ∀ R : ℝ, 1 ≤ R → (((zd d).outerBoundary (zdBall d R)).ncard : ℝ) ≤ Cb * R ^ (d - 1))
    {r m a : ℝ} (hr : 2 < r) {n s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hm : 3 * (s₀ : ℝ) * Real.sqrt d ≤ m - 1)
    (hcount : (n : ℝ) - ((zdBall d a).ncard : ℝ) ≤ b * (s₀ : ℝ) ^ d) :
    (walksLaw {ω | zdBall d a ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n) ∧
        ¬ (↑(restartRun d (zdBall d (r - 2)) (fun _ => 0) ω n) : Set (Fin d → ℤ)) ⊆ zdBall d (r + m)}).toReal ≤
      Cb * (r + m) ^ (d - 1) * (c₀ * Real.exp (-c₁ * s₀)) := by
  have hm0 : 0 ≤ m - 1 := le_trans (by positivity) hm
  have hX : 0 ≤ c₀ * Real.exp (-c₁ * s₀) := by positivity
  have h1 := walksLaw_subset_and_not_subset_le hd (a := a) hr (show r - 1 ≤ r + m by linarith) n
    (fun z hz => walksLaw_subset_and_mem_restartRun_le hd hc₀ H hr hs₀ hm hcount (not_lt.1 hz.1))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hX] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (hbd _ (by linarith)) hX)

/-- `t.idlaweak` for given constants (proof lines 757-817): with `c, C'` the constants of `t.IDLAinner` (`hin`),
`b, c₀, c₁` those of `l.cubedeath` (`H`), the counts `hp` (lines 776-785) and `hbd` (line 807), and a constant `C`
that is large in the five ways the proof asks for (lines 764-766, 769-772, 797-799, 807-811), the bound of the theorem
holds with `c = min(c/2, c₁/(6√d))` (lines 814-816). -/
theorem weak_bound (hd : 2 ≤ d) {cin Cin b c₀ c₁ Cp Cb K C : ℝ} (hcin : 0 < cin) (hb : 0 < b) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁)
    (hin : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 4 ≤ r →
      ∀ ρ : ℕ, 2 ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
          Cin * r ^ d * Real.exp (-cin * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))))
    (H : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
      ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
      ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
              (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    (hp : ∀ r ρ : ℝ, 1 ≤ ρ → ρ ≤ r →
      unitBallVolume d * r ^ d - ((zdBall d (r - ρ)).ncard : ℝ) ≤ Cp * ρ * r ^ (d - 1))
    (hbd : ∀ R : ℝ, 1 ≤ R → (((zd d).outerBoundary (zdBall d R)).ncard : ℝ) ≤ Cb * R ^ (d - 1))
    (hK : 2 * (d + Real.log (max Cin 1)) ≤ cin * K) (hC4 : 4 ≤ C) (hC12 : (12 * Real.sqrt d) ^ d ≤ C)
    (hCK : K ≤ C) (hCp : Cp * (6 * Real.sqrt d) ^ d / b ≤ C) (hCb : Cb * c₀ ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r = pointSourceRadius d n) {ρ m : ℕ} (hρ : 1 ≤ ρ)
    (h1 : C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3) (h2 : (ρ : ℝ) ≤ r / 2)
    (h3 : C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d) :
    (walksLaw {ω | ¬ (zdBall d (r - ρ) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
        ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m))}).toReal ≤
      Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) +
        C * (r + m) ^ (d - 1) * Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * m) := by
  have hd1 : 1 ≤ d := by omega
  have hq1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
  obtain ⟨hρ2, hr4, hm12⟩ := forced_bounds hd1 hC4 hC12 hρ h1 h2 h3
  obtain ⟨hs1, hs3, hs6⟩ := floor_facts hq1 hm12
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hr0 : 0 < r := by linarith
  have hℓ := one_le_idlaLogFactor d hr0.le
  have hL : 1 ≤ Real.log (Real.exp 1 + r) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hX0 : 0 ≤ (ρ : ℝ) ^ 3 / (r * idlaLogFactor d r) :=
    div_nonneg (by positivity) (mul_nonneg hr0.le (by linarith))
  have hrℓL : 0 ≤ r * idlaLogFactor d r * Real.log (Real.exp 1 + r) :=
    mul_nonneg (mul_nonneg hr0.le (by linarith)) (by linarith)
  have hS1 := inner_inclusion_fails_le hcin hin hK hn hr hr4 hρ2 h2 (by
    have := mul_le_mul_of_nonneg_right hCK hrℓL
    calc K * r * idlaLogFactor d r * Real.log (Real.exp 1 + r)
        = K * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) := by ring
      _ ≤ C * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) := this
      _ = C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) := by ring
      _ ≤ _ := h1)
  have hnr : unitBallVolume d * r ^ d = n := by
    rw [hr]
    exact unitBallVolume_mul_pointSourceRadius_pow hd1 (Nat.cast_nonneg n)
  have hcount : (n : ℝ) - ((zdBall d (r - ρ)).ncard : ℝ) ≤
      b * (⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ : ℝ) ^ d := by
    have h := hp r ρ hρ1 (by linarith)
    rw [hnr] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact paused_le_cube_count d hb (by linarith) (mul_nonneg (by linarith) (pow_nonneg hr0.le _)) hCp
      (by rw [← mul_assoc]; exact h3) (Nat.cast_nonneg m) hs6
  have hS2 := outer_inclusion_fails_le hd1 hc₀ H hbd (show 2 < r by linarith) hs1 hs3 hcount
  have hcomb := walksLaw_not_and_le hd1 (zdBall d (r - 2)) (fun _ => 0) n (zdBall d (r - ρ)) (zdBall d (r + m))
  have hreal := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    hcomb).trans_eq (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
  have e1 : Real.exp (-(cin / 2) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) ≤
      Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_left (cin / 2) (c₁ / (6 * Real.sqrt d))) hX0
    linarith
  have e2 : Real.exp (-c₁ * (⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ : ℝ)) ≤
      Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * m) := by
    refine Real.exp_le_exp.2 ?_
    have a1 : min (cin / 2) (c₁ / (6 * Real.sqrt d)) * m ≤ c₁ / (6 * Real.sqrt d) * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg m)
    have a2 : c₁ / (6 * Real.sqrt d) * m = c₁ * ((m : ℝ) / (6 * Real.sqrt d)) := by ring
    have a3 := mul_le_mul_of_nonneg_left hs6 hc₁.le
    linarith
  have hRpow : 0 ≤ (r + m) ^ (d - 1) := pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) _
  have e3 : Cb * (r + m) ^ (d - 1) * (c₀ * Real.exp (-c₁ * (⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ : ℝ))) ≤
      C * (r + m) ^ (d - 1) * Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * m) := by
    calc Cb * (r + m) ^ (d - 1) * (c₀ * Real.exp (-c₁ * (⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ : ℝ)))
        = Cb * c₀ * ((r + m) ^ (d - 1) * Real.exp (-c₁ * (⌊((m : ℝ) - 1) / (3 * Real.sqrt d)⌋₊ : ℝ))) := by
          ring
      _ ≤ C * ((r + m) ^ (d - 1) * Real.exp (-(min (cin / 2) (c₁ / (6 * Real.sqrt d))) * m)) :=
          mul_le_mul hCb (mul_le_mul_of_nonneg_left e2 hRpow) (mul_nonneg hRpow (Real.exp_pos _).le)
            (by linarith)
      _ = _ := by ring
  linarith

end LaplacianGrowth.IDLA.Weak

namespace LaplacianGrowth.IDLA

open LaplacianGrowth.IDLA.Weak

/-- `t.idlaweak` (lines 722-745), proved as printed (lines 757-817): there are `c, C > 0` such that, for `n ≥ 1`,
`r = (n/ω_d)^{1/d}` and positive integers `ρ, m` with `ρ³ ≥ C r ℓ(r) log(e + r)`, `ρ ≤ r/2` and `m^d ≥ C ρ r^{d-1}`,
`P{(𝔹_{r-ρ} ⊂ A_n ⊂ 𝔹_{r+m})^c} ≤ exp(-c ρ³/(rℓ(r))) + C (r + m)^{d-1} e^{-cm}`. The hypotheses are the bodies of
`Book.Statement.t_IDLAinner` (`hinner`; library `idla_inner_bound`) and `Book.Statement.l_cubedeath` (`hcube`; library
`cubedeath`). Step 1 is `Weak.inner_inclusion_fails_le`, Step 2 is `Weak.outer_inclusion_fails_le`, and they are
combined in `Weak.weak_bound`; the constants are `c = min(c/2, c₁/(6√d))` (lines 814-816) and
`C = 4 + (12√d)^d + K + C' (6√d)^d / b + C'' c₀`, the sum of the five lower bounds that the proof asks of `C`
(lines 764-766, 769-772 with `K = 2(d + log max(C_inner, 1))/c`, 797-799, 807-811; `C'`, `C''` the constants of the
counts `Weak.paused_count` and `Weak.ncard_outerBoundary_zdBall_le`). -/
theorem idla_weak
    (hinner : ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 4 ≤ r →
        ∀ ρ : ℕ, 2 ≤ ρ → (ρ : ℝ) ≤ r / 2 →
          (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
            C * r ^ d * Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))))
    (hcube : ∀ d : ℕ, 2 ≤ d → ∃ b c₀ c₁ : ℝ, 0 < b ∧ 0 < c₀ ∧ 0 < c₁ ∧
      ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
        ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
        ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
          (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
              (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
                (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
            c₀ * Real.exp (-c₁ * ρ)) :
    ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n →
        ∀ ρ m : ℕ, 1 ≤ ρ → 1 ≤ m →
          C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3 → (ρ : ℝ) ≤ r / 2 →
          C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d →
            (walksLaw {ω | ¬ (zdBall d (r - ρ) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
                ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m))}).toReal ≤
              Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) +
                C * (r + m) ^ (d - 1) * Real.exp (-c * m) := by
  intro d hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨cin, Cin, hcin, -, hin⟩ := hinner d hd
  obtain ⟨b, c₀, c₁, hb, hc₀, hc₁, H⟩ := hcube d hd
  obtain ⟨Cp, hCp, hp⟩ := paused_count hd1
  obtain ⟨Cb, hCb, hbd⟩ := ncard_outerBoundary_zdBall_le hd1
  have hq1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
  have hlog : 0 ≤ Real.log (max Cin 1) := Real.log_nonneg (le_max_right _ _)
  have hK0 : 0 ≤ 2 * (d + Real.log (max Cin 1)) / cin := by positivity
  have n1 : 0 ≤ (12 * Real.sqrt d) ^ d := by positivity
  have n3 : 0 ≤ Cp * (6 * Real.sqrt d) ^ d / b := by positivity
  have n4 : 0 < Cb * c₀ := by positivity
  refine ⟨min (cin / 2) (c₁ / (6 * Real.sqrt d)),
    4 + (12 * Real.sqrt d) ^ d + 2 * (d + Real.log (max Cin 1)) / cin + Cp * (6 * Real.sqrt d) ^ d / b + Cb * c₀,
    lt_min (by positivity) (by positivity), by linarith, ?_⟩
  intro n hn r hr ρ m hρ _ h1 h2 h3
  exact weak_bound hd hcin hb hc₀ hc₁ hin H hp hbd (K := 2 * (d + Real.log (max Cin 1)) / cin)
    (le_of_eq (by field_simp)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hn hr hρ
    h1 h2 h3

end LaplacianGrowth.IDLA
