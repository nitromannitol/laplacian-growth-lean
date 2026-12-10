import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.FirstDifferences

/-!
# Harmonic measure from infinity in `ℤ²` (`l.external-harmonic-measure-exists`)

`chapter-discrete-potential-theory.tex`, lines 2433-2538 (statement 2469-2484, proof 2486-2538). The proof follows the
book step by step:

* Section `OptionalStopping`: `eq:beurling-optional-stopping` (lines 2447-2459): `g(y) = E_y[g(X_{τ_K})]` for `g` bounded and
  harmonic off `K`, by optional stopping, with `τ_K < ∞` a.s. from `l.polya`.
* Section `HitSum`: `E_y[F(X_{τ_K})] = ∑_{z ∈ K} F(z) P_y{X_{τ_K} = z}` (FILL: the book writes the hitting distribution
  `μ_y` of line 2495 and uses it as a measure on `K`).
* Section `Laplacian`: the potential `a * ν` (line 2464) and `Δ (a * ν) = ν` on `K` (from `Δ a = δ_0`).
* Section `Translates`: `eq:potential-translates-vanish` (lines 2433-2444), from `l.potential-kernel` and
  `l.first-differences` on `𝔹^∙(x, |x|/2)`.
* Section `PartA`: `eq:harmonic-measure-potential-identity` (lines 2497-2504), subsequential limits (2505-2514),
  uniqueness (2515-2522): part (a).
* Section `PartBC`: part (b) (lines 2524-2533, with `l.discreteMP`) and part (c) (lines 2535-2537).
* `external_harmonic_measure_exists`: the three parts, in the shape of the frozen statement.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.ExternalHarmonicMeasure

local notation "pk" => potentialKernel 2

/-- The potential `(a * ν)(x) = ∑_{v ∈ K} ν(v) a(x - v)` of a measure `ν` on `K` (book line 2464). -/
noncomputable def pot (K : Finset Z2) (ν : Z2 → ℝ) (x : Z2) : ℝ := ∑ v ∈ K, ν v * pk (x - v)

/-! ### The equation `eq:beurling-optional-stopping` (book lines 2447-2459) -/

section OptionalStopping

/-- `τ_K < ∞` almost surely, for a nonempty `K` (book line 2450, from `l.polya`). -/
theorem hitTime_ne_top_ae (K : Set Z2) (hK : K.Nonempty) (y : Z2) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hK
  filter_upwards [Polya.ae_infinite_visits_zd (d := 2) (by norm_num) (by norm_num) y z] with ω hω
  obtain ⟨k, hk⟩ := hω.nonempty
  intro htop
  have hk' : (zd 2).walkPath y ω k = z := hk
  have h : Digraph.hitTime K ((zd 2).walkPath y ω) ≤ (k : ℕ∞) :=
    Digraph.hitT_le_of_mem K ((zd 2).walkPath y ω) k (by rw [hk']; exact hz)
  rw [htop] at h
  exact ENat.coe_ne_top k (top_le_iff.1 h)

/-- At a finite hitting time the walk is in `K` (`X_{τ_K} ∈ K`). -/
theorem walk_hit_mem {K : Set Z2} (y : Z2) (ω : ℕ → ℝ)
    (h : Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤) :
    (zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat ∈ K := by
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain K _ h
  rw [hjeq, ENat.toNat_coe]
  exact hj

/-- Before the hitting time of `K` the walk is outside `K`, so the Laplacian terms of the compensator vanish. -/
theorem sum_lap_eq_zero {K : Set Z2} {g : Z2 → ℝ} (hh : ∀ x ∉ K, (zd 2).laplacian g x = 0) (y : Z2)
    (ω : ℕ → ℝ) (m : ℕ) (hm : (m : ℕ∞) ≤ Digraph.hitTime K ((zd 2).walkPath y ω)) :
    ∑ k ∈ Finset.range m, (zd 2).laplacian g ((zd 2).walkPath y ω k) = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkm : k < m := Finset.mem_range.1 hk
  apply hh
  intro hmem
  have h1 := Digraph.hitT_le_of_mem K ((zd 2).walkPath y ω) k hmem
  have h2 : ((k : ℕ) : ℕ∞) < (m : ℕ∞) := by exact_mod_cast hkm
  exact absurd (lt_of_lt_of_le h2 hm) (not_lt.2 h1)

theorem Mg_eq_of_le {K : Set Z2} {g : Z2 → ℝ} (hh : ∀ x ∉ K, (zd 2).laplacian g x = 0) (y : Z2)
    (ω : ℕ → ℝ) (m : ℕ) (hm : (m : ℕ∞) ≤ Digraph.hitTime K ((zd 2).walkPath y ω)) :
    KilledGreen.Mg g y m ω = g ((zd 2).walkPath y ω m) := by
  unfold KilledGreen.Mg
  rw [sum_lap_eq_zero hh y ω m hm]
  ring

/-- `eq:beurling-optional-stopping` (book lines 2447-2459): for `K` nonempty and `g` bounded and harmonic off `K`,
`g(y) = E_y[g(X_{τ_K})]`. The process `g(X_{n ∧ τ_K})` is the stopped martingale `M_n = g(X_n) - (2d)⁻¹ ∑_{k<n} Δg(X_k)`
(its compensator vanishes before `τ_K`), and `t.DOST` (a) applies since `τ_K < ∞` a.s. -/
theorem hitExp_eq (K : Set Z2) (hK : K.Nonempty) (g : Z2 → ℝ) {C : ℝ} (hC : ∀ z, |g z| ≤ C)
    (hh : ∀ x ∉ K, (zd 2).laplacian g x = 0) (y : Z2) : zdHitExp 2 K g y = g y := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hM := KilledGreen.martingale_Mg (d := 2) (by norm_num) g hC y
  have hT := BallExit.isStoppingTime_hitTime (d := 2) y K
  have hfin := hitTime_ne_top_ae K hK y
  have hbd : ∀ n, ∀ᵐ ω ∂driverLaw,
      |stoppedProcess (KilledGreen.Mg g y) (fun ω => Digraph.hitTime K ((zd 2).walkPath y ω)) n ω| ≤ C := by
    intro n
    refine ae_of_all _ fun ω => ?_
    rw [BallExit.stoppedProcess_eq_toNat]
    have hne : min (n : ℕ∞) (Digraph.hitTime K ((zd 2).walkPath y ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
    rw [Mg_eq_of_le hh y ω _ ((ENat.coe_toNat hne).le.trans (min_le_right _ _))]
    exact hC _
  obtain ⟨-, hval⟩ := martingale_optionalStopping driverLaw BallExit.driverFiltration (KilledGreen.Mg g y) _ hM hT hfin
    (Or.inl ⟨fun _ => C, integrable_const C, hbd⟩)
  have h0 : ∀ ω, KilledGreen.Mg g y 0 ω = g y := fun ω => by simp [KilledGreen.Mg, Digraph.walkPath]
  have hsv : ∀ ω, Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤ →
      stoppedValue (KilledGreen.Mg g y) (fun ω => Digraph.hitTime K ((zd 2).walkPath y ω)) ω =
        g ((zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat) := by
    intro ω h
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
    have e : stoppedValue (KilledGreen.Mg g y) (fun ω => Digraph.hitTime K ((zd 2).walkPath y ω)) ω =
        KilledGreen.Mg g y k ω := by
      show KilledGreen.Mg g y (Digraph.hitTime K ((zd 2).walkPath y ω)).untopA ω = _
      rw [← hk]
      rfl
    rw [e, Mg_eq_of_le hh y ω k hk.le, ← hk, ENat.toNat_coe]
  have h1 : zdHitExp 2 K g y = ∫ ω, stoppedValue (KilledGreen.Mg g y)
      (fun ω => Digraph.hitTime K ((zd 2).walkPath y ω)) ω ∂driverLaw := by
    unfold zdHitExp
    exact integral_congr_ae (hfin.mono fun ω hω => (hsv ω hω).symm)
  rw [h1, hval]
  simp [h0]

end OptionalStopping

/-! ### Hitting distribution as a finite sum -/

section HitSum

/-- The event `{τ_K < ∞, X_{τ_K} = z}` for the walk from `y`. -/
def hitEvent (K : Set Z2) (y z : Z2) : Set (ℕ → ℝ) :=
  {ω | Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤ ∧
    (zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat = z}

theorem zdHitProb_eq (K : Set Z2) (y z : Z2) : zdHitProb 2 K y z = (driverLaw (hitEvent K y z)).toReal := rfl

theorem exitF_hitEvent (K : Set Z2) (y z : Z2) (ω : ℕ → ℝ) :
    BallExit.exitF K (fun w => if w = z then (1 : ℝ) else 0) ((zd 2).walkPath y ω) =
      (hitEvent K y z).indicator 1 ω := by
  unfold BallExit.exitF hitEvent
  by_cases h : Digraph.hitTime K ((zd 2).walkPath y ω) = ⊤
  · simp [h]
  · by_cases hz : (zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat = z
    · simp [h, hz]
    · simp [h, hz]

theorem measurableSet_hitEvent (K : Set Z2) (y z : Z2) : MeasurableSet (hitEvent K y z) := by
  have hf : Measurable (fun ω => BallExit.exitF K (fun w => if w = z then (1 : ℝ) else 0) ((zd 2).walkPath y ω)) :=
    (BallExit.measurable_exitF K _).comp (Digraph.measurable_walkPath (zd 2) y)
  have := hf (measurableSet_singleton (1 : ℝ))
  convert this using 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, exitF_hitEvent]
  by_cases h : ω ∈ hitEvent K y z <;> simp [h]

/-- `E_y[F(X_{τ_K})] = ∑_{z ∈ K} F(z) P_y{X_{τ_K} = z}` for a finite nonempty `K`. -/
theorem hitExp_eq_sum (K : Finset Z2) (hK : K.Nonempty) (F : Z2 → ℝ) (y : Z2) :
    zdHitExp 2 (K : Set Z2) F y = ∑ z ∈ K, F z * zdHitProb 2 (K : Set Z2) y z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  classical
  have hae : ∀ᵐ ω ∂driverLaw,
      F ((zd 2).walkPath y ω (Digraph.hitTime (K : Set Z2) ((zd 2).walkPath y ω)).toNat) =
        ∑ z ∈ K, F z * (hitEvent (K : Set Z2) y z).indicator 1 ω := by
    filter_upwards [hitTime_ne_top_ae (K : Set Z2) (Finset.coe_nonempty.2 hK) y] with ω hω
    have hX := walk_hit_mem (K := (K : Set Z2)) y ω hω
    rw [Finset.sum_eq_single
      ((zd 2).walkPath y ω (Digraph.hitTime (K : Set Z2) ((zd 2).walkPath y ω)).toNat)]
    · simp [hitEvent, hω]
    · intro z _ hne
      simp [hitEvent, Ne.symm hne]
    · intro hn
      exact absurd (Finset.mem_coe.1 hX) hn
  have hint : ∀ z ∈ K, Integrable (fun ω => F z * (hitEvent (K : Set Z2) y z).indicator 1 ω) driverLaw :=
    fun z _ => ((integrable_const (1 : ℝ)).indicator (measurableSet_hitEvent _ y z)).const_mul (F z)
  unfold zdHitExp
  rw [integral_congr_ae hae, integral_finsetSum K hint]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, integral_indicator_one (measurableSet_hitEvent _ y z), zdHitProb_eq]
  rfl

/-- The hitting distribution is a probability measure on `K` (`τ_K < ∞` a.s.). -/
theorem sum_hitProb (K : Finset Z2) (hK : K.Nonempty) (y : Z2) :
    ∑ z ∈ K, zdHitProb 2 (K : Set Z2) y z = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h := hitExp_eq_sum K hK (fun _ => 1) y
  simp only [one_mul] at h
  rw [← h]
  unfold zdHitExp
  simp

theorem hitProb_nonneg (K : Set Z2) (y z : Z2) : 0 ≤ zdHitProb 2 K y z := ENNReal.toReal_nonneg

theorem hitProb_le_one (K : Set Z2) (y z : Z2) : zdHitProb 2 K y z ≤ 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have : driverLaw (hitEvent K y z) ≤ 1 := prob_le_one
  exact ENNReal.toReal_mono ENNReal.one_ne_top this

end HitSum

/-! ### Laplacian of potentials -/

section Laplacian

theorem laplacian_sum_shift (K : Finset Z2) (ν f : Z2 → ℝ) (x : Z2) :
    (zd 2).laplacian (fun z => ∑ v ∈ K, ν v * f (z - v)) x = ∑ v ∈ K, ν v * (zd 2).laplacian f (x - v) := by
  simp only [zd_laplacian_apply]
  have h1 : ∀ i : Fin 2, ((∑ v ∈ K, ν v * f (x + Pi.single i 1 - v)) + ∑ v ∈ K, ν v * f (x - Pi.single i 1 - v) -
      2 * ∑ v ∈ K, ν v * f (x - v)) =
        ∑ v ∈ K, ν v * (f (x - v + Pi.single i 1) + f (x - v - Pi.single i 1) - 2 * f (x - v)) := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show x + Pi.single i 1 - v = x - v + Pi.single i 1 by abel,
      show x - Pi.single i 1 - v = x - v - Pi.single i 1 by abel]
    ring
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

/-- `Δ(a * ν) = ν` on `K` and `0` off `K` (book line 2524: `Δ a = δ_0`). -/
theorem laplacian_pot (K : Finset Z2) (ν : Z2 → ℝ) (x : Z2) :
    (zd 2).laplacian (pot K ν) x = if x ∈ K then ν x else 0 := by
  show (zd 2).laplacian (fun z => ∑ v ∈ K, ν v * pk (z - v)) x = _
  rw [laplacian_sum_shift]
  simp only [PotentialKernel.laplacian_potentialKernel, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem laplacian_sub_const (f : Z2 → ℝ) (c : ℝ) (x : Z2) :
    (zd 2).laplacian (fun z => f z - c) x = (zd 2).laplacian f x := by
  have := KilledGreen.laplacian_sub_apply f (fun _ => c) x
  rw [this]
  have h0 : (zd 2).laplacian (fun _ : Z2 => c) x = 0 := by
    unfold Digraph.laplacian
    simp
  rw [h0, sub_zero]

theorem pot_sub (K : Finset Z2) (ν₁ ν₂ : Z2 → ℝ) (x : Z2) :
    pot K ν₁ x - pot K ν₂ x = pot K (fun v => ν₁ v - ν₂ v) x := by
  unfold pot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- `(a * ν)(x) - (∑ ν) a(x) = ∑_v ν(v) [a(x - v) - a(x)]`. -/
theorem pot_sub_mass (K : Finset Z2) (ν : Z2 → ℝ) (x : Z2) :
    pot K ν x - (∑ v ∈ K, ν v) * pk x = ∑ v ∈ K, ν v * (pk (x - v) - pk x) := by
  unfold pot
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

end Laplacian

/-! ### The translates `a(x - v) - a(x)` vanish (book lines 2433-2444, `eq:potential-translates-vanish`) -/

section Translates

/-- The points of the outer boundary of `𝔹^∙(x, R)` are at distance in `[R, R + 1)` from `x`
(book lines 2441-2442, the outer boundary of `𝔹^∙(x, |x|/2)`). -/
theorem bdry_dist_bounds (x : Z2) (R : ℝ) {y : Z2} (hy : y ∈ (zd 2).outerBoundary (zdBallAt 2 x R)) :
    R ≤ zdNorm (y - x) ∧ zdNorm (y - x) < R + 1 := by
  obtain ⟨h1, z, hz, k, hk⟩ := hy
  refine ⟨not_lt.1 h1, ?_⟩
  have h4 : zdNorm (z - x) < R := hz
  obtain ⟨j, hj | hj⟩ := BallExit.head_cases z k
  · rw [hj] at hk
    have e : y - x = (z - x) + Pi.single j 1 := by rw [← hk]; abel
    have := PolynomialGrowth.zdNorm_add_le' (z - x) (Pi.single j 1)
    rw [PolynomialGrowth.zdNorm_single] at this
    rw [e]; linarith
  · rw [hj] at hk
    have e : y - x = (z - x) - Pi.single j 1 := by rw [← hk]; abel
    have := PolynomialGrowth.zdNorm_sub_le' (z - x) (Pi.single j 1)
    rw [PolynomialGrowth.zdNorm_single] at this
    rw [e]; linarith

/-- `a` oscillates by a bounded amount on the outer boundary of `𝔹^∙(x, |x|/2)` (book lines 2441-2442, from
`l.potential-kernel`): `|a(y) - (1/2π) log(1 + |x|)| ≤ B` there, for `|x| ≥ 2`. -/
theorem pk_bdry_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Z2, 2 ≤ zdNorm x →
    ∀ y ∈ (zd 2).outerBoundary (zdBallAt 2 x (zdNorm x / 2)),
      |pk y - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤ B := by
  obtain ⟨C0, hC0⟩ := PotentialKernel.log_bound
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨C0 + 1 / (2 * Real.pi) * Real.log 3, ?_, fun x hx y hy => ?_⟩
  · have := (abs_nonneg _).trans (hC0 0)
    have := mul_nonneg hc.le hl3
    linarith
  · obtain ⟨-, hy2⟩ := bdry_dist_bounds x _ hy
    have hxn := BallExit.zdNorm_nonneg x
    have hyn := BallExit.zdNorm_nonneg y
    have b1 : zdNorm x ≤ zdNorm y + zdNorm (y - x) := by
      have := PolynomialGrowth.zdNorm_sub_le' y (y - x)
      rwa [sub_sub_cancel] at this
    have b2 : zdNorm y ≤ zdNorm (y - x) + zdNorm x := by
      have := PolynomialGrowth.zdNorm_add_le' (y - x) x
      rwa [sub_add_cancel] at this
    have h3 : (1 + zdNorm x) / 3 ≤ 1 + zdNorm y := by linarith
    have h4 : 1 + zdNorm y ≤ 3 * (1 + zdNorm x) := by linarith
    have hpos : 0 < 1 + zdNorm x := by linarith
    have l1 : Real.log (1 + zdNorm y) ≤ Real.log 3 + Real.log (1 + zdNorm x) := by
      rw [← Real.log_mul (by norm_num) hpos.ne']
      exact Real.log_le_log (by linarith) h4
    have l2 : Real.log (1 + zdNorm x) - Real.log 3 ≤ Real.log (1 + zdNorm y) := by
      rw [← Real.log_div hpos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) h3
    have hC := abs_le.1 (hC0 y)
    have m1 := mul_le_mul_of_nonneg_left l1 hc.le
    have m2 := mul_le_mul_of_nonneg_left l2 hc.le
    rw [abs_le]
    constructor <;> nlinarith [hC.1, hC.2]

/-- `a(x + v) - a(x) → 0` for a unit step `v = σ 𝐞_i` (book lines 2442-2443): `l.first-differences` on `𝔹^∙(x, |x|/2)`
bounds the unit difference by `(4d/R) · osc ≤ 32 B / |x|`. -/
theorem pk_unit_step_tendsto (i : Fin 2) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun x : Z2 => pk (x + σ • Pi.single i 1) - pk x) cofinite (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := pk_bdry_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ x : Z2 in cofinite, max 2 (32 * B / ε + 1) ≤ zdNorm x := by
    rw [eventually_cofinite]
    exact (PolynomialGrowth.finite_zdBall (d := 2) (max 2 (32 * B / ε + 1))).subset fun x hx => not_le.1 hx
  filter_upwards [hev] with x hx
  have hx2 : 2 ≤ zdNorm x := (le_max_left _ _).trans hx
  have hx3 : 32 * B / ε + 1 ≤ zdNorm x := (le_max_right _ _).trans hx
  have hxpos : 0 < zdNorm x := by linarith
  have hR : 0 < zdNorm x / 2 := by linarith
  set c : ℝ := (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x) with hcdef
  have hharm : ∀ y ∈ zdBallAt 2 x (zdNorm x / 2), (zd 2).laplacian (fun w => pk w - c) y = 0 := by
    intro y hy
    rw [laplacian_sub_const, PotentialKernel.laplacian_potentialKernel, if_neg]
    rintro rfl
    have : zdNorm (0 - x) < zdNorm x / 2 := hy
    rw [zero_sub, KilledGreen.zdNorm_neg] at this
    linarith
  have key := PolynomialGrowth.first_differences_aux (d := 2) le_rfl hR x (fun w => pk w - c) hharm i σ hσ
  have hosc := PolynomialGrowth.osc_le_two_mul x (zdNorm x / 2) (fun w => pk w - c) hB0
    (fun y hy => hB x hx2 y hy)
  have e : |(pk (x + σ • Pi.single i 1) - c) - (pk x - c)| = |pk (x + σ • Pi.single i 1) - pk x| := by
    congr 1; ring
  simp only [e] at key
  rw [Real.dist_eq, sub_zero]
  have hfac : 0 ≤ 4 * ((2 : ℕ) : ℝ) / (zdNorm x / 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hosc hfac
  have h2 : 4 * ((2 : ℕ) : ℝ) / (zdNorm x / 2) * (2 * B) = 32 * B / zdNorm x := by
    push_cast; field_simp; ring
  rw [h2] at h1
  refine lt_of_le_of_lt (key.trans h1) ?_
  rw [div_lt_iff₀ hxpos]
  have : 32 * B / ε < zdNorm x := by linarith
  rw [div_lt_iff₀ hε] at this
  linarith

/-- `{v | a(x + v) - a(x) → 0}` is an additive subgroup of `ℤ²` (summing along a path, book lines 2443-2444). -/
def translatesVanish : AddSubgroup Z2 where
  carrier := {v | Tendsto (fun x : Z2 => pk (x + v) - pk x) cofinite (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    have h1 := (hb.comp (add_left_injective a).tendsto_cofinite).add ha
    simp only [zero_add] at h1
    refine h1.congr fun x => ?_
    simp only [Function.comp, add_assoc]
    ring
  neg_mem' := by
    intro a ha
    have h1 := (ha.comp (add_left_injective (-a)).tendsto_cofinite).neg
    simp only [neg_zero] at h1
    refine h1.congr fun x => ?_
    simp only [Function.comp, neg_sub, neg_add_cancel_right]

/-- `eq:potential-translates-vanish` (book lines 2433-2444): `a(x - v) - a(x) → 0` as `|x| → ∞`, for every `v ∈ ℤ²`. -/
theorem translates_vanish (v : Z2) : Tendsto (fun x : Z2 => pk (x - v) - pk x) cofinite (𝓝 0) := by
  have hunit : ∀ i : Fin 2, Pi.single i (1 : ℤ) ∈ translatesVanish := fun i => by
    have := pk_unit_step_tendsto i 1 (Or.inl rfl)
    show Tendsto (fun x : Z2 => pk (x + Pi.single i 1) - pk x) cofinite (𝓝 0)
    simpa using this
  have hv : -v ∈ translatesVanish := by
    have : -v = ∑ i : Fin 2, (-v i) • (Pi.single i (1 : ℤ) : Z2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hunit i) _
  have hv' : Tendsto (fun x : Z2 => pk (x + -v) - pk x) cofinite (𝓝 0) := hv
  simpa only [← sub_eq_add_neg] using hv'

end Translates

/-- A function tending to `0` at infinity of `ℤ²` is bounded (used implicitly by the book, lines 2489-2491, 2518-2519). -/
theorem bounded_of_tendsto_zero {f : Z2 → ℝ} (h : Tendsto f cofinite (𝓝 0)) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  have h1 : ∀ᶠ x in cofinite, |f x| < 1 := by
    have := (Metric.tendsto_nhds.1 h) 1 one_pos
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨M, hM⟩ := ((eventually_cofinite.1 h1).image fun x => |f x|).bddAbove
  refine ⟨max M 1, fun x => ?_⟩
  by_cases hx : |f x| < 1
  · exact hx.le.trans (le_max_right _ _)
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)

/-! ### Part (a): the limit exists and the measure is unique (book lines 2486-2522) -/

section PartA

/-- The cofinite filter of `ℤ²` (`|y| → ∞`) is countably generated, so that "every sequence has a subsequence" can be
used to prove convergence (book lines 2521-2522). -/
instance cofinite_isCountablyGenerated : (cofinite : Filter Z2).IsCountablyGenerated := by
  obtain ⟨e⟩ : Nonempty (Z2 ≃ ℕ) := nonempty_equiv_of_countable
  have : (cofinite : Filter Z2) = Filter.comap e (cofinite : Filter ℕ) := e.injective.comap_cofinite_eq.symm
  rw [this, Nat.cofinite_eq_atTop]
  infer_instance

/-- `a(x - y) = a(y - x)` (`a` is even, book line 2433). -/
theorem pk_sub_comm (x y : Z2) : pk (x - y) = pk (y - x) := by
  rw [← neg_sub y x, PotentialKernel.potentialKernel_neg]

/-- `a(x - v) - a(x - w) → 0` as `|x| → ∞`: the difference of two translates (book lines 2492-2494). -/
theorem translates_diff_vanish (v w : Z2) : Tendsto (fun x : Z2 => pk (x - v) - pk (x - w)) cofinite (𝓝 0) := by
  have h := (translates_vanish v).sub (translates_vanish w)
  rw [sub_zero] at h
  exact h.congr fun x => by ring

/-- `(a * ν)(x) - (∑ ν) a(x) → 0` as `|x| → ∞`, from `eq:potential-translates-vanish` (book lines 2517-2519). -/
theorem pot_sub_mass_tendsto (K : Finset Z2) (ν : Z2 → ℝ) :
    Tendsto (fun x : Z2 => pot K ν x - (∑ v ∈ K, ν v) * pk x) cofinite (𝓝 0) := by
  have h : Tendsto (fun x : Z2 => ∑ v ∈ K, ν v * (pk (x - v) - pk x)) cofinite (𝓝 (∑ v ∈ K, ν v * 0)) :=
    tendsto_finsetSum _ fun v _ => (translates_vanish v).const_mul (ν v)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h.congr fun x => (pot_sub_mass K ν x).symm

/-- A measure of total mass zero has a potential tending to `0` at infinity (book lines 2517-2519). -/
theorem pot_tendsto_zero (K : Finset Z2) (ν : Z2 → ℝ) (h : ∑ v ∈ K, ν v = 0) :
    Tendsto (pot K ν) cofinite (𝓝 0) := by
  have := pot_sub_mass_tendsto K ν
  simpa [h] using this

/-- `eq:harmonic-measure-potential-identity` (book lines 2497-2504): for `v, w ∈ K` and `μ_y(z) = P_y{X_{τ_K} = z}`,
`a(y - v) - a(y - w) = ∑_{z ∈ K} μ_y(z) [a(z - v) - a(z - w)] = (a * μ_y)(v) - (a * μ_y)(w)`. The function
`x ↦ a(x - v) - a(x - w)` is bounded (it tends to `0`) and harmonic off `{v, w} ⊂ K`, so
`eq:beurling-optional-stopping` applies; the last equality is the evenness of `a`. -/
theorem potential_identity (K : Finset Z2) (hK : K.Nonempty) {v w : Z2} (hv : v ∈ K) (hw : w ∈ K) (y : Z2) :
    pk (y - v) - pk (y - w) =
      pot K (fun z => zdHitProb 2 (K : Set Z2) y z) v - pot K (fun z => zdHitProb 2 (K : Set Z2) y z) w := by
  set g : Z2 → ℝ := fun x => pk (x - v) - pk (x - w) with hg
  obtain ⟨C, hC⟩ := bounded_of_tendsto_zero (translates_diff_vanish v w)
  have hh : ∀ x ∉ (K : Set Z2), (zd 2).laplacian g x = 0 := by
    intro x hx
    have hxv : x - v ≠ 0 := fun h => hx (by rw [sub_eq_zero.1 h]; exact hv)
    have hxw : x - w ≠ 0 := fun h => hx (by rw [sub_eq_zero.1 h]; exact hw)
    have := KilledGreen.laplacian_sub_apply (fun z => pk (z - v)) (fun z => pk (z - w)) x
    rw [KilledGreen.laplacian_shift_zd, KilledGreen.laplacian_shift_zd] at this
    rw [hg]
    rw [this, PotentialKernel.laplacian_potentialKernel, PotentialKernel.laplacian_potentialKernel,
      if_neg hxv, if_neg hxw, sub_self]
  have h1 := hitExp_eq (K : Set Z2) (Finset.coe_nonempty.2 hK) g hC hh y
  rw [hitExp_eq_sum K hK g y] at h1
  change g y = _
  rw [← h1]
  unfold pot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hg]
  simp only []
  rw [pk_sub_comm v z, pk_sub_comm w z]
  ring

/-- A probability measure on `K` whose potential is constant on `K` (the objects of part (a), book lines 2472-2475;
measures on `K` are functions `ℤ² → ℝ` whose values off `K` are ignored). -/
def IsProbConstPotential (K : Finset Z2) (ν : Z2 → ℝ) : Prop :=
  (∀ z ∈ K, 0 ≤ ν z) ∧ ∑ z ∈ K, ν z = 1 ∧ ∃ c : ℝ, ∀ x ∈ K, pot K ν x = c

/-- Uniqueness of the probability measure on `K` with constant potential on `K` (book lines 2515-2522): for two such
measures `ν₁, ν₂`, `P = a * ν₁ - a * ν₂` has `P(x) = ∑_v (ν₁ - ν₂)(v) [a(x - v) - a(x)] → 0`, so is bounded; it is harmonic
off `K` and constant on `K`, so constant on `ℤ²` by `eq:beurling-optional-stopping`; hence `ν₁ - ν₂ = Δ P = 0` on `K`. -/
theorem eq_of_isProbConstPotential (K : Finset Z2) (hK : K.Nonempty) {ν₁ ν₂ : Z2 → ℝ}
    (h₁ : IsProbConstPotential K ν₁) (h₂ : IsProbConstPotential K ν₂) : ∀ z ∈ K, ν₁ z = ν₂ z := by
  obtain ⟨-, hs1, c1, hc1⟩ := h₁
  obtain ⟨-, hs2, c2, hc2⟩ := h₂
  set ν : Z2 → ℝ := fun v => ν₁ v - ν₂ v with hν
  have hmass : ∑ v ∈ K, ν v = 0 := by rw [hν]; simp only []; rw [Finset.sum_sub_distrib, hs1, hs2, sub_self]
  obtain ⟨C, hC⟩ := bounded_of_tendsto_zero (pot_tendsto_zero K ν hmass)
  have hh : ∀ x ∉ (K : Set Z2), (zd 2).laplacian (pot K ν) x = 0 := by
    intro x hx
    rw [laplacian_pot, if_neg (fun h => hx (Finset.mem_coe.2 h))]
  have hconst : ∀ x ∈ K, pot K ν x = c1 - c2 := by
    intro x hx
    rw [← pot_sub, hc1 x hx, hc2 x hx]
  have hP : ∀ y, pot K ν y = c1 - c2 := by
    intro y
    have h1 := hitExp_eq (K : Set Z2) (Finset.coe_nonempty.2 hK) (pot K ν) hC hh y
    rw [hitExp_eq_sum K hK (pot K ν) y] at h1
    rw [← h1, Finset.sum_congr rfl fun z hz => by rw [hconst z hz]]
    rw [← Finset.mul_sum, sum_hitProb K hK y, mul_one]
  intro z hz
  have h2 : (zd 2).laplacian (pot K ν) z = 0 := by
    have : pot K ν = fun _ => c1 - c2 := funext hP
    rw [this]
    unfold Digraph.laplacian
    simp
  rw [laplacian_pot, if_pos hz] at h2
  have : ν z = 0 := h2
  simpa [hν, sub_eq_zero] using this

/-- Subsequential limits (book lines 2505-2513): along any sequence `y_n → ∞` (cofinite filter), the probability measures
`μ_{y_n}` on `K` have a convergent subsequence (compactness of the probability simplex in `ℝ^K`), and the limit `ν` is a
probability measure with constant potential on `K`, because the left side of the identity tends to `0`. -/
theorem subseq_limit (K : Finset Z2) (hK : K.Nonempty) (ns : ℕ → Z2) (hns : Tendsto ns atTop cofinite) :
    ∃ ν : Z2 → ℝ, IsProbConstPotential K ν ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z ∈ K, Tendsto (fun n => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) atTop (𝓝 (ν z)) := by
  classical
  let S : Set (K → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  let x : ℕ → (K → ℝ) := fun n k => zdHitProb 2 (K : Set Z2) (ns n) k
  have hx : ∀ n, x n ∈ S := fun n k _ => ⟨hitProb_nonneg _ _ _, hitProb_le_one _ _ _⟩
  obtain ⟨a, haS, φ, hφ, hlim⟩ := hS.tendsto_subseq hx
  let ν : Z2 → ℝ := fun z => if h : z ∈ K then a ⟨z, h⟩ else 0
  have hcoord : ∀ z ∈ K, Tendsto (fun n => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) atTop (𝓝 (ν z)) := by
    intro z hz
    have := (tendsto_pi_nhds.1 hlim) ⟨z, hz⟩
    simpa [ν, hz, x] using this
  have hpot : ∀ u : Z2, Tendsto (fun n => pot K (fun z => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) u) atTop
      (𝓝 (pot K ν u)) := fun u =>
    tendsto_finsetSum _ fun v hv => (hcoord v hv).mul_const (pk (u - v))
  have hsum : ∑ z ∈ K, ν z = 1 := by
    have h1 : Tendsto (fun n => ∑ z ∈ K, zdHitProb 2 (K : Set Z2) (ns (φ n)) z) atTop (𝓝 (∑ z ∈ K, ν z)) :=
      tendsto_finsetSum _ hcoord
    have h2 : (fun n => ∑ z ∈ K, zdHitProb 2 (K : Set Z2) (ns (φ n)) z) = fun _ => (1 : ℝ) :=
      funext fun n => sum_hitProb K hK _
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hdiff : ∀ v ∈ K, ∀ w ∈ K, pot K ν v = pot K ν w := by
    intro v hv w hw
    have h1 : Tendsto (fun n => pot K (fun z => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) v -
        pot K (fun z => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) w) atTop (𝓝 (pot K ν v - pot K ν w)) :=
      (hpot v).sub (hpot w)
    have h2 : Tendsto (fun n => pot K (fun z => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) v -
        pot K (fun z => zdHitProb 2 (K : Set Z2) (ns (φ n)) z) w) atTop (𝓝 0) := by
      have := (translates_diff_vanish v w).comp (hns.comp hφ.tendsto_atTop)
      exact this.congr fun n => potential_identity K hK hv hw (ns (φ n))
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  obtain ⟨z₀, hz₀⟩ := hK
  refine ⟨ν, ⟨fun z hz => ?_, hsum, pot K ν z₀, fun x hx => hdiff x hx z₀ hz₀⟩, φ, hφ, hcoord⟩
  have := (haS ⟨z, hz⟩ (Set.mem_univ _)).1
  simpa [ν, hz] using this

/-- Part (a), existence of the limit (book lines 2505-2522): there is a probability measure `ν` on `K` with constant
potential, and `P_y{X_{τ_K} = z} → ν(z)` as `|y| → ∞` for every `z ∈ K`: every sequence `y_k → ∞` has a subsequence along
which the measures converge to a probability measure with constant potential, which is `ν` by uniqueness. -/
theorem exists_limit (K : Finset Z2) (hK : K.Nonempty) :
    ∃ ν : Z2 → ℝ, IsProbConstPotential K ν ∧
      ∀ z ∈ K, Tendsto (fun y => zdHitProb 2 (K : Set Z2) y z) cofinite (𝓝 (ν z)) := by
  obtain ⟨ns, hns⟩ := Filter.exists_seq_tendsto (cofinite : Filter Z2)
  obtain ⟨ν, hν, -⟩ := subseq_limit K hK ns hns
  refine ⟨ν, hν, fun z hz => ?_⟩
  refine tendsto_of_subseq_tendsto fun ms hms => ?_
  obtain ⟨ν', hν', φ, -, hlim⟩ := subseq_limit K hK ms hms
  refine ⟨φ, ?_⟩
  have := hlim z hz
  rwa [eq_of_isProbConstPotential K hK hν' hν z hz] at this

/-- Part (a) (book lines 2486-2522, `l.external-harmonic-measure-exists`(a)): `ℋ_K = extHarmonicMeasure K` is the limit
of the hitting distributions, is a probability measure on `K` with constant potential, and is the only one. -/
theorem part_a (K : Finset Z2) (hK : K.Nonempty) :
    (∀ z ∈ K, Tendsto (fun y => zdHitProb 2 (K : Set Z2) y z) cofinite (𝓝 (extHarmonicMeasure (K : Set Z2) z))) ∧
    IsProbConstPotential K (extHarmonicMeasure (K : Set Z2)) ∧
    ∀ ν : Z2 → ℝ, IsProbConstPotential K ν → ∀ z ∈ K, ν z = extHarmonicMeasure (K : Set Z2) z := by
  obtain ⟨ν, hν, hlim⟩ := exists_limit K hK
  have hH : ∀ z ∈ K, extHarmonicMeasure (K : Set Z2) z = ν z := fun z hz => (hlim z hz).limUnder_eq
  have hpot : ∀ x, pot K (extHarmonicMeasure (K : Set Z2)) x = pot K ν x := fun x =>
    Finset.sum_congr rfl fun v hv => by rw [hH v hv]
  refine ⟨fun z hz => by rw [hH z hz]; exact hlim z hz, ?_, fun ν' hν' z hz => ?_⟩
  · obtain ⟨h0, h1, c, hc⟩ := hν
    exact ⟨fun z hz => by rw [hH z hz]; exact h0 z hz,
      by rw [Finset.sum_congr rfl fun z hz => hH z hz]; exact h1, c, fun x hx => by rw [hpot]; exact hc x hx⟩
  · rw [hH z hz]; exact eq_of_isProbConstPotential K hK hν' hν z hz

end PartA

/-! ### Parts (b) and (c) (book lines 2524-2537) -/

section PartBC

/-- `a(x) → ∞` as `|x| → ∞` (book line 2528), from `l.potential-kernel`: for every `M` there is `R` with `a(x) ≥ M`
whenever `|x| ≥ R`. -/
theorem pk_ge (M : ℝ) : ∃ R : ℝ, ∀ x : Z2, R ≤ zdNorm x → M ≤ pk x := by
  obtain ⟨C0, hC0⟩ := PotentialKernel.log_bound
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  refine ⟨Real.exp ((M + C0) / (1 / (2 * Real.pi))), fun x hx => ?_⟩
  have hxn := BallExit.zdNorm_nonneg x
  have h1 : (M + C0) / (1 / (2 * Real.pi)) ≤ Real.log (1 + zdNorm x) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith)
  have h2 : M + C0 ≤ Real.log (1 + zdNorm x) * (1 / (2 * Real.pi)) := (div_le_iff₀ hc).1 h1
  have h3 := (abs_le.1 (hC0 x)).1
  linarith

/-- `U_K - a` is bounded (book lines 2526-2528): `U_K(x) - a(x) = ∑_v ℋ_K(v) [a(x - v) - a(x)] - (value on K)`, and
`a(x - v) - a(x) → 0` by `eq:potential-translates-vanish`. -/
theorem U_sub_pk_bounded (K : Finset Z2) {ν : Z2 → ℝ} (hν : IsProbConstPotential K ν) {z₀ : Z2}
    {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) : ∃ C : ℝ, ∀ x, |U x - pk x| ≤ C := by
  obtain ⟨-, hs, -, -⟩ := hν
  have h := pot_sub_mass_tendsto K ν
  simp only [hs, one_mul] at h
  have h' : Tendsto (fun x => U x - pk x + pot K ν z₀) cofinite (𝓝 0) := by
    refine h.congr fun x => ?_
    rw [hU x]
    ring
  obtain ⟨C, hC⟩ := bounded_of_tendsto_zero h'
  refine ⟨C + |pot K ν z₀|, fun x => ?_⟩
  have e : U x - pk x = (U x - pk x + pot K ν z₀) - pot K ν z₀ := by ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (hC x) le_rfl)

/-- Part (b), book `65beea4` lines 2527-2529: "the function `U_K - a` is bounded. Since `a(x) → ∞`, it follows that
`U_K(x) → ∞` as `|x| → ∞`": for every `M` there is `R` with `M ≤ U_K(x)` when `|x| ≥ R` (`U_sub_pk_bounded` and `pk_ge`
at `M + C`). -/
theorem U_tendsto_atTop (K : Finset Z2) {ν : Z2 → ℝ} (hν : IsProbConstPotential K ν) {z₀ : Z2}
    {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) (M : ℝ) : ∃ R : ℝ, ∀ x, R ≤ zdNorm x → M ≤ U x := by
  obtain ⟨C, hC⟩ := U_sub_pk_bounded K hν hU
  obtain ⟨R, hR⟩ := pk_ge (M + C)
  refine ⟨R, fun x hx => ?_⟩
  have h1 := hR x hx
  have h2 := (abs_le.1 (hC x)).1
  linarith

/-- Part (b), minimum principle (book lines 2529-2533): `U_K ≥ 0`. For `x ∉ K` take `R > |x|` with `U_K ≥ 0` outside
`𝔹^∙(0, R)` (`U_K(x) → ∞`, `U_tendsto_atTop`); every point `y` of the outer boundary of the finite set `A = 𝔹^∙(0, R) ∖ K` is in `K`
(where `U_K = 0`) or outside the ball (where `U_K ≥ 0`), and `l.discreteMP` on `A` gives `y` in the boundary with
`U_K(y) ≤ U_K(x)`. -/
theorem U_nonneg (K : Finset Z2) {ν : Z2 → ℝ} (hν : IsProbConstPotential K ν) {z₀ : Z2} (hz₀ : z₀ ∈ K)
    {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) : ∀ x, 0 ≤ U x := by
  -- lines 2529-2531: `U_K ≥ 0` outside `𝔹^∙(0, R₀)`, from `U_K(x) → ∞` (`U_tendsto_atTop` at `M = 0`)
  obtain ⟨R₀, hout⟩ := U_tendsto_atTop K hν hU 0
  obtain ⟨-, -, c, hc⟩ := hν
  have hKU : ∀ y ∈ K, U y = 0 := fun y hy => by rw [hU y, hc y hy, hc z₀ hz₀, sub_self]
  have hlap : ∀ y ∉ K, (zd 2).laplacian U y = 0 := fun y hy => by
    have : U = fun x => pot K ν x - pot K ν z₀ := funext hU
    rw [this, laplacian_sub_const, laplacian_pot, if_neg hy]
  intro x
  by_cases hx : x ∈ K
  · rw [hKU x hx]
  · have hxn := BallExit.zdNorm_nonneg x
    set R : ℝ := max R₀ (zdNorm x + 1) with hR
    set A : Set Z2 := zdBall 2 R \ (K : Set Z2) with hA
    have hAfin : A.Finite := (PolynomialGrowth.finite_zdBall (d := 2) R).subset Set.sdiff_subset
    have hxA : x ∈ A := ⟨show zdNorm x < R by have := le_max_right R₀ (zdNorm x + 1); linarith,
      fun h => hx (Finset.mem_coe.1 h)⟩
    obtain ⟨-, hmin⟩ := zd_discreteMP 2 (by norm_num) A hAfin ⟨x, hxA⟩ U
      (fun y hy => (hlap y (fun h => hy.2 (Finset.mem_coe.2 h))).le)
    obtain ⟨y, hy, hyx⟩ := hmin x (Or.inl hxA)
    refine le_trans ?_ hyx
    by_cases hyK : y ∈ K
    · rw [hKU y hyK]
    · refine hout y (not_lt.1 fun hlt => hy.1 ⟨?_, fun h => hyK (Finset.mem_coe.1 h)⟩)
      exact lt_of_lt_of_le hlt (le_max_left _ _)

/-- Part (b) (book lines 2524-2533): `U_K ≥ 0`, `U_K = 0` on `K`, `U_K` harmonic on `ℤ² ∖ K`, `Δ U_K(v) = ℋ_K(v)` on `K`
(from `Δ a = δ_0`), and `U_K - a` bounded. -/
theorem part_b (K : Finset Z2) {ν : Z2 → ℝ} (hν : IsProbConstPotential K ν) {z₀ : Z2} (hz₀ : z₀ ∈ K)
    {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) :
    (∀ x, 0 ≤ U x) ∧ (∀ x ∈ K, U x = 0) ∧ (∀ x ∉ K, (zd 2).laplacian U x = 0) ∧
      (∀ v ∈ K, (zd 2).laplacian U v = ν v) ∧ ∃ C R : ℝ, ∀ x, R ≤ zdNorm x → |U x - pk x| ≤ C := by
  have hlapU : ∀ y, (zd 2).laplacian U y = if y ∈ K then ν y else 0 := fun y => by
    have : U = fun x => pot K ν x - pot K ν z₀ := funext hU
    rw [this, laplacian_sub_const, laplacian_pot]
  obtain ⟨C, hC⟩ := U_sub_pk_bounded K hν hU
  have hnn := U_nonneg K hν hz₀ hU
  obtain ⟨-, -, c, hc⟩ := hν
  refine ⟨hnn, fun y hy => by rw [hU y, hc y hy, hc z₀ hz₀, sub_self],
    fun y hy => by rw [hlapU, if_neg hy], fun v hv => by rw [hlapU, if_pos hv], C, 0, fun x _ => hC x⟩

/-- Part (c) (book lines 2535-2537): for `F` harmonic off `K` with `F - a` bounded, `F - U_K` is bounded (as `U_K - a` is),
harmonic off `K` and equal to `F` on `K`; `eq:beurling-optional-stopping` for `F - U_K` gives
`F(x) - U_K(x) = E_x[F(X_{τ_K})]`. -/
theorem part_c (K : Finset Z2) (hK : K.Nonempty) {ν : Z2 → ℝ} (hν : IsProbConstPotential K ν) {z₀ : Z2}
    (hz₀ : z₀ ∈ K) {U : Z2 → ℝ} (hU : ∀ x, U x = pot K ν x - pot K ν z₀) (F : Z2 → ℝ)
    (hF : ∀ x ∉ K, (zd 2).laplacian F x = 0) (hFa : ∃ C : ℝ, ∀ x, |F x - pk x| ≤ C) (x : Z2) :
    F x - U x = zdHitExp 2 (K : Set Z2) F x := by
  obtain ⟨C1, hC1⟩ := hFa
  obtain ⟨C2, hC2⟩ := U_sub_pk_bounded K hν hU
  obtain ⟨-, -, c, hc⟩ := hν
  have hKU : ∀ y ∈ K, U y = 0 := fun y hy => by rw [hU y, hc y hy, hc z₀ hz₀, sub_self]
  have hlap : ∀ y ∉ K, (zd 2).laplacian U y = 0 := fun y hy => by
    have : U = fun x => pot K ν x - pot K ν z₀ := funext hU
    rw [this, laplacian_sub_const, laplacian_pot, if_neg hy]
  have hbd : ∀ y, |F y - U y| ≤ C1 + C2 := fun y => by
    have e : F y - U y = (F y - pk y) - (U y - pk y) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (hC1 y) (hC2 y))
  have hh : ∀ y ∉ (K : Set Z2), (zd 2).laplacian (fun w => F w - U w) y = 0 := fun y hy => by
    have hy' : y ∉ K := fun h => hy (Finset.mem_coe.2 h)
    rw [KilledGreen.laplacian_sub_apply, hF y hy', hlap y hy', sub_zero]
  have h1 := hitExp_eq (K : Set Z2) (Finset.coe_nonempty.2 hK) (fun w => F w - U w) hbd hh x
  rw [hitExp_eq_sum K hK (fun w => F w - U w) x] at h1
  rw [← h1, hitExp_eq_sum K hK F x]
  exact Finset.sum_congr rfl fun z hz => by rw [hKU z hz, sub_zero]

end PartBC

/-- `l.external-harmonic-measure-exists` (book lines 2469-2484, proof 2486-2538), in the form of the frozen statement
`Statement.l_external_harmonic_measure_exists` (stated here with its exact body, as the library does not import the book
layer). -/
theorem external_harmonic_measure_exists :
  ∀ K : Finset (Fin 2 → ℤ), K.Nonempty →
    ((∀ z ∈ K, Tendsto (fun y => zdHitProb 2 (K : Set (Fin 2 → ℤ)) y z) cofinite (𝓝 (extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z))) ∧
      (∀ z ∈ K, 0 ≤ extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z) ∧ ∑ z ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z = 1 ∧
      (∃ c : ℝ, ∀ x ∈ K, ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) = c) ∧
      ∀ ν : (Fin 2 → ℤ) → ℝ, (∀ z ∈ K, 0 ≤ ν z) → ∑ z ∈ K, ν z = 1 →
        (∃ c : ℝ, ∀ x ∈ K, ∑ v ∈ K, ν v * potentialKernel 2 (x - v) = c) →
          ∀ z ∈ K, ν z = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z) ∧
    (∀ z₀ ∈ K, ∀ U : (Fin 2 → ℤ) → ℝ,
        (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
          ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
        (∀ x, 0 ≤ U x) ∧ (∀ x ∈ K, U x = 0) ∧ (∀ x ∉ K, (zd 2).laplacian U x = 0) ∧
        (∀ v ∈ K, (zd 2).laplacian U v = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v) ∧
        ∃ C R : ℝ, ∀ x, R ≤ zdNorm x → |U x - potentialKernel 2 x| ≤ C) ∧
    (∀ z₀ ∈ K, ∀ U : (Fin 2 → ℤ) → ℝ,
        (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
          ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
        ∀ F : (Fin 2 → ℤ) → ℝ, (∀ x ∉ K, (zd 2).laplacian F x = 0) → (∃ C : ℝ, ∀ x, |F x - potentialKernel 2 x| ≤ C) →
          ∀ x, F x - U x = zdHitExp 2 (K : Set (Fin 2 → ℤ)) F x) := by
  intro K hK
  obtain ⟨hlim, hprob, huniq⟩ := part_a K hK
  obtain ⟨h0, h1, c, hc⟩ := hprob
  refine ⟨⟨hlim, h0, h1, ⟨c, hc⟩, fun ν hν0 hν1 hνc z hz => huniq ν ⟨hν0, hν1, hνc⟩ z hz⟩, ?_, ?_⟩
  · intro z₀ hz₀ U hU
    exact part_b K ⟨h0, h1, c, hc⟩ hz₀ hU
  · intro z₀ hz₀ U hU F hF hFa x
    exact part_c K hK ⟨h0, h1, c, hc⟩ hz₀ hU F hF hFa x

end LaplacianGrowth.ExternalHarmonicMeasure
