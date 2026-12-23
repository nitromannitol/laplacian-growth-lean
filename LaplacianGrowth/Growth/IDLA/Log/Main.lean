import LaplacianGrowth.Growth.IDLA.Log.Statements
import LaplacianGrowth.Growth.IDLA.WeakCount

/-!
Logarithmic fluctuations of internal DLA in `Z^d`, `d ≥ 2`: the two final statements, derived from the statements of
the inner bound, the tentacle estimate, the two facts on the first pause and the bounds for the two events.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Main

/-- The width of the layer: `K log r` in the plane and `K √(log r)` in higher dimensions. -/
private noncomputable def width (d : ℕ) (K r : ℝ) : ℝ :=
  if d = 2 then K * Real.log r else K * Real.sqrt (Real.log r)

/-- For all large `n` the radius and the width satisfy the finitely many inequalities that are used. -/
theorem exists_threshold (d : ℕ) (hd : 2 ≤ d) {K : ℝ} (hK : 0 < K) (A M B : ℝ) (hM : 0 < M) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n ∧ Real.exp 1 ≤ pointSourceRadius d (n : ℝ) ∧
      B ≤ pointSourceRadius d (n : ℝ) ∧ A ≤ width d K (pointSourceRadius d (n : ℝ)) ∧
      M * width d K (pointSourceRadius d (n : ℝ)) ≤ pointSourceRadius d (n : ℝ) := by
  have hω : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrad : Filter.Tendsto (fun n : ℕ => pointSourceRadius d (n : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hd0)).comp (tendsto_natCast_atTop_atTop.atTop_div_const hω)
  have hwidth : Filter.Tendsto (width d K) Filter.atTop Filter.atTop := by
    unfold width
    split_ifs
    · exact Real.tendsto_log_atTop.const_mul_atTop hK
    · exact (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hK
  have hsmall : ∀ᶠ r : ℝ in Filter.atTop, M * width d K r ≤ r := by
    have hMK : 0 < (M * K)⁻¹ := inv_pos.2 (mul_pos hM hK)
    filter_upwards [Real.isLittleO_log_id_atTop.bound hMK, Filter.eventually_ge_atTop (Real.exp 1)] with r hlog hr
    have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr
    have hL : 1 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
    rw [id, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le, inv_mul_eq_div,
      le_div_iff₀ (mul_pos hM hK)] at hlog
    have hw : width d K r ≤ K * Real.log r := by
      unfold width
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_left (by linarith)).2 (by nlinarith)) hK.le
    calc M * width d K r ≤ M * (K * Real.log r) := mul_le_mul_of_nonneg_left hw hM.le
      _ = Real.log r * (M * K) := by ring
      _ ≤ r := hlog
  have hall : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ Real.exp 1 ≤ pointSourceRadius d (n : ℝ) ∧
      B ≤ pointSourceRadius d (n : ℝ) ∧ A ≤ width d K (pointSourceRadius d (n : ℝ)) ∧
      M * width d K (pointSourceRadius d (n : ℝ)) ≤ pointSourceRadius d (n : ℝ) :=
    (Filter.eventually_ge_atTop 1).and (hrad.eventually ((Filter.eventually_ge_atTop (Real.exp 1)).and
      ((Filter.eventually_ge_atTop B).and ((hwidth.eventually_ge_atTop A).and hsmall))))
  exact Filter.eventually_atTop.1 hall

/-- The exponential of `-c m² / ℓ(r)` is at most a negative power of `r`. -/
theorem exp_le_rpow (d : ℕ) {K r c₀ c : ℝ} (hr : Real.exp 1 ≤ r) (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) :
    Real.exp (-(c * width d K r ^ 2 / idlaLogFactor d r)) ≤ r ^ (-(c₀ * K ^ 2 / 2)) := by
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr
  have hL : 1 ≤ Real.log r := (Real.le_log_iff_exp_le hr0).2 hr
  have key : K ^ 2 / 2 * Real.log r ≤ width d K r ^ 2 / idlaLogFactor d r := by
    unfold width idlaLogFactor
    split_ifs
    · have h2 : (2 : ℝ) ≤ r := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hℓ0 : 0 < Real.log (Real.exp 1 + r) :=
        Real.log_pos (by linarith [Real.one_le_exp (zero_le_one' ℝ)])
      have hℓ : Real.log (Real.exp 1 + r) ≤ 2 * Real.log r := by
        have h := Real.log_le_log (by positivity) (show Real.exp 1 + r ≤ r ^ 2 by nlinarith)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      rw [le_div_iff₀ hℓ0]
      calc K ^ 2 / 2 * Real.log r * Real.log (Real.exp 1 + r)
          ≤ K ^ 2 / 2 * Real.log r * (2 * Real.log r) := mul_le_mul_of_nonneg_left hℓ (by positivity)
        _ = (K * Real.log r) ^ 2 := by ring
    · rw [div_one, mul_pow, Real.sq_sqrt (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K]) (by linarith)
  rw [Real.rpow_def_of_pos hr0, Real.exp_le_exp, mul_div_assoc, mul_neg, neg_le_neg_iff]
  calc Real.log r * (c₀ * K ^ 2 / 2) = c₀ * (K ^ 2 / 2 * Real.log r) := by ring
    _ ≤ c * (width d K r ^ 2 / idlaLogFactor d r) :=
        mul_le_mul hc key (mul_nonneg (by positivity) (by linarith)) (hc₀.trans hc)

/-- The cover: outside the event that the inner ball is not full after pausing, a failure of the two inclusions
forces a first pause, with a thin or a thick neighbourhood. -/
theorem compl_subset (noPause : LogNoPauseStatement) (firstPause : LogFirstPauseStatement) (d n : ℕ)
    {r m ρ bound : ℝ} (h0 : (0 : Fin d → ℤ) ∈ zdBall d (r + m)) (hρm : ρ ≤ m) (S : Finset (Fin d → ℤ))
    (hS : (zd d).outerBoundary (zdBall d (r + m)) ⊆ ↑S) :
    {ω : ℕ → ℕ → ℝ | zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
        ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)}ᶜ ⊆
      {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r + m)) (fun _ => 0) ω n)} ∪
        (⋃ i ∈ Finset.range n, ⋃ z ∈ S, logThin d (zdBall d (r + m)) z i (m / 8) bound) ∪
        ⋃ z ∈ S, logFull d (zdBall d (r + m)) z n (r - ρ) (m / 8) bound := by
  intro ω hω
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨hF, hE⟩, hG⟩ := hcon
  have hin : zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r + m)) (fun _ => 0) ω n) := not_not.1 hF
  refine hω (show _ ∧ _ from ?_)
  by_cases hex : ∀ i < n, pausedRunExit d (zdBall d (r + m)) (fun _ => 0) ω i ∈ zdBall d (r + m)
  · rw [← noPause d _ ω n hex]
    exact ⟨fun x (hx : zdNorm x < r - m) => hin (show zdNorm x < r - ρ by linarith),
      pausedRun_subset _ _ _ _⟩
  · exfalso
    push Not at hex
    classical
    set i := Nat.find hex with hi
    obtain ⟨hin_lt, hout⟩ := Nat.find_spec hex
    rw [← hi] at hin_lt hout
    have hbefore : ∀ j < i, pausedRunExit d (zdBall d (r + m)) (fun _ => 0) ω j ∈ zdBall d (r + m) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj ⟨lt_trans hj hin_lt, h⟩
    set z := pausedRunExit d (zdBall d (r + m)) (fun _ => 0) ω i with hz
    have hzS : z ∈ S := hS (firstPause d _ h0 ω i hbefore hout).2
    rcases lt_or_ge (((↑(idlaCluster d (fun _ => 0) ω (i + 1)) ∩ zdBallAt d z (m / 8)).ncard : ℝ)) bound with h | h
    · exact hE (Set.mem_biUnion (Finset.mem_range.2 hin_lt) (Set.mem_biUnion hzS
        ⟨hbefore, hz.symm, hout, h⟩))
    · exact hG (Set.mem_biUnion hzS ⟨hin, i, hin_lt, hbefore, hz.symm, hout, h⟩)

/-- The union bound for the three parts of the cover. -/
theorem real_union_le {α β : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (F : Set α)
    (E : ℕ → β → Set α) (G : β → Set α) (n : ℕ) (S : Finset β) {a b c : ℝ} (hF : μ.real F ≤ a)
    (hE : ∀ i, ∀ z ∈ S, μ.real (E i z) ≤ b) (hG : ∀ z ∈ S, μ.real (G z) ≤ c) :
    μ.real (F ∪ (⋃ i ∈ Finset.range n, ⋃ z ∈ S, E i z) ∪ ⋃ z ∈ S, G z) ≤
      a + n * (S.card * b) + S.card * c := by
  have hGsum : μ.real (⋃ z ∈ S, G z) ≤ S.card * c := by
    refine (measureReal_biUnion_finset_le S G).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hG
  have hEsum : μ.real (⋃ i ∈ Finset.range n, ⋃ z ∈ S, E i z) ≤ n * (S.card * b) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h : ∀ i ∈ Finset.range n, μ.real (⋃ z ∈ S, E i z) ≤ S.card * b := fun i _ => by
      refine (measureReal_biUnion_finset_le S (E i)).trans ?_
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ (hE i)
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ hGsum)
  exact (measureReal_union_le _ _).trans (add_le_add hF hEsum)

/-- The arithmetic of the three parts: the exponent `γ` beats the number of particles and of boundary sites. -/
theorem total_le (d : ℕ) (hd : 1 ≤ d) {r p γ CI CT w N D Cs n : ℝ} (hr : 1 ≤ r) (hCI : 0 ≤ CI)
    (hCT : 0 ≤ CT) (hw : 0 ≤ w) (hD : 0 ≤ D) (hn : n = w * r ^ d) (hN : N ≤ D * r ^ (d - 1))
    (hγ : 2 * d + p + 1 ≤ γ) (hCs : CI + w * D * CT + D ≤ Cs) (hCsr : Cs ≤ r) :
    CI * r ^ d * r ^ (-γ) + n * (N * (CT * r ^ (-γ))) + N * r ^ (-γ) ≤ r ^ (-p) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hx : 0 ≤ r ^ (-γ) := (Real.rpow_pos_of_pos hr0 _).le
  have h1 : r ^ d ≤ r ^ (2 * d) := pow_le_pow_right₀ hr (by omega)
  have h2 : r ^ (d - 1) ≤ r ^ (2 * d) := pow_le_pow_right₀ hr (by omega)
  have h3 : r ^ d * r ^ (d - 1) ≤ r ^ (2 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hr (by omega)
  have hmid : n * (N * (CT * r ^ (-γ))) ≤ w * D * CT * r ^ (2 * d) * r ^ (-γ) := by
    calc n * (N * (CT * r ^ (-γ))) ≤ w * r ^ d * (D * r ^ (d - 1) * (CT * r ^ (-γ))) := by
          rw [hn]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN (mul_nonneg hCT hx)) (by positivity)
      _ = w * D * CT * (r ^ d * r ^ (d - 1)) * r ^ (-γ) := by ring
      _ ≤ w * D * CT * r ^ (2 * d) * r ^ (-γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hx
  have hfirst : CI * r ^ d * r ^ (-γ) ≤ CI * r ^ (2 * d) * r ^ (-γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCI) hx
  have hlast : N * r ^ (-γ) ≤ D * r ^ (2 * d) * r ^ (-γ) :=
    mul_le_mul_of_nonneg_right (hN.trans (mul_le_mul_of_nonneg_left h2 hD)) hx
  have hexp : r * (r ^ (2 * d) * r ^ (-γ)) ≤ r ^ (-p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    nth_rewrite 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
    refine Real.rpow_le_rpow_of_exponent_le hr ?_
    push_cast
    linarith
  have hy : 0 ≤ r ^ (2 * d) * r ^ (-γ) := mul_nonneg (by positivity) hx
  calc CI * r ^ d * r ^ (-γ) + n * (N * (CT * r ^ (-γ))) + N * r ^ (-γ)
      ≤ (CI + w * D * CT + D) * (r ^ (2 * d) * r ^ (-γ)) := by
        linear_combination hfirst + hmid + hlast
    _ ≤ r * (r ^ (2 * d) * r ^ (-γ)) := mul_le_mul_of_nonneg_right (hCs.trans hCsr) hy
    _ ≤ r ^ (-p) := hexp

end Main

open Main

/-- **The theorem, from the pieces.** Logarithmic fluctuations of internal DLA follow from the inner bound, the
tentacle estimate, the two facts on pausing and the bounds for the thin and the thick event. -/
theorem idlaLog_of (inner : LogInnerStatement) (tentacle : LogTentacleStatement) (noPause : LogNoPauseStatement)
    (firstPause : LogFirstPauseStatement) (thin : LogThinBoundStatement) (full : LogFullBoundStatement) :
    IdlaLogStatement := by
  intro d hd p hp
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CI, cI, hCI, hcI, hI⟩ := inner d hd
  obtain ⟨b, cT, CT, hb, hcT, hT⟩ := tentacle d hd
  have hT' : LogTentacle d b cT (max CT 0) := fun k hk O hO hdisj x N hx =>
    (hT k hk O hO hdisj x N hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hsd : (0 : ℝ) < 64 * Real.sqrt d := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hb' : 0 < b * (64 * Real.sqrt d) ^ (-(d : ℝ)) := mul_pos hb (Real.rpow_pos_of_pos hsd _)
  obtain ⟨ε, cE, m₁, M₁, hε, hε1, hcE, hm₁, hM₁, hE⟩ := full d hd _ hb'
  obtain ⟨Cb, hCb, hbd⟩ := IDLA.Weak.ncard_outerBoundary_zdBall_le (d := d) hd1
  have hw : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  obtain ⟨cs, hcs, hcsI, hcsT, hcsE⟩ : ∃ cs : ℝ, 0 < cs ∧ cs ≤ cI * ε ^ 2 ∧
      cs ≤ cT / (64 * Real.sqrt d) ^ 2 ∧ cs ≤ cE :=
    ⟨min (cI * ε ^ 2) (min (cT / (64 * Real.sqrt d) ^ 2) cE),
      lt_min (by positivity) (lt_min (by positivity) hcE), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨K, hK, hKγ⟩ : ∃ K : ℝ, 0 < K ∧ 2 * d + p + 1 ≤ cs * K ^ 2 / 2 := by
    have hq : 0 ≤ 2 * (2 * (d : ℝ) + p + 1) / cs := div_nonneg (by positivity) hcs.le
    refine ⟨max 1 (Real.sqrt (2 * (2 * d + p + 1) / cs)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have h1 : 2 * (2 * (d : ℝ) + p + 1) / cs ≤ max 1 (Real.sqrt (2 * (2 * d + p + 1) / cs)) ^ 2 :=
      (Real.sq_sqrt hq).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    rw [div_le_iff₀ hcs] at h1
    linarith
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ,
      CI + unitBallVolume d * (Cb * 2 ^ (d - 1)) * max CT 0 + Cb * 2 ^ (d - 1) ≤ Cs := ⟨_, le_rfl⟩
  obtain ⟨n₀, hn₀⟩ := exists_threshold d hd hK (max m₁ (64 * Real.sqrt d)) M₁ Cs (by linarith)
  refine ⟨K, hK, n₀, fun n hn => ?_⟩
  obtain ⟨hn1, hre, hCsr, hAm, hMm⟩ := hn₀ n hn
  change 1 - pointSourceRadius d n ^ (-p) ≤ walksLaw.real
    {ω | zdBall d (pointSourceRadius d n - width d K (pointSourceRadius d n)) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
      ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (pointSourceRadius d n + width d K (pointSourceRadius d n))}
  set r := pointSourceRadius d (n : ℝ) with hr
  set m := width d K r with hm
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hr1 : 1 ≤ r := he1.trans hre
  have hr2 : 2 ≤ r := he2.trans hre
  have hm₁m : m₁ ≤ m := (le_max_left _ _).trans hAm
  have h64 : 64 * Real.sqrt d ≤ m := (le_max_right _ _).trans hAm
  have hm0 : 0 < m := hsd.trans_le h64
  have hmr : m ≤ r := by
    have : 1 * m ≤ M₁ * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
    linarith
  -- the ball in which the particles are stopped and its boundary
  have hrm : 1 ≤ r + m := by linarith
  set S := (IDLA.Weak.finite_outerBoundary_zdBall (d := d) (R := r + m) (by linarith)).toFinset with hSdef
  have hmemS : ∀ z ∈ S, z ∈ (zd d).outerBoundary (zdBall d (r + m)) := fun z hz => by
    simpa [hSdef] using hz
  have hSz : ∀ z ∈ S, r + m ≤ zdNorm z ∧ zdNorm z < r + m + 1 := fun z hz => by
    have h := IDLA.Weak.outerBoundary_zdBall_subset (by linarith : 0 < r + m) (hmemS z hz)
    exact ⟨not_lt.1 h.2, h.1⟩
  have hScard : (S.card : ℝ) ≤ Cb * 2 ^ (d - 1) * r ^ (d - 1) := by
    have h := hbd (r + m) hrm
    rw [Set.ncard_eq_toFinset_card _ (IDLA.Weak.finite_outerBoundary_zdBall (by linarith))] at h
    refine h.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hCb.le
  have h0 : (0 : Fin d → ℤ) ∈ zdBall d (r + m) := by
    change zdNorm (0 : Fin d → ℤ) < r + m
    simp [zdNorm]
    linarith
  -- the three parts
  have hF : walksLaw.real
      {ω | ¬ zdBall d (r - ε * m) ⊆ ↑(pausedRun d (zdBall d (r + m)) (fun _ => 0) ω n)} ≤
      CI * r ^ d * r ^ (-(cs * K ^ 2 / 2)) := by
    have hD : (↑(bF d (r + m)) : Set (Fin d → ℤ)) = zdBall d (r + m) := by simp [bF]
    have h := hI n hn1 (by rw [← hr]; exact hr2) (bF d (r + m))
      (by rw [hD, ← hr]; exact fun x (hx : zdNorm x < r) => show zdNorm x < r + m by linarith)
      (ε * m) (mul_pos hε hm0)
    rw [hD, ← hr] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 := exp_le_rpow d (K := K) hre hcs.le hcsI
    rw [← hm] at h2
    rwa [show cI * (ε * m) ^ 2 = cI * ε ^ 2 * m ^ 2 by ring]
  have hThin : ∀ i, ∀ z ∈ S, walksLaw.real
      (logThin d (zdBall d (r + m)) z i (m / 8) (b * (64 * Real.sqrt d) ^ (-(d : ℝ)) * m ^ d)) ≤
      max CT 0 * r ^ (-(cs * K ^ 2 / 2)) := by
    intro i z hz
    refine (thin d hd b cT (max CT 0) hb hcT hT' r m h64 hmr z (hSz z hz).1 i).trans
      (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [hm]
    exact exp_le_rpow d hre hcs.le hcsT
  have hFull : ∀ z ∈ S, walksLaw.real
      (logFull d (zdBall d (r + m)) z n (r - ε * m) (m / 8) (b * (64 * Real.sqrt d) ^ (-(d : ℝ)) * m ^ d)) ≤
      r ^ (-(cs * K ^ 2 / 2)) := by
    intro z hz
    refine (hE n m hm₁m (by rw [← hr]; exact hMm) z (by rw [← hr]; exact (hSz z hz).1)
      (by rw [← hr]; exact (hSz z hz).2)).trans ?_
    rw [← hr, hm]
    exact exp_le_rpow d hre hcs.le hcsE
  have hbad := (measureReal_mono (μ := walksLaw) (compl_subset noPause firstPause d n h0
      (mul_le_of_le_one_left hm0.le hε1) S (fun z hz => by simpa [hSdef] using hz))).trans
    (real_union_le walksLaw _ _ _ n S hF hThin hFull)
  have hnr : (n : ℝ) = unitBallVolume d * r ^ d := by
    rw [hr, pointSourceRadius, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    field_simp
  have htot := hbad.trans (total_le d hd1 hr1 hCI.le (le_max_right _ _) hw.le (by positivity) hnr
    hScard hKγ hCs hCsr)
  have hsplit := measureReal_union_le (μ := walksLaw)
    {ω | zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧ ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)}
    {ω | zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧ ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)}ᶜ
  rw [Set.union_compl_self, probReal_univ] at hsplit
  linarith

/-- **The almost sure form, from the theorem.** The failure probabilities with `p = d + 1` are summable in the number
of particles. -/
theorem idlaLogAs_of (h : IdlaLogStatement) : IdlaLogAsStatement := by
  intro d hd
  obtain ⟨K, hK, n₀, hn⟩ := h d hd (d + 1) (by positivity)
  refine ⟨K, hK, ?_⟩
  set E : ℕ → Set (ℕ → ℕ → ℝ) := fun n =>
    {ω | zdBall d (pointSourceRadius d n - width d K (pointSourceRadius d n)) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
      ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (pointSourceRadius d n + width d K (pointSourceRadius d n))}
    with hEdef
  change ∀ᵐ ω ∂walksLaw, ∀ᶠ n : ℕ in Filter.atTop, ω ∈ E n
  have hmeas : ∀ n, MeasurableSet (E n) := fun n =>
    measurable_idlaCluster (d := d) (fun _ => 0) n (MeasurableSet.of_discrete (s := {F : Finset (Fin d → ℤ) |
      zdBall d (pointSourceRadius d n - width d K (pointSourceRadius d n)) ⊆ ↑F ∧
        ↑F ⊆ zdBall d (pointSourceRadius d n + width d K (pointSourceRadius d n))}))
  have hω : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set e : ℝ := 1 / (d : ℝ) * -((d : ℝ) + 1) with he
  have he1 : e < -1 := by
    have : e = -1 - 1 / (d : ℝ) := by
      rw [he]
      field_simp
      ring
    have := one_div_pos.2 hd0
    linarith
  have hsum : Summable fun n : ℕ => walksLaw.real (E n)ᶜ := by
    have hg : Summable fun n : ℕ => (n : ℝ) ^ e / unitBallVolume d ^ e :=
      (Real.summable_nat_rpow.2 he1).div_const _
    refine Summable.of_norm_bounded_eventually_nat hg ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hnn
    rw [Real.norm_of_nonneg measureReal_nonneg, probReal_compl_eq_one_sub (hmeas n),
      ← Real.div_rpow (Nat.cast_nonneg n) hω.le, he, Real.rpow_mul (div_nonneg (Nat.cast_nonneg n) hω.le)]
    have h1 : 1 - pointSourceRadius d n ^ (-((d : ℝ) + 1)) ≤ walksLaw.real (E n) := hn n hnn
    rw [pointSourceRadius] at h1
    linarith
  have htsum : ∑' n, walksLaw (E n)ᶜ ≠ ⊤ := by
    rw [tsum_congr fun n => (ofReal_measureReal (measure_ne_top walksLaw (E n)ᶜ)).symm]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω'
  exact hω'.mono fun n hn' => not_not.1 hn'

end LaplacianGrowth.IDLALog
