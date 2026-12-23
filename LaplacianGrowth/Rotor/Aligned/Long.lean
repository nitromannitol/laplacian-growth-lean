import LaplacianGrowth.Rotor.Aligned.Deviation
import LaplacianGrowth.Rotor.Aligned.Model
import LaplacianGrowth.Rotor.Aligned.Root
import LaplacianGrowth.Rotor.Aligned.Comparison
import LaplacianGrowth.Rotor.Aligned.SideExit
import LaplacianGrowth.Rotor.Aligned.Envelope
import LaplacianGrowth.Rotor.Aligned.Growth

/-!
# Comparison over a long interval of scales

`LongStream_holds`: the common affine approximation and the single rational direction give one stream function for all base
points of the box. `LongInterval_of`: a slope which differs too much from the slope at the top is carried by the comparison
with the cylinder solution to a side of the box, which the envelope of cones forbids.

The statement of the cylinder solution is a hypothesis here.
-/

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack Set

namespace Long

/-! ### Lattice sites as points of the plane -/

lemma zdNorm_eq_norm (z : Z2) : zdNorm z = ‖toC z‖ := by
  rw [zdNorm, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
  congr 1
  simp [toC, sq]

lemma toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

lemma toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

lemma norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  rw [← zdNorm_eq_norm, zdNorm, Fin.sum_univ_two]
  fin_cases d <;> simp [step]

lemma interp_toC (f : Z2 → ℝ) (z : Z2) : interp f (toC z) = f z := by
  have h : (![z 0, z 1] : Z2) = z := by
    ext i; fin_cases i <;> rfl
  simp [interp, toC, h]

/-- A lattice site within distance one of a point. -/
lemma exists_near (p : ℂ) : ∃ z : Z2, ‖toC z - p‖ ≤ 1 := by
  refine ⟨![round p.re, round p.im], ?_⟩
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have h1 := abs_sub_round p.re
  have h2 := abs_sub_round p.im
  rw [abs_sub_comm] at h1 h2
  have e1 : (toC ![round p.re, round p.im] - p).re = (round p.re : ℝ) - p.re := by simp [toC]
  have e2 : (toC ![round p.re, round p.im] - p).im = (round p.im : ℝ) - p.im := by simp [toC]
  rw [e1, e2]; linarith

/-! ### The chart -/

/-- The height coordinate of a point. -/
noncomputable def cH (a : ℝ) (q : ℂ) : ℝ := -a * Real.log (‖q‖ / a)

/-- The angular coordinate of a point. -/
noncomputable def cT (a : ℝ) (y q : ℂ) : ℝ := a * Complex.arg (q / y)

lemma norm_chart {a : ℝ} {y : ℂ} (hy : ‖y‖ = a) (t h : ℝ) : ‖chart a y t h‖ = a * Real.exp (-h / a) := by
  have : ((Complex.I * t - h) / (a : ℂ)).re = -h / a := by
    rw [Complex.div_ofReal_re]; simp
  rw [chart, norm_mul, Complex.norm_exp, hy, this]

lemma chart_coords {a : ℝ} (ha : 0 < a) {y q : ℂ} (hy : ‖y‖ = a) (hq : q ≠ 0) :
    chart a y (cT a y q) (cH a q) = q := by
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hy; linarith
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hn : ‖q / y‖ = ‖q‖ / a := by rw [norm_div, hy]
  have hpos : 0 < ‖q‖ / a := div_pos (norm_pos_iff.2 hq) ha
  have e : (Complex.I * (cT a y q : ℂ) - (cH a q : ℂ)) / (a : ℂ)
      = (Real.log (‖q‖ / a) : ℂ) + (Complex.arg (q / y) : ℂ) * Complex.I := by
    rw [cT, cH]; push_cast; field_simp; ring
  rw [chart, e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos, ← hn,
    Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hy0]

/-- A point within distance one of a point of the chart has coordinates within three of it. -/
lemma coords_near {a : ℝ} (ha : 10 ≤ a) {y : ℂ} (hy : ‖y‖ = a) {t h : ℝ} (ht : |t| ≤ a) (hh : h ≤ a / 4) {q : ℂ}
    (hq : ‖q - chart a y t h‖ ≤ 1) : |cT a y q - t| ≤ 3 ∧ |cH a q - h| ≤ 3 := by
  have ha0 : 0 < a := by linarith
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hy; linarith
  set p := chart a y t h with hp
  have hpn : ‖p‖ = a * Real.exp (-h / a) := norm_chart hy t h
  have hp34 : 3 * a / 4 ≤ ‖p‖ := by
    rw [hpn]
    have h1 := Real.add_one_le_exp (-h / a)
    have h2 : -(1 / 4 : ℝ) ≤ -h / a := by
      rw [le_div_iff₀ ha0]; linarith
    nlinarith
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by linarith)
  set w := q / p - 1 with hw
  have hwn : ‖w‖ ≤ 4 / (3 * a) := by
    have : w = (q - p) / p := by rw [hw]; field_simp
    rw [this, norm_div, div_le_div_iff₀ (norm_pos_iff.2 hp0) (by linarith)]
    nlinarith
  have hw2 : ‖w‖ ≤ 1 / 2 := by
    refine le_trans hwn ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set l := Complex.log (1 + w) with hl
  have hln : ‖l‖ ≤ 2 / a := by
    refine le_trans (Complex.norm_log_one_add_half_le_self hw2) ?_
    have : (3 / 2 : ℝ) * (4 / (3 * a)) = 2 / a := by field_simp; ring
    rw [← this]; gcongr
  have h1w : 1 + w ≠ 0 := by
    intro h0
    have : w = -1 := by linear_combination h0
    rw [this] at hw2; norm_num at hw2
  have hel : Complex.exp l = 1 + w := Complex.exp_log h1w
  set Z := (Complex.I * t - h) / (a : ℂ) + l with hZ
  have hqy : q / y = Complex.exp Z := by
    have h1 : q = p * (1 + w) := by rw [hw]; field_simp; ring
    rw [hZ, Complex.exp_add, hel, h1, hp, chart]; field_simp
  have hlre : |l.re| ≤ 2 / a := le_trans (Complex.abs_re_le_norm _) hln
  have hlim : |l.im| ≤ 2 / a := le_trans (Complex.abs_im_le_norm _) hln
  have hZim : Z.im = t / a + l.im := by
    rw [hZ, Complex.add_im, Complex.div_ofReal_im]; simp
  have hZre : Z.re = -h / a + l.re := by
    rw [hZ, Complex.add_re, Complex.div_ofReal_re]; simp
  have hbound : |Z.im| < Real.pi := by
    rw [hZim]
    have h1 : |t / a| ≤ 1 := by
      rw [abs_div, abs_of_pos ha0, div_le_one ha0]; exact ht
    have h2 : (2 : ℝ) / a ≤ 1 / 5 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
    have := Real.pi_gt_three
    have := abs_add_le (t / a) l.im
    linarith
  rw [abs_lt] at hbound
  have harg : Complex.arg (q / y) = Z.im := by
    rw [hqy, ← Complex.log_im, Complex.log_exp hbound.1 hbound.2.le]
  have hnorm : ‖q‖ / a = Real.exp Z.re := by
    rw [← hy, ← norm_div, hqy, Complex.norm_exp]
  have h2a : a * (2 / a) = 2 := by field_simp
  constructor
  · have : cT a y q - t = a * l.im := by rw [cT, harg, hZim]; field_simp; ring
    rw [this, abs_mul, abs_of_pos ha0]
    have := mul_le_mul_of_nonneg_left hlim ha0.le
    linarith
  · have : cH a q - h = -(a * l.re) := by rw [cH, hnorm, Real.log_exp, hZre]; field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos ha0]
    have := mul_le_mul_of_nonneg_left hlre ha0.le
    linarith

/-! ### The radial solution inside the circle -/

lemma radial_bounds {r : ℝ} (hr : 0 < r) {z : ℂ} (h1 : r / 2 ≤ ‖z‖) :
    0 ≤ radial r z ∧ radial r z ≤ 2 * (r - ‖z‖) ^ 2 := by
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := by linarith
  have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hr hρ0)
  have hup := Real.log_le_sub_one_of_pos (div_pos hr hρ0)
  rw [inv_div] at hlow
  have hr2 : 0 ≤ r ^ 2 / 2 := by positivity
  unfold radial
  rw [← hρ]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left hlow hr2
    have e : (ρ ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (1 - ρ / r) = (r - ρ) ^ 2 / 4 := by field_simp; ring
    nlinarith [sq_nonneg (r - ρ)]
  · have h3 := mul_le_mul_of_nonneg_left hup hr2
    have e : (ρ ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (r / ρ - 1)
        = (r - ρ) ^ 2 * ((2 * r + ρ) / (4 * ρ)) := by field_simp; ring
    have h4 : (2 * r + ρ) / (4 * ρ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (r - ρ))
    linarith

lemma acyclic_mono {u : Z2 → ℤ} {S T : Set Z2} (h : AcyclicOn u T) (hST : S ⊆ T) : AcyclicOn u S := by
  intro x hx
  refine h x (Relation.TransGen.mono ?_ x x hx)
  rintro a b ⟨ha, hb, hab⟩
  exact ⟨hST ha, hST hb, hab⟩

lemma inflow_add_four (v : Z2 → ℤ) (m : ℤ) (x : Z2) : inflow (fun y => v y + 4 * m) x = inflow v x := by
  unfold inflow
  simp only [dep_add_four, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Long

/-! ### One stream function on the box of a long interval -/

theorem LongStream_holds : LongStream := by
  intro C c D₀ hC hc haff
  obtain ⟨Cr, cr, Dr, hCr, hcr, hr⟩ := RationalDirection_holds
  refine ⟨4 * C * cr ^ (-(1 / 20000) : ℝ), max D₀ (max Dr (4 * c + 4)), by positivity, ?_⟩
  intro G hD hD6 y hy M lo hi hS hhi
  have hD₀ : D₀ ≤ G.D := le_trans (le_max_left _ _) hD
  have hDr : Dr ≤ G.D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDc : 4 * c + 4 ≤ G.D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hD100 := G.hundred_le
  obtain ⟨g, hg⟩ := haff G hD₀ hD6 y hy
  refine ⟨g, ?_⟩
  -- the radius is large
  have hD1 : 1 ≤ G.D := by linarith
  have hr4 : 4 * G.D ≤ G.r := by
    have h5 : G.D ≤ G.D ^ 5 := le_self_pow₀ hD1 (by norm_num)
    have h6 : 4 * c * G.D ≤ G.D ^ 6 := by
      have : 4 * c ≤ G.D ^ 5 := by linarith
      calc 4 * c * G.D ≤ G.D ^ 5 * G.D := mul_le_mul_of_nonneg_right this (by linarith)
        _ = G.D ^ 6 := by ring
    have h7 : c * (4 * G.D) ≤ c * G.r := by nlinarith
    exact le_of_mul_le_mul_left h7 hc
  have ha : 0 < G.a := by
    unfold Agg.a; linarith
  -- the numbers of the interval
  have hq : (100 : ℝ) ≤ 100 * M := by have := hS.one_le; linarith
  have hq1 : (1 : ℝ) ≤ 100 * M := by linarith
  have hhi0 : 0 ≤ hi := by
    have h1 : 0 ≤ lo := le_trans (by positivity) hS.lo_ge
    exact le_trans (mul_nonneg (pow_nonneg (by linarith) _) h1) hS.long
  have hLhi : topHeight M hi ≤ hi := by
    unfold topHeight
    refine le_trans (div_le_self (by positivity) (one_le_pow₀ hq1)) (by linarith)
  have hbD : 4 * G.D ^ 2 ≤ lowHeight M G.D := by
    unfold lowHeight
    have : (4 : ℝ) ≤ (100 * M) ^ 20 := le_trans (by linarith) (le_self_pow₀ hq1 (by norm_num))
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  intro t h t' h' ht hbh hhL htt hh'1 hh'2
  have hD2h : G.D ^ 2 ≤ h := by linarith
  have h1h : 1 ≤ h := by nlinarith
  have hhc : h ≤ c * G.r := le_trans hhL (le_trans hLhi hhi)
  have htc : |t| ≤ c * G.r := by
    have h1 : 2 * topHeight M hi ≤ hi := by
      unfold topHeight
      have h2 : (100 : ℝ) ≤ (100 * M) ^ 10 := le_trans hq (le_self_pow₀ hq1 (by norm_num))
      have h3 : hi / 8 / (100 * M) ^ 10 ≤ hi / 8 / 100 := by gcongr
      linarith
    linarith
  have hh0 : 0 < h := by linarith
  -- the gain at the base point
  set ν' := chart G.a y t 0 / (G.a : ℂ) with hν'
  have haC : (G.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hν : ‖(y / (G.a : ℂ))‖ = 1 := by
    rw [norm_div, hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_self ha.ne']
  have he : ν' = y / (G.a : ℂ) * Complex.exp (Complex.I * ((t / G.a : ℝ) : ℂ)) := by
    have : (Complex.I * (t : ℂ) - ((0 : ℝ) : ℂ)) / (G.a : ℂ) = Complex.I * ((t / G.a : ℝ) : ℂ) := by
      push_cast; ring
    rw [hν', chart, this]; ring
  have hν'1 : ‖ν'‖ = 1 := by
    rw [he, norm_mul, hν, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hνν : ‖ν' - y / (G.a : ℂ)‖ ≤ 4 * topHeight M hi / G.r := by
    have h1 : ν' - y / (G.a : ℂ) = y / (G.a : ℂ) * (Complex.exp (Complex.I * ((t / G.a : ℝ) : ℂ)) - 1) := by
      rw [he]; ring
    rw [h1, norm_mul, hν, one_mul]
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ha]
    have hr0 : 0 < G.r := by linarith
    rw [div_le_div_iff₀ ha hr0]
    have h2 : G.r ≤ 2 * G.a := by unfold Agg.a; linarith
    have hL0 : 0 ≤ topHeight M hi := by linarith
    calc |t| * G.r ≤ (2 * topHeight M hi) * (2 * G.a) := mul_le_mul ht h2 hr0.le (by linarith)
      _ = 4 * topHeight M hi * G.a := by ring
  obtain ⟨τ, -, -, -, -, hgain⟩ := hr G.r G.D (y / (G.a : ℂ)) M lo hi hDr hS
  have hgn : cr * M ≤ gain 2 G.r G.D ν' h := hgain ν' hν'1 hνν h (by linarith) hhL
  have hM0 : 0 < M := by linarith [hS.one_le]
  -- the error at the base point
  have hE : affineError C G ν' h ≤ C * h * (cr ^ (-(1 / 20000) : ℝ) * smallness M) := by
    rw [affineError, if_pos hD2h]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [smallness, ← Real.mul_rpow hcr.le hM0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hcr hM0) hgn (by norm_num)
  have key := hg t h htc h1h hhc 0 h (t' - t) h' (by rw [abs_zero]; linarith) (by linarith) (by linarith)
    htt hh'1 hh'2
  have key' := hg t h htc h1h hhc (t' - t) h' 0 h htt hh'1 hh'2 (by rw [abs_zero]; linarith) (by linarith)
    (by linarith)
  have hw := key'.1
  have hgg := key.2
  rw [show t + (t' - t) = t' by ring] at hw hgg
  rw [show t + 0 = t by ring] at hgg
  have hh'0 : 0 < h' := by linarith
  set A := G.slope y t h with hA
  set E := C * h * (cr ^ (-(1 / 20000) : ℝ) * smallness M) with hEdef
  have hsm : 0 < smallness M := Real.rpow_pos_of_pos hM0 _
  have hcrp : 0 < cr ^ (-(1 / 20000) : ℝ) := Real.rpow_pos_of_pos hcr _
  constructor
  · have h1 : G.slope y t' h' - A = (G.w y t' h' - A * h') / h' := by
      rw [Agg.slope]; field_simp
    rw [h1, abs_div, abs_of_pos hh'0, div_le_iff₀ hh'0]
    refine le_trans (le_trans hw hE) ?_
    have h2 : h ≤ 4 * h' := by linarith
    have h3 : 0 ≤ C * (cr ^ (-(1 / 20000) : ℝ) * smallness M) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    calc E = C * (cr ^ (-(1 / 20000) : ℝ) * smallness M) * h := by rw [hEdef]; ring
      _ ≤ C * (cr ^ (-(1 / 20000) : ℝ) * smallness M) * (4 * h') := h4
      _ = 4 * C * cr ^ (-(1 / 20000) : ℝ) * smallness M * h' := by ring
  · have h1 : |g t' h' - g t h - A * (t' - t)| ≤ E := by
      have h2 : g t' h' - g t h - A * (t' - t) = -((g t h - A * 0) - (g t' h' - A * (t' - t))) := by ring
      rw [h2, abs_neg]
      exact le_trans hgg hE
    refine le_trans h1 ?_
    have h3 : 0 ≤ C * cr ^ (-(1 / 20000) : ℝ) * smallness M * h := by positivity
    have e : E = C * cr ^ (-(1 / 20000) : ℝ) * smallness M * h := by rw [hEdef]; ring
    have e' : 4 * C * cr ^ (-(1 / 20000) : ℝ) * smallness M * h
        = 4 * (C * cr ^ (-(1 / 20000) : ℝ) * smallness M * h) := by ring
    rw [e, e']; linarith

/-! ### The comparison over a long interval -/

/-- On the lower layer the odometer differs from the model solution by at most `C5 b²`. -/
theorem Long.bottom_bound
    (C₀ : ℝ) (hC₀ : 0 < C₀) (J : ℝ) (Cm : ℝ) (hCm : 0 < Cm) (Cc : ℝ) (hCc : 0 < Cc) (CQ : ℝ) (n₀ : ℕ)
    (hQ : ∀ (n : ℕ),
        n₀ ≤ n →
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate alignedStack (Pi.single 0 (↑n : ℤ)) A v →
              ∀ (x y : Fin 2 → ℤ),
                v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (↑(v x) : ℝ) / 4 ≤ CQ * zdNorm (x - y) ^ 2)
    (C4 : ℝ) (K1 : ℝ) (C5 : ℝ) (hC5 : C5 = 4 * max CQ 0 + 2 * K1 + 2 * C4 + 16) (hC4pos : 0 < C4)
    (hK1C : C₀ + C4 + 1 ≤ K1) (hK1pos : 0 < K1) (G : Agg) (y : ℂ) (M : ℝ) (hi : ℝ) (s : ℝ) (hD_K : K1 ≤ G.D)
    (hD_n : (↑n₀ : ℝ) ≤ G.D) (hD100 : 100 ≤ G.D) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (L : ℝ) (hs2 : s ≤ L) (b : ℝ)
    (hbbig : 1000000 ≤ b) (hbD : G.D ≤ b) (hbD3 : 3 * G.D + 5 ≤ b) (hsb : 100 * b ≤ s) (hLr : 800 * L ≤ G.r)
    (hrD : 100000000 * G.D ≤ G.r) (a : ℝ) (hy : ‖y‖ = a) (har : a = G.r - 2 * G.D) (ha10 : 10 ≤ a) (ha0 : 0 < a)
    (As : ℝ) (hAL : |As| ≤ G.D) (ω : ℝ) (hωabs : |ω| = 1) (v₀ : Z2 → ℤ) (m : ℤ) (T : Z2 → ℝ) (H : Z2 → ℝ)
    (Φ : Z2 → ℝ) (hsite : ∀ (z : Z2), z ≠ 0 → chart a y (T z) (H z) = toC z) (hne : ∀ (z : Z2), 0 < H z → z ≠ 0)
    (herr : ∀ (z : Z2),
        z ≠ 0 →
          |T z| ≤ L + 10 →
            b - 10 ≤ H z →
              H z ≤ L + 10 →
                |(↑(v₀ z) : ℝ) / 4 + (↑m : ℝ) - radial G.r (toC z) - (As + ω * K1 * ε) * H z| ≤
                  C4 * ε * H z)
    (B0 : ℤ) (hB1 : (C5 + 1) * b ^ 2 ≤ (↑B0 : ℝ)) (hB2 : (↑B0 : ℝ) ≤ (C5 + 2) * b ^ 2)
    (hC4 : C4 = Cm + 1028 * Cc + 1) (hK1 : K1 = max (J + C4) (C₀ + C4 + 1)) (hε : ε = smallness M)
    (hL : L = topHeight M hi) (hb : b = lowHeight M G.D) (ha : a = G.a) (hAs : As = G.slope y 0 L)
    (hm_def : m = ⌊2 * G.D ^ 2⌋) (hT : T = fun z => Long.cT a y (toC z)) (hH : H = fun z => Long.cH a (toC z))
    (hΦ : Φ = fun z => G.U z - ((v₀ z : ℝ) / 4 + m)) :
    ∀ (z : Z2), |T z| ≤ L + 4 → b - 4 ≤ H z → H z ≤ b + 4 → |Φ z| ≤ C5 * b ^ 2 := by
  classical
  subst hΦ
  subst hH
  subst hT
  subst hm_def
  subst hAs
  subst ha
  subst hb
  subst hL
  subst hε
  subst hC5
  subst hK1
  subst hC4
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set C5 := 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16 with hC5
  set ε := smallness M with hε
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set As := G.slope y 0 L with hAs
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  set T : Z2 → ℝ := fun z => Long.cT a y (toC z) with hT
  set H : Z2 → ℝ := fun z => Long.cH a (toC z) with hH
  set Φ : Z2 → ℝ := fun z => G.U z - ((v₀ z : ℝ) / 4 + m) with hΦ
  intro z h1 h2 h3
  have hz : z ≠ 0 := hne z (by linarith)
  have h4 := herr z hz (by linarith) (by linarith) (by linarith)
  have hρ : ‖toC z‖ = a * Real.exp (-(H z) / a) := by
    rw [← hsite z hz]; exact Long.norm_chart hy _ _
  set ρ := ‖toC z‖ with hρdef
  have hρa : ρ ≤ a := by
    rw [hρ]
    have : Real.exp (-(H z) / a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
    exact le_trans (mul_le_mul_of_nonneg_left this ha0.le) (mul_one _).le
  have hρlow : a - H z ≤ ρ := by
    rw [hρ]
    have h5 := Real.add_one_le_exp (-(H z) / a)
    have h6 := mul_le_mul_of_nonneg_left h5 ha0.le
    have e1 : a * (-(H z) / a + 1) = a - H z := by field_simp; ring
    linarith
  have hρ0 : 0 < ρ := by linarith
  have hρr2 : G.r / 2 ≤ ρ := by linarith
  have hr_pos : 0 < G.r := by linarith
  have hP := Long.radial_bounds hr_pos (z := toC z) (by rw [← hρdef]; exact hρr2)
  rw [← hρdef] at hP
  have hgap : G.r - ρ ≤ 2 * b := by linarith
  have hP2 : radial G.r (toC z) ≤ 8 * b ^ 2 := by
    have h5 : (G.r - ρ) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (by linarith) hgap 2
    have e1 : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
    linarith [hP.2]
  -- a site without departures nearby
  obtain ⟨y', hy'⟩ := Long.exists_near ((((G.r + G.D) / ρ : ℝ) : ℂ) * toC z)
  have hfac : 1 ≤ (G.r + G.D) / ρ := by rw [le_div_iff₀ hρ0]; linarith
  have hfac0 : 0 ≤ (G.r + G.D) / ρ := by linarith
  have hn1 : ‖(((G.r + G.D) / ρ : ℝ) : ℂ) * toC z‖ = G.r + G.D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfac0, ← hρdef]; field_simp
  have hn2 : ‖(((G.r + G.D) / ρ : ℝ) : ℂ) * toC z - toC z‖ = G.r + G.D - ρ := by
    have : (((G.r + G.D) / ρ : ℝ) : ℂ) * toC z - toC z = ((((G.r + G.D) / ρ - 1 : ℝ)) : ℂ) * toC z := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← hρdef]
    field_simp
  have hy1 : G.r + G.D - 1 ≤ zdNorm y' := by
    rw [Long.zdNorm_eq_norm]
    have := norm_sub_norm_le ((((G.r + G.D) / ρ : ℝ) : ℂ) * toC z) (toC y')
    rw [norm_sub_rev] at this
    linarith
  have hvy : G.v y' = 0 := by
    obtain ⟨hb1, -, hb3, -⟩ := deviationBasic_holds G
    by_contra h5
    have h6 := hb1 y' (hb3 y' (Nat.pos_of_ne_zero h5))
    linarith
  have hxy : zdNorm (z - y') ≤ 2 * b := by
    rw [Long.zdNorm_eq_norm, Long.toC_sub]
    have h5 := norm_sub_le_norm_sub_add_norm_sub (toC z) ((((G.r + G.D) / ρ : ℝ) : ℂ) * toC z) (toC y')
    have h6 : ‖toC z - (((G.r + G.D) / ρ : ℝ) : ℂ) * toC z‖ = G.r + G.D - ρ := by rw [norm_sub_rev]; exact hn2
    have h7 : ‖(((G.r + G.D) / ρ : ℝ) : ℂ) * toC z - toC y'‖ ≤ 1 := by rw [norm_sub_rev]; exact hy'
    linarith
  have hn : n₀ ≤ G.n := by
    have h5 : G.r ^ 2 = G.n / Real.pi := Real.sq_sqrt (by positivity)
    have h6 : (G.n : ℝ) = Real.pi * G.r ^ 2 := by rw [h5]; field_simp
    have h7 : G.r ≤ G.r ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    have h8 : G.r ^ 2 ≤ Real.pi * G.r ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.pi_gt_three])
    have h9 : (n₀ : ℝ) ≤ G.n := by linarith
    exact_mod_cast h9
  have hUQ := hQ G.n hn G.A G.v G.isAgg z y' hvy (by
    have : 6 * b + 10 < G.r + G.D - 1 := by linarith
    linarith)
  have hU : G.U z ≤ 4 * (max CQ 0) * b ^ 2 := by
    have h5 : CQ * zdNorm (z - y') ^ 2 ≤ max CQ 0 * (2 * b) ^ 2 :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hxy 2) (sq_nonneg _)
        (le_max_right _ _)
    have e1 : max CQ 0 * (2 * b) ^ 2 = 4 * (max CQ 0) * b ^ 2 := by ring
    rw [Agg.U]; linarith
  have hU0 : 0 ≤ G.U z := by unfold Agg.U; positivity
  have hV : |(v₀ z : ℝ) / 4 + m| ≤ (16 + 2 * K1 + 2 * C4) * b ^ 2 := by
    have hH1 : 0 ≤ H z := by linarith
    have h5 : |As + ω * K1 * ε| ≤ G.D + K1 := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, hωabs, one_mul, abs_of_pos hK1pos, abs_of_pos hε0]
      have := mul_le_of_le_one_right hK1pos.le hε1
      linarith
    have h6 : |(As + ω * K1 * ε) * H z| ≤ (G.D + K1) * (2 * b) := by
      rw [abs_mul, abs_of_nonneg hH1]
      exact mul_le_mul h5 (by linarith) hH1 (by linarith)
    have h7 : (G.D + K1) * (2 * b) ≤ (2 + 2 * K1) * b ^ 2 := by
      have h8 : G.D * b ≤ b * b := mul_le_mul_of_nonneg_right hbD (by linarith)
      have h9 : K1 * b ≤ K1 * b ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) hK1pos.le
      have e1 : (G.D + K1) * (2 * b) = 2 * (G.D * b) + 2 * (K1 * b) := by ring
      have e2 : (2 + 2 * K1) * b ^ 2 = 2 * (b * b) + 2 * (K1 * b ^ 2) := by ring
      linarith
    have h10 : C4 * ε * H z ≤ 2 * C4 * b ^ 2 := by
      have h11 : C4 * ε * H z ≤ C4 * (2 * b) :=
        mul_le_mul (mul_le_of_le_one_right hC4pos.le hε1) (by linarith) hH1 hC4pos.le
      have h12 : C4 * b ≤ C4 * b ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num)) hC4pos.le
      linarith
    have h13 := abs_le.1 h4
    have h14 := abs_le.1 h6
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg _
    have e3 : (16 + 2 * K1 + 2 * C4) * b ^ 2 = 8 * b ^ 2 + (2 + 2 * K1) * b ^ 2 + 2 * C4 * b ^ 2 + 6 * b ^ 2 := by
      ring
    rw [e3, abs_le]
    constructor <;> linarith [h13.1, h13.2, h14.1, h14.2, hP.1]
  have e4 : C5 * b ^ 2 = 4 * (max CQ 0) * b ^ 2 + (16 + 2 * K1 + 2 * C4) * b ^ 2 := by rw [hC5]; ring
  have hV' := abs_le.1 hV
  have hmax : 0 ≤ 4 * max CQ 0 * b ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sq_nonneg _)
  show |G.U z - ((v₀ z : ℝ) / 4 + m)| ≤ C5 * b ^ 2
  rw [e4, abs_le]
  constructor <;> linarith [hV'.1, hV'.2]

/-- A finite set of sites with a large difference has a neighbour outside it where the difference is still large. -/
theorem Long.boundary_step
    (G : Agg) (y : ℂ) (M : ℝ) (hi : ℝ) (ω : ℝ) (hω : ω = 1 ∨ ω = -1) (v₀ : Z2 → ℤ) (B0 : ℤ) (L : ℝ) (b : ℝ) (a : ℝ)
    (m : ℤ) (T : Z2 → ℝ) (H : Z2 → ℝ) (Φ : Z2 → ℝ) (hΦ : Φ = fun (z : Z2) => G.U z - ((↑(v₀ z) : ℝ) / 4 + (↑m : ℝ)))
    (N : ℕ) (R : Finset Z2) (hin : ∀ z ∈ R, inflow (fun (w : Z2) => (↑(G.v w) : ℤ)) z = inflow v₀ z)
    (hacv : AcyclicOn (fun (w : Z2) => (↑(G.v w) : ℤ)) (↑R : Set Z2)) (hacv₀ : AcyclicOn v₀ (↑R : Set Z2))
    (p : Z2 → Prop)
    (hL : L = topHeight M hi) (hb : b = lowHeight M G.D) (ha : a = G.a) (hm_def : m = ⌊2 * G.D ^ 2⌋)
    (hT : T = fun z => Long.cT a y (toC z)) (hH : H = fun z => Long.cH a (toC z)) (hN : N = ⌈a⌉₊)
    (hR : R = (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N).filter
    (fun z => |T z| < L ∧ b < H z ∧ H z < L))
    (hp : p = fun z => (B0 : ℝ) < ω * Φ z) :
    ∀ (S : Finset Z2),
  S.Nonempty → S ⊆ R → (∀ z ∈ S, p z) → ∃ z ∈ S, ∃ (d : Fin 4), z + step d ∉ S ∧ p (z + step d) := by
  classical
  subst hp
  subst hR
  subst hN
  subst hΦ
  subst hH
  subst hT
  subst hm_def
  subst ha
  subst hb
  subst hL
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  set T : Z2 → ℝ := fun z => Long.cT a y (toC z) with hT
  set H : Z2 → ℝ := fun z => Long.cH a (toC z) with hH
  set Φ : Z2 → ℝ := fun z => G.U z - ((v₀ z : ℝ) / 4 + m) with hΦ
  set N : ℕ := ⌈a⌉₊ with hN
  set R : Finset Z2 := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N).filter
      (fun z => |T z| < L ∧ b < H z ∧ H z < L) with hR
  set p : Z2 → Prop := fun z => (B0 : ℝ) < ω * Φ z with hp
  intro S hSne hSR hSp
  by_contra h
  have h' : ∀ z ∈ S, ∀ d, z + step d ∉ S → ω * Φ (z + step d) ≤ (B0 : ℝ) := fun z hz d hd =>
    not_lt.1 fun hlt => h ⟨z, hz, d, hd, hlt⟩
  rcases hω with hω' | hω'
  · refine Comparison_holds R (fun w => (G.v w : ℤ)) v₀ hin hacv (m + B0) S hSne hSR (fun z hz => ?_)
      (fun z hz d hd => ?_)
    · have h1 : (B0 : ℝ) < ω * Φ z := hSp z hz
      rw [hω', one_mul] at h1
      simp only [hΦ, Agg.U] at h1
      have h2 : ((v₀ z : ℝ) + 4 * ((m : ℝ) + B0)) < (G.v z : ℝ) := by linarith
      exact_mod_cast h2
    · have h1 := h' z hz d hd
      rw [hω', one_mul] at h1
      simp only [hΦ, Agg.U] at h1
      have h2 : (G.v (z + step d) : ℝ) ≤ (v₀ (z + step d) : ℝ) + 4 * ((m : ℝ) + B0) := by linarith
      exact_mod_cast h2
  · refine Comparison_holds R v₀ (fun w => (G.v w : ℤ)) (fun z hz => (hin z hz).symm) hacv₀ (B0 - m) S hSne hSR
      (fun z hz => ?_) (fun z hz d hd => ?_)
    · have h1 : (B0 : ℝ) < ω * Φ z := hSp z hz
      rw [hω', neg_one_mul] at h1
      simp only [hΦ, Agg.U] at h1
      have h2 : (G.v z : ℝ) + 4 * ((B0 : ℝ) - m) < (v₀ z : ℝ) := by linarith
      exact_mod_cast h2
    · have h1 := h' z hz d hd
      rw [hω', neg_one_mul] at h1
      simp only [hΦ, Agg.U] at h1
      have h2 : (v₀ (z + step d) : ℝ) ≤ (G.v (z + step d) : ℝ) + 4 * ((B0 : ℝ) - m) := by linarith
      exact_mod_cast h2

/-- A site with a large difference forces an exit through a side, hence an envelope, which cannot exist. -/
theorem Long.side_envelope
    (C₀ : ℝ) (hC₀ : 0 < C₀) (J : ℝ)
    (henv : ∀ (ε b L : ℝ) (A g : ℝ → ℝ → ℝ),
        0 < ε →
          20 ≤ b →
            b ≤ L →
              SlopeStream (C₀ * ε) b L A g →
                ∀ (ω : ℝ),
                  ω = 1 ∨ ω = -1 →
                    ∀ (F : Finset (ℝ × ℝ)),
                      (∀ p ∈ F, |p.1| ≤ L ∧ b ≤ p.2 ∧ p.2 ≤ L ∧ J * ε ≤ ω * (A p.1 p.2 - A 0 L)) →
                        ∀ (c : ℝ),
                          -L ≤ c →
                            c + L / 2 ≤ L → (∀ t ∈ Icc c (c + L / 2), ∃ p ∈ F, |t - p.1| ≤ 10) → False)
    (Cm : ℝ) (hCm : 0 < Cm) (Cc : ℝ) (hCc : 0 < Cc) (CQ : ℝ) (C4 : ℝ) (K1 : ℝ) (C5 : ℝ) (hK1J : J + C4 ≤ K1)
    (hK1C : C₀ + C4 + 1 ≤ K1) (G : Agg) (y : ℂ) (M : ℝ) (hi : ℝ) (s : ℝ) (hD_K : K1 ≤ G.D) (ε : ℝ) (hε0 : 0 < ε)
    (L : ℝ) (b : ℝ) (hbbig : 1000000 ≤ b) (hsb : 100 * b ≤ s) (hbL : b ≤ L) (hLr : 800 * L ≤ G.r)
    (hrD : 100000000 * G.D ≤ G.r) (a : ℝ) (hy : ‖y‖ = a) (har : a = G.r - 2 * G.D) (ha10 : 10 ≤ a) (ha0 : 0 < a)
    (τ : Z2) (e : ℂ) (As : ℝ) (ω : ℝ) (hω : ω = 1 ∨ ω = -1) (hωabs : |ω| = 1) (v₀ : Z2 → ℤ)
    (hv1 : ∀ (x : Z2), |height (normal τ) y (toC x)| ≤ 4 * L → inflow v₀ x = 1)
    (hv2 : AcyclicOn v₀ {x : Z2 | |height (normal τ) y (toC x)| ≤ 4 * L}) (m : ℤ) (T : Z2 → ℝ) (H : Z2 → ℝ)
    (Φ : Z2 → ℝ) (hΦ : Φ = fun (z : Z2) => G.U z - ((↑(v₀ z) : ℝ) / 4 + (↑m : ℝ)))
    (hsite : ∀ (z : Z2), z ≠ 0 → chart a y (T z) (H z) = toC z) (hne : ∀ (z : Z2), 0 < H z → z ≠ 0)
    (hslab : ∀ (z : Z2), z ≠ 0 → |T z| ≤ L + 10 → b - 10 ≤ H z → H z ≤ L + 10 → |height e y (toC z)| ≤ 4 * L)
    (hdiff : ∀ (z : Z2),
        z ≠ 0 →
          |T z| ≤ L + 10 →
            b - 10 ≤ H z →
              H z ≤ L + 10 →
                (ω * (G.slope y (T z) (H z) - As) - K1 * ε - C4 * ε) * H z ≤ ω * Φ z ∧
                  ω * Φ z ≤ (ω * (G.slope y (T z) (H z) - As) - K1 * ε + C4 * ε) * H z)
    (g : ℝ → ℝ → ℝ) (hg : SlopeStream (C₀ * smallness M) (lowHeight M G.D) (topHeight M hi) (G.slope y) g)
    (htop : ∀ (z : Z2), |T z| ≤ L + 4 → L - 4 ≤ H z → H z ≤ L + 4 → ω * Φ z < 0) (B0 : ℤ)
    (hB1 : (C5 + 1) * b ^ 2 ≤ (↑B0 : ℝ)) (hB2 : (↑B0 : ℝ) ≤ (C5 + 2) * b ^ 2) (hB0 : 0 < (↑B0 : ℝ))
    (hbot : ∀ (z : Z2), |T z| ≤ L + 4 → b - 4 ≤ H z → H z ≤ b + 4 → |Φ z| ≤ C5 * b ^ 2) (x : Z2) (hxT : |T x| ≤ 3)
    (hxH : -3 ≤ H x - s ∧ H x - s ≤ 3) (hxmain : (↑B0 : ℝ) < ω * Φ x) (hxlow : H x < L - 4)
    (hC4 : C4 = Cm + 1028 * Cc + 1) (hK1 : K1 = max (J + C4) (C₀ + C4 + 1))
    (hC5 : C5 = 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16) (hε : ε = smallness M) (hL : L = topHeight M hi)
    (hb : b = lowHeight M G.D) (ha : a = G.a) (he : e = normal τ) (hAs : As = G.slope y 0 L)
    (hm_def : m = ⌊2 * G.D ^ 2⌋) (hT : T = fun z => Long.cT a y (toC z)) (hH : H = fun z => Long.cH a (toC z)) :
    False := by
  classical
  subst hΦ
  subst hH
  subst hT
  subst hm_def
  subst hAs
  subst he
  subst ha
  subst hb
  subst hL
  subst hε
  subst hC5
  subst hK1
  subst hC4
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set C5 := 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16 with hC5
  set ε := smallness M with hε
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set e := normal τ with he
  set As := G.slope y 0 L with hAs
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  set T : Z2 → ℝ := fun z => Long.cT a y (toC z) with hT
  set H : Z2 → ℝ := fun z => Long.cH a (toC z) with hH
  set Φ : Z2 → ℝ := fun z => G.U z - ((v₀ z : ℝ) / 4 + m) with hΦ
  -- the box
  set N : ℕ := ⌈a⌉₊ with hN
  set R : Finset Z2 := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N).filter
    (fun z => |T z| < L ∧ b < H z ∧ H z < L) with hR
  have hnorm : ∀ z : Z2, b < H z → ‖toC z‖ ≤ a := by
    intro z hz
    have hz0 : z ≠ 0 := hne z (by linarith)
    rw [← hsite z hz0, Long.norm_chart hy]
    have : Real.exp (-(H z) / a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
    exact le_trans (mul_le_mul_of_nonneg_left this ha0.le) (mul_one _).le
  have hmemR : ∀ z : Z2, z ∈ R ↔ |T z| < L ∧ b < H z ∧ H z < L := by
    intro z
    rw [hR, Finset.mem_filter, and_iff_right_of_imp]
    intro hz
    have h1 := hnorm z hz.2.1
    have h2 : a ≤ (N : ℝ) := Nat.le_ceil a
    rw [Fintype.mem_piFinset]
    intro i
    have h3 : |((z i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      refine le_trans ?_ (le_trans h1 h2)
      fin_cases i
      · exact Complex.abs_re_le_norm (toC z)
      · exact Complex.abs_im_le_norm (toC z)
    rw [Finset.mem_Icc]
    rw [abs_le] at h3
    exact_mod_cast h3
  have hnb : ∀ z ∈ R, ∀ d, |T (z + step d) - T z| ≤ 3 ∧ |H (z + step d) - H z| ≤ 3 := by
    intro z hz d
    rw [hmemR] at hz
    have hz0 : z ≠ 0 := hne z (by linarith [hz.2.1])
    refine Long.coords_near ha10 hy (by linarith [hz.1]) (by linarith [hz.2.2]) ?_
    rw [hsite z hz0, Long.toC_add, add_sub_cancel_left, Long.norm_toC_step]
  have hfired : ∀ z ∈ R, z ≠ 0 ∧ 0 < G.v z ∧ z ∈ G.A := by
    intro z hz
    rw [hmemR] at hz
    obtain ⟨-, hb2, hb3, -⟩ := deviationBasic_holds G
    have h1 : 0 < G.v z := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have h2 := hb2 z h0
      rw [Long.zdNorm_eq_norm] at h2
      have h3 := hnorm z hz.2.1
      linarith
    exact ⟨hne z (by linarith [hz.2.1]), h1, hb3 z h1⟩
  have hRslab : ∀ z ∈ R, |height e y (toC z)| ≤ 4 * L := by
    intro z hz
    have hz0 := (hfired z hz).1
    rw [hmemR] at hz
    exact hslab z hz0 (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
  have hin : ∀ z ∈ R, inflow (fun w => (G.v w : ℤ)) z = inflow v₀ z := by
    intro z hz
    obtain ⟨hz0, -, hzA⟩ := hfired z hz
    rw [hv1 z (hRslab z hz), AggregateInflow_holds G.n G.A G.v G.isAgg z, Set.indicator_of_mem hzA, if_neg hz0,
      sub_zero]
  have hacv : AcyclicOn (fun w => (G.v w : ℤ)) R :=
    Long.acyclic_mono (AggregateAcyclic_holds G.n G.A G.v G.isAgg) fun z hz => (hfired z hz).2.1
  have hacv₀ : AcyclicOn v₀ R := Long.acyclic_mono hv2 fun z hz => hRslab z hz
  set p : Z2 → Prop := fun z => (B0 : ℝ) < ω * Φ z with hp
  have hxR : x ∈ R := by
    rw [hmemR]
    exact ⟨by linarith, by linarith [hxH.1], by linarith⟩
  have hcomp : ∀ S : Finset Z2, S.Nonempty → S ⊆ R → (∀ z ∈ S, p z) → ∃ z ∈ S, ∃ d, z + step d ∉ S ∧ p (z + step d) := by
    exact Long.boundary_step G y M hi ω hω v₀ B0 L b a m T H Φ hΦ N R hin hacv hacv₀ p hL hb ha hm_def hT hH hN hR hp
  have hexit : ∀ z ∈ R, ∀ d, z + step d ∉ R → p z → p (z + step d) → L ≤ |T (z + step d)| := by
    intro z hz d hout _ hp'
    by_contra hlt
    rw [not_le] at hlt
    have hHd := abs_le.1 (hnb z hz d).2
    rw [hmemR] at hz hout
    have hp1 : (B0 : ℝ) < ω * Φ (z + step d) := hp'
    rcases le_or_gt (H (z + step d)) b with h1 | h1
    · have h2 := hbot (z + step d) (by linarith) (by linarith [hz.2.1, hHd.1]) (by linarith)
      have h3 : ω * Φ (z + step d) ≤ |Φ (z + step d)| := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, hωabs, one_mul]
      have h4 : C5 * b ^ 2 < (C5 + 1) * b ^ 2 := by
        have : 0 < b ^ 2 := by
          have : 0 < b := by linarith
          positivity
        linarith
      linarith
    · have h2 : L ≤ H (z + step d) := not_lt.1 fun h3 => hout ⟨hlt, h1, h3⟩
      have h3 := htop (z + step d) (by linarith) (by linarith) (by linarith [hz.2.2, hHd.2])
      linarith
  obtain ⟨ω', hω'1, hcov⟩ := SideExit_holds R p T L x (by linarith) hxR hxmain hxT (fun z hz d => (hnb z hz d).1)
    hexit hcomp
  -- the points of the component give an envelope, which cannot exist
  set F : Finset (ℝ × ℝ) := (R.filter p).image (fun z => (T z, H z)) with hF
  have hFprop : ∀ pt ∈ F, |pt.1| ≤ L ∧ b ≤ pt.2 ∧ pt.2 ≤ L ∧ J * ε ≤ ω * (G.slope y pt.1 pt.2 - G.slope y 0 L) := by
    intro pt hpt
    rw [hF, Finset.mem_image] at hpt
    obtain ⟨z, hz, rfl⟩ := hpt
    rw [Finset.mem_filter, hmemR] at hz
    obtain ⟨⟨h1, h2, h3⟩, hpz⟩ := hz
    refine ⟨h1.le, h2.le, h3.le, ?_⟩
    have hz0 : z ≠ 0 := hne z (by linarith)
    have h4 := (hdiff z hz0 (by linarith) (by linarith) (by linarith)).2
    have hpz' : (B0 : ℝ) < ω * Φ z := hpz
    have h5 : 0 < ω * (G.slope y (T z) (H z) - As) - K1 * ε + C4 * ε :=
      pos_of_mul_pos_left (lt_of_lt_of_le (lt_trans hB0 hpz') h4) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right hK1J hε0.le
    show J * ε ≤ ω * (G.slope y (T z) (H z) - As)
    linarith
  have hcover : ∀ u ∈ Icc (L / 4) (3 * L / 4), ∃ pt ∈ F, |ω' * u - pt.1| ≤ 10 := by
    intro u hu
    obtain ⟨z, hz, hpz, h1⟩ := hcov u hu
    exact ⟨(T z, H z), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hz, hpz⟩), h1⟩
  have hb20 : 20 ≤ b := by linarith
  have henv' := henv ε b L (G.slope y) g hε0 hb20 hbL hg ω hω F hFprop
  rcases hω'1 with h1 | h1
  · refine henv' (L / 4) (by linarith) (by linarith) fun t ht => ?_
    obtain ⟨pt, hpt, h2⟩ := hcover t ⟨ht.1, by linarith [ht.2]⟩
    rw [h1, one_mul] at h2
    exact ⟨pt, hpt, h2⟩
  · refine henv' (-(3 * L / 4)) (by linarith) (by linarith) fun t ht => ?_
    obtain ⟨pt, hpt, h2⟩ := hcover (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [h1, neg_one_mul, neg_neg] at h2
    exact ⟨pt, hpt, h2⟩

/-- The comparison between the top and bottom layers, ending in the contradiction. -/
theorem Long.two_layers
    (c : ℝ) (C₀ : ℝ) (D₁ : ℝ) (hC₀ : 0 < C₀)
    (hstream : ∀ (G : Agg),
        D₁ ≤ G.D →
          G.D ^ 6 ≤ c * G.r →
            ∀ (y : ℂ),
              ‖y‖ = G.a →
                ∀ (M lo hi : ℝ),
                  Scales G.r G.D (y / (↑G.a : ℂ)) M lo hi →
                    hi ≤ c * G.r →
                      ∃ (g : ℝ → ℝ → ℝ),
                        SlopeStream (C₀ * smallness M) (lowHeight M G.D) (topHeight M hi) (G.slope y) g)
    (J : ℝ) (hJ : 0 < J)
    (henv : ∀ (ε b L : ℝ) (A g : ℝ → ℝ → ℝ),
        0 < ε →
          20 ≤ b →
            b ≤ L →
              SlopeStream (C₀ * ε) b L A g →
                ∀ (ω : ℝ),
                  ω = 1 ∨ ω = -1 →
                    ∀ (F : Finset (ℝ × ℝ)),
                      (∀ p ∈ F, |p.1| ≤ L ∧ b ≤ p.2 ∧ p.2 ≤ L ∧ J * ε ≤ ω * (A p.1 p.2 - A 0 L)) →
                        ∀ (c : ℝ),
                          -L ≤ c →
                            c + L / 2 ≤ L → (∀ t ∈ Icc c (c + L / 2), ∃ p ∈ F, |t - p.1| ≤ 10) → False)
    (Cm : ℝ) (hCm : 0 < Cm) (Cc : ℝ) (hCc : 0 < Cc) (CQ : ℝ) (n₀ : ℕ)
    (hQ : ∀ (n : ℕ),
        n₀ ≤ n →
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate alignedStack (Pi.single 0 (↑n : ℤ)) A v →
              ∀ (x y : Fin 2 → ℤ),
                v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (↑(v x) : ℝ) / 4 ≤ CQ * zdNorm (x - y) ^ 2)
    (C4 : ℝ) (hC4 : C4 = Cm + 1028 * Cc + 1) (K1 : ℝ) (C6 : ℝ) (hK1 : K1 = max (J + C4) C6) (hC6 : C6 = C₀ + C4 + 1)
    (C5 : ℝ) (hC5 : C5 = 4 * max CQ 0 + 2 * K1 + 2 * C4 + 16) (hC4pos : 0 < C4) (hK1J : J + C4 ≤ K1)
    (hK1C : C₀ + C4 + 1 ≤ K1) (hK1pos : 0 < K1) (G : Agg) (y : ℂ) (M : ℝ) (lo : ℝ) (hi : ℝ) (s : ℝ)
    (hD_1 : D₁ ≤ G.D) (hD_K : K1 ≤ G.D) (hD_5 : C5 + 2 ≤ G.D) (hD_n : (↑n₀ : ℝ) ≤ G.D) (hD100 : 100 ≤ G.D)
    (hD1 : 1 ≤ G.D) (hD6c : G.D ^ 6 ≤ c * G.r) (hhic : hi ≤ c * G.r) (hM1 : 1 ≤ M) (q : ℝ) (hq1 : 1 ≤ q) (ε : ℝ)
    (hε : ε = smallness M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hqε : 1 ≤ q * ε) (L : ℝ) (hs2 : s ≤ L)
    (hL : L = topHeight M hi) (b : ℝ) (hb : b = lowHeight M G.D) (hbq : b = q ^ 20 * G.D ^ 2) (hbbig : 1000000 ≤ b)
    (hbD : G.D ≤ b) (hbD3 : 3 * G.D + 5 ≤ b) (hq50 : q ^ 50 * G.D ^ 6 ≤ s) (hsb : 100 * b ≤ s) (hbL : b ≤ L)
    (hLr : 800 * L ≤ G.r) (hrD : 100000000 * G.D ≤ G.r) (a : ℝ) (hy : ‖y‖ = a) (ha : a = G.a)
    (har : a = G.r - 2 * G.D) (ha10 : 10 ≤ a) (ha0 : 0 < a) (ν : ℂ) (hS : Scales G.r G.D ν M lo hi) (τ : Z2) (e : ℂ)
    (he : e = normal τ) (As : ℝ) (hAL : |As| ≤ G.D) (hAs : As = G.slope y 0 L) (ω : ℝ) (hω : ω = 1 ∨ ω = -1)
    (hbig : (K1 + C6) * ε < ω * (G.slope y 0 s - As)) (hωabs : |ω| = 1) (v₀ : Z2 → ℤ)
    (hv1 : ∀ (x : Z2), |height (normal τ) y (toC x)| ≤ 4 * L → inflow v₀ x = 1)
    (hv2 : AcyclicOn v₀ {x : Z2 | |height (normal τ) y (toC x)| ≤ 4 * L}) (m : ℤ) (hm_def : m = ⌊2 * G.D ^ 2⌋)
    (T : Z2 → ℝ) (hT : T = fun (z : Z2) => Long.cT a y (toC z)) (H : Z2 → ℝ)
    (hH : H = fun (z : Z2) => Long.cH a (toC z)) (Φ : Z2 → ℝ)
    (hΦ : Φ = fun (z : Z2) => G.U z - ((↑(v₀ z) : ℝ) / 4 + (↑m : ℝ)))
    (hsite : ∀ (z : Z2), z ≠ 0 → chart a y (T z) (H z) = toC z) (hne : ∀ (z : Z2), 0 < H z → z ≠ 0)
    (hslab : ∀ (z : Z2), z ≠ 0 → |T z| ≤ L + 10 → b - 10 ≤ H z → H z ≤ L + 10 → |height e y (toC z)| ≤ 4 * L)
    (herr : ∀ (z : Z2),
        z ≠ 0 →
          |T z| ≤ L + 10 →
            b - 10 ≤ H z →
              H z ≤ L + 10 →
                |(↑(v₀ z) : ℝ) / 4 + (↑m : ℝ) - radial G.r (toC z) - (As + ω * K1 * ε) * H z| ≤
                  C4 * ε * H z)
    (hdiff : ∀ (z : Z2),
        z ≠ 0 →
          |T z| ≤ L + 10 →
            b - 10 ≤ H z →
              H z ≤ L + 10 →
                (ω * (G.slope y (T z) (H z) - As) - K1 * ε - C4 * ε) * H z ≤ ω * Φ z ∧
                  ω * Φ z ≤ (ω * (G.slope y (T z) (H z) - As) - K1 * ε + C4 * ε) * H z)
    (hq : q = 100 * M) (hν : ν = y / (a : ℂ)) :
    False := by
  classical
  subst hΦ
  subst hH
  subst hT
  subst hm_def
  subst hAs
  subst he
  subst hν
  subst ha
  subst hb
  subst hL
  subst hε
  subst hq
  subst hC5
  subst hC6
  subst hK1
  subst hC4
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set C6 := C₀ + C4 + 1 with hC6
  set C5 := 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16 with hC5
  set q := 100 * M with hq
  set ε := smallness M with hε
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set ν := y / (a : ℂ) with hν
  set e := normal τ with he
  set As := G.slope y 0 L with hAs
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  set T : Z2 → ℝ := fun z => Long.cT a y (toC z) with hT
  set H : Z2 → ℝ := fun z => Long.cH a (toC z) with hH
  set Φ : Z2 → ℝ := fun z => G.U z - ((v₀ z : ℝ) / 4 + m) with hΦ
  -- one stream function, and the two layers
  obtain ⟨g, hg⟩ := hstream G hD_1 hD6c y hy M lo hi hS hhic
  have hL0 : 0 ≤ L := by linarith
  have htop : ∀ z : Z2, |T z| ≤ L + 4 → L - 4 ≤ H z → H z ≤ L + 4 → ω * Φ z < 0 := by
    intro z h1 h2 h3
    have hz : z ≠ 0 := hne z (by linarith)
    have h4 := (hdiff z hz (by linarith) (by linarith) (by linarith)).2
    have h5 := (hg 0 L (T z) (H z) (by rw [abs_zero]; linarith) (by linarith) le_rfl
      (by rw [sub_zero]; linarith) (by linarith) (by linarith)).1
    rw [← hAs] at h5
    have h6 : ω * (G.slope y (T z) (H z) - As) ≤ C₀ * ε := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, hωabs, one_mul]; exact h5
    have h7 : ω * (G.slope y (T z) (H z) - As) - K1 * ε + C4 * ε < 0 := by
      have h8 := mul_le_mul_of_nonneg_right hK1C hε0.le
      linarith
    exact lt_of_le_of_lt h4 (mul_neg_of_neg_of_pos h7 (by linarith))
  obtain ⟨B0, hB1, hB2⟩ : ∃ B0 : ℤ, (C5 + 1) * b ^ 2 ≤ B0 ∧ (B0 : ℝ) ≤ (C5 + 2) * b ^ 2 := by
    refine ⟨⌈(C5 + 1) * b ^ 2⌉, Int.le_ceil _, ?_⟩
    have h1 := Int.ceil_lt_add_one ((C5 + 1) * b ^ 2)
    have h2 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hB0 : (0 : ℝ) < B0 := by
    have : 0 < (C5 + 1) * b ^ 2 := by
      have : 0 < b := by linarith
      positivity
    linarith
  have hbot : ∀ z : Z2, |T z| ≤ L + 4 → b - 4 ≤ H z → H z ≤ b + 4 → |Φ z| ≤ C5 * b ^ 2 := by
    exact Long.bottom_bound C₀ hC₀ J Cm hCm Cc hCc CQ n₀ hQ C4 K1 C5 hC5 hC4pos hK1C hK1pos G y M hi s hD_K hD_n hD100 ε hε0
      hε1 L hs2 b hbbig hbD hbD3 hsb hLr hrD a hy har ha10 ha0 As hAL ω hωabs v₀ m T H Φ hsite hne herr B0 hB1 hB2 hC4
      hK1 hε hL hb ha hAs hm_def hT hH hΦ
  -- a lattice site near the depth where the slope is too large
  have hs0 : 0 < s := by linarith
  obtain ⟨x, hx⟩ := Long.exists_near (chart a y 0 s)
  have hsa : s ≤ a / 4 := by linarith
  have hxc := Long.coords_near ha10 hy (t := 0) (h := s) (by rw [abs_zero]; linarith) hsa hx
  have hxT : |T x| ≤ 3 := by
    have := hxc.1; rwa [sub_zero] at this
  have hxH : -3 ≤ H x - s ∧ H x - s ≤ 3 := abs_le.1 hxc.2
  have hx0 : x ≠ 0 := hne x (by linarith [hxH.1])
  have hsmall : (C5 + 2) * b ^ 2 < ε * (s / 2) := by
    have h1 : q ^ 49 * G.D ^ 6 ≤ ε * s := by
      calc q ^ 49 * G.D ^ 6 = 1 * (q ^ 49 * G.D ^ 6) := (one_mul _).symm
        _ ≤ (q * ε) * (q ^ 49 * G.D ^ 6) := mul_le_mul_of_nonneg_right hqε (by positivity)
        _ = ε * (q ^ 50 * G.D ^ 6) := by ring
        _ ≤ ε * s := mul_le_mul_of_nonneg_left hq50 hε0.le
    have h2 : (C5 + 2) * b ^ 2 ≤ q ^ 40 * G.D ^ 6 := by
      rw [hbq]
      calc (C5 + 2) * (q ^ 20 * G.D ^ 2) ^ 2 ≤ G.D * (q ^ 20 * G.D ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hD_5 (sq_nonneg _)
        _ = q ^ 40 * G.D ^ 5 := by ring
        _ ≤ q ^ 40 * G.D ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) (by positivity)
    have h3 : 2 * (q ^ 40 * G.D ^ 6) < q ^ 49 * G.D ^ 6 := by
      have h4 : (2 : ℝ) < q ^ 9 := lt_of_lt_of_le (by linarith) (le_self_pow₀ hq1 (by norm_num))
      have h5 : 0 < q ^ 40 * G.D ^ 6 := by positivity
      calc 2 * (q ^ 40 * G.D ^ 6) < q ^ 9 * (q ^ 40 * G.D ^ 6) := mul_lt_mul_of_pos_right h4 h5
        _ = q ^ 49 * G.D ^ 6 := by ring
    linarith
  have hxmain : (B0 : ℝ) < ω * Φ x := by
    have h1 := (hdiff x hx0 (by linarith) (by linarith [hxH.1]) (by linarith [hxH.2])).1
    have h2 := (hg 0 s (T x) (H x) (by rw [abs_zero]; linarith) (by linarith) hs2 (by rw [sub_zero]; linarith)
      (by linarith [hxH.1]) (by linarith [hxH.2])).1
    have h3 : ω * (G.slope y 0 s - As) - C₀ * ε ≤ ω * (G.slope y (T x) (H x) - As) := by
      have h4 : |ω * (G.slope y (T x) (H x) - G.slope y 0 s)| ≤ C₀ * ε := by
        rw [abs_mul, hωabs, one_mul]; exact h2
      have h5 := (abs_le.1 h4).1
      have e1 : ω * (G.slope y (T x) (H x) - As)
          = ω * (G.slope y 0 s - As) + ω * (G.slope y (T x) (H x) - G.slope y 0 s) := by ring
      linarith
    have h4 : ε ≤ ω * (G.slope y (T x) (H x) - As) - K1 * ε - C4 * ε := by
      have e1 : (K1 + C6) * ε = K1 * ε + C₀ * ε + C4 * ε + ε := by rw [hC6]; ring
      linarith
    have h5 : ε * (s / 2) ≤ (ω * (G.slope y (T x) (H x) - As) - K1 * ε - C4 * ε) * H x :=
      mul_le_mul h4 (by linarith [hxH.1]) (by linarith) (le_trans hε0.le h4)
    linarith
  have hxlow : H x < L - 4 := by
    by_contra h
    rw [not_lt] at h
    have := htop x (by linarith) h (by linarith [hxH.2])
    linarith
  exact Long.side_envelope C₀ hC₀ J henv Cm hCm Cc hCc CQ C4 K1 C5 hK1J hK1C G y M hi s hD_K ε hε0 L b hbbig hsb hbL hLr hrD a
    hy har ha10 ha0 τ e As ω hω hωabs v₀ hv1 hv2 m T H Φ hΦ hsite hne hslab hdiff g hg htop B0 hB1 hB2 hB0 hbot x hxT
    hxH hxmain hxlow hC4 hK1 hC5 hε hL hb ha he hAs hm_def hT hH

/-- The comparison at lattice sites, in the coordinates of the chart. -/
theorem Long.lattice_compare
    (c : ℝ) (C₀ : ℝ) (D₁ : ℝ) (hC₀ : 0 < C₀)
    (hstream : ∀ (G : Agg),
        D₁ ≤ G.D →
          G.D ^ 6 ≤ c * G.r →
            ∀ (y : ℂ),
              ‖y‖ = G.a →
                ∀ (M lo hi : ℝ),
                  Scales G.r G.D (y / (↑G.a : ℂ)) M lo hi →
                    hi ≤ c * G.r →
                      ∃ (g : ℝ → ℝ → ℝ),
                        SlopeStream (C₀ * smallness M) (lowHeight M G.D) (topHeight M hi) (G.slope y) g)
    (J : ℝ) (hJ : 0 < J)
    (henv : ∀ (ε b L : ℝ) (A g : ℝ → ℝ → ℝ),
        0 < ε →
          20 ≤ b →
            b ≤ L →
              SlopeStream (C₀ * ε) b L A g →
                ∀ (ω : ℝ),
                  ω = 1 ∨ ω = -1 →
                    ∀ (F : Finset (ℝ × ℝ)),
                      (∀ p ∈ F, |p.1| ≤ L ∧ b ≤ p.2 ∧ p.2 ≤ L ∧ J * ε ≤ ω * (A p.1 p.2 - A 0 L)) →
                        ∀ (c : ℝ),
                          -L ≤ c →
                            c + L / 2 ≤ L → (∀ t ∈ Icc c (c + L / 2), ∃ p ∈ F, |t - p.1| ≤ 10) → False)
    (Cm : ℝ) (hCm : 0 < Cm) (Cc : ℝ) (hCc : 0 < Cc) (CQ : ℝ) (n₀ : ℕ)
    (hQ : ∀ (n : ℕ),
        n₀ ≤ n →
          ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
            IsStackAggregate alignedStack (Pi.single 0 (↑n : ℤ)) A v →
              ∀ (x y : Fin 2 → ℤ),
                v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (↑(v x) : ℝ) / 4 ≤ CQ * zdNorm (x - y) ^ 2)
    (C4 : ℝ) (hC4 : C4 = Cm + 1028 * Cc + 1) (K1 : ℝ) (C6 : ℝ) (hK1 : K1 = max (J + C4) C6) (hC6 : C6 = C₀ + C4 + 1)
    (C5 : ℝ) (hC5 : C5 = 4 * max CQ 0 + 2 * K1 + 2 * C4 + 16) (hC4pos : 0 < C4) (hK1J : J + C4 ≤ K1)
    (hK1C : C₀ + C4 + 1 ≤ K1) (hK1pos : 0 < K1) (G : Agg) (y : ℂ) (M : ℝ) (lo : ℝ) (hi : ℝ) (s : ℝ)
    (hD_1 : D₁ ≤ G.D) (hD_K : K1 ≤ G.D) (hD_5 : C5 + 2 ≤ G.D) (hD_n : (↑n₀ : ℝ) ≤ G.D) (hD100 : 100 ≤ G.D)
    (hD1 : 1 ≤ G.D) (hD6c : G.D ^ 6 ≤ c * G.r) (hhic : hi ≤ c * G.r) (hM1 : 1 ≤ M) (hM0 : 0 < M) (q : ℝ)
    (hq : q = 100 * M) (hq1 : 1 ≤ q) (ε : ℝ) (hε : ε = smallness M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hqε : 1 ≤ q * ε)
    (L : ℝ) (hs2 : s ≤ L) (hL : L = topHeight M hi) (b : ℝ) (hb : b = lowHeight M G.D) (hbq : b = q ^ 20 * G.D ^ 2)
    (hbbig : 1000000 ≤ b) (hbD : G.D ≤ b) (hbD3 : 3 * G.D + 5 ≤ b) (hq50 : q ^ 50 * G.D ^ 6 ≤ s) (hsb : 100 * b ≤ s)
    (hbL : b ≤ L) (hLr : 800 * L ≤ G.r) (hrD : 100000000 * G.D ≤ G.r) (a : ℝ) (hy : ‖y‖ = a) (ha : a = G.a)
    (har : a = G.r - 2 * G.D) (ha10 : 10 ≤ a) (ha0 : 0 < a) (ν : ℂ) (hS : Scales G.r G.D ν M lo hi)
    (hν : ν = y / (↑a : ℂ)) (τ : Z2) (hτ1 : M / 2 ≤ zdNorm τ) (hτ2 : zdNorm τ ≤ 2 * M) (e : ℂ) (he : e = normal τ)
    (As : ℝ) (hAL : |As| ≤ G.D) (hAs : As = G.slope y 0 L) (ω : ℝ) (hω : ω = 1 ∨ ω = -1)
    (hbig : (K1 + C6) * ε < ω * (G.slope y 0 s - As)) (hωabs : |ω| = 1) (σ : ℝ) (hσ : σ = 2 * G.D + As + ω * K1 * ε)
    (v₀ : Z2 → ℤ) (hv1 : ∀ (x : Z2), |height (normal τ) y (toC x)| ≤ 4 * L → inflow v₀ x = 1)
    (hv2 : AcyclicOn v₀ {x : Z2 | |height (normal τ) y (toC x)| ≤ 4 * L})
    (hv3 : ∀ (x : Z2),
        |height (normal τ) y (toC x)| ≤ 4 * L →
          |(↑(v₀ x) : ℝ) / 4 - quad σ (height (normal τ) y (toC x))| ≤
            Cc * (zdNorm τ ^ 10 + zdNorm τ ^ (-(1 / 2) : ℝ) * |height (normal τ) y (toC x)|))
    (m : ℤ) (hm_def : m = ⌊2 * G.D ^ 2⌋) (hm1 : |(↑m : ℝ) - 2 * G.D ^ 2| ≤ 1)
    (hεb : ∀ (h : ℝ), b - 10 ≤ h → 1 ≤ ε * h ∧ M ^ 10 ≤ ε * h)
    (hmodel : ∀ (t h : ℝ),
        |t| ≤ L + 10 →
          b - 10 ≤ h →
            h ≤ L + 10 →
              |height e y (chart a y t h)| ≤ 2 * h ∧
                |quad σ (height e y (chart a y t h)) + 2 * G.D ^ 2 - radial G.r (chart a y t h) -
                      (σ - 2 * G.D) * h| ≤
                  Cm * ε * h) :
    False := by
  classical
  subst hm_def
  subst hσ
  subst hAs
  subst he
  subst hν
  subst ha
  subst hb
  subst hL
  subst hε
  subst hq
  subst hC5
  subst hC6
  subst hK1
  subst hC4
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set C6 := C₀ + C4 + 1 with hC6
  set C5 := 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16 with hC5
  set q := 100 * M with hq
  set ε := smallness M with hε
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set ν := y / (a : ℂ) with hν
  set e := normal τ with he
  set As := G.slope y 0 L with hAs
  set σ := 2 * G.D + As + ω * K1 * ε with hσ
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  -- lattice sites in the chart
  set T : Z2 → ℝ := fun z => Long.cT a y (toC z) with hT
  set H : Z2 → ℝ := fun z => Long.cH a (toC z) with hH
  set Φ : Z2 → ℝ := fun z => G.U z - ((v₀ z : ℝ) / 4 + m) with hΦ
  have hsite : ∀ z : Z2, z ≠ 0 → chart a y (T z) (H z) = toC z := by
    intro z hz
    refine Long.chart_coords ha0 hy ?_
    intro h0
    apply hz
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [toC] at h1 h2
    ext i; fin_cases i <;> simpa
  have hH0 : H 0 = 0 := by
    have : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
    simp [hH, Long.cH, this]
  have hne : ∀ z : Z2, 0 < H z → z ≠ 0 := by
    intro z hz h0
    rw [h0, hH0] at hz; exact lt_irrefl _ hz
  have hslab : ∀ z : Z2, z ≠ 0 → |T z| ≤ L + 10 → b - 10 ≤ H z → H z ≤ L + 10 →
      |height e y (toC z)| ≤ 4 * L := by
    intro z hz h1 h2 h3
    have h4 := (hmodel (T z) (H z) h1 h2 h3).1
    rw [hsite z hz] at h4
    linarith
  have herr : ∀ z : Z2, z ≠ 0 → |T z| ≤ L + 10 → b - 10 ≤ H z → H z ≤ L + 10 →
      |(v₀ z : ℝ) / 4 + m - radial G.r (toC z) - (As + ω * K1 * ε) * H z| ≤ C4 * ε * H z := by
    intro z hz h1 h2 h3
    obtain ⟨h4, h5⟩ := hmodel (T z) (H z) h1 h2 h3
    rw [hsite z hz] at h4 h5
    have h6 := hv3 z (hslab z hz h1 h2 h3)
    set h0 := height e y (toC z) with hh0
    have hHb : 0 ≤ H z := by linarith
    obtain ⟨hε1h, hM10⟩ := hεb (H z) h2
    have hcylerr : Cc * (zdNorm τ ^ 10 + zdNorm τ ^ (-(1 / 2) : ℝ) * |h0|) ≤ 1028 * Cc * ε * H z := by
      have hτpos : 0 < zdNorm τ := by linarith
      have t1 : zdNorm τ ^ 10 ≤ 1024 * (ε * H z) := by
        calc zdNorm τ ^ 10 ≤ (2 * M) ^ 10 := pow_le_pow_left₀ hτpos.le hτ2 _
          _ = 1024 * M ^ 10 := by ring
          _ ≤ 1024 * (ε * H z) := by linarith
      have t2 : zdNorm τ ^ (-(1 / 2) : ℝ) ≤ 2 * ε := by
        have s1 : zdNorm τ ^ (-(1 / 2) : ℝ) ≤ (M / 2) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hτ1 (by norm_num)
        have s2 : (M / 2) ^ (-(1 / 2) : ℝ) = M ^ (-(1 / 2) : ℝ) * 2 ^ (1 / 2 : ℝ) := by
          rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
        have s3 : M ^ (-(1 / 2) : ℝ) ≤ ε := by
          rw [hε, smallness]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        have s4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        have s5 := mul_le_mul s3 s4 (Real.rpow_nonneg (by norm_num) _) hε0.le
        linarith
      have t3 : zdNorm τ ^ (-(1 / 2) : ℝ) * |h0| ≤ 4 * (ε * H z) := by
        have := mul_le_mul t2 h4 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * ε)
        linarith
      have := mul_le_mul_of_nonneg_left (add_le_add t1 t3) hCc.le
      linarith
    have h7 := le_trans h6 hcylerr
    have h8 : σ - 2 * G.D = As + ω * K1 * ε := by rw [hσ]; ring
    rw [h8] at h5
    have e1 : (v₀ z : ℝ) / 4 + m - radial G.r (toC z) - (As + ω * K1 * ε) * H z
        = ((v₀ z : ℝ) / 4 - quad σ h0) + ((m : ℝ) - 2 * G.D ^ 2)
          + (quad σ h0 + 2 * G.D ^ 2 - radial G.r (toC z) - (As + ω * K1 * ε) * H z) := by ring
    rw [e1]
    refine le_trans (abs_add_three _ _ _) ?_
    have e2 : C4 * ε * H z = 1028 * Cc * ε * H z + ε * H z + Cm * ε * H z := by rw [hC4]; ring
    rw [e2]
    linarith [le_trans hm1 hε1h]
  -- the difference at a lattice site
  have hdiff : ∀ z : Z2, z ≠ 0 → |T z| ≤ L + 10 → b - 10 ≤ H z → H z ≤ L + 10 →
      (ω * (G.slope y (T z) (H z) - As) - K1 * ε - C4 * ε) * H z ≤ ω * Φ z ∧
      ω * Φ z ≤ (ω * (G.slope y (T z) (H z) - As) - K1 * ε + C4 * ε) * H z := by
    intro z hz h1 h2 h3
    have h4 := herr z hz h1 h2 h3
    have hH0' : 0 < H z := by linarith
    have hU : G.U z = G.slope y (T z) (H z) * H z + radial G.r (toC z) := by
      have h5 : G.w y (T z) (H z) = G.U z - radial G.r (toC z) := by
        rw [Agg.w, ← ha, hsite z hz, Long.interp_toC]
      rw [Agg.slope, div_mul_cancel₀ _ hH0'.ne', h5]; ring
    set E := (v₀ z : ℝ) / 4 + m - radial G.r (toC z) - (As + ω * K1 * ε) * H z with hE
    have hω2 : ω * ω = 1 := by rcases hω with h | h <;> simp [h]
    have e1 : ω * Φ z = (ω * (G.slope y (T z) (H z) - As) - K1 * ε) * H z - ω * E := by
      have : Φ z = (G.slope y (T z) (H z) - As) * H z - ω * K1 * ε * H z - E := by
        rw [hΦ, hE]; simp only; rw [hU]; ring
      rw [this]
      linear_combination (-(K1 * ε * H z)) * hω2
    have h6 : |ω * E| ≤ C4 * ε * H z := by rw [abs_mul, hωabs, one_mul]; exact h4
    rw [abs_le] at h6
    rw [e1]
    constructor <;> linarith [h6.1, h6.2]
  exact Long.two_layers c C₀ D₁ hC₀ hstream J hJ henv Cm hCm Cc hCc CQ n₀ hQ C4 hC4 K1 C6 hK1 hC6 C5 hC5 hC4pos hK1J hK1C
    hK1pos G y M lo hi s hD_1 hD_K hD_5 hD_n hD100 hD1 hD6c hhic hM1 q hq1 ε hε hε0 hε1 hqε L hs2 hL b hb hbq hbbig
    hbD hbD3 hq50 hsb hbL hLr hrD a hy ha har ha10 ha0 ν hS τ e he As hAL hAs ω hω hbig hωabs v₀ hv1 hv2 m hm_def T hT
    H hH Φ hΦ hsite hne hslab herr hdiff hq hν

/-- At a point of the chart the model quantity is close to a linear function of the depth. -/
theorem Long.chart_model
    (C₀ : ℝ) (hC₀ : 0 < C₀) (J : ℝ) (Cr : ℝ) (Cm : ℝ) (Dm : ℝ) (hCm : 0 < Cm)
    (hm : ∀ (r D : ℝ) (ν : ℂ) (M lo hi : ℝ),
        Dm ≤ D →
          Scales r D ν M lo hi →
            ∀ (e : ℂ),
              ‖e‖ = 1 →
                ‖e + ν‖ ≤ Cr * M / (hi / 8) →
                  ∀ (σ : ℝ),
                    |σ - 2 * D| ≤ 2 * D →
                      ∀ (t h : ℝ),
                        |t| ≤ topHeight M hi + 10 →
                          lowHeight M D - 10 ≤ h →
                            h ≤ topHeight M hi + 10 →
                              |quad σ
                                          (height e ((↑(r - 2 * D) : ℂ) * ν)
                                            (chart (r - 2 * D) ((↑(r - 2 * D) : ℂ) * ν) t h)) +
                                        2 * D ^ 2 -
                                      radial r (chart (r - 2 * D) ((↑(r - 2 * D) : ℂ) * ν) t h) -
                                    (σ - 2 * D) * h| ≤
                                Cm * smallness M * h)
    (Cc : ℝ) (hCc : 0 < Cc) (C4 : ℝ) (K1 : ℝ) (hK1C : C₀ + C4 + 1 ≤ K1) (G : Agg) (y : ℂ) (M : ℝ) (lo : ℝ) (hi : ℝ)
    (hD_m : Dm ≤ G.D) (hD_K : K1 ≤ G.D) (hD_Cm : Cm ≤ G.D) (ε : ℝ) (hε1 : ε ≤ 1) (L : ℝ) (b : ℝ)
    (hbbig : 1000000 ≤ b) (a : ℝ) (har : a = G.r - 2 * G.D) (ν : ℂ) (hS : Scales G.r G.D ν M lo hi)
    (haν : (↑a : ℂ) * ν = y) (τ : Z2) (e : ℂ) (hτν : ‖e + ν‖ ≤ Cr * M / (hi / 8)) (he1 : ‖e‖ = 1) (As : ℝ) (ω : ℝ)
    (σ : ℝ) (hσD : |σ - 2 * G.D| ≤ 2 * G.D)
    (hC4 : C4 = Cm + 1028 * Cc + 1) (hK1 : K1 = max (J + C4) (C₀ + C4 + 1)) (hε : ε = smallness M)
    (hL : L = topHeight M hi) (hb : b = lowHeight M G.D) (ha : a = G.a) (hν : ν = y / (a : ℂ)) (he : e = normal τ)
    (hAs : As = G.slope y 0 L) (hσ : σ = 2 * G.D + As + ω * K1 * ε) :
    ∀ (t h : ℝ),
  |t| ≤ L + 10 →
    b - 10 ≤ h →
      h ≤ L + 10 →
        |height e y (chart a y t h)| ≤ 2 * h ∧
          |quad σ (height e y (chart a y t h)) + 2 * G.D ^ 2 - radial G.r (chart a y t h) -
                (σ - 2 * G.D) * h| ≤
            Cm * ε * h := by
  classical
  subst hσ
  subst hAs
  subst he
  subst hν
  subst ha
  subst hb
  subst hL
  subst hε
  subst hK1
  subst hC4
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set ε := smallness M with hε
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  set a := G.a with ha
  set ν := y / (a : ℂ) with hν
  set e := normal τ with he
  set As := G.slope y 0 L with hAs
  set σ := 2 * G.D + As + ω * K1 * ε with hσ
  intro t h ht hh1 hh2
  have key : ∀ σ' : ℝ, |σ' - 2 * G.D| ≤ 2 * G.D →
      |quad σ' (height e y (chart a y t h)) + 2 * G.D ^ 2 - radial G.r (chart a y t h) - (σ' - 2 * G.D) * h|
        ≤ Cm * ε * h := by
    intro σ' hσ'
    have := hm G.r G.D ν M lo hi hD_m hS e he1 hτν σ' hσ' t h ht hh1 hh2
    rw [← har, haν] at this
    exact this
  refine ⟨?_, key σ hσD⟩
  have k1 := key (2 * G.D) (by rw [sub_self, abs_zero]; linarith)
  have k2 := key (4 * G.D) (by rw [show 4 * G.D - 2 * G.D = 2 * G.D by ring, abs_of_pos (by linarith)])
  set h0 := height e y (chart a y t h) with hh0
  have hh : 0 ≤ h := by linarith
  have h3 : |2 * G.D * (h0 - h)| ≤ 2 * (Cm * ε * h) := by
    have e1 : 2 * G.D * (h0 - h)
        = (quad (4 * G.D) h0 + 2 * G.D ^ 2 - radial G.r (chart a y t h) - (4 * G.D - 2 * G.D) * h)
          - (quad (2 * G.D) h0 + 2 * G.D ^ 2 - radial G.r (chart a y t h) - (2 * G.D - 2 * G.D) * h) := by
      unfold quad; ring
    rw [e1]
    refine le_trans (abs_sub _ _) ?_
    linarith
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * G.D by linarith)] at h3
  have h4 : |h0 - h| ≤ h := by
    have h5 : Cm * ε * h ≤ G.D * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh
      exact le_trans (mul_le_of_le_one_right hCm.le hε1) hD_Cm
    have h6 : 2 * G.D * |h0 - h| ≤ 2 * G.D * h := by linarith
    exact le_of_mul_le_mul_left h6 (by linarith)
  have h7 := abs_sub_abs_le_abs_sub h0 h
  rw [abs_of_nonneg hh] at h7
  linarith

theorem LongInterval_of (hcyl : CylinderLemma) : LongInterval := by
  classical
  intro C c D₀ hC hc haff
  obtain ⟨C₀, D₁, hC₀, hstream⟩ := LongStream_holds C c D₀ hC hc haff
  obtain ⟨J, hJ, henv⟩ := envelopeImpossible_holds C₀ hC₀
  obtain ⟨Cr, cr, Dr, hCr, hcr, hr⟩ := RationalDirection_holds
  obtain ⟨Cm, Dm, hCm, hm⟩ := ModelGeometry_holds Cr hCr
  obtain ⟨Cc, hCc, hcy⟩ := hcyl
  obtain ⟨CQ, n₀, hQ⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  -- the constants, in this order
  set C4 := Cm + 1028 * Cc + 1 with hC4
  set K1 := max (J + C4) (C₀ + C4 + 1) with hK1
  set C6 := C₀ + C4 + 1 with hC6
  set C5 := 4 * (max CQ 0) + 2 * K1 + 2 * C4 + 16 with hC5
  have hC4pos : 0 < C4 := by positivity
  have hK1J : J + C4 ≤ K1 := le_max_left _ _
  have hK1C : C₀ + C4 + 1 ≤ K1 := le_max_right _ _
  have hK1pos : 0 < K1 := by linarith
  have hC5pos : 0 < C5 := by
    have := le_max_right CQ 0
    positivity
  set D₂ := max D₁ (max Dr (max Dm (max K1 (max Cm (max (C5 + 2) (n₀ : ℝ)))))) with hD₂
  refine ⟨K1 + C6, min c 1, D₂, by positivity, lt_min hc one_pos, ?_⟩
  intro G hD hD6 y hy M lo hi hS hhi hAL s hs1 hs2
  have hD_1 : D₁ ≤ G.D := le_trans (le_max_left _ _) hD
  have hD_r : Dr ≤ G.D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD_m : Dm ≤ G.D :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hD
  have hrest : max K1 (max Cm (max (C5 + 2) (n₀ : ℝ))) ≤ G.D :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hD
  have hD_K : K1 ≤ G.D := le_trans (le_max_left _ _) hrest
  have hD_Cm : Cm ≤ G.D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrest
  have hD_5 : C5 + 2 ≤ G.D :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hrest
  have hD_n : (n₀ : ℝ) ≤ G.D :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hrest
  have hD100 := G.hundred_le
  have hD1 : 1 ≤ G.D := by linarith
  have hD0 : 0 < G.D := by linarith
  have hr0 : 0 ≤ G.r := Real.sqrt_nonneg _
  have hD6c : G.D ^ 6 ≤ c * G.r := le_trans hD6 (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0)
  have hD6r : G.D ^ 6 ≤ G.r :=
    le_trans hD6 (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0) (one_mul _).le)
  have hhic : hi ≤ c * G.r := le_trans hhi (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0)
  have hhir : hi ≤ G.r := le_trans hhi (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0) (one_mul _).le)
  -- the numbers of the interval
  have hM1 := hS.one_le
  have hM0 : 0 < M := by linarith
  set q := 100 * M with hq
  have hq100 : (100 : ℝ) ≤ q := by rw [hq]; linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  set ε := smallness M with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hM0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hMε : M ^ (-1 : ℝ) ≤ ε := by
    rw [hε, smallness]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hqε : 1 ≤ q * ε := by
    rw [Real.rpow_neg_one] at hMε
    have h1 : 1 ≤ M * ε := by
      have := mul_le_mul_of_nonneg_left hMε hM0.le
      rwa [mul_inv_cancel₀ hM0.ne'] at this
    have h2 : M * ε ≤ q * ε := mul_le_mul_of_nonneg_right (by rw [hq]; linarith) hε0.le
    linarith
  set L := topHeight M hi with hL
  set b := lowHeight M G.D with hb
  have hbq : b = q ^ 20 * G.D ^ 2 := by rw [hb, lowHeight]
  have hD2 : (10000 : ℝ) ≤ G.D ^ 2 := by nlinarith
  have hq20 : (100 : ℝ) ≤ q ^ 20 := le_trans hq100 (le_self_pow₀ hq1 (by norm_num))
  have hbbig : 1000000 ≤ b := by
    rw [hbq]; calc (1000000 : ℝ) = 100 * 10000 := by norm_num
      _ ≤ q ^ 20 * G.D ^ 2 := mul_le_mul hq20 hD2 (by norm_num) (by positivity)
  have hbD : G.D ≤ b := by
    rw [hbq]
    calc G.D ≤ G.D ^ 2 := le_self_pow₀ hD1 (by norm_num)
      _ ≤ q ^ 20 * G.D ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1)
  have hbD3 : 3 * G.D + 5 ≤ b := by
    have h1 : 4 * G.D ≤ b := by
      rw [hbq]
      calc 4 * G.D ≤ G.D * G.D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
        _ = G.D ^ 2 := by ring
        _ ≤ q ^ 20 * G.D ^ 2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq1)
    linarith
  have hlo0 : 0 ≤ lo := le_trans (by positivity) hS.lo_ge
  have hq50 : q ^ 50 * G.D ^ 6 ≤ s := le_trans (mul_le_mul_of_nonneg_left hS.lo_ge (by positivity)) hs1
  have hsb : 100 * b ≤ s := by
    refine le_trans ?_ hq50
    rw [hbq]
    calc 100 * (q ^ 20 * G.D ^ 2) ≤ q * (q ^ 20 * G.D ^ 2) := mul_le_mul_of_nonneg_right hq100 (by positivity)
      _ = q ^ 21 * G.D ^ 2 := by ring
      _ ≤ q ^ 50 * G.D ^ 6 :=
        mul_le_mul (pow_le_pow_right₀ hq1 (by norm_num)) (pow_le_pow_right₀ hD1 (by norm_num))
          (by positivity) (by positivity)
  have hbL : b ≤ L := by linarith
  have hL6 : 1000000 ≤ L := by linarith
  have hhi0 : 0 ≤ hi := le_trans (mul_nonneg (pow_nonneg hq0.le _) hlo0) hS.long
  have hLr : 800 * L ≤ G.r := by
    have h1 : L ≤ hi / 8 / 100 := by
      rw [hL, topHeight, ← hq]
      have : (100 : ℝ) ≤ q ^ 10 := le_trans hq100 (le_self_pow₀ hq1 (by norm_num))
      gcongr
    linarith
  -- the radius
  have hrD : 100000000 * G.D ≤ G.r := by
    have h1 : (100000000 : ℝ) ≤ G.D ^ 5 := by
      have : (100 : ℝ) ^ 5 ≤ G.D ^ 5 := pow_le_pow_left₀ (by norm_num) hD100 5
      linarith
    calc 100000000 * G.D ≤ G.D ^ 5 * G.D := mul_le_mul_of_nonneg_right h1 hD0.le
      _ = G.D ^ 6 := by ring
      _ ≤ G.r := hD6r
  set a := G.a with ha
  have har : a = G.r - 2 * G.D := rfl
  have ha10 : 10 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have har2 : G.r ≤ 2 * a := by linarith
  have haL : L + 10 ≤ a / 4 := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  -- the direction and the cylinder solution
  set ν := y / (a : ℂ) with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_div, hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, div_self ha0.ne']
  have haν : (a : ℂ) * ν = y := by rw [hν]; field_simp
  obtain ⟨τ, hτ, hτ1, hτ2, hτν, -⟩ := hr G.r G.D ν M lo hi hD_r hS
  set e := normal τ with he
  have hτ0 : 0 < ‖toC τ‖ := by rw [← Long.zdNorm_eq_norm]; linarith
  have he1 : ‖e‖ = 1 := by
    rw [he, normal, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hτ0, div_self hτ0.ne']
  by_contra hcon
  rw [not_le] at hcon
  set As := G.slope y 0 L with hAs
  obtain ⟨ω, hω, hbig⟩ : ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧ (K1 + C6) * ε < ω * (G.slope y 0 s - As) := by
    rcases abs_cases (G.slope y 0 s - As) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← h1]; exact hcon⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← h1]; exact hcon⟩
  have hωabs : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  set σ := 2 * G.D + As + ω * K1 * ε with hσ
  have hσD : |σ - 2 * G.D| ≤ 2 * G.D := by
    have h1 : σ - 2 * G.D = As + ω * K1 * ε := by rw [hσ]; ring
    have h2 : |ω * K1 * ε| ≤ G.D := by
      rw [abs_mul, abs_mul, hωabs, one_mul, abs_of_pos hK1pos, abs_of_pos hε0]
      exact le_trans (mul_le_of_le_one_right hK1pos.le hε1) hD_K
    rw [h1]
    have := abs_add_le As (ω * K1 * ε)
    linarith
  obtain ⟨v₀, hv1, hv2, hv3⟩ := hcy τ hτ y σ (4 * L) (by linarith)
  set m : ℤ := ⌊2 * G.D ^ 2⌋ with hm_def
  have hm1 : |(m : ℝ) - 2 * G.D ^ 2| ≤ 1 := by
    have h1 := Int.floor_le (2 * G.D ^ 2)
    have h2 := Int.lt_floor_add_one (2 * G.D ^ 2)
    rw [hm_def, abs_le]; constructor <;> linarith
  -- the model quantity at a point of the chart
  have hεb : ∀ h : ℝ, b - 10 ≤ h → 1 ≤ ε * h ∧ M ^ 10 ≤ ε * h := by
    intro h hh
    have h1 : q ^ 20 ≤ h := by
      have h2 : 2 * q ^ 20 ≤ b := by
        rw [hbq, mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (10 : ℝ) ≤ q ^ 20 := by linarith
      linarith
    have h4 : q ^ 19 ≤ ε * h := by
      calc q ^ 19 = 1 * q ^ 19 := (one_mul _).symm
        _ ≤ (q * ε) * q ^ 19 := mul_le_mul_of_nonneg_right hqε (by positivity)
        _ = ε * q ^ 20 := by ring
        _ ≤ ε * h := mul_le_mul_of_nonneg_left h1 hε0.le
    refine ⟨le_trans (one_le_pow₀ hq1) h4, le_trans ?_ h4⟩
    calc M ^ 10 ≤ q ^ 10 := pow_le_pow_left₀ hM0.le (by rw [hq]; linarith) _
      _ ≤ q ^ 19 := pow_le_pow_right₀ hq1 (by norm_num)
  have hmodel : ∀ t h : ℝ, |t| ≤ L + 10 → b - 10 ≤ h → h ≤ L + 10 →
      |height e y (chart a y t h)| ≤ 2 * h ∧
      |quad σ (height e y (chart a y t h)) + 2 * G.D ^ 2 - radial G.r (chart a y t h) - (σ - 2 * G.D) * h|
        ≤ Cm * ε * h := by
    exact Long.chart_model C₀ hC₀ J Cr Cm Dm hCm hm Cc hCc C4 K1 hK1C G y M lo hi hD_m hD_K hD_Cm ε hε1 L b hbbig a har ν hS
      haν τ e hτν he1 As ω σ hσD hC4 hK1 hε hL hb ha hν he hAs hσ
  exact Long.lattice_compare c C₀ D₁ hC₀ hstream J hJ henv Cm hCm Cc hCc CQ n₀ hQ C4 hC4 K1 C6 hK1 hC6 C5 hC5 hC4pos hK1J hK1C
    hK1pos G y M lo hi s hD_1 hD_K hD_5 hD_n hD100 hD1 hD6c hhic hM1 hM0 q hq hq1 ε hε hε0 hε1 hqε L hs2 hL b hb hbq
    hbbig hbD hbD3 hq50 hsb hbL hLr hrD a hy ha har ha10 ha0 ν hS hν τ hτ1 hτ2 e he As hAL hAs ω hω hbig hωabs σ hσ v₀
    hv1 hv2 hv3 m hm_def hm1 hεb hmodel

end AlignedRotor

/- Axiom check. -/
