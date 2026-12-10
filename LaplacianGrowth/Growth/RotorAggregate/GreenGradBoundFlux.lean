import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LaplacianGrowth.Growth.RotorAggregate.GreenGradient
import LaplacianGrowth.Walk.StrongMarkov
import LaplacianGrowth.Potential.FirstDifferences

/-!
# The plane L, the strong Markov property at τ_L, the flux through L, reaching L before leaving A (RR 322-345)

The first sections of `GreenGradBound`, moved unchanged; `LaplacianGrowth.Growth.RotorAggregate.GreenGradBound` imports this module.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.RotorAggregate

variable {d : ℕ}

/-! ### The plane `L` and the walk (RR 322-325) -/

/-- The plane `L = {v : e·(v - x) = m}` (RR 323) for the direction `e = σ 𝐞_i`, that is `{v : σ (v_i - x_i) = m}`. -/
def dirPlane (x : Fin d → ℤ) (i : Fin d) (σ : ℤ) (m : ℕ) : Set (Fin d → ℤ) := {v | σ * (v i - x i) = m}

/-- The coordinate `e·(X_j - x)` of the walk changes by at most one at each step (RR 323-324). -/
theorem walk_coord_step (hd : 1 ≤ d) (x : Fin d → ℤ) (ω : ℕ → ℝ) (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (j : ℕ) :
    σ * ((zd d).walkPath x ω (j + 1) i - x i) ≤ σ * ((zd d).walkPath x ω j i - x i) + 1 := by
  rw [BallExit.walkPath_succ_zd hd]
  set y := (zd d).walkPath x ω j
  have key : ∀ t : ℤ, (t = 0 ∨ t = 1 ∨ t = -1) → σ * (y i + t - x i) ≤ σ * (y i - x i) + 1 := by
    rintro t (rfl | rfl | rfl) <;> rcases hσ with rfl | rfl <;> omega
  obtain ⟨i', h | h⟩ := BallExit.head_cases y (BallExit.idx hd (ω j)) <;> rw [h]
  · have e : (y + Pi.single i' (1 : ℤ) : Fin d → ℤ) i = y i + (Pi.single i' (1 : ℤ) : Fin d → ℤ) i := rfl
    rw [e]
    refine key _ ?_
    by_cases hii : i = i'
    · subst hii; simp
    · simp [hii]
  · have e : (y - Pi.single i' (1 : ℤ) : Fin d → ℤ) i = y i + -(Pi.single i' (1 : ℤ) : Fin d → ℤ) i := by
      rw [Pi.sub_apply, sub_eq_add_neg]
    rw [e]
    refine key _ ?_
    by_cases hii : i = i'
    · subst hii; simp
    · simp [hii]

/-- All visits to a site `w` with `e·(w - x) ≥ m` occur at or after the hitting time `τ_L` of the plane `L`, since the
coordinate `e·(X_j - x)` starts at `0` and changes by at most one at each step (RR 323-325). -/
theorem hitTime_dirPlane_le (hd : 1 ≤ d) (x : Fin d → ℤ) (ω : ℕ → ℝ) (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (m n : ℕ) (hn : (m : ℤ) ≤ σ * ((zd d).walkPath x ω n i - x i)) :
    Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) ≤ n := by
  suffices h : ∀ n, (m : ℤ) ≤ σ * ((zd d).walkPath x ω n i - x i) →
      ∃ j ≤ n, σ * ((zd d).walkPath x ω j i - x i) = m by
    obtain ⟨j, hj, hjm⟩ := h n hn
    exact (Digraph.hitT_le_of_mem _ _ j hjm).trans (by exact_mod_cast hj)
  intro n
  induction n with
  | zero =>
    intro h0
    refine ⟨0, le_rfl, ?_⟩
    have e : (zd d).walkPath x ω 0 = x := rfl
    rw [e, sub_self, mul_zero] at h0 ⊢
    omega
  | succ n ih =>
    intro h1
    by_cases hc : (m : ℤ) ≤ σ * ((zd d).walkPath x ω n i - x i)
    · obtain ⟨j, hj, hjm⟩ := ih hc
      exact ⟨j, by omega, hjm⟩
    · refine ⟨n + 1, le_rfl, ?_⟩
      have := walk_coord_step hd x ω i hσ n
      omega

/-- After a time `k < τ_S`, the hitting time of `S` by the path shifted by `k` is `τ_S - k`. -/
theorem lt_hitTime_shift_iff {V : Type*} (S : Set V) (p : ℕ → V) {k : ℕ} (hk : (k : ℕ∞) < Digraph.hitTime S p)
    (n : ℕ) :
    ((k + n : ℕ) : ℕ∞) < Digraph.hitTime S p ↔ (n : ℕ∞) < Digraph.hitTime S (fun j => p (k + j)) := by
  rw [lt_hitTime_iff, lt_hitTime_iff]
  rw [lt_hitTime_iff] at hk
  constructor
  · intro h j hj
    exact h (k + j) (by omega)
  · intro h j hj
    by_cases hjk : j ≤ k
    · exact hk j hjk
    · have h2 := h (j - k) (by omega)
      rwa [show k + (j - k) = j by omega] at h2

/-! ### The killed Green function as an expected number of visits (`eq:thegreenkernel`) -/

/-- The number of visits of the path `p` to `w` before `τ_{A^c}`, `∑_{n ≥ 0} 1{p_n = w, n < τ_{A^c}}`, the sum in
`eq:thegreenkernel` (`𝒢_A(y, w) = (2d)⁻¹ E_y[killedVisits A w X]`). -/
noncomputable def killedVisits (A : Set (Fin d → ℤ)) (w : Fin d → ℤ) (p : ℕ → Fin d → ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, {q : ℕ → Fin d → ℤ | q n = w ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q}.indicator 1 p

theorem measurable_killedVisits (A : Set (Fin d → ℤ)) (w : Fin d → ℤ) : Measurable (killedVisits A w) :=
  Measurable.tsum fun n => measurable_one.indicator (measurableSet_visitEvent A w n)

/-- `𝒢_A(y, w) = (2d)⁻¹ E_y[∑_n 1{X_n = w, n < τ_{A^c}}]` (`eq:thegreenkernel`). -/
theorem killedGreen_eq_lintegral_killedVisits (A : Set (Fin d → ℤ)) (y w : Fin d → ℤ) :
    zdKilledGreen d A y w =
      (2 * d : ℝ≥0∞)⁻¹ * ∫⁻ ω, killedVisits A w ((zd d).walkPath y ω) ∂driverLaw := by
  rw [KilledGreen.zdKilledGreen_eq_tsum]
  congr 1
  unfold killedVisits
  rw [lintegral_tsum (f := fun n ω =>
      {q : ℕ → Fin d → ℤ | q n = w ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q}.indicator 1 ((zd d).walkPath y ω))
    fun n => ((measurable_one.indicator (measurableSet_visitEvent A w n)).comp
      (Digraph.measurable_walkPath (zd d) y)).aemeasurable]
  refine tsum_congr fun n => ?_
  unfold KilledGreen.kP
  rw [← lintegral_indicator_one (KilledGreen.measurableSet_kP A n y w)]
  rfl

/-! ### The strong Markov property at `τ_L` (RR 325-327) -/

/-- The event `{τ_L < τ_{A^c}}` of paths: the path reaches the plane `L` before leaving `A`. It is decided by the path
up to `τ_L`. -/
theorem planeEvent_decided (x : Fin d → ℤ) (i : Fin d) (σ : ℤ) (m : ℕ) (A : Set (Fin d → ℤ)) :
    ∀ (p p' : ℕ → Fin d → ℤ) (k : ℕ), Digraph.hitTime (dirPlane x i σ m) p = k → (∀ j ≤ k, p j = p' j) →
      p ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime (dirPlane x i σ m) q < Digraph.hitTime Aᶜ q} →
      p' ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime (dirPlane x i σ m) q < Digraph.hitTime Aᶜ q} := by
  intro p p' k hk hpp' hp
  have hk' := Digraph.isPathStoppingTimeENat_hitTime (dirPlane x i σ m) p p' k hk hpp'
  simp only [Set.mem_setOf_eq] at hp ⊢
  rw [hk] at hp
  rw [hk', lt_hitTime_iff]
  rw [lt_hitTime_iff] at hp
  intro j hj
  rw [← hpp' j hj]
  exact hp j hj

/-- The pathwise identity behind RR 323-327: if `e·(w - x) ≥ m`, every visit to `w` occurs at or after `τ_L`, so the
visits to `w` before `τ_{A^c}` are those of the path after `τ_L`, on the event `{τ_L < τ_{A^c}}`, and there are none off
this event. -/
theorem killedVisits_eq_indicator (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (m : ℕ) (w : Fin d → ℤ) (hw : (m : ℤ) ≤ σ * (w i - x i)) (ω : ℕ → ℝ) :
    killedVisits A w ((zd d).walkPath x ω) =
      {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | Digraph.hitTime (dirPlane x i σ m) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) < ⊤}.indicator
        (fun ω => killedVisits A w (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω)).toNat + n))) ω := by
  set p := (zd d).walkPath x ω with hp
  set T := Digraph.hitTime (dirPlane x i σ m) p with hT
  have hvisit : ∀ n, p n = w → T ≤ n := fun n hn =>
    hitTime_dirPlane_le hd x ω i hσ m n (by rw [← hp, hn]; exact hw)
  by_cases hS : T < Digraph.hitTime Aᶜ p ∧ T < ⊤
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (zd d).walkPath x ω ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime (dirPlane x i σ m) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) < ⊤} from hS)]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hS.2.ne
    have hkT : T.toNat = k := by rw [← hk, ENat.toNat_coe]
    have hkA : (k : ℕ∞) < Digraph.hitTime Aᶜ p := hk ▸ hS.1
    show killedVisits A w p = killedVisits A w (fun n => p (T.toNat + n))
    rw [hkT]
    unfold killedVisits
    -- the terms before `τ_L = k` vanish, so the sum starts at `k`
    rw [← (add_right_injective k).tsum_eq (f := fun n =>
      {q : ℕ → Fin d → ℤ | q n = w ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q}.indicator 1 p)]
    · refine tsum_congr fun n => ?_
      simp only [Set.indicator_apply, Set.mem_setOf_eq, lt_hitTime_shift_iff Aᶜ p hkA n, Pi.one_apply]
    · intro n hn
      have hn' : p n = w := by
        by_contra h
        exact hn (Set.indicator_of_notMem (fun h' => h h'.1) _)
      have h1 : (k : ℕ∞) ≤ n := hk ▸ hvisit n hn'
      have h2 : k ≤ n := by exact_mod_cast h1
      exact ⟨n - k, by simp only; omega⟩
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (zd d).walkPath x ω ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime (dirPlane x i σ m) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) < ⊤} from hS)]
    unfold killedVisits
    refine ENNReal.tsum_eq_zero.2 fun n => Set.indicator_of_notMem ?_ _
    rintro ⟨hn, hlt⟩
    exact hS ⟨lt_of_le_of_lt (hvisit n hn) hlt, lt_of_le_of_lt (hvisit n hn) (ENat.coe_lt_top n)⟩

/-- The strong Markov property at time `τ_L` (RR 325-327): for `w` with `e·(w - x) ≥ m` (in particular
`w ∈ {v, v + e}` with `v ∈ L`), `𝒢_A(x, w)` is the expectation of `𝒢_A(X_{τ_L}, w)` restricted to the event
`{τ_L < τ_{∂A}}`. -/
theorem killedGreen_eq_setLIntegral (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (i : Fin d) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (m : ℕ) (w : Fin d → ℤ) (hw : (m : ℤ) ≤ σ * (w i - x i)) :
    zdKilledGreen d A x w =
      ∫⁻ ω in {ω | Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath x ω)},
        zdKilledGreen d A ((zd d).walkPath x ω
          (Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω)).toNat) w ∂driverLaw := by
  set L := dirPlane x i σ m with hL
  set E := {q : ℕ → Fin d → ℤ | Digraph.hitTime L q < Digraph.hitTime Aᶜ q} with hE
  have hT := Digraph.isPathStoppingTimeENat_hitTime (V := Fin d → ℤ) L
  have hEd := planeEvent_decided x i σ m A
  have hSm := (zd d).walkSM_measurableSet_stopFinite x hT E hEd
  have hSeq : {ω | (zd d).walkPath x ω ∈ E ∧ Digraph.hitTime L ((zd d).walkPath x ω) < ⊤} =
      {ω | Digraph.hitTime L ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, hE]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le h le_top⟩⟩
  have hinv : (2 * d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d ≠ 0)))
  rw [killedGreen_eq_lintegral_killedVisits,
    lintegral_congr fun ω => killedVisits_eq_indicator hd A x i hσ m w hw ω, lintegral_indicator hSm,
    (zd d).lintegral_strongMarkov x hT E hEd _ (measurable_killedVisits A w), ← lintegral_const_mul' _ _ hinv,
    hSeq]
  exact lintegral_congr fun ω => (killedGreen_eq_lintegral_killedVisits A _ w).symm

/-! ### The flux through `L` (RR 327-336) -/

/-- On `{τ_L < τ_{∂A}}` the walk is in `A` at time `τ_L` (RR 327). -/
theorem walk_stop_mem (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (L : Set (Fin d → ℤ)) (ω : ℕ → ℝ)
    (h : Digraph.hitTime L ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)) :
    (zd d).walkPath x ω (Digraph.hitTime L ((zd d).walkPath x ω)).toNat ∈ A := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (lt_of_lt_of_le h le_top).ne
  rw [← hk, ENat.toNat_coe]
  rw [← hk, lt_hitTime_iff] at h
  exact not_not.1 (h k le_rfl)

/-- `eq:green-plane-flux` for the plane `L` and the direction `e = σ 𝐞_i` (RR 328-330): for `y ∈ A`,
`∑_{v ∈ L} |𝒢_A(y, v) - 𝒢_A(y, v + e)| ≤ 1`. For `e = 𝐞_i` this is `killedGreen_plane_flux` with `k = x_i + m`, and for
`e = -𝐞_i` it is `killedGreen_plane_flux_sub` with `k = x_i - m`. -/
theorem killedGreen_dirPlane_flux (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x y : Fin d → ℤ)
    (hy : y ∈ A) (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (m : ℕ) :
    ∑ᶠ v ∈ dirPlane x i σ m,
        |(zdKilledGreen d A y v).toReal - (zdKilledGreen d A y (v + Pi.single i σ)).toReal| ≤ 1 := by
  rcases hσ with rfl | rfl
  · have hL : dirPlane x i 1 m = {v : Fin d → ℤ | v i = x i + m} := by
      ext v
      simp only [dirPlane, Set.mem_setOf_eq]
      omega
    rw [hL]
    exact killedGreen_plane_flux i (x i + m) hd A hA y hy
  · have hL : dirPlane x i (-1) m = {v : Fin d → ℤ | v i = x i - m} := by
      ext v
      simp only [dirPlane, Set.mem_setOf_eq]
      omega
    have he : ∀ v : Fin d → ℤ, v + Pi.single i (-1 : ℤ) = v - Pi.single i 1 := fun v => by
      rw [Pi.single_neg, ← sub_eq_add_neg]
    rw [hL]
    simp only [he]
    exact killedGreen_plane_flux_sub i (x i - m) hd A hA y hy

/-- For finite `a, b ∈ [0, ∞]`, `|a - b| = (a - b) + (b - a)`, with the truncated subtraction of `[0, ∞]`. -/
theorem ofReal_abs_toReal_sub {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ENNReal.ofReal |a.toReal - b.toReal| = (a - b) + (b - a) := by
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hb h)), ← ENNReal.toReal_sub_of_le h hb,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
  · rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha h)),
      ← ENNReal.toReal_sub_of_le h ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]

/-- Subtracting two identities `a = E[α; S]`, `b = E[β; S]` with `α, β` finite (RR 331-336):
`|a - b| ≤ E[|α - β|; S]`. -/
theorem ofReal_abs_sub_setLIntegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω)
    {α β : Ω → ℝ≥0∞} (hα : Measurable α) (hβ : Measurable β) (hα' : ∀ ω, α ω ≠ ⊤) (hβ' : ∀ ω, β ω ≠ ⊤)
    (ha : ∫⁻ ω in S, α ω ∂μ ≠ ⊤) (hb : ∫⁻ ω in S, β ω ∂μ ≠ ⊤) :
    ENNReal.ofReal |(∫⁻ ω in S, α ω ∂μ).toReal - (∫⁻ ω in S, β ω ∂μ).toReal| ≤
      ∫⁻ ω in S, ENNReal.ofReal |(α ω).toReal - (β ω).toReal| ∂μ := by
  rw [ofReal_abs_toReal_sub ha hb]
  calc (∫⁻ ω in S, α ω ∂μ) - (∫⁻ ω in S, β ω ∂μ) + ((∫⁻ ω in S, β ω ∂μ) - ∫⁻ ω in S, α ω ∂μ)
      ≤ (∫⁻ ω in S, (α ω - β ω) ∂μ) + ∫⁻ ω in S, (β ω - α ω) ∂μ :=
        add_le_add (lintegral_sub_le β α hβ) (lintegral_sub_le α β hα)
    _ ≤ ∫⁻ ω in S, ((α ω - β ω) + (β ω - α ω)) ∂μ := le_lintegral_add _ _
    _ = ∫⁻ ω in S, ENNReal.ofReal |(α ω).toReal - (β ω).toReal| ∂μ :=
        lintegral_congr fun ω => (ofReal_abs_toReal_sub (hα' ω) (hβ' ω)).symm

/-- RR 322-336: `∑_{v ∈ L} |𝒢_A(x, v) - 𝒢_A(x, v + e)| ≤ P_x{τ_L < τ_{∂A}}`. By the strong Markov property at `τ_L`
(`killedGreen_eq_setLIntegral`), for `w ∈ {v, v + e}` the value `𝒢_A(x, w)` is the expectation of `𝒢_A(X_{τ_L}, w)` on
`{τ_L < τ_{∂A}}`, on which `X_{τ_L} ∈ A` (`walk_stop_mem`); subtracting the identities for `v` and `v + e` and using
`eq:green-plane-flux` with `y = X_{τ_L}` (`killedGreen_dirPlane_flux`) gives the bound. The sums over `L` have finitely
many nonzero terms, at the sites `v` with `v ∈ A` or `v + e ∈ A`. -/
theorem killedGreen_dirPlane_le_prob (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) (x : Fin d → ℤ)
    (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (m : ℕ) :
    ∑ᶠ v ∈ dirPlane x i σ m,
        |(zdKilledGreen d A x v).toReal - (zdKilledGreen d A x (v + Pi.single i σ)).toReal| ≤
      (driverLaw {ω | Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}).toReal := by
  classical
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set L := dirPlane x i σ m with hL
  set e : Fin d → ℤ := Pi.single i σ with he
  set S := {ω | Digraph.hitTime L ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} with hS
  set XT : (ℕ → ℝ) → (Fin d → ℤ) := fun ω =>
    (zd d).walkPath x ω (Digraph.hitTime L ((zd d).walkPath x ω)).toNat with hXT
  have hXTm : Measurable XT :=
    (zd d).walkSM_measurable_stopped x (Digraph.isPathStoppingTimeENat_hitTime L) 0
  set φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun y v =>
    |(zdKilledGreen d A y v).toReal - (zdKilledGreen d A y (v + e)).toReal| with hφ
  -- the sites `v ∈ L` with `v ∈ A` or `v + e ∈ A` carry all the nonzero terms
  set F : Finset (Fin d → ℤ) := (hA.toFinset ∪ hA.toFinset.image (fun a => a - e)).filter (· ∈ L) with hF
  have hsum : ∀ y, ∑ᶠ v ∈ L, φ y v = ∑ v ∈ F, φ y v := by
    intro y
    refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · rintro v ⟨hvL, hv⟩
      rw [Finset.mem_coe, hF, Finset.mem_filter]
      refine ⟨?_, hvL⟩
      by_contra hvF
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_image, not_or, not_exists,
        not_and] at hvF
      have h1 : v + e ∉ A := fun h => hvF.2 (v + e) h (add_sub_cancel_right v e)
      apply hv
      simp only [hφ, KilledGreenFacts.killedGreen_of_not_mem_right A y v hvF.1,
        KilledGreenFacts.killedGreen_of_not_mem_right A y _ h1, ENNReal.toReal_zero, sub_zero, abs_zero]
    · intro v hv
      exact (Finset.mem_filter.1 hv).2
  -- `v` and `v + e` lie at or beyond `L`, seen from `x` in the direction `e`
  have hmv : ∀ v ∈ L, (m : ℤ) ≤ σ * (v i - x i) := fun v hv => le_of_eq (Eq.symm hv)
  have hmve : ∀ v ∈ L, (m : ℤ) ≤ σ * ((v + e) i - x i) := fun v hv => by
    have hv' : σ * (v i - x i) = m := hv
    have h1 : (v + e) i = v i + σ := by simp [he]
    rw [h1]
    rcases hσ with rfl | rfl <;> omega
  have hmeasG : ∀ w, Measurable fun ω => zdKilledGreen d A (XT ω) w := fun w =>
    (measurable_of_countable (fun y => zdKilledGreen d A y w)).comp hXTm
  have hfin : ∀ y w, zdKilledGreen d A y w ≠ ⊤ := fun y w => (KilledGreen.killedGreen_lt_top hd A hA y w).ne
  -- each term: `|𝒢_A(x, v) - 𝒢_A(x, v + e)| ≤ E_x[|𝒢_A(X_{τ_L}, v) - 𝒢_A(X_{τ_L}, v + e)|; τ_L < τ_{∂A}]`
  have hterm : ∀ v ∈ F, ENNReal.ofReal (φ x v) ≤ ∫⁻ ω in S, ENNReal.ofReal (φ (XT ω) v) ∂driverLaw := by
    intro v hv
    have hvL : v ∈ L := (Finset.mem_filter.1 hv).2
    have h1 := killedGreen_eq_setLIntegral hd A x i hσ m v (hmv v hvL)
    have h2 := killedGreen_eq_setLIntegral hd A x i hσ m (v + e) (hmve v hvL)
    have h1' : ∫⁻ ω in S, zdKilledGreen d A (XT ω) v ∂driverLaw ≠ ⊤ := h1 ▸ hfin x v
    have h2' : ∫⁻ ω in S, zdKilledGreen d A (XT ω) (v + e) ∂driverLaw ≠ ⊤ := h2 ▸ hfin x (v + e)
    have key := ofReal_abs_sub_setLIntegral_le driverLaw S (hmeasG v) (hmeasG (v + e)) (fun ω => hfin _ _)
      (fun ω => hfin _ _) h1' h2'
    rw [← h1, ← h2] at key
    exact key
  -- on `{τ_L < τ_{∂A}}`, `X_{τ_L} ∈ A` and `eq:green-plane-flux` bounds the flux from `X_{τ_L}` by `1`
  have hbound : ∀ ω ∈ S, ∑ v ∈ F, ENNReal.ofReal (φ (XT ω) v) ≤ 1 := by
    intro ω hω
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => abs_nonneg _), ← hsum, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (killedGreen_dirPlane_flux hd A hA x (XT ω) (walk_stop_mem A x L ω hω) i hσ m)
  have hmeasφ : ∀ v, Measurable fun ω => ENNReal.ofReal (φ (XT ω) v) := fun v =>
    (measurable_of_countable (fun y => ENNReal.ofReal (φ y v))).comp hXTm
  have hmain : ENNReal.ofReal (∑ᶠ v ∈ L, φ x v) ≤ driverLaw S := by
    calc ENNReal.ofReal (∑ᶠ v ∈ L, φ x v) = ∑ v ∈ F, ENNReal.ofReal (φ x v) := by
          rw [hsum x, ENNReal.ofReal_sum_of_nonneg (fun v _ => abs_nonneg _)]
      _ ≤ ∑ v ∈ F, ∫⁻ ω in S, ENNReal.ofReal (φ (XT ω) v) ∂driverLaw := Finset.sum_le_sum hterm
      _ = ∫⁻ ω in S, ∑ v ∈ F, ENNReal.ofReal (φ (XT ω) v) ∂driverLaw :=
          (lintegral_finsetSum F fun v _ => hmeasφ v).symm
      _ ≤ ∫⁻ _ω in S, 1 ∂driverLaw := setLIntegral_mono measurable_const hbound
      _ = driverLaw S := setLIntegral_one S
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hmain

/-! ### The probability of reaching `L` before leaving `A` (RR 338-345) -/

/-- RR 338-345: for `m ≥ 1`, `P_x{τ_L < τ_{∂A}} ≤ ds(m + 1)/m² ≤ 2ds/m`. With a unit vector `b` with `b·x = |x|`
(`b = 𝐞_1` if `x = 0`), `A` lies in the half-space `{y : b·(y - x) ≤ s - 1}`; the plane `L` is at distance at least `m`
from `x`, so on `{τ_L < τ_{∂A}}` the walk leaves `𝔹^∙(x, m)` by the time it leaves this half-space, and `l.slicedball`
(library `PolynomialGrowth.slicedball`), applied to the walk translated to start at the origin, with ball radius `m` and
half-space `{y : b·y ≤ s - 1}`, bounds the probability. -/
theorem prob_dirPlane_before_exit_le (hd : 1 ≤ d) {R : ℝ} (A : Set (Fin d → ℤ)) (hAR : A ⊆ zdBall d R)
    (x : Fin d → ℤ) (hx : x ∈ A) (i : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {m : ℕ} (hm : 1 ≤ m) :
    (driverLaw {ω | Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}).toReal ≤ 2 * d * (1 + R - zdNorm x) / m := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set s := 1 + R - zdNorm x with hs
  have hxR : zdNorm x < R := hAR hx
  -- a unit vector `b` with `b·x = |x|` (`b = 𝐞_1` if `x = 0`), RR 338-339
  obtain ⟨b, hb1, hbx⟩ : ∃ b : EucSpace d, ‖b‖ = 1 ∧ inner ℝ b (zdToEuc d x) = zdNorm x := by
    by_cases h0 : zdToEuc d x = 0
    · refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, ?_⟩
      rw [h0, inner_zero_right, ← PolynomialGrowth.norm_zdToEuc, h0, norm_zero]
    · have hn : ‖zdToEuc d x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨(‖zdToEuc d x‖)⁻¹ • zdToEuc d x, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← PolynomialGrowth.norm_zdToEuc]
        field_simp
  -- `A` lies in the half-space `{y : b·(y - x) ≤ s - 1}` (RR 339-340)
  have hAH : ∀ y ∈ A, inner ℝ b (zdToEuc d (y - x)) ≤ s - 1 := by
    intro y hy
    rw [PolynomialGrowth.zdToEuc_sub, inner_sub_right, hbx]
    have h1 := real_inner_le_norm b (zdToEuc d y)
    rw [hb1, one_mul, PolynomialGrowth.norm_zdToEuc] at h1
    have hyR : zdNorm y < R := hAR hy
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : 0 ≤ s - 1 := by linarith
  have hsb := PolynomialGrowth.slicedball hd hm0 hs1 hb1
  -- on `{τ_L < τ_{∂A}}` the walk leaves `𝔹^∙(x, m)` by the time it leaves the half-space (RR 340-342)
  have hsub : {ω | Digraph.hitTime (dirPlane x i σ m) ((zd d).walkPath x ω) <
      Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} ⊆
      {ω | Digraph.hitTime (zdBall d m)ᶜ ((zd d).walkPath 0 ω) ≤
        Digraph.hitTime (PolynomialGrowth.Hout d b (s - 1)) ((zd d).walkPath 0 ω)} := by
    intro ω hω
    have hp : (zd d).walkPath x ω = fun n => x + (zd d).walkPath 0 ω n :=
      funext (PolynomialGrowth.walkPath_start_add hd x ω)
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hp] at hω
    rw [← PolynomialGrowth.hitTime_add_left x (zdBallAt d x m)ᶜ (zdBall d m)ᶜ
        (fun y => by simp [zdBallAt, zdBall]),
      ← PolynomialGrowth.hitTime_add_left x {z | ¬ inner ℝ b (zdToEuc d (z - x)) ≤ s - 1}
        (PolynomialGrowth.Hout d b (s - 1)) (fun y => by simp [PolynomialGrowth.Hout])]
    calc Digraph.hitTime (zdBallAt d x m)ᶜ (fun n => x + (zd d).walkPath 0 ω n)
        ≤ Digraph.hitTime (dirPlane x i σ m) (fun n => x + (zd d).walkPath 0 ω n) :=
          FiniteVolume.hitTime_mono ?_ _
      _ ≤ Digraph.hitTime Aᶜ (fun n => x + (zd d).walkPath 0 ω n) := hω.le
      _ ≤ _ := FiniteVolume.hitTime_mono ?_ _
    · -- the plane `L` is at distance at least `m` from `x`
      intro v hv
      have hv' : σ * (v i - x i) = m := hv
      simp only [Set.mem_compl_iff, zdBallAt, Set.mem_setOf_eq, not_lt]
      have h1 : (m : ℤ) ≤ |v i - x i| := by
        rw [le_abs]
        rcases hσ with rfl | rfl
        · left; omega
        · right; omega
      have h2 : |((v i - x i : ℤ) : ℝ)| ≤ zdNorm (v - x) := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (v - x) i
      have h3 : ((m : ℤ) : ℝ) ≤ ((|v i - x i| : ℤ) : ℝ) := Int.cast_le.2 h1
      rw [Int.cast_abs, Int.cast_natCast] at h3
      linarith
    · -- the half-space contains `A`
      intro z hz hzA
      exact hz (hAH z hzA)
  calc _ ≤ (driverLaw {ω | Digraph.hitTime (zdBall d m)ᶜ ((zd d).walkPath 0 ω) ≤
        Digraph.hitTime (PolynomialGrowth.Hout d b (s - 1)) ((zd d).walkPath 0 ω)}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ d * (s - 1 + 1) * (m + 1) / m ^ 2 := hsb
    _ ≤ 2 * d * s / m := by
        rw [div_le_div_iff₀ (by positivity) hm0]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hs0 : 0 ≤ s := by linarith
        have key : (d : ℝ) * s * m * (m + 1) ≤ d * s * m * (2 * m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith [key]

end LaplacianGrowth.RotorAggregate
