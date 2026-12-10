import LaplacianGrowth.Rotor.ExercisesVisitsRotor
import LaplacianGrowth.Rotor.ExercisesVisitsWalk

/-!
# `x.swee.hong.lemma35`: visits of rotor walks against expected visits of simple random walk

`chapter-solutions.tex` (pin 65beea4), solution of `x.swee.hong.lemma35`, lines 5037-5099, in the solution's order:
the edge-traversal bound (`abs_nu_sub_le`, lines 5038-5045), `K_s = (I - P)^{-1}` (`visitKernel_eq`, 5046-5058),
conservation of particles with the error `ε_n` and `|ε_n(x)| ≤ deg(x)` (`visits_eq_add_eps`, `abs_eps_le`,
5058-5075), `ℓ_n = n K_s(o, ·) + ε_n K_s` (`visits_eq_kernel`, 5076-5082), reversibility and `∑_y K_s(x, y) = 𝔼_x τ_s`
(`abs_visits_sub_le`, 5083-5096), and the limit (`tendsto_visits_div`, line 5098).
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesVisits

open Digraph FiniteVolume

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- `ε_n(x) = ∑_{y ∼ x, y ≠ s} (N_n(y, x) - ℓ_n(ρ, y)/deg(y))` (solution lines 5067-5072), written as
`∑_y (N_n(y, x) - ℓ_n(ρ, y) P(y, x))`: the terms with `y = s` or `y ≁ x` vanish. -/
noncomputable def eps {s : V} (ρ : G.RotorConfig {s}) (l : List {v : V // v ∉ ({s} : Set V)}) (x : V) : ℝ :=
  ∑ y, (traversals G ρ l y x - visits l y * killedKernel G ({s}ᶜ : Set V) y x)

/-- Solution lines 5062-5064: `ℓ_n(ρ, x) = n 1{x = o} + ∑_{y ≠ s} ℓ_n(ρ, y) P(y, x) + ε_n(x)` for `x ≠ s`
(conservation, `visits_eq_sum_traversals`, rearranged). -/
theorem visits_eq_add_eps {s : V} (σ : V → ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l)
    (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable) {x : V} (hx : x ∉ ({s} : Set V)) :
    visits l x = σ x + ∑ y, visits l y * killedKernel G ({s}ᶜ : Set V) y x + eps G ρ l x := by
  rw [visits_eq_sum_traversals G σ ρ l hl hst hx]
  unfold eps
  rw [Finset.sum_sub_distrib]
  ring

open Classical in
/-- The vertices `y` with `y ∼ x` number at most `deg(x)` (on a symmetric digraph they are heads of out-edges of `x`). -/
theorem card_adj_le (hsym : G.IsSymmetric) (x : V) :
    ((Finset.univ.filter fun y => G.Adj y x).card : ℝ) ≤ G.deg x := by
  have h : (Finset.univ.filter fun y => G.Adj y x) ⊆ Finset.univ.image (G.head x) := by
    intro y hy
    obtain ⟨i, hi⟩ := (hsym y x).1 (Finset.mem_filter.1 hy).2
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- Solution lines 5067-5076: `|ε_n(x)| ≤ deg(x)`. Each term with `y ∼ x`, `y ≠ s` is at most `1` in absolute value
(`abs_nu_sub_le`, the rotor mechanism at `y`); the other terms vanish (`nu_eq_zero_of_not_adj`, and nothing departs
from `s`); there are at most `deg(x)` neighbours. -/
theorem abs_eps_le (hs : G.IsSimple) (hsym : G.IsSymmetric) {s : V} (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (x : V) : |eps G ρ l x| ≤ G.deg x := by
  classical
  unfold eps
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y, |traversals G ρ l y x - visits l y * killedKernel G ({s}ᶜ : Set V) y x| ≤
      if G.Adj y x then 1 else 0 := by
    intro y
    unfold traversals visits killedKernel
    by_cases hy : y ∉ ({s} : Set V)
    · have hyA : y ∈ ({s}ᶜ : Set V) := hy
      rw [dif_pos hy, dif_pos hy]
      by_cases hadj : G.Adj y x
      · rw [if_pos ⟨hyA, hadj⟩, if_pos hadj, ← div_eq_mul_inv]
        exact abs_nu_sub_le G ⟨y, hy⟩ (hs.2 y) (ρ ⟨y, hy⟩) _ hadj
      · rw [if_neg (fun h => hadj h.2), if_neg hadj, nu_eq_zero_of_not_adj G ⟨y, hy⟩ _ _ hadj]
        simp
    · rw [dif_neg hy, dif_neg hy]
      split_ifs <;> simp
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact card_adj_le G hsym x

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] [Nontrivial V]

/-- Solution lines 5077-5083: from `ℓ_n(ρ, ·)(I - P) = n 1_o + ε_n` and `(I - P) K_s = I` (`visitKernel_eq`),
`ℓ_n(ρ, x) = n K_s(o, x) + ∑_{y ≠ s} ε_n(y) K_s(y, x)` for `x ≠ s`. -/
theorem visits_eq_kernel (hs : G.IsSimple) (hc : G.IsStronglyConnected) {s o : V} (n : ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨Pi.single o n, ρ⟩ l)
    (hst : (G.actuateList ⟨Pi.single o n, ρ⟩ l).IsStable) {x : V} (hx : x ∉ ({s} : Set V)) :
    visits l x = n * visitKernel G s o x + ∑ y, eps G ρ l y * visitKernel G s y x := by
  classical
  -- `∑_z ℓ(z) K(z, x) = ℓ(x) + ∑_y (∑_z ℓ(z) P(z, y)) K(y, x)` by `(I - P) K = I`
  have h1 : ∑ z, visits l z * visitKernel G s z x =
      visits l x + ∑ y, (∑ z, visits l z * killedKernel G ({s}ᶜ : Set V) z y) * visitKernel G s y x := by
    have hK := fun z => visitKernel_eq G hs hc s z x
    rw [Finset.sum_congr rfl fun z _ => congrArg (visits l z * ·) (hK z)]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_eq_single x]
      · have hxs : x ≠ s := fun h => hx (by simp [h])
        simp [hxs]
      · intro z _ hz
        simp [hz]
      · intro h
        exact absurd (Finset.mem_univ x) h
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  -- for `y ≠ s`, `∑_z ℓ(z) P(z, y) = ℓ(y) - n 1{y = o} - ε(y)`; for `y = s`, `K(s, x) = 0`
  have h2 : ∀ y, (∑ z, visits l z * killedKernel G ({s}ᶜ : Set V) z y) * visitKernel G s y x =
      (visits l y - ((Pi.single o n : V → ℕ) y : ℝ) - eps G ρ l y) * visitKernel G s y x := by
    intro y
    by_cases hy : y ∉ ({s} : Set V)
    · rw [visits_eq_add_eps G _ ρ l hl hst hy]
      ring
    · have hys : y = s := by simpa using hy
      rw [hys, visitKernel_of_left, mul_zero, mul_zero]
  simp_rw [h2, sub_mul, Finset.sum_sub_distrib] at h1
  have h3 : ∑ y, (((Pi.single o n : V → ℕ) y : ℝ) : ℝ) * visitKernel G s y x = n * visitKernel G s o x := by
    rw [Finset.sum_eq_single o]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact absurd (Finset.mem_univ o) h
  rw [h3] at h1
  linarith

/-- Solution lines 5084-5097: `|ℓ_n(ρ, x) - n K_s(o, x)| ≤ ∑_{y ≠ s} deg(y) K_s(y, x) = deg(x) ∑_{y ≠ s} K_s(x, y)
= deg(x) 𝔼_x τ_s`, by `|ε_n(y)| ≤ deg(y)`, reversibility (`deg_mul_visitKernel`) and `sum_visitKernel`. -/
theorem abs_visits_sub_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) {s o : V} (n : ℕ)
    (ρ : G.RotorConfig {s}) (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨Pi.single o n, ρ⟩ l)
    (hst : (G.actuateList ⟨Pi.single o n, ρ⟩ l).IsStable) {x : V} (hx : x ∉ ({s} : Set V)) :
    |visits l x - n * visitKernel G s o x| ≤ G.deg x * (G.expHitTime {s} x).toReal := by
  rw [visits_eq_kernel G hs hc n ρ l hl hst hx, add_sub_cancel_left, ← sum_visitKernel G hs hc s x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (visitKernel_nonneg G s y x), ← deg_mul_visitKernel G hs hsym hc s y x]
  exact mul_le_mul_of_nonneg_right (abs_eps_le G hs hsym ρ l y) (visitKernel_nonneg G s y x)

/-- Solution line 5098, "dividing by `n` gives the convergence": `ℓ_n(ρ, x)/n → K_s(o, x)`. -/
theorem tendsto_visits_div (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) {s o : V}
    (ρ : G.RotorConfig {s}) (L : ℕ → List {v : V // v ∉ ({s} : Set V)})
    (hL : ∀ n, G.IsLegalAct ⟨Pi.single o n, ρ⟩ (L n) ∧ (G.actuateList ⟨Pi.single o n, ρ⟩ (L n)).IsStable)
    {x : V} (hx : x ∉ ({s} : Set V)) :
    Filter.Tendsto (fun n : ℕ => visits (L n) x / n) Filter.atTop (nhds (visitKernel G s o x)) := by
  set C := G.deg x * (G.expHitTime {s} x).toReal
  have hb : ∀ n : ℕ, 1 ≤ n → |visits (L n) x / n - visitKernel G s o x| ≤ C / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h := abs_visits_sub_le G hs hsym hc n ρ (L n) (hL n).1 (hL n).2 hx
    rw [show visits (L n) x / n - visitKernel G s o x = (visits (L n) x - n * visitKernel G s o x) / n by
      rw [sub_div, mul_div_cancel_left₀ _ hnR.ne'], abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right h hnR.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs] using hb n hn

end LaplacianGrowth.ExercisesVisits

namespace LaplacianGrowth.ExercisesVisits

open Digraph

/-- `x.swee.hong.lemma35`: solution lines 5037-5099. The expected number of visits is `K_s(o, x)`
(`lintegral_visits_toReal`, lines 5050-5056); the bound for `n ≥ 1` is `abs_visits_sub_le` (lines 5038-5097) and the
limit is `tendsto_visits_div` (line 5098). The walks' finiteness (lines 5046-5047, `l.rotor-hits-absorbing-set`) is the
hypothesis that the legal list ends stable. The statement is the frozen statement `Statement.x_swee_hong_lemma35` for
fixed `G`, with `Statement.expVisitsBeforeHit G s o x` unfolded to its integral. -/
theorem swee_hong_lemma35 {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V) :
    G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ (s o : V), o ≠ s → ∀ ρ : G.RotorConfig {s},
      (∀ n : ℕ, 1 ≤ n → ∀ l : List {v : V // v ∉ ({s} : Set V)},
        G.IsLegalAct ⟨Pi.single o n, ρ⟩ l → (G.actuateList ⟨Pi.single o n, ρ⟩ l).IsStable →
          ∀ x : {v : V // v ∉ ({s} : Set V)},
            |(l.count x : ℝ) - n * (∫⁻ ω, ∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath o ω) ∧
              G.walkPath o ω k = x.1} (fun _ => (1 : ENNReal)) k ∂driverLaw).toReal| ≤
              G.deg x.1 * (G.expHitTime {s} x.1).toReal) ∧
      (∀ L : ℕ → List {v : V // v ∉ ({s} : Set V)},
        (∀ n, G.IsLegalAct ⟨Pi.single o n, ρ⟩ (L n) ∧ (G.actuateList ⟨Pi.single o n, ρ⟩ (L n)).IsStable) →
          ∀ x : {v : V // v ∉ ({s} : Set V)},
            Filter.Tendsto (fun n : ℕ => ((L n).count x : ℝ) / n) Filter.atTop
              (nhds (∫⁻ ω, ∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath o ω) ∧
                G.walkPath o ω k = x.1} (fun _ => (1 : ENNReal)) k ∂driverLaw).toReal)) := by
  intro hs hsym hc s o hos ρ
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : Nontrivial V := ⟨⟨o, s, hos⟩⟩
  have hK : ∀ x, (∫⁻ ω, ∑' k : ℕ, Set.indicator {k : ℕ | (k : ℕ∞) < hitTime {s} (G.walkPath o ω) ∧
      G.walkPath o ω k = x} (fun _ => (1 : ENNReal)) k ∂driverLaw).toReal = visitKernel G s o x := fun x =>
    lintegral_visits_toReal G s o x
  have hv : ∀ (l : List {v : V // v ∉ ({s} : Set V)}) (x : {v : V // v ∉ ({s} : Set V)}),
      (l.count x : ℝ) = visits l x.1 := fun l x => by
    unfold visits
    rw [dif_pos x.2]
  refine ⟨fun n _ l hl hst x => ?_, fun L hL x => ?_⟩
  · rw [hv, hK]
    exact abs_visits_sub_le G hs hsym hc n ρ l hl hst x.2
  · simp_rw [hv]
    rw [hK]
    exact tendsto_visits_div G hs hsym hc ρ L hL x.2

end LaplacianGrowth.ExercisesVisits
