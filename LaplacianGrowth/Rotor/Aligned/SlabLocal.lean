/-
Local estimates for the periodic solution in a slab. The energy of one period gives the energy of a large ball, and so
bounded second differences. It also gives a sup bound, which is enough for the affine approximation of the interpolant
and then for the energy inequality on the lattice.
-/
import LaplacianGrowth.Rotor.Aligned.SlabEnergy
import LaplacianGrowth.Rotor.Aligned.Harmonic
import LaplacianGrowth.Rotor.Aligned.LatticeEnergy
import LaplacianGrowth.Rotor.Aligned.Interpolation
import LaplacianGrowth.Rotor.Aligned.Interior
import LaplacianGrowth.Rotor.Aligned.Cauchy
import LaplacianGrowth.Rotor.Aligned.Reflection
import Mathlib.Analysis.Calculus.Rademacher

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Metric Filter Topology

namespace SlabLocal

/-! ### The height -/

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem tau_facts {τ : Z2} (hτ : Int.gcd (τ 0) (τ 1) = 1) : 1 ≤ ‖toC τ‖ ∧ zdNorm τ = ‖toC τ‖ := by
  refine ⟨?_, Harmonic.zdNorm_eq_norm τ⟩
  have h1 : (1 : ℤ) ≤ τ 0 ^ 2 + τ 1 ^ 2 := by
    have : τ 0 ≠ 0 ∨ τ 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      simp [h.1, h.2] at hτ
    rcases this with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 1)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 0)]
  have hn2 : ‖toC τ‖ ^ 2 = (τ 0 : ℝ) ^ 2 + (τ 1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
  have h2 : (1 : ℝ) ≤ ‖toC τ‖ ^ 2 := by rw [hn2]; exact_mod_cast h1
  nlinarith [norm_nonneg (toC τ)]

theorem norm_normal {τ : Z2} (hτ : 0 < ‖toC τ‖) : ‖normal τ‖ = 1 := by
  rw [normal, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hτ.le, div_self hτ.ne']

theorem height_eq (e x₀ z : ℂ) : height e x₀ z = e.re * (z.re - x₀.re) + e.im * (z.im - x₀.im) := by
  simp only [height, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem sq_add_sq_of_norm {e : ℂ} (he : ‖e‖ = 1) : e.re ^ 2 + e.im ^ 2 = 1 := by
  have h : Complex.normSq e = 1 := by rw [← Complex.sq_norm, he, one_pow]
  rw [Complex.normSq_apply] at h
  nlinarith

theorem abs_height_sub_le {e : ℂ} (he : ‖e‖ = 1) (x₀ z w : ℂ) : |height e x₀ z - height e x₀ w| ≤ ‖z - w‖ := by
  have h : height e x₀ z - height e x₀ w = (starRingEnd ℂ e * (z - w)).re := by
    simp only [height, ← Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right]
  rw [h]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_conj, he, one_mul]

theorem abs_height_le {e : ℂ} (he : ‖e‖ = 1) (x₀ z w : ℂ) {r : ℝ} (h : ‖z - w‖ ≤ r) :
    |height e x₀ z| ≤ |height e x₀ w| + r := by
  have h1 := (abs_height_sub_le he x₀ z w).trans h
  have h2 := abs_sub_abs_le_abs_sub (height e x₀ z) (height e x₀ w)
  linarith

theorem height_add (e x₀ : ℂ) (x s : Z2) :
    height e x₀ (toC (x + s)) = height e x₀ (toC x) + (e.re * (s 0 : ℝ) + e.im * (s 1 : ℝ)) := by
  simp only [height_eq, toC, Pi.add_apply, Int.cast_add]
  ring

theorem norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  have h : ‖toC (step d)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases d <;> simp [toC, step]
  nlinarith [norm_nonneg (toC (step d))]

theorem abs_step_height {e : ℂ} (he : ‖e‖ = 1) (d : Fin 4) :
    |e.re * ((step d) 0 : ℝ) + e.im * ((step d) 1 : ℝ)| ≤ 1 := by
  have h := abs_height_sub_le he 0 (toC (step d)) 0
  rw [sub_zero, norm_toC_step] at h
  simpa [height_eq, toC] using h

/-- The second differences of `Q` of the height are at most 1. -/
theorem abs_sdiff_quad {e : ℂ} (he : ‖e‖ = 1) (x₀ : ℂ) (σ : ℝ) (d d' : Fin 4) (x : Z2) :
    |sdiff d (sdiff d' fun y => quad σ (height e x₀ (toC y))) x| ≤ 1 := by
  set a := e.re * ((step d) 0 : ℝ) + e.im * ((step d) 1 : ℝ) with ha
  set b := e.re * ((step d') 0 : ℝ) + e.im * ((step d') 1 : ℝ) with hb
  have h : sdiff d (sdiff d' fun y => quad σ (height e x₀ (toC y))) x = a * b := by
    simp only [sdiff, height_add, ← ha, ← hb, quad]
    ring
  rw [h, abs_mul]
  exact mul_le_one₀ (abs_step_height he d) (abs_nonneg _) (abs_step_height he d')

/-! ### The slab solution on the lattice -/

section Lattice

variable {τ : Z2} {x₀ : ℂ} {σ H : ℝ} {v : Z2 → ℤ}

theorem lap_slabError (hτ : Int.gcd (τ 0) (τ 1) = 1) (hv : IsSlabSolution τ x₀ σ H v) {x : Z2}
    (hx : |height (normal τ) x₀ (toC x)| < H) : lap (slabError τ x₀ σ v) x = divg (errField v) x := by
  have hp := (tau_facts hτ).1
  have h2 := (StackField_holds v).2.2 x
  rw [hv.2.1 x hx] at h2
  have h3 := SlabEnergy.lap_quad τ (by linarith : ‖toC τ‖ ≠ 0) x₀ σ x
  have h4 : lap (slabError τ x₀ σ v) x = lap (fun y => (v y : ℝ) / 4) x -
      lap (fun y => quad σ (height (normal τ) x₀ (toC y))) x := by
    simp only [lap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [slabError]; ring
  rw [h4, h2, h3, Int.cast_one]; ring

theorem abs_slabError_outside (hv : IsSlabSolution τ x₀ σ H v) {x : Z2}
    (hx : H ≤ |height (normal τ) x₀ (toC x)|) : |slabError τ x₀ σ v x| ≤ 1 := by
  have h := hv.2.2.1 x hx
  have h1 := Int.floor_le (quad σ (height (normal τ) x₀ (toC x)))
  have h2 := Int.sub_one_lt_floor (quad σ (height (normal τ) x₀ (toC x)))
  simp only [slabError, h]
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem height_periodic (τ : Z2) (x₀ : ℂ) :
    Function.Periodic (fun x => height (normal τ) x₀ (toC x)) τ := fun x => by
  have h : SlabEnergy.cross τ τ = 0 := by simp only [SlabEnergy.cross]; ring
  simp only [SlabEnergy.height_eq_cross, SlabEnergy.cross_add, h, add_zero]

theorem slabError_periodic (hv : IsSlabSolution τ x₀ σ H v) : Function.Periodic (slabError τ x₀ σ v) τ := fun x => by
  have h := height_periodic τ x₀ x
  simp only at h
  simp only [slabError, h, hv.1]

theorem diff_periodic (hv : IsSlabSolution τ x₀ σ H v) (i : Fin 2) :
    Function.Periodic (diff (slabError τ x₀ σ v) i) τ := fun x => by
  have h := slabError_periodic hv
  have h2 : slabError τ x₀ σ v (x + τ + unitStep i) = slabError τ x₀ σ v (x + unitStep i) := by
    rw [add_right_comm]; exact h _
  simp only [diff, h x, h2]

/-- The representative of a site in one period. -/
def quot (τ x : Z2) : ℤ := (τ 0 * x 0 + τ 1 * x 1) / (τ 0 ^ 2 + τ 1 ^ 2)

def rep (τ x : Z2) : Z2 := x - quot τ x • τ

theorem eq_rep_add (τ x : Z2) : x = rep τ x + quot τ x • τ := (sub_add_cancel _ _).symm

theorem rep_strip (hτ : Int.gcd (τ 0) (τ 1) = 1) (x : Z2) :
    0 ≤ τ 0 * rep τ x 0 + τ 1 * rep τ x 1 ∧ τ 0 * rep τ x 0 + τ 1 * rep τ x 1 < τ 0 ^ 2 + τ 1 ^ 2 := by
  have hN : 0 < τ 0 ^ 2 + τ 1 ^ 2 := by
    have : τ 0 ≠ 0 ∨ τ 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      simp [h.1, h.2] at hτ
    rcases this with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 1)]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 0)]
  have e : τ 0 * rep τ x 0 + τ 1 * rep τ x 1 = (τ 0 * x 0 + τ 1 * x 1) % (τ 0 ^ 2 + τ 1 ^ 2) := by
    rw [Int.emod_def]
    simp only [rep, quot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩

theorem periodic_rep {β : Type*} {f : Z2 → β} (hf : Function.Periodic f τ) (x : Z2) : f x = f (rep τ x) := by
  conv_lhs => rw [eq_rep_add τ x]
  exact hf.zsmul _ _

theorem height_rep (x : Z2) :
    height (normal τ) x₀ (toC (rep τ x)) = height (normal τ) x₀ (toC x) :=
  (periodic_rep (height_periodic τ x₀) x).symm

/-- A ball meets each class of sites at most `2 ρ / p + 1` times. -/
theorem card_fiber (hτ : Int.gcd (τ 0) (τ 1) = 1) (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : Z2) :
    (((latBall z ρ).filter fun x => rep τ x = y).card : ℝ) ≤ 2 * (ρ / ‖toC τ‖) + 1 := by
  have hp := (tau_facts hτ).1
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  set F := (latBall z ρ).filter fun x => rep τ x = y with hF
  have hx : ∀ x ∈ F, x = y + quot τ x • τ := fun x hx => by
    have := eq_rep_add τ x
    rwa [(Finset.mem_filter.1 hx).2] at this
  have hinj : Set.InjOn (quot τ) F := by
    intro a ha b hb h
    rw [hx a ha, hx b hb, h]
  rw [← Finset.card_image_of_injOn hinj]
  set w : ℂ := z - toC y with hw
  set c : ℝ := (starRingEnd ℂ (toC τ) * w).re / p ^ 2 with hc
  refine SlabEnergy.card_le_of_abs_le _ c (ρ / p) (by positivity) fun k hk => ?_
  obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.1 hk
  set m := quot τ x with hm
  have hn : ‖toC x - z‖ ≤ ρ := Harmonic.mem_latBall.1 (Finset.mem_filter.1 hxF).1
  have htx : toC x - z = (m : ℂ) * toC τ - w := by
    have e : toC x = toC y + (m : ℂ) * toC τ := by
      conv_lhs => rw [hx x hxF, ← hm]
      apply Complex.ext <;> simp [toC]
    rw [e, hw]; ring
  have hre : (starRingEnd ℂ (toC τ) * (toC x - z)).re = (m - c) * p ^ 2 := by
    have h1 : (starRingEnd ℂ (toC τ) * ((m : ℂ) * toC τ)).re = (m : ℝ) * p ^ 2 := by
      have e : starRingEnd ℂ (toC τ) * ((m : ℂ) * toC τ) = (m : ℂ) * (starRingEnd ℂ (toC τ) * toC τ) := by ring
      rw [e, Complex.conj_mul', ← hpd]
      norm_cast
    rw [htx, mul_sub, Complex.sub_re, h1, hc]
    field_simp
  have hbd : |(starRingEnd ℂ (toC τ) * (toC x - z)).re| ≤ p * ρ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, ← hpd]
    exact mul_le_mul_of_nonneg_left hn hp0.le
  rw [hre, abs_mul, abs_of_pos (pow_pos hp0 2)] at hbd
  rw [le_div_iff₀ hp0]
  have : |(m : ℝ) - c| * p * p ≤ ρ * p := by nlinarith
  exact le_of_mul_le_mul_right this hp0

variable {C : ℝ}

/-- The bound for one period, as a hypothesis. -/
def Period (C : ℝ) (τ : Z2) (x₀ : ℂ) (σ H : ℝ) (v : Z2 → ℤ) : Prop :=
  ∀ S : Finset Z2, (∀ x ∈ S, |height (normal τ) x₀ (toC x)| ≤ H + 5 ∧ 0 ≤ τ 0 * x 0 + τ 1 * x 1 ∧
    τ 0 * x 0 + τ 1 * x 1 < τ 0 ^ 2 + τ 1 ^ 2) → ∑ x ∈ S, ∑ i, diff (slabError τ x₀ σ v) i x ^ 2 ≤ C * H * ‖toC τ‖

/-- The energy of a ball. -/
theorem energy_ball (hτ : Int.gcd (τ 0) (τ 1) = 1) (hv : IsSlabSolution τ x₀ σ H v) (hE : Period C τ x₀ σ H v)
    (_hC : 0 ≤ C) (_hH : 0 ≤ H) (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : |height (normal τ) x₀ z| + ρ ≤ H + 5) :
    ∑ x ∈ latBall z ρ, ∑ i, diff (slabError τ x₀ σ v) i x ^ 2 ≤ C * H * (2 * ρ + ‖toC τ‖) := by
  have hp := (tau_facts hτ).1
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  set g : Z2 → ℝ := fun x => ∑ i, diff (slabError τ x₀ σ v) i x ^ 2 with hg
  have hgper : Function.Periodic g τ := fun x => by
    simp only [hg, diff_periodic hv _ x]
  have hn := norm_normal (τ := τ) hp0
  set B := latBall z ρ with hB
  have h1 : ∑ x ∈ B, g x = ∑ y ∈ B.image (rep τ), ((B.filter fun x => rep τ x = y).card : ℝ) * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep τ) (t := B.image (rep τ))
      fun x hx => Finset.mem_image_of_mem _ hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [periodic_rep hgper x, (Finset.mem_filter.1 hx).2]
  have h2 : ∑ y ∈ B.image (rep τ), g y ≤ C * H * p := by
    refine hE _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨?_, rep_strip hτ x⟩
    rw [height_rep]
    exact (abs_height_le hn x₀ _ z (Harmonic.mem_latBall.1 hx)).trans hz
  have h3 : ∑ x ∈ B, g x ≤ (2 * (ρ / p) + 1) * ∑ y ∈ B.image (rep τ), g y := by
    rw [h1, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (card_fiber hτ z hρ y)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  field_simp

theorem diff_sq_le (hτ : Int.gcd (τ 0) (τ 1) = 1) (hv : IsSlabSolution τ x₀ σ H v) (hE : Period C τ x₀ σ H v)
    {x : Z2} (hx : |height (normal τ) x₀ (toC x)| ≤ H + 5) (i : Fin 2) :
    diff (slabError τ x₀ σ v) i x ^ 2 ≤ C * H * ‖toC τ‖ := by
  have h := hE {rep τ x} fun y hy => by
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨by rwa [height_rep], rep_strip hτ x⟩
  rw [Finset.sum_singleton] at h
  rw [periodic_rep (diff_periodic hv i) x]
  exact (Finset.single_le_sum (f := fun j => diff (slabError τ x₀ σ v) j (rep τ x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h

/-- A step along which the height grows by at least one half. -/
theorem exists_up {e : ℂ} (he : ‖e‖ = 1) :
    ∃ d : Fin 4, 1 / 2 ≤ e.re * ((step d) 0 : ℝ) + e.im * ((step d) 1 : ℝ) := by
  have h := sq_add_sq_of_norm he
  have key : 1 / 2 ≤ |e.re| ∨ 1 / 2 ≤ |e.im| := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hc.1.le 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hc.2.le 2
    rw [sq_abs] at h1 h2
    linarith
  rcases key with h1 | h1
  · rcases le_abs.1 h1 with h2 | h2
    · exact ⟨0, by simpa [step] using h2⟩
    · exact ⟨2, by simpa [step] using h2⟩
  · rcases le_abs.1 h1 with h2 | h2
    · exact ⟨1, by simpa [step] using h2⟩
    · exact ⟨3, by simpa [step] using h2⟩

/-- One step of the lattice changes `V - Q` by one first difference. -/
theorem sq_step_le (f : Z2 → ℝ) (d : Fin 4) (y : Z2) :
    ∃ (i : Fin 2) (w : Z2), (w = y ∨ w = y + step d) ∧ (f (y + step d) - f y) ^ 2 = diff f i w ^ 2 := by
  have h2 : step 2 = -unitStep 0 := by
    funext j; fin_cases j <;> simp [step, unitStep]
  have h3 : step 3 = -unitStep 1 := by
    funext j; fin_cases j <;> simp [step, unitStep]
  fin_cases d
  · exact ⟨0, y, Or.inl rfl, by simp only [diff, Fin.zero_eta, step_zero]⟩
  · exact ⟨1, y, Or.inl rfl, by simp only [diff, Fin.mk_one, step_one]⟩
  · refine ⟨0, y + step 2, Or.inr rfl, ?_⟩
    have e : y + step 2 + unitStep 0 = y := by rw [h2, neg_add_cancel_right]
    simp only [diff, Fin.reduceFinMk, e]
    ring
  · refine ⟨1, y + step 3, Or.inr rfl, ?_⟩
    have e : y + step 3 + unitStep 1 = y := by rw [h3, neg_add_cancel_right]
    simp only [diff, Fin.reduceFinMk, e]
    ring

/-- A sup bound for `V - Q`: walk out of the slab. -/
theorem abs_slabError_le (hτ : Int.gcd (τ 0) (τ 1) = 1) (hv : IsSlabSolution τ x₀ σ H v) (hE : Period C τ x₀ σ H v)
    (hH : 1 ≤ H) (x : Z2) (hx : |height (normal τ) x₀ (toC x)| ≤ H) :
    |slabError τ x₀ σ v x| ≤ 1 + 5 * H * Real.sqrt (C * H * ‖toC τ‖) := by
  have hp := (tau_facts hτ).1
  have hn := norm_normal (τ := τ) (by linarith : 0 < ‖toC τ‖)
  obtain ⟨d, hd⟩ := exists_up hn
  set a := (normal τ).re * ((step d) 0 : ℝ) + (normal τ).im * ((step d) 1 : ℝ) with ha
  have ha1 : a ≤ 1 := (abs_le.1 (abs_step_height hn d)).2
  set f := slabError τ x₀ σ v with hf
  set M := Real.sqrt (C * H * ‖toC τ‖) with hM
  set X : ℕ → Z2 := fun k => x + k • step d with hX
  have hsucc : ∀ k, X (k + 1) = X k + step d := fun k => by
    simp only [hX, succ_nsmul, add_assoc]
  have hht : ∀ k : ℕ, height (normal τ) x₀ (toC (X k)) = height (normal τ) x₀ (toC x) + k * a := by
    intro k
    induction k with
    | zero => simp [hX]
    | succ k ih =>
      rw [hsucc, height_add, ih, ← ha]
      push_cast; ring
  have hex : ∃ k : ℕ, H ≤ height (normal τ) x₀ (toC (X k)) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (4 * H)
    refine ⟨k, ?_⟩
    rw [hht]
    have := (abs_le.1 hx).1
    nlinarith
  set N := Nat.find hex with hN
  have hNspec := Nat.find_spec hex
  rw [← hN] at hNspec
  have hbelow : ∀ k < N, height (normal τ) x₀ (toC (X k)) < H := fun k hk => not_le.1 (Nat.find_min hex hk)
  have hNle : (N : ℝ) ≤ 4 * H + 1 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; linarith
    have h1 := hbelow (N - 1) (by omega)
    rw [hht, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
    have h2 := (abs_le.1 hx).1
    have h3 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    nlinarith
  have hrange : ∀ k ≤ N, |height (normal τ) x₀ (toC (X k))| ≤ H + 5 := by
    intro k hk
    have h1 := abs_le.1 hx
    have hka : 0 ≤ (k : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [abs_le]
    refine ⟨by rw [hht]; linarith, ?_⟩
    rcases hk.lt_or_eq with h | h
    · linarith [hbelow k h]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [hht, h0, Nat.cast_zero, zero_mul]; linarith
    have h2 := hbelow (k - 1) (by omega)
    have e : X k = X (k - 1) + step d := by rw [← hsucc]; congr 1; omega
    have := (abs_le.1 (abs_step_height hn d)).2
    rw [e, height_add]
    linarith
  have hstep : ∀ k < N, |f (X (k + 1)) - f (X k)| ≤ M := by
    intro k hk
    obtain ⟨i, w, hw, he⟩ := sq_step_le f d (X k)
    have hwh : |height (normal τ) x₀ (toC w)| ≤ H + 5 := by
      rcases hw with h | h
      · rw [h]; exact hrange k hk.le
      · rw [h, ← hsucc]; exact hrange (k + 1) hk
    rw [hsucc, hM]
    refine Real.abs_le_sqrt ?_
    rw [he]
    exact diff_sq_le hτ hv hE hwh i
  have hsum : |f (X N) - f (X 0)| ≤ N * M := by
    have h : ∀ n ≤ N, |f (X n) - f (X 0)| ≤ n * M := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn'
        have h1 := ih (by omega)
        have h2 := hstep n (by omega)
        have h3 := abs_sub_le (f (X (n + 1))) (f (X n)) (f (X 0))
        push_cast
        linarith
    exact h N le_rfl
  have hend : |f (X N)| ≤ 1 := abs_slabError_outside hv (hNspec.trans (le_abs_self _))
  have h0 : X 0 = x := by simp [hX]
  rw [h0] at hsum
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hNM : (N : ℝ) * M ≤ 5 * H * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  have h1 := abs_sub_abs_le_abs_sub (f x) (f (X N))
  rw [abs_sub_comm] at h1
  linarith

end Lattice

/-! ### The interpolant -/

def tent (a s : ℝ) : ℝ := max 0 (1 - |s - a|)

theorem tent_nonneg (a s : ℝ) : 0 ≤ tent a s := le_max_left _ _

theorem tent_le_one (a s : ℝ) : tent a s ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (s - a)])

theorem tent_sub_le (a s t : ℝ) : |tent a s - tent a t| ≤ |s - t| := by
  rw [tent, tent, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - |s - a| - (1 - |t - a|) = |t - a| - |s - a| by ring]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right, abs_sub_comm]

theorem tent_eq_zero {a s : ℝ} (h : 1 ≤ |s - a|) : tent a s = 0 := max_eq_left (by linarith)

/-- The interpolant of the values on a finite set. -/
def tsum2 (S : Finset Z2) (f : Z2 → ℝ) (z : ℂ) : ℝ := ∑ x ∈ S, f x * (tent (x 0) z.re * tent (x 1) z.im)

theorem lipschitz_tsum2 (S : Finset Z2) (f : Z2 → ℝ) : LipschitzWith (∑ x ∈ S, 2 * |f x|).toNNReal (tsum2 S f) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => by positivity), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
    tsum2, tsum2, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul]
  have h1 : |tent (x 0) z.re - tent (x 0) w.re| ≤ ‖z - w‖ :=
    (tent_sub_le _ _ _).trans (by simpa using Complex.abs_re_le_norm (z - w))
  have h2 : |tent (x 1) z.im - tent (x 1) w.im| ≤ ‖z - w‖ :=
    (tent_sub_le _ _ _).trans (by simpa using Complex.abs_im_le_norm (z - w))
  have h : |tent (x 0) z.re * tent (x 1) z.im - tent (x 0) w.re * tent (x 1) w.im| ≤ 2 * ‖z - w‖ := by
    have e : tent (x 0) z.re * tent (x 1) z.im - tent (x 0) w.re * tent (x 1) w.im =
        (tent (x 0) z.re - tent (x 0) w.re) * tent (x 1) z.im +
          tent (x 0) w.re * (tent (x 1) z.im - tent (x 1) w.im) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (tent_nonneg (x 1) z.im), abs_of_nonneg (tent_nonneg (x 0) w.re)]
    have a := mul_le_mul h1 (tent_le_one (x 1) z.im) (tent_nonneg _ _) (norm_nonneg _)
    have b := mul_le_mul (tent_le_one (x 0) w.re) h2 (abs_nonneg _) zero_le_one
    linarith
  calc |f x| * |tent (x 0) z.re * tent (x 1) z.im - tent (x 0) w.re * tent (x 1) w.im|
      ≤ |f x| * (2 * ‖z - w‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = 2 * |f x| * ‖z - w‖ := by ring

theorem norm_corner_le (z : ℂ) {i j : ℤ} (hi : |(i : ℝ) - z.re| ≤ 1) (hj : |(j : ℝ) - z.im| ≤ 1) :
    ‖toC ![i, j] - z‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a : |(toC ![i, j] - z).re| ≤ 1 := by simpa [toC] using hi
  have b : |(toC ![i, j] - z).im| ≤ 1 := by simpa [toC] using hj
  linarith

theorem abs_floor_sub (s : ℝ) : |(⌊s⌋ : ℝ) - s| ≤ 1 ∧ |((⌊s⌋ + 1 : ℤ) : ℝ) - s| ≤ 1 := by
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem interp_eq_tsum2 (f : Z2 → ℝ) (S : Finset Z2) (z : ℂ) (hS : ∀ x : Z2, ‖toC x - z‖ ≤ 2 → x ∈ S) :
    interp f z = tsum2 S f z := by
  set i := ⌊z.re⌋ with hi
  set j := ⌊z.im⌋ with hj
  set Q : Finset Z2 := {![i, j], ![i + 1, j], ![i, j + 1], ![i + 1, j + 1]} with hQ
  have hQS : Q ⊆ S := by
    intro x hx
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hx
    refine hS x ?_
    rcases hx with rfl | rfl | rfl | rfl
    · exact norm_corner_le z (abs_floor_sub _).1 (abs_floor_sub _).1
    · exact norm_corner_le z (abs_floor_sub _).2 (abs_floor_sub _).1
    · exact norm_corner_le z (abs_floor_sub _).1 (abs_floor_sub _).2
    · exact norm_corner_le z (abs_floor_sub _).2 (abs_floor_sub _).2
  have far : ∀ (k : ℤ) (s : ℝ), k ≠ ⌊s⌋ → k ≠ ⌊s⌋ + 1 → tent k s = 0 := by
    intro k s h1 h2
    refine tent_eq_zero ?_
    have a := Int.floor_le s
    have b := Int.lt_floor_add_one s
    rcases lt_or_gt_of_ne h1 with h | h
    · have : (k : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast h
      rw [le_abs]; left; linarith
    · have : (⌊s⌋ : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : ⌊s⌋ + 2 ≤ k)
      rw [le_abs]; right; linarith
  have h1 : tsum2 S f z = tsum2 Q f z := by
    refine (Finset.sum_subset hQS fun x _ hx => ?_).symm
    by_cases h0 : x 0 = i ∨ x 0 = i + 1
    · by_cases h1 : x 1 = j ∨ x 1 = j + 1
      · exfalso
        refine hx ?_
        have e : x = ![x 0, x 1] := by
          funext k; fin_cases k <;> rfl
        rw [e, hQ]
        rcases h0 with a | a <;> rcases h1 with b | b <;> simp [a, b]
      · rw [not_or] at h1
        rw [far _ _ h1.1 h1.2, mul_zero, mul_zero]
    · rw [not_or] at h0
      rw [far _ _ h0.1 h0.2, zero_mul, mul_zero]
  have t0 : ∀ s : ℝ, tent (⌊s⌋ : ℤ) s = 1 - Int.fract s := by
    intro s
    have a := Int.fract_nonneg s
    have b := Int.fract_lt_one s
    rw [tent, Int.self_sub_floor, abs_of_nonneg a, max_eq_right (by linarith)]
  have t1 : ∀ s : ℝ, tent ((⌊s⌋ + 1 : ℤ) : ℝ) s = Int.fract s := by
    intro s
    have a := Int.fract_nonneg s
    have b := Int.fract_lt_one s
    have e : s - ((⌊s⌋ + 1 : ℤ) : ℝ) = Int.fract s - 1 := by
      rw [← Int.self_sub_floor]; push_cast; ring
    rw [tent, e, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  have ne : ∀ (a b c d : ℤ), a ≠ c ∨ b ≠ d → (![a, b] : Z2) ≠ ![c, d] := by
    intro a b c d h e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    rcases h with h | h
    exacts [h e0, h e1]
  have s1 : i ≠ i + 1 := by omega
  have s2 : j ≠ j + 1 := by omega
  rw [h1, tsum2, hQ, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hi, hj, t0, t1, interp]
    ring
  · rw [Finset.mem_singleton]
    exact ne _ _ _ _ (Or.inl s1)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (Or.inl s1.symm), ne _ _ _ _ (Or.inr s2)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (Or.inl s1), ne _ _ _ _ (Or.inr s2), ne _ _ _ _ (Or.inr s2)⟩

theorem abs_interp_le (f : Z2 → ℝ) (z : ℂ) (M : ℝ) (h : ∀ x : Z2, ‖toC x - z‖ ≤ 2 → |f x| ≤ M) :
    |interp f z| ≤ M := by
  have a0 := Int.fract_nonneg z.re
  have a1 := Int.fract_lt_one z.re
  have b0 := Int.fract_nonneg z.im
  have b1 := Int.fract_lt_one z.im
  have h00 := abs_le.1 (h _ (norm_corner_le z (abs_floor_sub _).1 (abs_floor_sub _).1))
  have h10 := abs_le.1 (h _ (norm_corner_le z (abs_floor_sub _).2 (abs_floor_sub _).1))
  have h01 := abs_le.1 (h _ (norm_corner_le z (abs_floor_sub _).1 (abs_floor_sub _).2))
  have h11 := abs_le.1 (h _ (norm_corner_le z (abs_floor_sub _).2 (abs_floor_sub _).2))
  have w00 : 0 ≤ (1 - Int.fract z.re) * (1 - Int.fract z.im) := mul_nonneg (by linarith) (by linarith)
  have w10 : 0 ≤ Int.fract z.re * (1 - Int.fract z.im) := mul_nonneg a0 (by linarith)
  have w01 : 0 ≤ (1 - Int.fract z.re) * Int.fract z.im := mul_nonneg (by linarith) b0
  have w11 : 0 ≤ Int.fract z.re * Int.fract z.im := mul_nonneg a0 b0
  rw [abs_le, interp]
  constructor
  · have := mul_le_mul_of_nonneg_left h00.1 w00
    have := mul_le_mul_of_nonneg_left h10.1 w10
    have := mul_le_mul_of_nonneg_left h01.1 w01
    have := mul_le_mul_of_nonneg_left h11.1 w11
    linarith
  · have := mul_le_mul_of_nonneg_left h00.2 w00
    have := mul_le_mul_of_nonneg_left h10.2 w10
    have := mul_le_mul_of_nonneg_left h01.2 w01
    have := mul_le_mul_of_nonneg_left h11.2 w11
    linarith

theorem interp_sub (f g : Z2 → ℝ) (z : ℂ) : interp (fun x => f x - g x) z = interp f z - interp g z := by
  simp only [interp]; ring

/-- The interpolant of `Q` is close to `Q`. -/
theorem abs_interp_quad {e : ℂ} (he : ‖e‖ = 1) (x₀ : ℂ) (σ : ℝ) (z : ℂ) :
    |interp (fun x => quad σ (height e x₀ (toC x))) z - quad σ (height e x₀ z)| ≤ 1 / 8 := by
  have h := sq_add_sq_of_norm he
  set a := Int.fract z.re with ha
  set b := Int.fract z.im with hb
  have a0 : 0 ≤ a := Int.fract_nonneg _
  have a1 : a < 1 := Int.fract_lt_one _
  have b0 : 0 ≤ b := Int.fract_nonneg _
  have b1 : b < 1 := Int.fract_lt_one _
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊z.re⌋ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊z.im⌋ := ⟨_, rfl⟩
  have ere : z.re = i + a := by rw [hi]; exact (Int.floor_add_fract _).symm
  have eim : z.im = j + b := by rw [hj]; exact (Int.floor_add_fract _).symm
  have key : interp (fun x => quad σ (height e x₀ (toC x))) z - quad σ (height e x₀ z) =
      (e.re ^ 2 * (a * (1 - a)) + e.im ^ 2 * (b * (1 - b))) / 2 := by
    simp only [interp, height_eq, toC, quad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ha, ← hb, ← hi, ← hj, Int.cast_add, Int.cast_one]
    rw [ere, eim]
    ring
  have qa : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have qb : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have pa : 0 ≤ a * (1 - a) := mul_nonneg a0 (by linarith)
  have pb : 0 ≤ b * (1 - b) := mul_nonneg b0 (by linarith)
  have u := mul_le_mul_of_nonneg_left qa (sq_nonneg e.re)
  have w := mul_le_mul_of_nonneg_left qb (sq_nonneg e.im)
  have u0 := mul_nonneg (sq_nonneg e.re) pa
  have w0 := mul_nonneg (sq_nonneg e.im) pb
  rw [key, abs_le]
  constructor <;> linarith

/-! ### The weak equation for the difference -/

theorem measurable_curStar (u : Z2 → ℤ) : Measurable (curStar u) := by
  have hz : Measurable fun z : ℂ => (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : Z2) := by
    refine measurable_pi_lambda _ fun k => ?_
    fin_cases k
    · exact (Complex.measurable_re.add_const _).floor
    · exact (Complex.measurable_im.add_const _).floor
  have hc : ∀ g : Z2 → ℝ, Measurable fun z : ℂ => g ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] := fun g =>
    (measurable_of_countable g).comp hz
  have fre : Measurable fun z : ℂ => Int.fract (z.re + 1 / 2) := (Complex.measurable_re.add_const _).fract
  have fim : Measurable fun z : ℂ => Int.fract (z.im + 1 / 2) := (Complex.measurable_im.add_const _).fract
  have h : Measurable fun z : ℂ => Complex.equivRealProdCLM.symm
      ((1 - Int.fract (z.re + 1 / 2)) * (cur u 0 (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] - unitStep 0) : ℝ) +
        Int.fract (z.re + 1 / 2) * (cur u 0 ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : ℝ),
       (1 - Int.fract (z.im + 1 / 2)) * (cur u 1 (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] - unitStep 1) : ℝ) +
        Int.fract (z.im + 1 / 2) * (cur u 1 ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : ℝ)) := by
    refine Complex.equivRealProdCLM.symm.continuous.measurable.comp (Measurable.prodMk ?_ ?_)
    · exact ((measurable_const.sub fre).mul (hc fun x => (cur u 0 (x - unitStep 0) : ℝ))).add
        (fre.mul (hc fun x => (cur u 0 x : ℝ)))
    · exact ((measurable_const.sub fim).mul (hc fun x => (cur u 1 (x - unitStep 1) : ℝ))).add
        (fim.mul (hc fun x => (cur u 1 x : ℝ)))
  exact h

theorem measurable_gradC (f : ℂ → ℝ) : Measurable (gradC f) := by
  have h : Measurable fun z => Complex.equivRealProdCLM.symm (fderiv ℝ f z 1, fderiv ℝ f z Complex.I) :=
    Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((measurable_fderiv_apply_const ℝ f 1).prodMk (measurable_fderiv_apply_const ℝ f Complex.I))
  exact h

theorem measurable_errStar (u : Z2 → ℤ) : Measurable (errStar u) :=
  ((measurable_curStar u).add (measurable_gradC _)).sub_const _

/-- Almost every point lies on no line of the lattice. -/
theorem ae_off_lines : ∀ᵐ z : ℂ, Int.fract z.re ≠ 0 ∧ Int.fract z.im ≠ 0 := by
  have hre : ∀ c : ℝ, ∀ᵐ z : ℂ, z.re ≠ c := by
    intro c
    have h : ∀ᵐ p : ℝ × ℝ, p.1 ≠ c :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume c)
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h
  have him : ∀ c : ℝ, ∀ᵐ z : ℂ, z.im ≠ c := by
    intro c
    have h : ∀ᵐ p : ℝ × ℝ, p.2 ≠ c :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume c)
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h
  have h1 : ∀ᵐ z : ℂ, ∀ n : ℤ, z.re ≠ n := ae_all_iff.2 fun n => hre n
  have h2 : ∀ᵐ z : ℂ, ∀ n : ℤ, z.im ≠ n := ae_all_iff.2 fun n => him n
  filter_upwards [h1, h2] with z a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h
    exact a n hn.symm
  · intro h
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h
    exact b n hn.symm

section Parts

variable {φ : ℂ → ℝ}

/-- The derivative of a test function in the direction `d`. -/
noncomputable def der (φ : ℂ → ℝ) (d z : ℂ) : ℝ := fderiv ℝ φ z d

theorem contDiff_der (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (d : ℂ) : ContDiff ℝ 1 (der φ d) := by
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (h2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem compact_der (hc : HasCompactSupport φ) (d : ℂ) : HasCompactSupport (der φ d) := hc.fderiv_apply ℝ d

theorem der_eq_zero {z : ℂ} (hz : z ∉ tsupport φ) (d : ℂ) : der φ d z = 0 := by
  simp [der, fderiv_of_notMem_tsupport ℝ hz]

theorem tsupport_der (d : ℂ) : tsupport (der φ d) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ d

theorem der_der_eq_zero {z : ℂ} (hz : z ∉ tsupport φ) (d d' : ℂ) : der (der φ d) d' z = 0 :=
  der_eq_zero (fun h => hz (tsupport_der d h)) d'

theorem lapC_eq (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (z : ℂ) : lapC φ z = der (der φ 1) 1 z + der (der φ Complex.I) Complex.I z := by
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have h : ∀ d : ℂ, fderiv ℝ (fderiv ℝ φ) z d d = der (der φ d) d z := by
    intro d
    have : der φ d = fun y => fderiv ℝ φ y d := rfl
    rw [der, this, fderiv_clm_apply hd (differentiableAt_const d)]
    simp
  rw [lapC, h, h]

/-- `∫ G ∂²φ = -∫ ∂G ∂φ` for a function that agrees with a Lipschitz one near the support. -/
theorem parts_lipschitz (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) {f G : ℂ → ℝ} {K : NNReal}
    (hG : LipschitzWith K G) (heq : ∀ z ∈ tsupport φ, f =ᶠ[𝓝 z] G) (d : ℂ) :
    ∫ z, f z * der (der φ d) d z = -∫ z, fderiv ℝ f z d * der φ d z := by
  have h1 := contDiff_der hφ d
  have hcd := compact_der hc d
  obtain ⟨D, hD⟩ := h1.lipschitzWith_of_hasCompactSupport hcd one_ne_zero
  have key := hG.integral_lineDeriv_mul_eq (μ := volume) hD hcd d
  have l : ∫ z, lineDeriv ℝ G z d * der φ d z = ∫ z, fderiv ℝ f z d * der φ d z := by
    refine integral_congr_ae ?_
    filter_upwards [hG.ae_differentiableAt (μ := volume)] with z hz
    by_cases hs : z ∈ tsupport φ
    · rw [hz.lineDeriv_eq_fderiv, (heq z hs).fderiv_eq]
    · rw [der_eq_zero hs, mul_zero, mul_zero]
  have r : ∫ z, lineDeriv ℝ (der φ d) z (-d) * G z = -∫ z, f z * der (der φ d) d z := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hdz : DifferentiableAt ℝ (der φ d) z := (h1.differentiable one_ne_zero).differentiableAt
    simp only
    rw [hdz.lineDeriv_eq_fderiv, map_neg]
    change -(der (der φ d) d z) * G z = -(f z * der (der φ d) d z)
    by_cases hs : z ∈ tsupport φ
    · rw [(heq z hs).eq_of_nhds]; ring
    · rw [der_der_eq_zero hs]; ring
  rw [← l, key, r, neg_neg]

/-- `∫ g ∂ψ = -∫ ∂g ψ` for a smooth `g` and a compactly supported `ψ`. -/
theorem parts_smooth {g g' ψ : ℂ → ℝ} (d : ℂ) (hg : Differentiable ℝ g) (hg' : ∀ z, fderiv ℝ g z d = g' z)
    (hc' : Continuous g') (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, g z * der ψ d z = -∫ z, g' z * ψ z := by
  have hdψ : Continuous (der ψ d) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun z => fderiv ℝ g z d * ψ z) := by
    simp only [hg']
    exact (hc'.mul hψ.continuous).integrable_of_hasCompactSupport (hψc.mul_left)
  have i2 : Integrable (fun z => g z * fderiv ℝ ψ z d) :=
    (hg.continuous.mul hdψ).integrable_of_hasCompactSupport ((hψc.fderiv_apply ℝ d).mul_left)
  have i3 : Integrable (fun z => g z * ψ z) :=
    (hg.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hψc.mul_left)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := d) i1 i2 i3
    (fun x _ => hg x) (fun x _ => (hψ.differentiable one_ne_zero) x)
  simp only [hg'] at h
  exact h

/-- `∫ Q Δφ = ∫ φ`. -/
theorem parts_quad (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) {e : ℂ} (_he : ‖e‖ = 1) (x₀ : ℂ)
    (σ : ℝ) (d : ℂ) :
    ∫ z, quad σ (height e x₀ z) * der (der φ d) d z = (e.re * d.re + e.im * d.im) ^ 2 * ∫ z, φ z := by
  set n := e.re * d.re + e.im * d.im with hn
  set L : ℂ →L[ℝ] ℝ := e.re • Complex.reCLM + e.im • Complex.imCLM with hL
  have hLd : L d = n := by simp [hL, hn]
  have hh : ∀ z, HasFDerivAt (fun w => height e x₀ w) L z := by
    intro z
    have e1 : (fun w => height e x₀ w) = fun w => L w - L x₀ := by
      funext w
      simp only [height_eq, hL, _root_.add_apply, _root_.smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul]
      ring
    rw [e1]
    exact L.hasFDerivAt.sub_const _
  have hcont : Continuous fun z => height e x₀ z :=
    continuous_iff_continuousAt.2 fun z => (hh z).continuousAt
  have hq : ∀ z, HasFDerivAt (fun w => quad σ (height e x₀ w)) ((height e x₀ z + σ) • L) z := by
    intro z
    have h1 : HasDerivAt (fun s => quad σ s) (height e x₀ z + σ) (height e x₀ z) := by
      have := ((hasDerivAt_pow 2 (height e x₀ z)).div_const 2).add ((hasDerivAt_id (height e x₀ z)).const_mul σ)
      refine this.congr_deriv ?_
      push_cast; ring
    exact h1.comp_hasFDerivAt z (hh z)
  have s1 : ∫ z, quad σ (height e x₀ z) * der (der φ d) d z = -∫ z, (height e x₀ z + σ) * n * der φ d z := by
    refine parts_smooth d (fun z => (hq z).differentiableAt) (fun z => ?_) ?_ (contDiff_der hφ d) (compact_der hc d)
    · rw [(hq z).fderiv, _root_.smul_apply, hLd, smul_eq_mul]
    · exact (hcont.add continuous_const).mul continuous_const
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have s2 : ∫ z, (height e x₀ z + σ) * der φ d z = -∫ z, n * φ z := by
    refine parts_smooth d (fun z => ((hh z).add_const σ).differentiableAt) (fun z => ?_) continuous_const h1 hc
    rw [((hh z).add_const σ).fderiv, hLd]
  have s3 : ∫ z, (height e x₀ z + σ) * n * der φ d z = n * ∫ z, (height e x₀ z + σ) * der φ d z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [s1, s3, s2, integral_const_mul]
  ring

end Parts

/-- **The difference `F = I V - Q`** satisfies `Δ F = div B` weakly where the inflow is one. -/
theorem weak (hW : InterpWeakEquation) {v : Z2 → ℤ} {e : ℂ} (he : ‖e‖ = 1) (x₀ : ℂ) (σ : ℝ) (z : ℂ) (R K : ℝ)
    (hin : ∀ x : Z2, ‖toC x - z‖ ≤ R + 4 → inflow v x = 1)
    (hB : ∀ᵐ ζ, ζ ∈ ball z R → ‖errStar v ζ‖ ≤ K) (φ : ℂ → ℝ) (hφ : IsTest (ball z R) φ) :
    ∫ ζ, (interp (fun x => (v x : ℝ) / 4) ζ - quad σ (height e x₀ ζ)) * lapC φ ζ =
      -∫ ζ, dotC (errStar v ζ) (gradC φ ζ) := by
  obtain ⟨hsm, hc, hsupp⟩ := hφ
  set V : Z2 → ℝ := fun x => (v x : ℝ) / 4 with hV
  set S := latBall z (R + 3) with hS
  set G := tsum2 S V with hG
  have hGl := lipschitz_tsum2 S V
  rw [← hG] at hGl
  have heq : ∀ ζ ∈ ball z R, interp V =ᶠ[𝓝 ζ] G := by
    intro ζ hζ
    filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
    refine interp_eq_tsum2 V S w fun x hx => ?_
    rw [hS, Harmonic.mem_latBall]
    rw [mem_ball, dist_eq_norm] at hw
    linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) w z]
  have h1 : ContDiff ℝ 1 φ := hsm.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have cd : ∀ d, Continuous (der φ d) := fun d => (contDiff_der hsm d).continuous
  have cdd : ∀ d, Continuous (der (der φ d) d) := fun d =>
    ((contDiff_der hsm d).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have idd : ∀ (f : ℂ → ℝ), ContinuousOn f (ball z R) → ∀ d, Integrable fun ζ => f ζ * der (der φ d) d ζ := by
    intro f hf d
    have hsub : tsupport (fun ζ => f ζ * der (der φ d) d ζ) ⊆ tsupport φ :=
      (tsupport_mul_subset_right).trans ((tsupport_der d).trans (tsupport_der d))
    have hcomp : HasCompactSupport fun ζ => f ζ * der (der φ d) d ζ :=
      hc.of_isClosed_subset (isClosed_tsupport _) hsub
    have hon : ContinuousOn (fun ζ => f ζ * der (der φ d) d ζ) (tsupport φ) :=
      (hf.mono hsupp).mul (cdd d).continuousOn
    refine (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hsub)).1 ?_
    exact hon.integrableOn_compact hc
  have hFc : ContinuousOn (interp V) (ball z R) := fun ζ hζ =>
    (hGl.continuous.continuousAt.congr (heq ζ hζ).symm).continuousWithinAt
  have hQc : Continuous fun ζ => quad σ (height e x₀ ζ) := by
    unfold quad height; fun_prop
  have idV : ∀ d : ℂ, Integrable fun ζ => fderiv ℝ (interp V) ζ d * der φ d ζ := by
    intro d
    have e1 : (fun ζ => fderiv ℝ (interp V) ζ d * der φ d ζ) = fun ζ => fderiv ℝ G ζ d * der φ d ζ := by
      funext ζ
      by_cases hs : ζ ∈ tsupport φ
      · rw [(heq ζ (hsupp hs)).fderiv_eq]
      · rw [der_eq_zero hs, mul_zero, mul_zero]
    rw [e1]
    refine Integrable.bdd_mul (c := (∑ x ∈ S, 2 * |V x|).toNNReal * ‖d‖) ?_
      (measurable_fderiv_apply_const ℝ G d).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
    · exact (cd d).integrable_of_hasCompactSupport (compact_der hc d)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hGl) (norm_nonneg _))
  have iB : Integrable fun ζ => dotC (errStar v ζ) (gradC φ ζ) := by
    have hm : AEStronglyMeasurable (fun ζ => dotC (errStar v ζ) (gradC φ ζ)) volume := by
      refine Measurable.aestronglyMeasurable ?_
      exact Complex.measurable_re.comp
        ((Complex.continuous_conj.measurable.comp (measurable_errStar v)).mul (measurable_gradC φ))
    have i1 : Integrable fun ζ => |K| * ‖der φ 1 ζ‖ + |K| * ‖der φ Complex.I ζ‖ :=
      (((cd 1).integrable_of_hasCompactSupport (compact_der hc 1)).norm.const_mul _).add
        (((cd Complex.I).integrable_of_hasCompactSupport (compact_der hc Complex.I)).norm.const_mul _)
    refine i1.mono' hm ?_
    filter_upwards [hB] with ζ hζ
    have e1 : dotC (errStar v ζ) (gradC φ ζ) =
        (errStar v ζ).re * der φ 1 ζ + (errStar v ζ).im * der φ Complex.I ζ := by
      simp only [dotC, gradC, der, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [e1]
    by_cases hs : ζ ∈ tsupport φ
    · have hb := (hζ (hsupp hs)).trans (le_abs_self K)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (norm_nonneg _)
    · simp [der_eq_zero hs]
  have pV : ∀ d, ∫ ζ, interp V ζ * der (der φ d) d ζ = -∫ ζ, fderiv ℝ (interp V) ζ d * der φ d ζ := fun d =>
    parts_lipschitz hsm hc hGl (fun ζ hζ => heq ζ (hsupp hζ)) d
  have pQ := fun d => parts_quad hsm hc he x₀ σ d
  have hsq := sq_add_sq_of_norm he
  have eQ : (∫ ζ, quad σ (height e x₀ ζ) * der (der φ 1) 1 ζ) +
      (∫ ζ, quad σ (height e x₀ ζ) * der (der φ Complex.I) Complex.I ζ) = ∫ ζ, φ ζ := by
    rw [pQ, pQ]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [← add_mul, hsq, one_mul]
  have lhs : ∫ ζ, (interp V ζ - quad σ (height e x₀ ζ)) * lapC φ ζ =
      -(∫ ζ, fderiv ℝ (interp V) ζ 1 * der φ 1 ζ) - (∫ ζ, fderiv ℝ (interp V) ζ Complex.I * der φ Complex.I ζ) -
        ∫ ζ, φ ζ := by
    have e1 : (fun ζ => (interp V ζ - quad σ (height e x₀ ζ)) * lapC φ ζ) = fun ζ =>
        (interp V ζ * der (der φ 1) 1 ζ + interp V ζ * der (der φ Complex.I) Complex.I ζ) -
          (quad σ (height e x₀ ζ) * der (der φ 1) 1 ζ +
            quad σ (height e x₀ ζ) * der (der φ Complex.I) Complex.I ζ) := by
      funext ζ
      rw [lapC_eq hsm]
      ring
    have a1 := idd _ hFc 1
    have a2 := idd _ hFc Complex.I
    have b1 := idd _ hQc.continuousOn 1
    have b2 := idd _ hQc.continuousOn Complex.I
    have s1 := integral_sub (a1.add a2) (b1.add b2)
    simp only [Pi.add_apply] at s1
    rw [e1, s1, integral_add a1 a2, integral_add b1 b2, eQ, pV, pV]
    ring
  have hw := hW v z R hin φ h1 hc hsupp
  have rhs : (∫ ζ, fderiv ℝ (interp V) ζ 1 * der φ 1 ζ) +
      (∫ ζ, fderiv ℝ (interp V) ζ Complex.I * der φ Complex.I ζ) - (∫ ζ, dotC (errStar v ζ) (gradC φ ζ)) =
        -∫ ζ, φ ζ := by
    rw [← hw, ← integral_add (idV 1) (idV Complex.I)]
    have s1 := integral_sub ((idV 1).add (idV Complex.I)) iB
    simp only [Pi.add_apply] at s1
    rw [← s1]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [dotC, gradC, der, ← hV, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [lhs]
  linarith

/-- The Laplacian of an affine function on the lattice vanishes. -/
theorem lap_affine (p z : ℂ) (q : ℝ) (x : Z2) : lap (fun y => dotC p (toC y - z) + q) x = 0 := by
  simp only [lap, Fin.sum_univ_four, dotC, toC, step, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_neg,
    Int.cast_one, Int.cast_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem diff_affine (p z : ℂ) (q : ℝ) (i : Fin 2) (x : Z2) :
    diff (fun y => dotC p (toC y - z) + q) i x = dotC p (toC (unitStep i)) := by
  simp only [diff, toC_add, dotC, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im]
  ring

/-- The energy of one period gives bounded second differences in the middle of the slab. -/
lemma secondBound_of_period {τ : Z2} {x₀ : ℂ} {σ H CE C₂ : ℝ} {v : Z2 → ℤ} (hτ : Int.gcd (τ 0) (τ 1) = 1)
    (hv : IsSlabSolution τ x₀ σ H v) (hE : Period CE τ x₀ σ H v) (hCE : 0 < CE) (hC₂ : 0 < C₂)
    (h2 : ∀ (R : ℝ) (z : Z2) (f : Z2 → ℝ) (b : Fin 2 → Z2 → ℝ), 20 ≤ R →
      (∀ x ∈ latBall (toC z) (4 * R), lap f x = divg b x ∧ ∀ i, |b i x| ≤ 1) → ∀ d e : Fin 4,
        |sdiff d (sdiff e f) z| ≤ C₂ * (1 + Real.sqrt (latMean (fun x => ∑ i, diff f i x ^ 2) (toC z) (4 * R)) / R))
    (hH0 : 0 ≤ H) (big : ∀ (c : ℝ) (k : ℕ), c ≤ 10 ^ 20 → k ≤ 22 → c * ‖toC τ‖ ^ k ≤ H)
    (bigC : ∀ (c : ℝ) (k : ℕ), c ≤ 10 ^ 20 → k ≤ 11 → c * (CE + 1) * ‖toC τ‖ ^ k ≤ H) :
    ∀ x : Z2, |height (normal τ) x₀ (toC x)| ≤ (1 - 1 / (200 * ‖toC τ‖ ^ 2)) * H →
      SecondBound v (2 * C₂ + 1) x := by
  have hp := (tau_facts hτ).1
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  have hn := norm_normal (τ := τ) hp0
  set n := normal τ with hnd
  set f := slabError τ x₀ σ v with hf
  have hb : ∀ (i : Fin 2) (x : Z2), |errField v i x| ≤ 1 := fun i x => (StackField_holds v).2.1 i x
  have hinflow : ∀ x : Z2, |height n x₀ (toC x)| < H → lap f x = divg (errField v) x := fun x hx =>
    lap_slabError hτ hv hx
  intro x hx d d'
  set R := H / (1600 * p ^ 2) with hR
  have hηR : (1 - 1 / (200 * p ^ 2)) * H = H - 8 * R := by rw [hR]; field_simp; ring
  have hR20 : 20 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]
    have := big (20 * 1600) 2 (by norm_num) (by norm_num)
    linarith
  have hRp : p ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]
    have := big 1600 3 (by norm_num) (by norm_num)
    nlinarith
  have hR0 : 0 < R := by linarith
  have hx' : |height n x₀ (toC x)| ≤ H - 8 * R := hηR ▸ hx
  have heq : ∀ y ∈ latBall (toC x) (4 * R), lap f y = divg (errField v) y ∧ ∀ i, |errField v i y| ≤ 1 := by
    intro y hy
    refine ⟨hinflow y ?_, fun i => hb i y⟩
    have := abs_height_le hn x₀ (toC y) (toC x) (Harmonic.mem_latBall.1 hy)
    linarith
  have h3 := h2 R x f (errField v) hR20 heq d d'
  have hmean : latMean (fun y => ∑ i, diff f i y ^ 2) (toC x) (4 * R) ≤ (60 * (CE + 1) * p) ^ 2 := by
    have hen := energy_ball hτ hv hE hCE.le hH0 (toC x) (ρ := 4 * R) (by positivity)
      (by linarith)
    rw [← hpd, ← hf] at hen
    have hcard : (2 * R) ^ 2 ≤ ((latBall (toC x) (4 * R)).card : ℝ) := by
      have := Harmonic.sq_le_card_latBall x (R := 2 * R) (by positivity)
      rwa [show 2 * (2 * R) = 4 * R by ring] at this
    have hcard0 : (0 : ℝ) < (latBall (toC x) (4 * R)).card := lt_of_lt_of_le (by positivity) hcard
    rw [latMean, div_le_iff₀ hcard0]
    have h4 : CE * H * (2 * (4 * R) + p) ≤ CE * H * (9 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have eH : H = 1600 * p ^ 2 * R := by rw [hR]; field_simp
    have h5 : CE * H * (9 * R) ≤ (60 * (CE + 1) * p) ^ 2 * (2 * R) ^ 2 := by
      rw [eH]
      have h6 : CE ≤ (CE + 1) ^ 2 := by nlinarith
      have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 14400 * p ^ 2 * R ^ 2)
      nlinarith [h7]
    exact (hen.trans (h4.trans h5)).trans (mul_le_mul_of_nonneg_left hcard (sq_nonneg _))
  have hsq : Real.sqrt (latMean (fun y => ∑ i, diff f i y ^ 2) (toC x) (4 * R)) / R ≤ 1 := by
    rw [div_le_one hR0]
    refine (Real.sqrt_le_sqrt hmean).trans ?_
    rw [Real.sqrt_sq (by positivity), hR, le_div_iff₀ (by positivity)]
    have := bigC 96000 3 (by norm_num) (by norm_num)
    nlinarith
  have h4 : |sdiff d (sdiff d' f) x| ≤ 2 * C₂ :=
    h3.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsq hC₂.le])
  have h5 := abs_sdiff_quad hn x₀ σ d d' x
  have e : sdiff d (sdiff d' fun y => (v y : ℝ) / 4) x = sdiff d (sdiff d' f) x +
      sdiff d (sdiff d' fun y => quad σ (height n x₀ (toC y))) x := by
    simp only [sdiff, hf, slabError, ← hnd]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h4 h5)

/-- The sup bound of the error times the scale is at most the square of the radius. -/
lemma sup_mul_scale_le_sq {CE H p : ℝ} (hCE : 0 < CE) (hp : 1 ≤ p) (hH1 : 1 ≤ H)
    (hsbig : 10 ^ 10 * (CE + 1) * p ^ 11 ≤ Real.sqrt H) :
    (1 + 5 * H * Real.sqrt (CE * H * p) + 1) * (100 * p ^ 6) ≤ (H / (400 * p ^ 2)) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hH0 : 0 ≤ H := by linarith
  set s := Real.sqrt H with hs
  have hs2 : s ^ 2 = H := Real.sq_sqrt hH0
  set R := H / (400 * p ^ 2) with hR
  set T : ℝ := 100 * p ^ 6 with hT
  set M : ℝ := 1 + 5 * H * Real.sqrt (CE * H * p) with hM
  have hT0 : 0 < T := by positivity
  have hsq : Real.sqrt (CE * H * p) ≤ (CE + 1) * p * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : CE * p ≤ (CE + 1) ^ 2 * p ^ 2 := by
      have a : CE ≤ (CE + 1) ^ 2 := by nlinarith
      have b : p ≤ p ^ 2 := by nlinarith
      exact mul_le_mul a b hp0.le (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right h1 hH0
    rw [mul_pow, mul_pow, hs2]
    linarith
  have hs1 : 1 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hH0]; simpa using hH1
  have hX : 1 ≤ (CE + 1) * p * s ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hp) (one_le_pow₀ hs1)
  have hM1 : M + 1 ≤ 7 * ((CE + 1) * p * s ^ 3) := by
    have h1 : 5 * H * Real.sqrt (CE * H * p) ≤ 5 * H * ((CE + 1) * p * s) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e : 5 * H * ((CE + 1) * p * s) = 5 * ((CE + 1) * p * s ^ 3) := by rw [← hs2]; ring
    linarith
  have e : R ^ 2 = s ^ 3 * s / (160000 * p ^ 4) := by
    rw [hR, ← hs2]; ring
  refine (mul_le_mul_of_nonneg_right hM1 hT0.le).trans ?_
  rw [e, le_div_iff₀ (by positivity), hT]
  have h1 : 112000000 * (CE + 1) * p ^ 11 ≤ s := by
    refine le_trans ?_ hsbig
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.sqrt_nonneg H) 3)
  rw [← hs] at h3
  refine le_trans (le_of_eq ?_) h3
  ring

end SlabLocal

open SlabLocal Harmonic in
set_option maxHeartbeats 400000 in
/-- **Uniform local estimates** in the middle of the slab. -/
theorem SlabLocal_of (hIA : InteriorAffine) : SlabLocal := by
  have hBd : ErrStarBound := ErrStarBound_holds
  have hW : InterpWeakEquation := InterpWeakEquation_holds
  obtain ⟨CE, hCE, hEn⟩ := SlabEnergy_holds
  obtain ⟨C₂, hC₂, h2⟩ := secondDifferencesEnergy_holds 1 one_pos
  set KV : ℝ := 2 * C₂ + 1 with hKV
  have hKV0 : 0 < KV := by positivity
  obtain ⟨KB, hKB, hB⟩ := hBd KV hKV0
  obtain ⟨CI, hCI, hI⟩ := hIA
  obtain ⟨CL, hCL, hL⟩ := LatticeEnergy_holds
  set K : ℝ := max 1 (CI * (KB + 1)) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨max KV (25 * CL * K ^ 2), lt_of_lt_of_le hKV0 (le_max_left _ _), fun τ hτ => ?_⟩
  obtain ⟨hp, hzd⟩ := tau_facts hτ
  rw [hzd]
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  have hn := norm_normal (τ := τ) hp0
  refine ⟨(10 ^ 10 * (CE + 1) * p ^ 11) ^ 2, fun x₀ σ H v hH hv => ?_⟩
  set n := normal τ with hnd
  -- the size of `H`
  have hH0 : 0 ≤ H := (sq_nonneg _).trans hH
  set s := Real.sqrt H with hs
  have hs2 : s ^ 2 = H := Real.sq_sqrt hH0
  have hsbig : 10 ^ 10 * (CE + 1) * p ^ 11 ≤ s := Real.le_sqrt_of_sq_le hH
  have hp11 : 1 ≤ p ^ 11 := one_le_pow₀ hp
  have big : ∀ (c : ℝ) (k : ℕ), c ≤ 10 ^ 20 → k ≤ 22 → c * p ^ k ≤ H := by
    intro c k hc hk
    have h1 : c * p ^ k ≤ 10 ^ 20 * p ^ 22 :=
      mul_le_mul hc (pow_le_pow_right₀ hp hk) (pow_nonneg hp0.le _) (by positivity)
    have h2 : 10 ^ 10 * p ^ 11 ≤ 10 ^ 10 * (CE + 1) * p ^ 11 := by
      have : 0 ≤ CE * p ^ 11 := by positivity
      nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have e : (10 ^ 10 * p ^ 11 : ℝ) ^ 2 = 10 ^ 20 * p ^ 22 := by ring
    linarith
  have bigC : ∀ (c : ℝ) (k : ℕ), c ≤ 10 ^ 20 → k ≤ 11 → c * (CE + 1) * p ^ k ≤ H := by
    intro c k hc hk
    have h1 : c * (CE + 1) * p ^ k ≤ 10 ^ 20 * (CE + 1) ^ 2 * p ^ 22 := by
      have a : c * (CE + 1) ≤ 10 ^ 20 * (CE + 1) ^ 2 := by
        refine mul_le_mul hc ?_ (by positivity) (by positivity)
        nlinarith
      exact mul_le_mul a (pow_le_pow_right₀ hp (by omega)) (pow_nonneg hp0.le _) (by positivity)
    have e : (10 ^ 10 * (CE + 1) * p ^ 11 : ℝ) ^ 2 = 10 ^ 20 * (CE + 1) ^ 2 * p ^ 22 := by ring
    linarith
  have hH1 : 1 ≤ H := by simpa using big 1 0 (by norm_num) (by norm_num)
  have hE : Period CE τ x₀ σ H v := fun S hS => by
    have := hEn τ hτ x₀ σ H v hH1 hv S hS
    rwa [hzd] at this
  set f := slabError τ x₀ σ v with hf
  have hb : ∀ (i : Fin 2) (x : Z2), |errField v i x| ≤ 1 := fun i x => (StackField_holds v).2.1 i x
  have hinflow : ∀ x : Z2, |height n x₀ (toC x)| < H → lap f x = divg (errField v) x := fun x hx =>
    lap_slabError hτ hv hx
  -- bounded second differences
  have second : ∀ x : Z2, |height n x₀ (toC x)| ≤ (1 - 1 / (200 * p ^ 2)) * H → SecondBound v KV x :=
    secondBound_of_period hτ hv hE hCE hC₂ h2 hH0 big bigC
  refine ⟨fun x hx d d' => (second x hx d d').trans (le_max_left _ _), fun z hz => ?_⟩
  -- the local energy
  set R := H / (400 * p ^ 2) with hR
  set T : ℝ := 100 * p ^ 6 with hT
  have hR0 : 0 < R := by positivity
  have hp6 : 1 ≤ p ^ 6 := one_le_pow₀ hp
  have hT100 : 100 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hz' : |height n x₀ z| ≤ H - 4 * R := by
    have e : (1 - 1 / (100 * p ^ 2)) * H = H - 4 * R := by rw [hR]; field_simp; ring
    exact e ▸ hz
  have hη : (1 - 1 / (200 * p ^ 2)) * H = H - 2 * R := by rw [hR]; field_simp; ring
  have h4R : 4 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]
    have := big 1600 2 (by norm_num) (by norm_num)
    linarith
  have hTR : 100 * T ≤ R := by
    rw [hR, hT, le_div_iff₀ (by positivity)]
    have := big 4000000 8 (by norm_num) (by norm_num)
    nlinarith
  have hball : ∀ ζ ∈ ball z R, |height n x₀ ζ| ≤ H - 3 * R := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have := abs_height_le hn x₀ ζ z hζ.le
    linarith
  -- the field
  have hBae : ∀ᵐ ζ, ζ ∈ ball z R → ‖errStar v ζ‖ ≤ KB := by
    filter_upwards [ae_off_lines] with ζ hζ hmem
    refine hB v ζ hζ.1 hζ.2 fun x hx => second x ?_
    have := abs_height_le hn x₀ (toC x) ζ hx
    have := hball ζ hmem
    rw [hη]
    linarith
  -- the sup bound
  set M : ℝ := 1 + 5 * H * Real.sqrt (CE * H * p) with hM
  have hFM : ∀ ζ ∈ ball z R, |interp (fun x => (v x : ℝ) / 4) ζ - quad σ (height n x₀ ζ)| ≤ M + 1 := by
    intro ζ hζ
    have h1 : |interp f ζ| ≤ M := by
      refine abs_interp_le f ζ M fun x hx => ?_
      have := abs_height_le hn x₀ (toC x) ζ hx
      have := hball ζ hζ
      exact abs_slabError_le hτ hv hE hH1 x (by linarith)
    have h2 := abs_interp_quad hn x₀ σ ζ
    have e : interp f ζ = interp (fun x => (v x : ℝ) / 4) ζ -
        interp (fun x => quad σ (height n x₀ (toC x))) ζ := by
      rw [← interp_sub]
      rfl
    have e2 : interp (fun x => (v x : ℝ) / 4) ζ - quad σ (height n x₀ ζ) = interp f ζ +
        (interp (fun x => quad σ (height n x₀ (toC x))) ζ - quad σ (height n x₀ ζ)) := by
      rw [e]; ring
    rw [e2]
    exact (abs_add_le _ _).trans (add_le_add h1 (h2.trans (by norm_num)))
  have hMT : (M + 1) * T ≤ R ^ 2 := sup_mul_scale_le_sq hCE hp hH1 hsbig
  -- the affine approximation
  have hin : ∀ x : Z2, ‖toC x - z‖ ≤ R + 4 → inflow v x = 1 := by
    intro x hx
    refine hv.2.1 x ?_
    have := abs_height_le hn x₀ (toC x) z hx
    linarith
  set F : ℂ → ℝ := fun ζ => interp (fun x => (v x : ℝ) / 4) ζ - quad σ (height n x₀ ζ) with hF
  have hFc : ContinuousOn F (ball z R) := by
    have hQc : Continuous fun ζ => quad σ (height n x₀ ζ) := by unfold quad height; fun_prop
    refine ContinuousOn.sub (fun ζ hζ => ?_) hQc.continuousOn
    set S := latBall z (R + 3) with hS
    have heq : interp (fun x => (v x : ℝ) / 4) =ᶠ[𝓝 ζ] tsum2 S fun x => (v x : ℝ) / 4 := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with w hw
      refine interp_eq_tsum2 _ S w fun x hx => ?_
      rw [hS, mem_latBall]
      rw [mem_ball, dist_eq_norm] at hw
      linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) w z]
    exact ((lipschitz_tsum2 S _).continuous.continuousAt.congr heq.symm).continuousWithinAt
  obtain ⟨q₁, q₀, haff⟩ := hI KB (M + 1) R T z F (errStar v) hT0 hTR hFc
    (measurable_errStar v).aestronglyMeasurable hBae hFM (fun φ hφ => weak hW hn x₀ σ z R KB hin hBae φ hφ)
  -- the energy on the lattice
  set A : Z2 → ℝ := fun y => dotC q₁ (toC y - z) + q₀ with hA
  set g : Z2 → ℝ := fun y => f y - A y with hg
  have hquad : (M + 1) * T ^ 2 / R ^ 2 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hMT hT0.le
    nlinarith
  have hgb : ∀ y ∈ latBall z (2 * (5 * T) + 2), |g y| ≤ K * (5 * T) := by
    intro y hy
    rw [mem_latBall] at hy
    have h1 := haff (toC y) (hy.trans (by linarith))
    have h2 : F (toC y) = f y := by
      have e : interp (fun x => (v x : ℝ) / 4) (toC y) = (v y : ℝ) / 4 := by
        have e0 : (![y 0, y 1] : Z2) = y := by
          funext k; fin_cases k <;> rfl
        simp [interp, toC, e0]
      simp only [hF, e, hf, slabError, ← hnd]
    rw [h2] at h1
    have h3 : CI * (KB * T + (M + 1) * T ^ 2 / R ^ 2) ≤ CI * (KB + 1) * T := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hCI.le
    have h4 : CI * (KB + 1) * T ≤ K * (5 * T) :=
      mul_le_mul (le_max_right _ _) (by linarith) hT0.le (le_trans zero_le_one hK1)
    exact (h1.trans h3).trans h4
  have hlap : ∀ y ∈ latBall z (2 * (5 * T)), lap g y = divg (errField v) y + (fun _ => (0 : ℝ)) y ∧
      |(fun _ => (0 : ℝ)) y| ≤ K / (5 * T) := by
    intro y hy
    refine ⟨?_, by rw [abs_zero]; exact div_nonneg (le_trans zero_le_one hK1) (by positivity)⟩
    have h1 : lap g y = lap f y - lap A y := by
      simp only [lap, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hg]; ring
    have h2 : |height n x₀ (toC y)| < H := by
      have := abs_height_le hn x₀ (toC y) z (mem_latBall.1 hy)
      linarith
    rw [h1, hinflow y h2, hA, lap_affine, sub_zero, add_zero]
  have hen := hL K (5 * T) z g (fun _ => 0) (errField v) (by linarith) hlap
    (fun y hy => ⟨hgb y hy, fun i => (hb i y).trans hK1⟩)
  refine ⟨fun i => dotC q₁ (toC (unitStep i)), ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  have e : ∀ (i : Fin 2) (x : Z2),
      diff (fun y => (v y : ℝ) / 4 - quad σ (height n x₀ (toC y))) i x - dotC q₁ (toC (unitStep i)) =
        diff g i x := by
    intro i x
    have h1 := diff_affine q₁ z q₀ i x
    have h2 : diff g i x = diff f i x - diff A i x := by
      simp only [diff, hg]; ring
    have h3 : (fun y => (v y : ℝ) / 4 - quad σ (height n x₀ (toC y))) = f := by
      funext y
      simp only [hf, slabError, ← hnd]
    rw [h2, h3, hA, h1]
  rw [localEnergy, div_le_iff₀ (pow_pos hT0 2)]
  simp only [e]
  refine hen.trans (le_of_eq ?_)
  ring

/-- **The local estimates in the slab**, with no hypotheses. -/
theorem SlabLocal_holds : SlabLocal :=
  SlabLocal_of (InteriorAffine_of CauchyPotential_holds CauchyLocal_holds weakHarmonic_holds)

end AlignedRotor
