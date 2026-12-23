import LaplacianGrowth.Rotor.Aligned.SlabDefs
import LaplacianGrowth.Rotor.Aligned.Slab
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Long
import LaplacianGrowth.Rotor.Aligned.SlabLocal

/-!
# The cylinder lemma

A periodic solution in a slab much wider than the band `|h₀| ≤ L` is taken. The flux estimate controls the means of
`I V - Q` over the tangent periods, the bound for the second differences controls its oscillation on one period, and a
multiple of four is subtracted to fix the constant.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

namespace Cylinder

/-! ### Piecewise linear interpolation -/

/-- Piecewise linear interpolation of a sequence. -/
noncomputable def line (a : ℤ → ℝ) (x : ℝ) : ℝ := a ⌊x⌋ + Int.fract x * (a (⌊x⌋ + 1) - a ⌊x⌋)

lemma abs_sub_le_of_le (a : ℤ → ℝ) (M : ℝ) (n m : ℤ) (h : n ≤ m) (hs : ∀ k, n ≤ k → k < m → |a (k + 1) - a k| ≤ M) :
    |a m - a n| ≤ M * ((m : ℝ) - n) := by
  induction m, h using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    have h1 := ih fun k hk hk' => hs k hk (by omega)
    have h2 := hs m hm (by omega)
    have h3 := abs_sub_le (a (m + 1)) (a m) (a n)
    push_cast
    linarith

lemma abs_sub_le_of_steps (a : ℤ → ℝ) (M : ℝ) (n m : ℤ)
    (hs : ∀ k, min n m ≤ k → k < max n m → |a (k + 1) - a k| ≤ M) : |a m - a n| ≤ M * |(m : ℝ) - n| := by
  rcases le_total n m with h | h
  · rw [min_eq_left h, max_eq_right h] at hs
    rw [abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 h))]
    exact abs_sub_le_of_le a M n m h hs
  · rw [min_eq_right h, max_eq_left h] at hs
    rw [abs_sub_comm, abs_sub_comm (m : ℝ), abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 h))]
    exact abs_sub_le_of_le a M m n h hs

lemma line_sub_le (a : ℤ → ℝ) (M : ℝ) (A B : ℤ) (hs : ∀ k, A ≤ k → k ≤ B → |a (k + 1) - a k| ≤ M) (x y : ℝ)
    (hx : (A : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ B) : |line a y - line a x| ≤ M * (y - x) := by
  have nA : A ≤ ⌊x⌋ := Int.le_floor.2 hx
  have mB : ⌊y⌋ ≤ B := (Int.floor_le_floor hy).trans (Int.floor_intCast B).le
  have nm : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_le_floor hxy
  have s1 := hs ⌊x⌋ nA (nm.trans mB)
  have M0 : 0 ≤ M := (abs_nonneg _).trans s1
  have ex := Int.floor_add_fract x
  have ey := Int.floor_add_fract y
  have fx0 := Int.fract_nonneg x
  have fx1 := Int.fract_lt_one x
  have fy0 := Int.fract_nonneg y
  unfold line
  rcases nm.eq_or_lt with e | lt
  · rw [← e] at ey ⊢
    have d : Int.fract y - Int.fract x = y - x := by linarith
    rw [show a ⌊x⌋ + Int.fract y * (a (⌊x⌋ + 1) - a ⌊x⌋) - (a ⌊x⌋ + Int.fract x * (a (⌊x⌋ + 1) - a ⌊x⌋))
        = (Int.fract y - Int.fract x) * (a (⌊x⌋ + 1) - a ⌊x⌋) by ring, d, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hxy), mul_comm M]
    exact mul_le_mul_of_nonneg_left s1 (sub_nonneg.2 hxy)
  · have s2 := hs ⌊y⌋ (nA.trans nm) mB
    have mid := abs_sub_le_of_le a M (⌊x⌋ + 1) ⌊y⌋ (by omega) fun k hk hk' => hs k (by omega) (by omega)
    push_cast at mid
    have t1 : |Int.fract y * (a (⌊y⌋ + 1) - a ⌊y⌋)| ≤ Int.fract y * M := by
      rw [abs_mul, abs_of_nonneg fy0]
      exact mul_le_mul_of_nonneg_left s2 fy0
    have t2 : |(1 - Int.fract x) * (a (⌊x⌋ + 1) - a ⌊x⌋)| ≤ (1 - Int.fract x) * M := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Int.fract x)]
      exact mul_le_mul_of_nonneg_left s1 (by linarith)
    rw [show a ⌊y⌋ + Int.fract y * (a (⌊y⌋ + 1) - a ⌊y⌋) - (a ⌊x⌋ + Int.fract x * (a (⌊x⌋ + 1) - a ⌊x⌋))
        = Int.fract y * (a (⌊y⌋ + 1) - a ⌊y⌋) + (a ⌊y⌋ - a (⌊x⌋ + 1))
          + (1 - Int.fract x) * (a (⌊x⌋ + 1) - a ⌊x⌋) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have e : Int.fract y * M + M * ((⌊y⌋ : ℝ) - (⌊x⌋ + 1)) + (1 - Int.fract x) * M = M * (y - x) := by
      linear_combination M * ey - M * ex
    linarith

lemma line_lip (a : ℤ → ℝ) (M : ℝ) (A B : ℤ) (hs : ∀ k, A ≤ k → k ≤ B → |a (k + 1) - a k| ≤ M) (x y : ℝ)
    (hx : (A : ℝ) ≤ x ∧ x ≤ B) (hy : (A : ℝ) ≤ y ∧ y ≤ B) : |line a y - line a x| ≤ M * |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact line_sub_le a M A B hs x y hx.1 h hy.2
  · rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 h)]
    exact line_sub_le a M A B hs y x hy.1 h hx.2

/-! ### The bilinear interpolant where the first differences are bounded -/

lemma mk_add_zero (i j : ℤ) : (![i, j] : Z2) + unitStep 0 = ![i + 1, j] := by
  ext k; fin_cases k <;> simp [unitStep]

lemma mk_add_one (i j : ℤ) : (![i, j] : Z2) + unitStep 1 = ![i, j + 1] := by
  ext k; fin_cases k <;> simp [unitStep]

lemma interp_sub_le (g : Z2 → ℝ) (M : ℝ) (c : Z2) (N : ℤ)
    (hg : ∀ x : Z2, (∀ i, c i - N ≤ x i ∧ x i ≤ c i + N + 1) → ∀ j, |g (x + unitStep j) - g x| ≤ M)
    (z w : ℂ) (zr : |z.re - c 0| ≤ N) (zi : |z.im - c 1| ≤ N) (wr : |w.re - c 0| ≤ N) (wi : |w.im - c 1| ≤ N) :
    |interp g w - interp g z| ≤ M * (|w.re - z.re| + |w.im - z.im|) := by
  have box : ∀ (u : ℝ) (i : Fin 2), |u - c i| ≤ N →
      (((c i - N : ℤ) : ℝ) ≤ u ∧ u ≤ ((c i + N : ℤ) : ℝ)) ∧ c i - N ≤ ⌊u⌋ ∧ ⌊u⌋ ≤ c i + N := by
    intro u i h
    rw [abs_le] at h
    have h1 : ((c i - N : ℤ) : ℝ) ≤ u := by push_cast; linarith
    have h2 : u ≤ ((c i + N : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨⟨h1, h2⟩, Int.le_floor.2 h1, (Int.floor_le_floor h2).trans (Int.floor_intCast _).le⟩
  -- along a row, then along a column
  have hor : ∀ y u u' : ℝ, |y - c 1| ≤ N → |u - c 0| ≤ N → |u' - c 0| ≤ N →
      |interp g ⟨u', y⟩ - interp g ⟨u, y⟩| ≤ M * |u' - u| := by
    intro y u u' hy hu hu'
    have row : ∀ j : ℤ, c 1 - N ≤ j → j ≤ c 1 + N + 1 →
        |line (fun i => g ![i, j]) u' - line (fun i => g ![i, j]) u| ≤ M * |u' - u| := by
      intro j j1 j2
      refine line_lip _ M (c 0 - N) (c 0 + N) (fun k k1 k2 => ?_) u u' (box u 0 hu).1 (box u' 0 hu').1
      have h := hg ![k, j] (fun i => by
        fin_cases i
        · simp; omega
        · simp; omega) 0
      rwa [mk_add_zero] at h
    have e : ∀ s : ℝ, interp g ⟨s, y⟩ = (1 - Int.fract y) * line (fun i => g ![i, ⌊y⌋]) s
        + Int.fract y * line (fun i => g ![i, ⌊y⌋ + 1]) s := fun s => by
      simp only [interp, line]; ring
    have r0 := row ⌊y⌋ (box y 1 hy).2.1 (by have := (box y 1 hy).2.2; omega)
    have r1 := row (⌊y⌋ + 1) (by have := (box y 1 hy).2.1; omega) (by have := (box y 1 hy).2.2; omega)
    have f0 := Int.fract_nonneg y
    have f1 : 0 ≤ 1 - Int.fract y := by linarith [Int.fract_lt_one y]
    rw [e, e]
    refine (le_of_eq (congrArg abs (show _ = (1 - Int.fract y) *
        (line (fun i => g ![i, ⌊y⌋]) u' - line (fun i => g ![i, ⌊y⌋]) u)
        + Int.fract y * (line (fun i => g ![i, ⌊y⌋ + 1]) u' - line (fun i => g ![i, ⌊y⌋ + 1]) u) by ring))).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg f0, abs_of_nonneg f1]
    refine (add_le_add (mul_le_mul_of_nonneg_left r0 f1) (mul_le_mul_of_nonneg_left r1 f0)).trans_eq ?_
    ring
  have ver : ∀ u y y' : ℝ, |u - c 0| ≤ N → |y - c 1| ≤ N → |y' - c 1| ≤ N →
      |interp g ⟨u, y'⟩ - interp g ⟨u, y⟩| ≤ M * |y' - y| := by
    intro u y y' hu hy hy'
    have col : ∀ i : ℤ, c 0 - N ≤ i → i ≤ c 0 + N + 1 →
        |line (fun j => g ![i, j]) y' - line (fun j => g ![i, j]) y| ≤ M * |y' - y| := by
      intro i i1 i2
      refine line_lip _ M (c 1 - N) (c 1 + N) (fun k k1 k2 => ?_) y y' (box y 1 hy).1 (box y' 1 hy').1
      have h := hg ![i, k] (fun l => by
        fin_cases l
        · simp; omega
        · simp; omega) 1
      rwa [mk_add_one] at h
    have e : ∀ s : ℝ, interp g ⟨u, s⟩ = (1 - Int.fract u) * line (fun j => g ![⌊u⌋, j]) s
        + Int.fract u * line (fun j => g ![⌊u⌋ + 1, j]) s := fun s => by
      simp only [interp, line]; ring
    have r0 := col ⌊u⌋ (box u 0 hu).2.1 (by have := (box u 0 hu).2.2; omega)
    have r1 := col (⌊u⌋ + 1) (by have := (box u 0 hu).2.1; omega) (by have := (box u 0 hu).2.2; omega)
    have f0 := Int.fract_nonneg u
    have f1 : 0 ≤ 1 - Int.fract u := by linarith [Int.fract_lt_one u]
    rw [e, e]
    refine (le_of_eq (congrArg abs (show _ = (1 - Int.fract u) *
        (line (fun j => g ![⌊u⌋, j]) y' - line (fun j => g ![⌊u⌋, j]) y)
        + Int.fract u * (line (fun j => g ![⌊u⌋ + 1, j]) y' - line (fun j => g ![⌊u⌋ + 1, j]) y) by ring))).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg f0, abs_of_nonneg f1]
    refine (add_le_add (mul_le_mul_of_nonneg_left r0 f1) (mul_le_mul_of_nonneg_left r1 f0)).trans_eq ?_
    ring
  have h1 := hor z.im z.re w.re zi zr wr
  have h2 := ver w.re z.im w.im wr zi wi
  simp only [Complex.eta] at h1 h2
  have h3 := abs_sub_le (interp g w) (interp g ⟨w.re, z.im⟩) (interp g z)
  rw [mul_add]
  linarith

/-! ### The oscillation on one period -/

lemma interp_add_period {v : Z2 → ℤ} {τ : Z2} (per : ∀ x, v (x + τ) = v x) (z : ℂ) :
    interp (fun x => (v x : ℝ) / 4) (z + toC τ) = interp (fun x => (v x : ℝ) / 4) z := by
  have hr : (z + toC τ).re = z.re + (τ 0 : ℝ) := rfl
  have hi : (z + toC τ).im = z.im + (τ 1 : ℝ) := rfl
  have e : ∀ a b : ℤ, v ![a + τ 0, b + τ 1] = v ![a, b] := fun a b => by
    rw [show (![a + τ 0, b + τ 1] : Z2) = ![a, b] + τ by ext k; fin_cases k <;> simp]
    exact per _
  have e1 : ∀ a b : ℤ, v ![a + τ 0 + 1, b + τ 1] = v ![a + 1, b] := fun a b => by
    rw [add_right_comm]; exact e _ _
  have e2 : ∀ a b : ℤ, v ![a + τ 0, b + τ 1 + 1] = v ![a, b + 1] := fun a b => by
    rw [add_right_comm b]; exact e _ _
  have e3 : ∀ a b : ℤ, v ![a + τ 0 + 1, b + τ 1 + 1] = v ![a + 1, b + 1] := fun a b => by
    rw [add_right_comm a, add_right_comm b]; exact e _ _
  simp only [interp, hr, hi, Int.floor_add_intCast, Int.fract_add_intCast, e, e1, e2, e3]

lemma interp_sub_linear (f : Z2 → ℝ) (d0 d1 : ℝ) (z : ℂ) :
    interp (fun x => f x - (d0 * (x 0 : ℝ) + d1 * (x 1 : ℝ))) z = interp f z - (d0 * z.re + d1 * z.im) := by
  simp only [interp, Int.fract, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- On a tangent period near which the second differences are bounded, the interpolant oscillates by `O(p²)`. -/
lemma oscillation {v : Z2 → ℤ} {τ : Z2} (per : ∀ x, v (x + τ) = v x) {p K : ℝ} (hp : ‖toC τ‖ = p) (p1 : 1 ≤ p)
    (K0 : 0 ≤ K) (z0 : ℂ) (second : ∀ x : Z2, ‖toC x - z0‖ ≤ 4 * p + 24 → SecondBound v K x) :
    ContinuousOn (fun t : ℝ => interp (fun x => (v x : ℝ) / 4) (z0 + t * toC τ)) (Icc 0 1) ∧
      ∀ a b : ℝ, |interp (fun x => (v x : ℝ) / 4) (z0 + a * toC τ) -
        interp (fun x => (v x : ℝ) / 4) (z0 + b * toC τ)| ≤ 80 * K * p ^ 2 := by
  set V : Z2 → ℝ := fun x => (v x : ℝ) / 4 with hV
  set c : Z2 := ![⌊z0.re⌋, ⌊z0.im⌋] with hc
  set N : ℤ := ⌈p⌉ + 2 with hN
  have Nlo : p + 2 ≤ N := by
    rw [hN]; push_cast; linarith [Int.le_ceil p]
  have Nhi : (N : ℝ) ≤ p + 3 := by
    rw [hN]; push_cast; linarith [Int.ceil_lt_add_one p]
  have N0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have cr : |z0.re - c 0| ≤ 1 := by
    have e : ((c 0 : ℤ) : ℝ) = ⌊z0.re⌋ := by simp [hc]
    rw [e, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have ci : |z0.im - c 1| ≤ 1 := by
    have e : ((c 1 : ℤ) : ℝ) = ⌊z0.im⌋ := by simp [hc]
    rw [e, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  -- the box of sites
  set Box : Z2 → Prop := fun x => ∀ i, c i - N ≤ x i ∧ x i ≤ c i + N + 1 with hBox
  have inBox : ∀ x, Box x → SecondBound v K x := by
    intro x hx
    refine second x ?_
    have co : ∀ (i : Fin 2) (u : ℝ), |u - c i| ≤ 1 → |(x i : ℝ) - u| ≤ N + 2 := by
      intro i u hu
      have h1 : -(N : ℝ) ≤ (x i : ℝ) - c i := by
        have h : -N ≤ x i - c i := by have := (hx i).1; omega
        exact_mod_cast h
      have h2 : (x i : ℝ) - c i ≤ N + 1 := by
        have h : x i - c i ≤ N + 1 := by have := (hx i).2; omega
        exact_mod_cast h
      rw [abs_le] at hu ⊢
      constructor <;> linarith
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(toC x - z0).re| ≤ N + 2 := co 0 z0.re cr
    have h2 : |(toC x - z0).im| ≤ N + 2 := co 1 z0.im ci
    linarith
  -- first differences vary little over the box
  have first : ∀ (i : Fin 2) (x : Z2), Box x → |diff V i x - diff V i c| ≤ K * (2 * (N + 1)) := by
    intro i x hx
    have step2 : ∀ (j : Fin 2) (y : Z2), Box y → |diff V i (y + unitStep j) - diff V i y| ≤ K := by
      intro j y hy
      have e : ∀ k : Fin 2, step (Fin.castLE (by norm_num) k) = unitStep k := fun k => by
        fin_cases k <;> (ext l; fin_cases l <;> simp [step, unitStep])
      have h := inBox y hy (Fin.castLE (by norm_num) j) (Fin.castLE (by norm_num) i)
      simp only [sdiff, e] at h
      exact h
    have path : ∀ (j : Fin 2) (base : ℤ → Z2), (∀ k, base k + unitStep j = base (k + 1)) → ∀ n m : ℤ,
        (∀ k, min n m ≤ k → k < max n m → Box (base k)) →
        |diff V i (base m) - diff V i (base n)| ≤ K * |(m : ℝ) - n| := by
      intro j base hb n m hbox
      refine abs_sub_le_of_steps (fun k => diff V i (base k)) K n m fun k k1 k2 => ?_
      have h := step2 j (base k) (hbox k k1 k2)
      rwa [hb] at h
    have x0 := hx 0
    have x1 := hx 1
    have h1 := path 0 (fun k => ![k, c 1]) (fun k => mk_add_zero k (c 1)) (c 0) (x 0) fun k k1 k2 l => by
      fin_cases l
      · simp; omega
      · simp; omega
    have h2 := path 1 (fun k => ![x 0, k]) (fun k => mk_add_one (x 0) k) (c 1) (x 1) fun k k1 k2 l => by
      fin_cases l
      · simp; omega
      · simp; omega
    have ec : (![c 0, c 1] : Z2) = c := by ext l; fin_cases l <;> rfl
    have ex : (![x 0, x 1] : Z2) = x := by ext l; fin_cases l <;> rfl
    simp only [ec] at h1
    simp only [ex] at h2
    have d : ∀ l : Fin 2, |(x l : ℝ) - c l| ≤ N + 1 := by
      intro l
      have h1 : -(N + 1 : ℝ) ≤ (x l : ℝ) - c l := by
        have h : -(N + 1) ≤ x l - c l := by have := (hx l).1; omega
        exact_mod_cast h
      have h2 : (x l : ℝ) - c l ≤ N + 1 := by
        have h : x l - c l ≤ N + 1 := by have := (hx l).2; omega
        exact_mod_cast h
      exact abs_le.2 ⟨h1, h2⟩
    have t := abs_sub_le (diff V i x) (diff V i ![x 0, c 1]) (diff V i c)
    have m0 := mul_le_mul_of_nonneg_left (d 0) K0
    have m1 := mul_le_mul_of_nonneg_left (d 1) K0
    linarith
  -- subtract the linear function with the first differences at the centre
  set d0 : ℝ := diff V 0 c with hd0
  set d1 : ℝ := diff V 1 c with hd1
  set g : Z2 → ℝ := fun x => V x - (d0 * (x 0 : ℝ) + d1 * (x 1 : ℝ)) with hg
  set M : ℝ := K * (2 * (N + 1)) with hM
  have M0 : 0 ≤ M := mul_nonneg K0 (by have : (0 : ℝ) ≤ N := by exact_mod_cast N0
                                       linarith)
  have Mle : M ≤ 10 * K * p := by
    have h : 2 * ((N : ℝ) + 1) ≤ 10 * p := by linarith
    have h' := mul_le_mul_of_nonneg_left h K0
    rw [hM]; linarith
  have gdiff : ∀ x, Box x → ∀ j, |g (x + unitStep j) - g x| ≤ M := by
    intro x hx j
    have e : g (x + unitStep j) - g x = diff V j x - diff V j c := by
      fin_cases j
      · simp [hg, hd0, diff, unitStep]; ring
      · simp [hg, hd1, diff, unitStep]; ring
    rw [e]
    exact first j x hx
  set z : ℝ → ℂ := fun t => z0 + t * toC τ with hz
  have zre : ∀ t, (z t).re = z0.re + t * (τ 0 : ℝ) := fun t => by simp [hz, toC]
  have zim : ∀ t, (z t).im = z0.im + t * (τ 1 : ℝ) := fun t => by simp [hz, toC]
  have t0 : |(τ 0 : ℝ)| ≤ p := hp ▸ Complex.abs_re_le_norm (toC τ)
  have t1 : |(τ 1 : ℝ)| ≤ p := hp ▸ Complex.abs_im_le_norm (toC τ)
  have near : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → |(z t).re - c 0| ≤ N ∧ |(z t).im - c 1| ≤ N := by
    intro t ht
    have one : ∀ (u w s : ℝ), |u - w| ≤ 1 → |s| ≤ p → |u + t * s - w| ≤ N := by
      intro u w s h1 h2
      have h3 : |t * s| ≤ p := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h2
      have h4 := abs_add_le (u - w) (t * s)
      rw [show u + t * s - w = u - w + t * s by ring]
      linarith
    rw [zre, zim]
    exact ⟨one _ _ _ cr t0, one _ _ _ ci t1⟩
  set D : ℝ := d0 * (τ 0 : ℝ) + d1 * (τ 1 : ℝ) with hD
  have split : ∀ t, interp V (z t) = interp g (z t) + (d0 * z0.re + d1 * z0.im) + t * D := by
    intro t
    have h := interp_sub_linear V d0 d1 (z t)
    rw [← hg, zre, zim] at h
    rw [h, hD]
    ring
  have lip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |interp g (z a) - interp g (z b)| ≤ M * (2 * p) * |a - b| := by
    intro a ha b hb
    have h := interp_sub_le g M c N gdiff (z b) (z a) (near b hb).1 (near b hb).2 (near a ha).1 (near a ha).2
    rw [zre, zre, zim, zim, show z0.re + a * (τ 0 : ℝ) - (z0.re + b * τ 0) = (a - b) * τ 0 by ring,
      show z0.im + a * (τ 1 : ℝ) - (z0.im + b * τ 1) = (a - b) * τ 1 by ring, abs_mul, abs_mul] at h
    have m0 := mul_le_mul_of_nonneg_left t0 (abs_nonneg (a - b))
    have m1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg (a - b))
    have m2 : |a - b| * |(τ 0 : ℝ)| + |a - b| * |(τ 1 : ℝ)| ≤ 2 * p * |a - b| := by linarith
    exact h.trans ((mul_le_mul_of_nonneg_left m2 M0).trans_eq (by ring))
  have per1 : Function.Periodic (fun t => interp V (z t)) 1 := by
    intro t
    have e : z (t + 1) = z t + toC τ := by simp only [hz]; push_cast; ring
    simp only [e, hV, interp_add_period per]
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Dle : |D| ≤ M * (2 * p) := by
    have e : interp V (z 1) = interp V (z 0) := by
      have h := per1 0
      rwa [zero_add] at h
    rw [split, split] at e
    have h := lip 0 i0 1 i1
    rw [show D = interp g (z 0) - interp g (z 1) by linarith]
    simpa using h
  have full : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |interp V (z a) - interp V (z b)| ≤ M * (4 * p) * |a - b| := by
    intro a ha b hb
    rw [split, split, show interp g (z a) + (d0 * z0.re + d1 * z0.im) + a * D
      - (interp g (z b) + (d0 * z0.re + d1 * z0.im) + b * D) = (interp g (z a) - interp g (z b)) + (a - b) * D by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := lip a ha b hb
    have h2 := mul_le_mul_of_nonneg_left Dle (abs_nonneg (a - b))
    linarith
  refine ⟨?_, fun a b => ?_⟩
  · have h : LipschitzOnWith (Real.toNNReal (M * (4 * p))) (fun t => interp V (z t)) (Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [Real.coe_toNNReal _ (mul_nonneg M0 (by linarith)), Real.dist_eq, Real.dist_eq]
      exact full a ha b hb
    exact h.continuousOn
  · have red : ∀ s : ℝ, interp V (z s) = interp V (z (Int.fract s)) := by
      intro s
      have h := per1.sub_int_mul_eq ⌊s⌋ (x := s)
      rw [mul_one, Int.self_sub_floor] at h
      exact h.symm
    change |interp V (z a) - interp V (z b)| ≤ _
    rw [red a, red b]
    have fr : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    refine (full _ (fr a) _ (fr b)).trans ?_
    have ab : |Int.fract a - Int.fract b| ≤ 1 := by
      have h1 := fr a
      have h2 := fr b
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h1 := mul_le_mul_of_nonneg_left ab (mul_nonneg M0 (by linarith : (0 : ℝ) ≤ 4 * p))
    have h2 := mul_le_mul_of_nonneg_right Mle (by linarith : (0 : ℝ) ≤ 4 * p)
    have h3 : 0 ≤ K * p ^ 2 := mul_nonneg K0 (sq_nonneg _)
    nlinarith

/-! ### Coordinates of the cylinder -/

lemma norm_normal {τ : Z2} (h : 0 < ‖toC τ‖) : ‖normal τ‖ = 1 := by
  rw [normal, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h, div_self h.ne']

lemma conj_mul_normal {τ : Z2} (h : 0 < ‖toC τ‖) : (starRingEnd ℂ) (normal τ) * normal τ = 1 := by
  rw [Complex.conj_mul', norm_normal h]
  simp

/-- A point is the base point, plus its height along the normal, plus a multiple of the tangent. -/
lemma decompose {τ : Z2} (h : 0 < ‖toC τ‖) (x₀ w : ℂ) :
    ∃ s : ℝ, w = x₀ + (height (normal τ) x₀ w : ℂ) * normal τ + (s : ℂ) * toC τ := by
  set e := normal τ with he
  set q : ℂ := (starRingEnd ℂ) e * (w - x₀) with hq
  have q1 : height e x₀ w = q.re := rfl
  have w1 : w - x₀ = e * q := by
    rw [hq, ← mul_assoc, mul_comm e, conj_mul_normal h, one_mul]
  have Ie : Complex.I * e = -(toC τ / (‖toC τ‖ : ℂ)) := by
    rw [he, normal, ← mul_div_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_div]
  refine ⟨-(q.im / ‖toC τ‖), ?_⟩
  have w2 : w = x₀ + e * ((q.re : ℂ) + (q.im : ℂ) * Complex.I) := by
    rw [Complex.re_add_im, ← w1]; ring
  rw [q1]
  conv_lhs => rw [w2]
  push_cast
  linear_combination (q.im : ℂ) * Ie

lemma height_base {τ : Z2} (h : 0 < ‖toC τ‖) (x₀ : ℂ) (t : ℝ) : height (normal τ) x₀ (x₀ + t * normal τ) = t := by
  unfold height
  rw [add_sub_cancel_left, mul_left_comm, conj_mul_normal h, mul_one, Complex.ofReal_re]

lemma abs_height_sub_le {τ : Z2} (h : 0 < ‖toC τ‖) (x₀ a b : ℂ) :
    |height (normal τ) x₀ a - height (normal τ) x₀ b| ≤ ‖a - b‖ := by
  unfold height
  rw [← Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, norm_normal h, one_mul]

end Cylinder

open Cylinder in
/-- **The cylinder lemma** from the flux estimate for the slab solutions. -/
theorem CylinderLemma_of (hflux : SlabFlux) : CylinderLemma := by
  obtain ⟨K, Kpos, hK⟩ := SlabLocal_holds
  obtain ⟨Cf, Cfpos, hF⟩ := hflux
  refine ⟨80 * K + Cf + 1, by positivity, fun τ hτ x₀ σ L hL => ?_⟩
  set p : ℝ := zdNorm τ with hp
  have pn : ‖toC τ‖ = p := (Long.zdNorm_eq_norm τ).symm
  have p1 : 1 ≤ p := by
    have ne : τ 0 ≠ 0 ∨ τ 1 ≠ 0 := by
      by_contra c
      simp only [not_or, not_not] at c
      rw [c.1, c.2] at hτ
      simp at hτ
    have one : ∀ i : Fin 2, τ i ≠ 0 → 1 ≤ |(τ i : ℝ)| := fun i hi => by
      exact_mod_cast Int.one_le_abs hi
    rw [← pn]
    rcases ne with h | h
    · exact (one 0 h).trans (Complex.abs_re_le_norm (toC τ))
    · exact (one 1 h).trans (Complex.abs_im_le_norm (toC τ))
  have p0 : 0 < ‖toC τ‖ := by rw [pn]; linarith
  obtain ⟨Hl, hl⟩ := hK τ hτ
  obtain ⟨Hf, hf⟩ := hF τ hτ L hL
  set H : ℝ := max (max Hf Hl) (4 * L + 100 * p + 100) with hH
  have H1 : Hf ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have H2 : Hl ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have H3 : 4 * L + 100 * p + 100 ≤ H := le_max_right _ _
  have LH : L < H := by linarith
  obtain ⟨v, sol⟩ := SlabSolutionExists_holds τ hτ x₀ σ H (by linarith)
  have loc := (hl x₀ σ H v H2 sol).1
  have flux := hf x₀ σ H v H1 sol
  obtain ⟨per, inf, -, ac⟩ := sol
  set k : ℤ := round (slabMean τ x₀ σ v 0) with hk
  refine ⟨fun x => v x + 4 * (-k), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(ShiftFour_holds v (-k)).1 x]
    exact inf x (hx.trans_lt LH)
  · refine ac x (Relation.TransGen.mono (fun a b hab => ?_) _ _ hx)
    obtain ⟨ha, hb, e⟩ := hab
    refine ⟨lt_of_le_of_lt ha LH, lt_of_le_of_lt hb LH, ?_⟩
    rw [e, (ShiftFour_holds v (-k)).2 a]
  · set h : ℝ := height (normal τ) x₀ (toC x) with hh
    set z0 : ℂ := x₀ + (h : ℂ) * normal τ with hz0
    have second : ∀ y : Z2, ‖toC y - z0‖ ≤ 4 * p + 24 → SecondBound v K y := by
      intro y hy
      refine loc y ?_
      have d := abs_height_sub_le p0 x₀ (toC y) z0
      rw [hz0, height_base p0] at d
      rw [← hz0] at d
      have t := abs_sub_abs_le_abs_sub (height (normal τ) x₀ (toC y)) h
      have half : 1 / 2 ≤ 1 - 1 / (200 * zdNorm τ ^ 2) := by
        rw [← hp]
        have : 1 / (200 * p ^ 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le two_pos (by nlinarith)
        linarith
      have m := mul_le_mul_of_nonneg_right half (show 0 ≤ H by linarith)
      linarith
    obtain ⟨cont, osc⟩ := oscillation per pn p1 Kpos.le z0 second
    obtain ⟨s, hs⟩ := decompose p0 x₀ (toC x)
    rw [← hh, ← hz0] at hs
    set g : ℝ → ℝ := fun t => interp (fun x => (v x : ℝ) / 4) (z0 + t * toC τ) with hg
    have val : (v x : ℝ) / 4 = g s := by
      simp only [hg, ← hs, Long.interp_toC]
    have gi : IntervalIntegrable g volume 0 1 := cont.intervalIntegrable_of_Icc zero_le_one
    have mean : slabMean τ x₀ σ v h = (∫ t in (0 : ℝ)..1, g t) - quad σ h := by
      change (∫ t in (0 : ℝ)..1, (g t - quad σ h)) = _
      rw [intervalIntegral.integral_sub gi intervalIntegrable_const]
      simp
    have dev : |g s - ∫ t in (0 : ℝ)..1, g t| ≤ 80 * K * p ^ 2 := by
      have e : g s - ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, (g s - g t) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const gi]
        simp
      rw [e, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 80 * K * p ^ 2) fun t _ => ?_).trans (by simp)
      exact osc s t
    have f := flux h hx
    rw [← hp] at f
    have rnd := abs_sub_round (slabMean τ x₀ σ v 0)
    rw [← hk] at rnd
    have e : ((v x + 4 * (-k) : ℤ) : ℝ) / 4 - quad σ h
        = (g s - ∫ t in (0 : ℝ)..1, g t) + (slabMean τ x₀ σ v h - slabMean τ x₀ σ v 0)
          + (slabMean τ x₀ σ v 0 - k) := by
      rw [mean, ← val]
      push_cast
      ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have q2 : p ^ 2 ≤ p ^ 10 := pow_le_pow_right₀ p1 (by norm_num)
    have q6 : p ^ 6 ≤ p ^ 10 := pow_le_pow_right₀ p1 (by norm_num)
    have q0 : 1 ≤ p ^ 10 := one_le_pow₀ p1
    have r0 : 0 ≤ p ^ (-(1 / 2) : ℝ) * |h| := mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    have a1 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 80 * K by linarith)
    have a2 := mul_le_mul_of_nonneg_left q6 Cfpos.le
    have a3 : 0 ≤ (80 * K + 1) * (p ^ (-(1 / 2) : ℝ) * |h|) := mul_nonneg (by linarith) r0
    have expand : (80 * K + Cf + 1) * (p ^ 10 + p ^ (-(1 / 2) : ℝ) * |h|)
        = 80 * K * p ^ 10 + Cf * p ^ 10 + p ^ 10 + (80 * K + 1) * (p ^ (-(1 / 2) : ℝ) * |h|)
          + Cf * (p ^ (-(1 / 2) : ℝ) * |h|) := by ring
    rw [mul_add Cf] at f
    rw [expand]
    linarith

/-- The comparison over a long interval of scales from the flux estimate for the slab solutions. -/
theorem LongInterval_of_slabFlux (hflux : SlabFlux) : LongInterval := LongInterval_of (CylinderLemma_of hflux)

end AlignedRotor

