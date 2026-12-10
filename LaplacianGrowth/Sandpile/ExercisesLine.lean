import LaplacianGrowth.Sandpile.ZeroOneRobust

/-!
# Toppling functions on `ℤ` with zero moments (exercise `x.one-d-topple`)

`chapter-sandpile.tex`, lines 2502-2519; solution `chapter-solutions.tex`, lines 4190-4207 ("S").

`ℤ` is `ℤ^1 = Fin 1 → ℤ` with the digraph `zd 1`; `site k` is the site with coordinate `k`. The book's Laplacian is
`Δ = A - diag(deg) = -(zd 1).lap`, and `(gΔ)(x) = ∑_y g(y) Δ(y, x)`.

* `finsum_mul_lap` (S 4192-4193): on `ℤ`, `(gΔ)(k) = g(k-1) + g(k+1) - 2g(k)`, the discrete Laplacian of `g`.
* `posPartSum`, `posPartSum_lap`, `posPartSum_of_le`, `posPartSum_of_ge` (S 4191-4197): the function
  `g(x) = ∑_{y=p}^q (x-y)^+ f(y)`.
* `exists_toppling` (S 4191-4197): part (a).
* `firstDifference_eq_sum` (S 4200-4201), `exists_step_lt`, `exists_step_gt`, `exists_neg_of_sum_neg`,
  `exists_pos_of_sum_pos`, `nonneg_of_no_sign_pattern`, `toppling_nonneg` (S 4199-4206): part (b).
-/

namespace LaplacianGrowth.ExercisesLine

open LaplacianGrowth Digraph

theorem eq_site (x : Fin 1 → ℤ) : x = site (x 0) :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem site_eq_iff {a b : ℤ} : site a = site b ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => by rw [h]⟩

/-! ### The row vector times the Laplacian -/

/-- The entries of the book's Laplacian `Δ = A - diag(deg)` of `ℤ`: `Δ(a, k)` is `1` if `k = a ± 1`, `-2` if `k = a`, and
`0` otherwise. -/
theorem neg_lap_site (a k : ℤ) :
    (-(zd 1).lap) (site a) (site k)
      = (if k = a + 1 then 1 else 0) + (if k = a - 1 then 1 else 0) - if a = k then 2 else 0 := by
  have hadj : ((zd 1).adj (site a) (site k) : ℤ) = (if k = a + 1 then 1 else 0) + (if k = a - 1 then 1 else 0) :=
    zadj_zpt a k
  have hdeg : (((zd 1).deg (site a) : ℕ) : ℤ) = 2 := rfl
  show -((if site a = site k then (((zd 1).deg (site a) : ℕ) : ℤ) else 0) - ((zd 1).adj (site a) (site k) : ℤ)) = _
  rw [hadj, hdeg]
  simp only [site_eq_iff]
  split_ifs <;> omega

/-- S 4192-4193: on `ℤ` the row vector `g` times the Laplacian is the discrete Laplacian of `g`:
`(gΔ)(k) = g(k-1) + g(k+1) - 2g(k)` (`eq:discrete-laplacian`). The sum over `y` has at most three nonzero terms. -/
theorem finsum_mul_lap (g : (Fin 1 → ℤ) → ℤ) (k : ℤ) :
    ∑ᶠ y, g y * (-(zd 1).lap) y (site k) = g (site (k - 1)) + g (site (k + 1)) - 2 * g (site k) := by
  have h1 : site (k - 1) ∉ ({site k, site (k + 1)} : Finset (Fin 1 → ℤ)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, site_eq_iff, site_eq_iff]
    omega
  have h2 : site k ≠ site (k + 1) := fun h => by
    have := site_eq_iff.1 h
    omega
  have e1 : (-(zd 1).lap) (site (k - 1)) (site k) = 1 := by
    rw [neg_lap_site]
    split_ifs <;> omega
  have e2 : (-(zd 1).lap) (site k) (site k) = -2 := by
    rw [neg_lap_site]
    split_ifs <;> omega
  have e3 : (-(zd 1).lap) (site (k + 1)) (site k) = 1 := by
    rw [neg_lap_site]
    split_ifs <;> omega
  rw [finsum_eq_sum_of_support_subset (s := insert (site (k - 1)) {site k, site (k + 1)}),
    Finset.sum_insert h1, Finset.sum_pair h2, e1, e2, e3]
  · ring
  · intro y hy
    rw [Function.mem_support] at hy
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hcon
    apply hy
    rw [eq_site y] at hcon ⊢
    simp only [site_eq_iff] at hcon
    rw [neg_lap_site]
    have h3 : ¬ k = y 0 + 1 := by omega
    have h4 : ¬ k = y 0 - 1 := by omega
    have h5 : ¬ y 0 = k := by omega
    rw [if_neg h3, if_neg h4, if_neg h5]
    ring

/-! ### Part (a): the function `g(x) = ∑_{y=p}^q (x-y)^+ f(y)` -/

/-- S 4191: `g(x) = ∑_{y=p}^q (x-y)^+ f(y)`. -/
noncomputable def posPartSum (p q : ℤ) (F : ℤ → ℤ) (x : ℤ) : ℤ := ∑ y ∈ Finset.Icc p q, max (x - y) 0 * F y

/-- S 4191-4193: the function `x ↦ (x-y)^+` has discrete Laplacian `δ_y`. -/
theorem posPart_lap (x y : ℤ) :
    max (x - 1 - y) 0 + max (x + 1 - y) 0 - 2 * max (x - y) 0 = if x = y then 1 else 0 := by
  split_ifs <;> omega

/-- S 4193: `Δg = f` on `[p, q]`, and `Δg = 0` outside. -/
theorem posPartSum_lap (p q : ℤ) (F : ℤ → ℤ) (x : ℤ) :
    posPartSum p q F (x - 1) + posPartSum p q F (x + 1) - 2 * posPartSum p q F x
      = if x ∈ Finset.Icc p q then F x else 0 := by
  have h : posPartSum p q F (x - 1) + posPartSum p q F (x + 1) - 2 * posPartSum p q F x
      = ∑ y ∈ Finset.Icc p q, (if x = y then F y else 0) := by
    unfold posPartSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h' := posPart_lap x y
    split_ifs at h' ⊢ <;> linear_combination (F y) * h'
  rw [h, Finset.sum_ite_eq]

/-- S 4193-4194: `g` vanishes for `x ≤ p`. -/
theorem posPartSum_of_le (p q : ℤ) (F : ℤ → ℤ) {x : ℤ} (hx : x ≤ p) : posPartSum p q F x = 0 :=
  Finset.sum_eq_zero fun y hy => by
    have := (Finset.mem_Icc.1 hy).1
    rw [max_eq_right (by omega), zero_mul]

/-- S 4194-4197: for `x ≥ q`, by the two moment conditions, `g(x) = x ∑ f(y) - ∑ y f(y) = 0`. -/
theorem posPartSum_of_ge (p q : ℤ) (F : ℤ → ℤ) (h0 : ∑ y ∈ Finset.Icc p q, F y = 0)
    (h1 : ∑ y ∈ Finset.Icc p q, y * F y = 0) {x : ℤ} (hx : q ≤ x) : posPartSum p q F x = 0 := by
  have h : posPartSum p q F x = ∑ y ∈ Finset.Icc p q, (x * F y - y * F y) :=
    Finset.sum_congr rfl fun y hy => by
      have := (Finset.mem_Icc.1 hy).2
      rw [max_eq_left (by omega)]
      ring
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1]
  ring

/-- `x.one-d-topple` (a) (S 4191-4197): let `f` be supported on `[p, q]` with `∑ f(y) = 0` and `∑ y f(y) = 0`. Then
`g(x) = ∑_{y=p}^q (x-y)^+ f(y)` satisfies `f = gΔ` and `g(x) = 0` unless `p < x < q`. -/
theorem exists_toppling (p q : ℤ) (f : (Fin 1 → ℤ) → ℤ) (hsupp : ∀ x, f x ≠ 0 → p ≤ x 0 ∧ x 0 ≤ q)
    (h0 : ∑ y ∈ Finset.Icc p q, f (site y) = 0) (h1 : ∑ y ∈ Finset.Icc p q, y * f (site y) = 0) :
    ∃ g : (Fin 1 → ℤ) → ℤ, (∀ x, f x = ∑ᶠ y, g y * (-(zd 1).lap) y x) ∧ ∀ x, g x ≠ 0 → p < x 0 ∧ x 0 < q := by
  refine ⟨fun x => posPartSum p q (fun k => f (site k)) (x 0), fun x => ?_, fun x hx => ?_⟩
  · rw [eq_site x, finsum_mul_lap]
    show f (site (x 0)) = posPartSum p q (fun k => f (site k)) (x 0 - 1)
      + posPartSum p q (fun k => f (site k)) (x 0 + 1) - 2 * posPartSum p q (fun k => f (site k)) (x 0)
    rw [posPartSum_lap]
    split_ifs with hmem
    · rfl
    · by_contra hne
      exact hmem (Finset.mem_Icc.2 (hsupp (site (x 0)) hne))
  · by_contra hcon
    rcases le_or_gt (x 0) p with h | h
    · exact hx (posPartSum_of_le p q _ h)
    · exact hx (posPartSum_of_ge p q _ h0 h1 (by omega))

/-! ### Part (b) -/

/-- FILL: a function on `ℤ` that is smaller at `b` than at `a ≤ b` decreases at some step between `a` and `b`. -/
theorem exists_step_lt (F : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) (h : F b < F a) :
    ∃ x, a ≤ x ∧ x < b ∧ F (x + 1) < F x := by
  by_contra hcon
  have hmono : ∀ x, a ≤ x → x < b → F x ≤ F (x + 1) := fun x h1 h2 =>
    not_lt.1 fun h3 => hcon ⟨x, h1, h2, h3⟩
  have key : ∀ n : ℕ, a + n ≤ b → F a ≤ F (a + n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      push_cast at hn
      have h1 := ih (by omega)
      have h2 := hmono (a + n) (by omega) (by omega)
      rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
      omega
  have e : a + ((b - a).toNat : ℤ) = b := by omega
  have h3 := key (b - a).toNat (by omega)
  rw [e] at h3
  omega

/-- FILL: a function on `ℤ` that is larger at `b` than at `a ≤ b` increases at some step between `a` and `b`. -/
theorem exists_step_gt (F : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) (h : F a < F b) :
    ∃ x, a ≤ x ∧ x < b ∧ F x < F (x + 1) := by
  obtain ⟨x, h1, h2, h3⟩ := exists_step_lt (fun x => -F x) hab (show -F b < -F a by omega)
  have h3' : -F (x + 1) < -F x := h3
  exact ⟨x, h1, h2, by omega⟩

/-- S 4200-4201: the first differences of `G` are `h(x) = G(x) - G(x-1) = ∑_{y=p}^{x-1} F(y)`, where `F = ΔG` and `G`
vanishes at `p` and `p - 1` (the sum is written over `y = p + i`, `0 ≤ i < n`, for `x = p + n`). FILL: the induction on
`n`, by `h(x+1) - h(x) = F(x)`. -/
theorem firstDifference_eq_sum (p : ℤ) (F G : ℤ → ℤ) (hlap : ∀ k, F k = G (k - 1) + G (k + 1) - 2 * G k)
    (hp : G p = 0) (hp' : G (p - 1) = 0) (n : ℕ) :
    G (p + n) - G (p + n - 1) = ∑ i ∈ Finset.range n, F (p + i) := by
  induction n with
  | zero => simp [hp, hp']
  | succ n ih =>
    have e1 : p + ((n : ℤ) + 1) - 1 = p + n := by ring
    have e2 : p + (n : ℤ) + 1 = p + (n + 1) := by ring
    rw [Finset.sum_range_succ, ← ih, hlap (p + n), Nat.cast_succ, e1, e2]
    ring

/-- FILL: a sum of integers that is negative has a negative term. -/
theorem exists_neg_of_sum_neg (F : ℕ → ℤ) (s : Finset ℕ) (h : ∑ i ∈ s, F i < 0) : ∃ i ∈ s, F i < 0 := by
  by_contra hcon
  exact absurd (Finset.sum_nonneg fun i hi => not_lt.1 fun h' => hcon ⟨i, hi, h'⟩) (not_le.2 h)

/-- FILL: a sum of integers that is positive has a positive term. -/
theorem exists_pos_of_sum_pos (F : ℕ → ℤ) (s : Finset ℕ) (h : 0 < ∑ i ∈ s, F i) : ∃ i ∈ s, 0 < F i := by
  by_contra hcon
  exact absurd (Finset.sum_nonpos fun i hi => not_lt.1 fun h' => hcon ⟨i, hi, h'⟩) (not_le.2 h)

/-- S 4199-4206: let `F = ΔG` on `ℤ` with `G = 0` outside `(p, q)`, and suppose that there are no `x₁ < x₂ < x₃` with
`F(x₁) < 0`, `F(x₂) > 0`, `F(x₃) < 0`. Then `G ≥ 0`. The first differences of `G` are the partial sums
`h(x) = G(x) - G(x-1) = ∑_{y=p}^{x-1} F(y)` (`firstDifference_eq_sum`). If `G(z) < 0`, then since `G` vanishes to the
left of `p` and to the right of `q`, there are `r ≤ z < t` with `h(r) < 0 < h(t)` (FILL: `exists_step_lt`,
`exists_step_gt`). Since the partial sums `h` start and end at zero, `F` takes a negative value before `r`, a positive
value between `r` and `t`, and a negative value at or after `t`. -/
theorem nonneg_of_no_sign_pattern (p q : ℤ) (F G : ℤ → ℤ) (hlap : ∀ k, F k = G (k - 1) + G (k + 1) - 2 * G k)
    (hG : ∀ k, G k ≠ 0 → p < k ∧ k < q)
    (hno : ¬ ∃ x₁ x₂ x₃ : ℤ, x₁ < x₂ ∧ x₂ < x₃ ∧ F x₁ < 0 ∧ 0 < F x₂ ∧ F x₃ < 0) (z : ℤ) : 0 ≤ G z := by
  by_contra hz
  have hz' : G z < 0 := not_le.1 hz
  have hzero : ∀ k, ¬ (p < k ∧ k < q) → G k = 0 := fun k hk => by
    by_contra h
    exact hk (hG k h)
  have hzpq := hG z (by omega)
  have hp := hzero p (by omega)
  have hp' := hzero (p - 1) (by omega)
  have hq := hzero q (by omega)
  have hq' := hzero (q + 1) (by omega)
  have e1 : ∀ k : ℤ, k + 1 - 1 = k := fun k => by ring
  -- `r = r' + 1 ≤ z` with `h(r) < 0` and `t = t' + 1 > z` with `h(t) > 0`
  obtain ⟨r', hr1, hr2, hr3⟩ := exists_step_lt G (a := p) (b := z) (by omega) (by omega)
  obtain ⟨t', ht1, ht2, ht3⟩ := exists_step_gt G (a := z) (b := q) (by omega) (by omega)
  -- the partial sums: `r = p + a`, `t = p + b`, `q + 1 = p + c`
  have hS := firstDifference_eq_sum p F G hlap hp hp'
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p + (a : ℤ) = r' + 1 := ⟨(r' + 1 - p).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, p + (b : ℤ) = t' + 1 := ⟨(t' + 1 - p).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, p + (c : ℤ) = q + 1 := ⟨(q + 1 - p).toNat, by omega⟩
  have hA : ∑ i ∈ Finset.range a, F (p + i) < 0 := by
    rw [← hS a, ha, e1]
    omega
  have hB : 0 < ∑ i ∈ Finset.range b, F (p + i) := by
    rw [← hS b, hb, e1]
    omega
  have hC : ∑ i ∈ Finset.range c, F (p + i) = 0 := by
    rw [← hS c, hc, e1]
    omega
  have hab : a ≤ b := by omega
  have hbc : b ≤ c := by omega
  have hAB := Finset.sum_range_add_sum_Ico (fun i : ℕ => F (p + i)) hab
  have hBC := Finset.sum_range_add_sum_Ico (fun i : ℕ => F (p + i)) hbc
  -- a negative value of `F` before `r`
  obtain ⟨i₁, hi₁, hF₁⟩ := exists_neg_of_sum_neg (fun i : ℕ => F (p + i)) _ hA
  -- a positive value of `F` between `r` and `t`
  obtain ⟨i₂, hi₂, hF₂⟩ := exists_pos_of_sum_pos (fun i : ℕ => F (p + i)) (Finset.Ico a b) (by linarith)
  -- a negative value of `F` at or after `t`
  obtain ⟨i₃, hi₃, hF₃⟩ := exists_neg_of_sum_neg (fun i : ℕ => F (p + i)) (Finset.Ico b c) (by linarith)
  have h1 := Finset.mem_range.1 hi₁
  have h2 := Finset.mem_Ico.1 hi₂
  have h3 := Finset.mem_Ico.1 hi₃
  exact hno ⟨p + i₁, p + i₂, p + i₃, by omega, by omega, hF₁, hF₂, hF₃⟩

/-- `x.one-d-topple` (b) (S 4199-4206): if `f = gΔ`, `g(x) = 0` unless `p < x < q`, and there are no `x₁ < x₂ < x₃` with
`f(x₁) < 0`, `f(x₂) > 0` and `f(x₃) < 0`, then `g ≥ 0` (`nonneg_of_no_sign_pattern` for the functions of the
coordinate). -/
theorem toppling_nonneg (p q : ℤ) (f g : (Fin 1 → ℤ) → ℤ) (hlap : ∀ x, f x = ∑ᶠ y, g y * (-(zd 1).lap) y x)
    (hg : ∀ x, g x ≠ 0 → p < x 0 ∧ x 0 < q)
    (hno : ¬ ∃ x₁ x₂ x₃ : Fin 1 → ℤ, x₁ 0 < x₂ 0 ∧ x₂ 0 < x₃ 0 ∧ f x₁ < 0 ∧ 0 < f x₂ ∧ f x₃ < 0)
    (x : Fin 1 → ℤ) : 0 ≤ g x := by
  rw [eq_site x]
  refine nonneg_of_no_sign_pattern p q (fun k => f (site k)) (fun k => g (site k))
    (fun k => by
      show f (site k) = g (site (k - 1)) + g (site (k + 1)) - 2 * g (site k)
      rw [hlap (site k), finsum_mul_lap]) (fun k hk => hg (site k) hk) ?_ (x 0)
  rintro ⟨x₁, x₂, x₃, h12, h23, h1, h2, h3⟩
  exact hno ⟨site x₁, site x₂, site x₃, h12, h23, h1, h2, h3⟩

end LaplacianGrowth.ExercisesLine
