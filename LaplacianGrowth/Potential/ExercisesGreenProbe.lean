import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Lattice.Properties

/-!
# The numbers `(f, h_z)` and the image of the Laplacian (exercises `x.probecoordinates`, `x.imageoflaplacian`)

`chapter-solutions.tex` (pin `65beea4`). For `d ≥ 2`, `z ∈ ℤ^d` and finitely supported `f : ℤ^d → ℝ`,
`h_z(x) = 𝒢(x - z)` and `(f, h_z) = ∑_x f(x) h_z(x)` (`probe d f z`).

Solution of `x.probecoordinates`, lines 2050-2065:
* line 2051, "the sum is finite since `f` has finite support": `probe_eq_sum`;
* lines 2053-2063, `Δ^∙ F(z) = (f, ∑_{y∼z} (h_y - h_z)) = (f, -δ_z) = -f(z)` for `F(z) = (f, h_z)`: `laplacian_probe`;
* line 2064, "if `F ≡ 0` then `f ≡ 0`": `eq_zero_of_probe_eq_zero`;
* line 2052, "Since `F` depends linearly on `f`, it suffices to show that if `F ≡ 0`, then `f ≡ 0`": `probe_sub`,
  `eq_of_probe_eq`.

Solution of `x.imageoflaplacian`, lines 2067-2079:
* lines 2068-2069, "the function `z ↦ (f, h_z)` has discrete Laplacian `-f`": `laplacian_probe`;
* lines 2069-2074, "by summation by parts, for every finitely supported `F`, `(Δ^∙ F, h_z) = (F, Δ^∙ h_z) = -F(z)`":
  `sum_by_parts` (FILL: the summation by parts on `ℤ^d`, by translating the sums) and `probe_laplacian`;
* lines 2075-2078, the two implications: `image_iff`.
-/

namespace LaplacianGrowth.ExercisesGreenProbe

variable {d : ℕ}

/-- `(f, h_z) = ∑_{x ∈ ℤ^d} f(x) h_z(x)` with `h_z(x) = 𝒢(x - z)` (exercise `x.probecoordinates`), a finite sum over
all sites. -/
noncomputable def probe (d : ℕ) (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) : ℝ := ∑ᶠ x, f x * zdGreen d (x - z)

/-- The summand of `(f, h_z)` has finite support. -/
theorem probe_hasFiniteSupport (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (z : Fin d → ℤ) :
    Function.HasFiniteSupport fun x => f x * zdGreen d (x - z) := by
  show (Function.support fun x => f x * zdGreen d (x - z)).Finite
  refine hf.subset fun x hx => ?_
  have hx' : f x * zdGreen d (x - z) ≠ 0 := hx
  exact Function.mem_support.2 fun h0 => hx' (by rw [h0, zero_mul])

/-- Solution line 2051 ("the sum is finite since `f` has finite support"): `(f, h_z)` as a sum over the support. -/
theorem probe_eq_sum (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (z : Fin d → ℤ) :
    probe d f z = ∑ x ∈ hf.toFinset, f x * zdGreen d (x - z) := by
  unfold probe
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  have hx' : f x * zdGreen d (x - z) ≠ 0 := hx
  rw [Set.Finite.coe_toFinset]
  exact Function.mem_support.2 fun h0 => hx' (by rw [h0, zero_mul])

/-- The Laplacian of a finite sum of functions. -/
theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    (zd d).laplacian (fun z => ∑ x ∈ s, F x z) y = ∑ x ∈ s, (zd d).laplacian (F x) y := by
  unfold Digraph.laplacian
  calc ∑ i, (∑ x ∈ s, F x ((zd d).head y i) - ∑ x ∈ s, F x y)
      = ∑ i, ∑ x ∈ s, (F x ((zd d).head y i) - F x y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_sub_distrib]
    _ = _ := Finset.sum_comm

/-- `∑_{y∼z} (g(x - y) - g(x - z)) = Δ^∙ g(x - z)`: the neighbours of `x - z` are the sites `x - y`, `y ∼ z`. -/
theorem laplacian_reflect (g : (Fin d → ℤ) → ℝ) (x z : Fin d → ℤ) :
    (zd d).laplacian (fun w => g (x - w)) z = (zd d).laplacian g (x - z) := by
  rw [zd_laplacian_apply, zd_laplacian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : x - (z + Pi.single i 1) = x - z - Pi.single i 1 := by abel
  have h2 : x - (z - Pi.single i 1) = x - z + Pi.single i 1 := by abel
  rw [h1, h2]
  ring

/-- Solution lines 2053-2063: for finitely supported `f` and `F(z) = (f, h_z)`,
`Δ^∙ F(z) = (f, ∑_{y∼z} (h_y - h_z)) = (f, -δ_z) = -f(z)`. -/
theorem laplacian_probe (hd : 2 ≤ d) (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (z : Fin d → ℤ) :
    (zd d).laplacian (probe d f) z = -f z := by
  have e : probe d f = fun w => ∑ x ∈ hf.toFinset, f x * zdGreen d (x - w) := funext fun w => probe_eq_sum f hf w
  have key : ∀ x, (zd d).laplacian (fun w => f x * zdGreen d (x - w)) z = if x = z then -f x else 0 := by
    intro x
    rw [KilledGreen.laplacian_const_mul, laplacian_reflect, KilledGreen.laplacian_zdGreen_all hd]
    by_cases hxz : x = z
    · rw [if_pos hxz, if_pos (sub_eq_zero.2 hxz)]
      ring
    · rw [if_neg hxz, if_neg (sub_ne_zero.2 hxz)]
      ring
  rw [e, laplacian_finset_sum, Finset.sum_congr rfl fun x _ => key x, Finset.sum_eq_single z]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg hb]
  · intro hz
    have h0 : f z = 0 := by
      by_contra h
      exact hz (hf.mem_toFinset.2 (Function.mem_support.2 h))
    rw [if_pos rfl, h0, neg_zero]

/-- Solution line 2064: "if `F ≡ 0` then `f ≡ 0`". -/
theorem eq_zero_of_probe_eq_zero (hd : 2 ≤ d) (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite)
    (h : ∀ z, probe d f z = 0) (z : Fin d → ℤ) : f z = 0 := by
  have h1 := laplacian_probe hd f hf z
  have e : probe d f = fun _ => (0 : ℝ) := funext h
  have h0 : (zd d).laplacian (fun _ : Fin d → ℤ => (0 : ℝ)) z = 0 := by simp [Digraph.laplacian]
  rw [e, h0] at h1
  linarith

/-- Solution line 2052: `(f, h_z)` depends linearly on `f`. -/
theorem probe_sub (f g : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (z : Fin d → ℤ) : probe d (fun x => f x - g x) z = probe d f z - probe d g z := by
  show ∑ᶠ x, (f x - g x) * zdGreen d (x - z) = ∑ᶠ x, f x * zdGreen d (x - z) - ∑ᶠ x, g x * zdGreen d (x - z)
  rw [← finsum_sub_distrib (probe_hasFiniteSupport f hf z) (probe_hasFiniteSupport g hg z)]
  exact finsum_congr fun x => by ring

/-- Exercise `x.probecoordinates` (solution lines 2050-2065): the numbers `(f, h_z)`, `z ∈ ℤ^d`, determine the
finitely supported function `f`. -/
theorem eq_of_probe_eq (hd : 2 ≤ d) (f g : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (h : ∀ z, probe d f z = probe d g z) : f = g := by
  have hfg : (Function.support fun x => f x - g x).Finite := (hf.union hg).subset (Function.support_sub f g)
  funext z
  have h0 := eq_zero_of_probe_eq_zero hd (fun x => f x - g x) hfg
    (fun w => by rw [probe_sub f g hf hg w, h w, sub_self]) z
  have h0' : f z - g z = 0 := h0
  linarith

/-! ### Summation by parts on `ℤ^d` (FILL of "by summation by parts", solution line 2070) -/

theorem shiftL_hasFiniteSupport (F h : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) (v : Fin d → ℤ) :
    Function.HasFiniteSupport fun x => F (x + v) * h x := by
  show (Function.support fun x => F (x + v) * h x).Finite
  refine (Set.Finite.preimage (add_left_injective v).injOn hF).subset fun x hx => ?_
  have hx' : F (x + v) * h x ≠ 0 := hx
  show F (x + v) ≠ 0
  exact fun h0 => hx' (by rw [h0, zero_mul])

theorem shiftR_hasFiniteSupport (F h : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) (v : Fin d → ℤ) :
    Function.HasFiniteSupport fun x => F x * h (x + v) := by
  show (Function.support fun x => F x * h (x + v)).Finite
  refine hF.subset fun x hx => ?_
  have hx' : F x * h (x + v) ≠ 0 := hx
  exact Function.mem_support.2 fun h0 => hx' (by rw [h0, zero_mul])

theorem comb_hasFiniteSupport {α : Type*} (a b c : α → ℝ) (ha : Function.HasFiniteSupport a)
    (hb : Function.HasFiniteSupport b) (hc : Function.HasFiniteSupport c) :
    Function.HasFiniteSupport fun x => a x + b x - 2 * c x := by
  have ha' : (Function.support a).Finite := ha
  have hb' : (Function.support b).Finite := hb
  have hc' : (Function.support c).Finite := hc
  show (Function.support fun x => a x + b x - 2 * c x).Finite
  refine ((ha'.union hb').union hc').subset fun x hx => ?_
  have hx' : a x + b x - 2 * c x ≠ 0 := hx
  by_contra hcon
  simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hcon
  exact hx' (by rw [hcon.1.1, hcon.1.2, hcon.2]; ring)

theorem finsum_comb {α : Type*} (a b c : α → ℝ) (ha : Function.HasFiniteSupport a)
    (hb : Function.HasFiniteSupport b) (hc : Function.HasFiniteSupport c) :
    ∑ᶠ x, (a x + b x - 2 * c x) = ∑ᶠ x, a x + ∑ᶠ x, b x - 2 * ∑ᶠ x, c x := by
  have ha' : (Function.support a).Finite := ha
  have hb' : (Function.support b).Finite := hb
  have hc' : (Function.support c).Finite := hc
  have hab : Function.HasFiniteSupport fun x => a x + b x := by
    show (Function.support fun x => a x + b x).Finite
    exact (ha'.union hb').subset (Function.support_add a b)
  have h2c : Function.HasFiniteSupport fun x => 2 * c x := by
    show (Function.support fun x => 2 * c x).Finite
    refine hc'.subset fun x hx => ?_
    have hx' : 2 * c x ≠ 0 := hx
    exact Function.mem_support.2 fun h0 => hx' (by rw [h0, mul_zero])
  calc ∑ᶠ x, (a x + b x - 2 * c x) = ∑ᶠ x, (a x + b x) - ∑ᶠ x, 2 * c x := finsum_sub_distrib hab h2c
    _ = ∑ᶠ x, a x + ∑ᶠ x, b x - 2 * ∑ᶠ x, c x := by rw [finsum_add_distrib ha hb, mul_finsum' c 2 hc]

/-- Translating the summation variable: `∑_x F(x + v) h(x) = ∑_x F(x) h(x - v)`. -/
theorem finsum_shift (F h : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    ∑ᶠ x, F (x + v) * h x = ∑ᶠ x, F x * h (x + -v) :=
  calc ∑ᶠ x, F (x + v) * h x = ∑ᶠ x, (fun y => F y * h (y + -v)) (Equiv.addRight v x) :=
        finsum_congr fun x => by simp
    _ = ∑ᶠ x, F x * h (x + -v) := finsum_comp_equiv (Equiv.addRight v) (f := fun y => F y * h (y + -v))

/-- `(Δ^∙ F, h)` as a sum over the `d` directions of translated sums. -/
theorem finsum_laplacian_mul (F h : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) :
    ∑ᶠ x, (zd d).laplacian F x * h x =
      ∑ i : Fin d, (∑ᶠ x, F (x + Pi.single i 1) * h x + ∑ᶠ x, F (x + -Pi.single i 1) * h x -
        2 * ∑ᶠ x, F (x + 0) * h x) := by
  have e1 : ∀ x, (zd d).laplacian F x * h x =
      ∑ i : Fin d, (F (x + Pi.single i 1) * h x + F (x + -Pi.single i 1) * h x - 2 * (F (x + 0) * h x)) := by
    intro x
    rw [zd_laplacian_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_zero, ← sub_eq_add_neg]
    ring
  rw [finsum_congr e1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact finsum_comb _ _ _ (shiftL_hasFiniteSupport F h hF (Pi.single i 1))
      (shiftL_hasFiniteSupport F h hF (-Pi.single i 1)) (shiftL_hasFiniteSupport F h hF 0)
  · intro i _
    exact comb_hasFiniteSupport _ _ _ (shiftL_hasFiniteSupport F h hF (Pi.single i 1))
      (shiftL_hasFiniteSupport F h hF (-Pi.single i 1)) (shiftL_hasFiniteSupport F h hF 0)

/-- `(F, Δ^∙ h)` as a sum over the `d` directions of translated sums. -/
theorem finsum_mul_laplacian (F h : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) :
    ∑ᶠ x, F x * (zd d).laplacian h x =
      ∑ i : Fin d, (∑ᶠ x, F x * h (x + Pi.single i 1) + ∑ᶠ x, F x * h (x + -Pi.single i 1) -
        2 * ∑ᶠ x, F x * h (x + 0)) := by
  have e1 : ∀ x, F x * (zd d).laplacian h x =
      ∑ i : Fin d, (F x * h (x + Pi.single i 1) + F x * h (x + -Pi.single i 1) - 2 * (F x * h (x + 0))) := by
    intro x
    rw [zd_laplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_zero, ← sub_eq_add_neg]
    ring
  rw [finsum_congr e1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact finsum_comb _ _ _ (shiftR_hasFiniteSupport F h hF (Pi.single i 1))
      (shiftR_hasFiniteSupport F h hF (-Pi.single i 1)) (shiftR_hasFiniteSupport F h hF 0)
  · intro i _
    exact comb_hasFiniteSupport _ _ _ (shiftR_hasFiniteSupport F h hF (Pi.single i 1))
      (shiftR_hasFiniteSupport F h hF (-Pi.single i 1)) (shiftR_hasFiniteSupport F h hF 0)

/-- Summation by parts on `ℤ^d` (solution line 2070): for finitely supported `F` and any `h`,
`(Δ^∙ F, h) = (F, Δ^∙ h)`. -/
theorem sum_by_parts (F h : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) :
    ∑ᶠ x, (zd d).laplacian F x * h x = ∑ᶠ x, F x * (zd d).laplacian h x := by
  rw [finsum_laplacian_mul F h hF, finsum_mul_laplacian F h hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_shift F h (Pi.single i 1), finsum_shift F h (-Pi.single i 1), finsum_shift F h 0, neg_neg, neg_zero]
  ring

/-- Solution lines 2070-2074: for every finitely supported `F`, `(Δ^∙ F, h_z) = (F, Δ^∙ h_z) = -F(z)`. -/
theorem probe_laplacian (hd : 2 ≤ d) (F : (Fin d → ℤ) → ℝ) (hF : (Function.support F).Finite) (z : Fin d → ℤ) :
    probe d ((zd d).laplacian F) z = -F z := by
  show ∑ᶠ x, (zd d).laplacian F x * zdGreen d (x - z) = -F z
  rw [sum_by_parts F (fun x => zdGreen d (x - z)) hF]
  refine (finsum_eq_single _ z fun x hx => ?_).trans ?_
  · rw [KilledGreen.laplacian_shift_zd, KilledGreen.laplacian_zdGreen_all hd, if_neg (sub_ne_zero.2 hx)]
    simp
  · rw [KilledGreen.laplacian_shift_zd, KilledGreen.laplacian_zdGreen_all hd]
    simp

/-- Exercise `x.imageoflaplacian` (solution lines 2067-2079): for finitely supported `f`, there is a finitely
supported `F` with `f = Δ^∙ F` if and only if `(f, h_z)` vanishes for all but finitely many `z`. If `f = Δ^∙ F`, then
`(f, h_z) = -F(z)` (lines 2075-2076); conversely `F(z) = -(f, h_z)` has finite support and `Δ^∙ F = f`
(lines 2076-2078). -/
theorem image_iff (hd : 2 ≤ d) (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) :
    (∃ F : (Fin d → ℤ) → ℝ, (Function.support F).Finite ∧ ∀ x, f x = (zd d).laplacian F x) ↔
      {z : Fin d → ℤ | probe d f z ≠ 0}.Finite := by
  constructor
  · rintro ⟨F, hF, hfF⟩
    have hf' : f = (zd d).laplacian F := funext hfF
    refine hF.subset fun z hz => ?_
    have hz' : probe d f z ≠ 0 := hz
    rw [hf', probe_laplacian hd F hF z] at hz'
    exact Function.mem_support.2 (neg_ne_zero.1 hz')
  · intro hfin
    refine ⟨fun z => -probe d f z, hfin.subset fun z hz => ?_, fun x => ?_⟩
    · have hz' : -probe d f z ≠ 0 := hz
      exact neg_ne_zero.1 hz'
    · rw [laplacian_neg, laplacian_probe hd f hf x, neg_neg]

end LaplacianGrowth.ExercisesGreenProbe
