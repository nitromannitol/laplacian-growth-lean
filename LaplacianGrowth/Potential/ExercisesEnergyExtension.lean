import LaplacianGrowth.Lattice.Properties

/-!
# Extension from two layers with a prescribed Laplacian (exercise `x.laplacian-extension`)

Book: `chapter-discrete-potential-theory.tex` line 2711 (pin `65beea4`); solution: `chapter-solutions.tex`, lines
1871-1886. The steps of the solution:

* lines 1872-1881, "If `F` is known on the two layers `x_1 = k - 1` and `x_1 = k`, then for a site `x` in the second
  layer, the equation `ΔF(x) = f(x)` uniquely determines
  `F(x + e_1) = f(x) + 2d F(x) - F(x - e_1) - ∑_{i=2}^d (F(x + e_i) + F(x - e_i))`": `laplacian_split` (the Laplacian
  with the first coordinate direction separated), `eq_on_layer_up` (uniqueness on the next layer) and the recurrence in
  the definition of `layerUp` (existence on the next layer, `layerUp_step`);
* lines 1883-1884, "Starting with the layers `x_1 = 0` and `x_1 = 1`, this recurrence determines `F` on every layer with
  `x_1 ≥ 2`": `layerUp`, and the induction upwards in `eq_of_laplacian_eq`;
* lines 1884-1886, "Solving `ΔF(x) = f(x)` for `F(x - e_1)` determines the layers with `x_1 ≤ -1`, which proves
  existence and uniqueness": `layerDown`, `layerDown_step`, `eq_on_layer_down`, the induction downwards in
  `eq_of_laplacian_eq`, and `extension`, `laplacian_extension`, `existsUnique_extension`.
-/

namespace LaplacianGrowth.ExercisesEnergy

open LaplacianGrowth Digraph

variable {d : ℕ}

/-- The first coordinate direction `e_1` of `ℤ^d`, `d ≥ 1`. -/
def firstDir (hd : 1 ≤ d) : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1

/-- The sum `∑_{i=2}^d (F(x + e_i) + F(x - e_i))` over the neighbours of `x` in its own layer (solution line 1879). -/
noncomputable def transSum (hd : 1 ≤ d) (F : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (F (x + Pi.single i 1) + F (x - Pi.single i 1))

/-- The discrete Laplacian with the first coordinate direction separated (solution lines 1875-1880):
`ΔF(x) = F(x + e_1) + F(x - e_1) + ∑_{i=2}^d (F(x + e_i) + F(x - e_i)) - 2d F(x)`. -/
theorem laplacian_split (hd : 1 ≤ d) (F : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian F x = F (x + firstDir hd) + F (x - firstDir hd) + transSum hd F x - 2 * d * F x := by
  rw [zd_laplacian_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd]
  unfold transSum firstDir
  push_cast
  ring

/-- The sum over the neighbours of `x` in its own layer depends only on the values on the layer of `x`. -/
theorem transSum_congr (hd : 1 ≤ d) (x : Fin d → ℤ) {F U : (Fin d → ℤ) → ℝ}
    (h : ∀ y : Fin d → ℤ, y ⟨0, hd⟩ = x ⟨0, hd⟩ → F y = U y) : transSum hd F x = transSum hd U x := by
  unfold transSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : (Pi.single i 1 : Fin d → ℤ) ⟨0, hd⟩ = 0 :=
    Pi.single_eq_of_ne (fun h' => (Finset.mem_erase.1 hi).1 h'.symm) 1
  rw [h (x + Pi.single i 1) (by rw [Pi.add_apply, hi0, add_zero]),
    h (x - Pi.single i 1) (by rw [Pi.sub_apply, hi0, sub_zero])]

/-- The first coordinate of `x + e_1`. -/
theorem add_e1_apply (hd : 1 ≤ d) (x : Fin d → ℤ) : (x + firstDir hd) ⟨0, hd⟩ = x ⟨0, hd⟩ + 1 := by
  simp [firstDir]

/-- The first coordinate of `x - e_1`. -/
theorem sub_e1_apply (hd : 1 ≤ d) (x : Fin d → ℤ) : (x - firstDir hd) ⟨0, hd⟩ = x ⟨0, hd⟩ - 1 := by
  simp [firstDir]

/-! ### Existence: the recurrence -/

/-- The values on the layers `x_1 = n`, `n ≥ 0`, given by the recurrence of the solution (lines 1875-1882): the
layers `0` and `1` carry `F₀`, and for a site `x` of the layer `n + 2`, with `y = x - e_1` in the layer `n + 1`,
`F(x) = f(y) + 2d F(y) - F(y - e_1) - ∑_{i=2}^d (F(y + e_i) + F(y - e_i))`. -/
noncomputable def layerUp (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) : ℕ → (Fin d → ℤ) → ℝ
  | 0 => F₀
  | 1 => F₀
  | n + 2 => fun x => f (x - firstDir hd) + 2 * d * layerUp hd f F₀ (n + 1) (x - firstDir hd) -
      layerUp hd f F₀ n (x - firstDir hd - firstDir hd) - transSum hd (layerUp hd f F₀ (n + 1)) (x - firstDir hd)

/-- The values on the layers `x_1 = 1 - n`, `n ≥ 0`, given by solving `ΔF(y) = f(y)` for `F(y - e_1)` (solution lines
1884-1886): the layers `1` and `0` carry `F₀`, and for a site `x` of the layer `1 - (n + 2)`, with `y = x + e_1`,
`F(x) = f(y) + 2d F(y) - F(y + e_1) - ∑_{i=2}^d (F(y + e_i) + F(y - e_i))`. -/
noncomputable def layerDown (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) : ℕ → (Fin d → ℤ) → ℝ
  | 0 => F₀
  | 1 => F₀
  | n + 2 => fun x => f (x + firstDir hd) + 2 * d * layerDown hd f F₀ (n + 1) (x + firstDir hd) -
      layerDown hd f F₀ n (x + firstDir hd + firstDir hd) - transSum hd (layerDown hd f F₀ (n + 1)) (x + firstDir hd)

/-- The recurrence upwards is the equation `ΔF(x) = f(x)` at a site `x` of the layer `n + 1` (solution lines
1873-1880). -/
theorem layerUp_step (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) (n : ℕ) (x : Fin d → ℤ) :
    layerUp hd f F₀ (n + 2) (x + firstDir hd) + layerUp hd f F₀ n (x - firstDir hd) + transSum hd (layerUp hd f F₀ (n + 1)) x -
      2 * d * layerUp hd f F₀ (n + 1) x = f x := by
  have h : layerUp hd f F₀ (n + 2) (x + firstDir hd) = f (x + firstDir hd - firstDir hd) +
      2 * d * layerUp hd f F₀ (n + 1) (x + firstDir hd - firstDir hd) - layerUp hd f F₀ n (x + firstDir hd - firstDir hd - firstDir hd) -
      transSum hd (layerUp hd f F₀ (n + 1)) (x + firstDir hd - firstDir hd) := rfl
  rw [h, add_sub_cancel_right]
  ring

/-- The recurrence downwards is the equation `ΔF(x) = f(x)` at a site `x` of the layer `1 - (n + 1)` (solution lines
1884-1886). -/
theorem layerDown_step (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) (n : ℕ) (x : Fin d → ℤ) :
    layerDown hd f F₀ n (x + firstDir hd) + layerDown hd f F₀ (n + 2) (x - firstDir hd) +
      transSum hd (layerDown hd f F₀ (n + 1)) x - 2 * d * layerDown hd f F₀ (n + 1) x = f x := by
  have h : layerDown hd f F₀ (n + 2) (x - firstDir hd) = f (x - firstDir hd + firstDir hd) +
      2 * d * layerDown hd f F₀ (n + 1) (x - firstDir hd + firstDir hd) - layerDown hd f F₀ n (x - firstDir hd + firstDir hd + firstDir hd) -
      transSum hd (layerDown hd f F₀ (n + 1)) (x - firstDir hd + firstDir hd) := rfl
  rw [h, sub_add_cancel]
  ring

/-- The extension of the solution (lines 1883-1886): on a layer `x_1 ≥ 0` the value of the recurrence upwards, on a
layer `x_1 < 0` the value of the recurrence downwards. -/
noncomputable def extension (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  if 0 ≤ x ⟨0, hd⟩ then layerUp hd f F₀ (x ⟨0, hd⟩).toNat x else layerDown hd f F₀ (1 - x ⟨0, hd⟩).toNat x

/-- On the layer `x_1 = n ≥ 0` the extension is the recurrence upwards. -/
theorem extension_eq_layerUp (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} {n : ℕ}
    (h : x ⟨0, hd⟩ = (n : ℤ)) : extension hd f F₀ x = layerUp hd f F₀ n x := by
  have hn : (x ⟨0, hd⟩).toNat = n := by omega
  unfold extension
  rw [if_pos (by omega), hn]

/-- The extension agrees with `F₀` on the layers `x_1 = 0` and `x_1 = 1`. -/
theorem extension_of_layer (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ}
    (h : x ⟨0, hd⟩ = 0 ∨ x ⟨0, hd⟩ = 1) : extension hd f F₀ x = F₀ x := by
  rcases h with h | h
  · exact (extension_eq_layerUp hd f F₀ (n := 0) (by omega)).trans rfl
  · exact (extension_eq_layerUp hd f F₀ (n := 1) (by omega)).trans rfl

/-- On the layer `x_1 = 1 - n ≤ 1` the extension is the recurrence downwards (the two recurrences agree on the layers
`0` and `1`, where both are `F₀`). -/
theorem extension_eq_layerDown (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} {n : ℕ}
    (h : x ⟨0, hd⟩ = 1 - (n : ℤ)) : extension hd f F₀ x = layerDown hd f F₀ n x := by
  match n, h with
  | 0, h => exact (extension_of_layer hd f F₀ (Or.inr (by omega))).trans rfl
  | 1, h => exact (extension_of_layer hd f F₀ (Or.inl (by omega))).trans rfl
  | n + 2, h =>
    have hn : (1 - x ⟨0, hd⟩).toNat = n + 2 := by omega
    unfold extension
    rw [if_neg (by omega), hn]

/-- Existence (solution lines 1883-1886): the extension satisfies `ΔF = f` at every site. -/
theorem laplacian_extension (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (extension hd f F₀) x = f x := by
  rw [laplacian_split hd]
  have hp := add_e1_apply hd x
  have hm := sub_e1_apply hd x
  rcases le_or_gt 1 (x ⟨0, hd⟩) with h1 | h1
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x ⟨0, hd⟩ = ((n + 1 : ℕ) : ℤ) := ⟨(x ⟨0, hd⟩ - 1).toNat, by omega⟩
    rw [extension_eq_layerUp hd f F₀ (x := x + firstDir hd) (n := n + 2) (by omega),
      extension_eq_layerUp hd f F₀ (x := x - firstDir hd) (n := n) (by omega),
      extension_eq_layerUp hd f F₀ (x := x) (n := n + 1) hn,
      transSum_congr hd x (F := extension hd f F₀) (U := layerUp hd f F₀ (n + 1)) fun y hy =>
        extension_eq_layerUp hd f F₀ (hy.trans hn)]
    exact layerUp_step hd f F₀ n x
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x ⟨0, hd⟩ = 1 - ((n + 1 : ℕ) : ℤ) := ⟨(-x ⟨0, hd⟩).toNat, by omega⟩
    rw [extension_eq_layerDown hd f F₀ (x := x + firstDir hd) (n := n) (by omega),
      extension_eq_layerDown hd f F₀ (x := x - firstDir hd) (n := n + 2) (by omega),
      extension_eq_layerDown hd f F₀ (x := x) (n := n + 1) hn,
      transSum_congr hd x (F := extension hd f F₀) (U := layerDown hd f F₀ (n + 1)) fun y hy =>
        extension_eq_layerDown hd f F₀ (hy.trans hn)]
    exact layerDown_step hd f F₀ n x

/-! ### Uniqueness -/

/-- Two functions with the same Laplacian that agree on the layers `x_1 = k - 1` and `x_1 = k` agree on the layer
`x_1 = k + 1` (solution lines 1872-1880: the equation at a site of the layer `k` determines the value at `x + e_1`). -/
theorem eq_on_layer_up (hd : 1 ≤ d) {F F' : (Fin d → ℤ) → ℝ}
    (hlap : ∀ x, (zd d).laplacian F x = (zd d).laplacian F' x) (k : ℤ)
    (h0 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = k - 1 → F x = F' x) (h1 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = k → F x = F' x) :
    ∀ y : Fin d → ℤ, y ⟨0, hd⟩ = k + 1 → F y = F' y := by
  intro y hy
  have hx : (y - firstDir hd) ⟨0, hd⟩ = k := by
    have := sub_e1_apply hd y
    omega
  have hxm : (y - firstDir hd - firstDir hd) ⟨0, hd⟩ = k - 1 := by
    have := sub_e1_apply hd (y - firstDir hd)
    omega
  have hL := hlap (y - firstDir hd)
  rw [laplacian_split hd, laplacian_split hd, sub_add_cancel, h0 _ hxm, h1 _ hx,
    transSum_congr hd (y - firstDir hd) (F := F) (U := F') fun z hz => h1 z (hz.trans hx)] at hL
  linarith

/-- Two functions with the same Laplacian that agree on the layers `x_1 = k + 1` and `x_1 = k` agree on the layer
`x_1 = k - 1` (solution lines 1884-1886: solving the equation for `F(x - e_1)`). -/
theorem eq_on_layer_down (hd : 1 ≤ d) {F F' : (Fin d → ℤ) → ℝ}
    (hlap : ∀ x, (zd d).laplacian F x = (zd d).laplacian F' x) (k : ℤ)
    (h0 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = k + 1 → F x = F' x) (h1 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = k → F x = F' x) :
    ∀ y : Fin d → ℤ, y ⟨0, hd⟩ = k - 1 → F y = F' y := by
  intro y hy
  have hx : (y + firstDir hd) ⟨0, hd⟩ = k := by
    have := add_e1_apply hd y
    omega
  have hxp : (y + firstDir hd + firstDir hd) ⟨0, hd⟩ = k + 1 := by
    have := add_e1_apply hd (y + firstDir hd)
    omega
  have hL := hlap (y + firstDir hd)
  rw [laplacian_split hd, laplacian_split hd, add_sub_cancel_right, h0 _ hxp, h1 _ hx,
    transSum_congr hd (y + firstDir hd) (F := F) (U := F') fun z hz => h1 z (hz.trans hx)] at hL
  linarith

/-- Uniqueness (solution lines 1883-1886): two functions with the same Laplacian that agree on the layers `x_1 = 0`
and `x_1 = 1` are equal, by induction on the layers upwards and downwards. -/
theorem eq_of_laplacian_eq (hd : 1 ≤ d) {F F' : (Fin d → ℤ) → ℝ}
    (hlap : ∀ x, (zd d).laplacian F x = (zd d).laplacian F' x)
    (h0 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = 0 → F x = F' x) (h1 : ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = 1 → F x = F' x) :
    F = F' := by
  have hup : ∀ n : ℕ, (∀ x : Fin d → ℤ, x ⟨0, hd⟩ = (n : ℤ) → F x = F' x) ∧
      ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = (n : ℤ) + 1 → F x = F' x := by
    intro n
    induction n with
    | zero => exact ⟨fun x hx => h0 x (by omega), fun x hx => h1 x (by omega)⟩
    | succ n ih =>
      have hnext := eq_on_layer_up hd hlap ((n : ℤ) + 1) (fun x hx => ih.1 x (by omega)) ih.2
      exact ⟨fun x hx => ih.2 x (by omega), fun x hx => hnext x (by omega)⟩
  have hdown : ∀ n : ℕ, (∀ x : Fin d → ℤ, x ⟨0, hd⟩ = 1 - (n : ℤ) → F x = F' x) ∧
      ∀ x : Fin d → ℤ, x ⟨0, hd⟩ = -(n : ℤ) → F x = F' x := by
    intro n
    induction n with
    | zero => exact ⟨fun x hx => h1 x (by omega), fun x hx => h0 x (by omega)⟩
    | succ n ih =>
      have hnext := eq_on_layer_down hd hlap (-(n : ℤ)) (fun x hx => ih.1 x (by omega)) ih.2
      exact ⟨fun x hx => ih.2 x (by omega), fun x hx => hnext x (by omega)⟩
  funext x
  rcases le_or_gt 0 (x ⟨0, hd⟩) with hx | hx
  · exact (hup (x ⟨0, hd⟩).toNat).1 x (by omega)
  · exact (hdown (-x ⟨0, hd⟩).toNat).2 x (by omega)

/-- The exercise (solution lines 1872-1885): for every `f` and every `F₀` there is a unique `F` on `ℤ^d` that agrees
with `F₀` on the layers `x_1 = 0` and `x_1 = 1` and satisfies `ΔF = f`. -/
theorem existsUnique_extension (hd : 1 ≤ d) (f F₀ : (Fin d → ℤ) → ℝ) :
    ∃! F : (Fin d → ℤ) → ℝ, (∀ x : Fin d → ℤ, x ⟨0, hd⟩ = 0 ∨ x ⟨0, hd⟩ = 1 → F x = F₀ x) ∧
      ∀ x, (zd d).laplacian F x = f x := by
  refine ⟨extension hd f F₀, ⟨fun x hx => extension_of_layer hd f F₀ hx, laplacian_extension hd f F₀⟩,
    fun F' hF' => ?_⟩
  refine eq_of_laplacian_eq hd (fun x => (hF'.2 x).trans (laplacian_extension hd f F₀ x).symm) (fun x hx => ?_)
    fun x hx => ?_
  · exact (hF'.1 x (Or.inl hx)).trans (extension_of_layer hd f F₀ (Or.inl hx)).symm
  · exact (hF'.1 x (Or.inr hx)).trans (extension_of_layer hd f F₀ (Or.inr hx)).symm

end LaplacianGrowth.ExercisesEnergy
