import LaplacianGrowth.Divisible.Basic
import LaplacianGrowth.Rotor.Recurrence

/-!
# Summation by parts; harmonic weights are preserved; the two families

`divisible-foundations.tex` (book pin `65beea4`), lines 291-356: `l.divsand-harmonic-mass` (summation by parts on a finitely supported odometer)
and `l.twofamilies` (`𝓕_σ = 𝓢_γ - γ` when `Δγ = σ - 1`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open scoped Classical in
/-- Helper: the sum over the heads of `x` is a sum over a finite set `F`, provided `f` vanishes on the neighbours of
`x` outside `F`. Uses that the heads of `x` are distinct. -/
theorem divHM_sum_head (x : V) (hinj : Function.Injective (G.head x)) (F : Finset V) (f : V → ℝ)
    (hF : ∀ y, G.Adj x y → y ∉ F → f y = 0) :
    ∑ i : Fin (G.deg x), f (G.head x i) = ∑ y ∈ F, if G.Adj x y then f y else 0 := by
  have hN : ∑ i : Fin (G.deg x), f (G.head x i) = ∑ y ∈ Finset.univ.image (G.head x), f y :=
    (Finset.sum_image hinj.injOn).symm
  have hmem : ∀ y, y ∈ Finset.univ.image (G.head x) ↔ G.Adj x y := by
    intro y
    rw [Finset.mem_image]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, Finset.mem_univ _, ha⟩⟩
  have hite : ∑ y ∈ F, (if G.Adj x y then f y else 0)
      = ∑ y ∈ F, (if y ∈ Finset.univ.image (G.head x) then f y else 0) :=
    Finset.sum_congr rfl fun y _ => if_congr (hmem y).symm rfl rfl
  rw [hN, hite, Finset.sum_ite_mem]
  symm
  refine Finset.sum_subset Finset.inter_subset_right fun y hy hyF => hF y ((hmem y).1 hy) fun hyF' =>
    hyF (Finset.mem_inter.2 ⟨hyF', hy⟩)

omit [DecidableEq V] in
/-- Helper: the Laplacian is additive. -/
theorem divHM_laplacian_add (f g : V → ℝ) (x : V) :
    G.laplacian (f + g) x = G.laplacian f x + G.laplacian g x := by
  unfold laplacian
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq V] in
/-- Helper: the Laplacian is subtractive. -/
theorem divHM_laplacian_sub (f g : V → ℝ) (x : V) :
    G.laplacian (f - g) x = G.laplacian f x - G.laplacian g x := by
  unfold laplacian
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Summation by parts (book lines 304-308): on an undirected simple graph, for finitely supported `u`,
`∑_v Δu(v) h(v) = ∑_v u(v) Δh(v)`. -/
theorem finsum_laplacian_mul_eq (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (u h : V → ℝ)
    (hu : (Function.support u).Finite) :
    ∑ᶠ x, G.laplacian u x * h x = ∑ᶠ x, u x * G.laplacian h x := by
  classical
  -- `S` is the support of `u`; `F` adds the heads of the vertices of `S`, so it contains every neighbour of `S`.
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ x, x ∈ S ↔ u x ≠ 0 :=
    ⟨hu.toFinset, fun x => by rw [Set.Finite.mem_toFinset, Function.mem_support]⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = S ∪ S.biUnion (fun s => Finset.univ.image (G.head s)) :=
    ⟨_, rfl⟩
  have hu0 : ∀ x, x ∉ S → u x = 0 := fun x hx => by
    by_contra h0
    exact hx ((hS x).2 h0)
  have hSF : ∀ x ∈ S, x ∈ F := fun x hx => by
    rw [hFdef]
    exact Finset.mem_union_left _ hx
  have hheads : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ F := by
    rintro x hx y ⟨i, rfl⟩
    rw [hFdef]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
  -- Off `F`, the heads of `x` carry no mass: a head in `S` would put `x` in `F` (by symmetry).
  have hnb : ∀ x, x ∉ F → ∀ i, u (G.head x i) = 0 := by
    intro x hx i
    by_contra h0
    apply hx
    obtain ⟨j, hj⟩ := (hsymm x (G.head x i)).1 ⟨i, rfl⟩
    rw [hFdef]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨G.head x i, (hS _).2 h0, Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩⟩)
  have hulx : ∀ x, x ∉ F → u x = 0 := fun x hx => hu0 x (fun h' => hx (hSF x h'))
  have hlapu : ∀ x, x ∉ F → G.laplacian u x = 0 := by
    intro x hx
    unfold laplacian
    simp [hnb x hx, hulx x hx]
  have hsupp1 : Function.support (fun x => G.laplacian u x * h x) ⊆ ↑F := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx (by simp [hlapu x hxF])
  have hsupp2 : Function.support (fun x => u x * G.laplacian h x) ⊆ ↑F := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe]
    by_contra hxF
    exact hx (by simp [hulx x hxF])
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2]
  -- Expand the Laplacians: the diagonal terms `deg(x) u(x) h(x)` agree; the cross terms are handled below.
  have hL1 : ∀ x, G.laplacian u x * h x = ∑ i, u (G.head x i) * h x - G.deg x * (u x * h x) := by
    intro x
    unfold laplacian
    simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hL2 : ∀ x, u x * G.laplacian h x = ∑ i, u x * h (G.head x i) - G.deg x * (u x * h x) := by
    intro x
    unfold laplacian
    simp [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  -- Each head sum is a sum over `F`; the two cross sums are then the same double sum over `F × F`.
  have hA : ∀ x, ∑ i, u (G.head x i) * h x = ∑ y ∈ F, if G.Adj x y then u y * h x else 0 := by
    intro x
    exact divHM_sum_head G x (hsimple.2 x) F (fun y => u y * h x) (fun y _ hyF => by simp [hulx y hyF])
  have hB : ∀ x, ∑ i, u x * h (G.head x i) = ∑ y ∈ F, if G.Adj x y then u x * h y else 0 := by
    intro x
    refine divHM_sum_head G x (hsimple.2 x) F (fun y => u x * h y) (fun y hxy hyF => ?_)
    by_cases hux : u x = 0
    · simp [hux]
    · exact absurd (hheads x ((hS x).2 hux) y hxy) hyF
  have hcross : ∑ x ∈ F, ∑ i, u (G.head x i) * h x = ∑ x ∈ F, ∑ i, u x * h (G.head x i) := by
    simp only [hA, hB]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr (hsymm x y) rfl rfl
  simp only [hL1, hL2, Finset.sum_sub_distrib, hcross]

/-- `l.divsand-harmonic-mass` (line 291): with `u := u_∞` finitely supported and `h` harmonic where `u_∞ > 0`,
`∑_v (σ_∞(v) - σ(v)) h(v) = 0`. -/
theorem finsum_divFinal_sub_mul_eq_zero (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ : V → ℝ) (v : ℕ → V)
    (hfin : {x | 0 < G.divOdometerLim σ v x}.Finite) (h : V → ℝ)
    (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x = 0) :
    ∑ᶠ x, (G.divFinal σ v x - σ x) * h x = 0 := by
  have hdiv : ∀ x, G.divFinal σ v x - σ x
      = G.laplacian (fun x => (G.divOdometerLim σ v x).toReal) x := by
    intro x
    simp [divFinal]
  have hsupp : (Function.support (fun x => (G.divOdometerLim σ v x).toReal)).Finite := by
    refine hfin.subset fun x hx => ?_
    have hne : (G.divOdometerLim σ v x).toReal ≠ 0 := Function.mem_support.1 hx
    show 0 < G.divOdometerLim σ v x
    exact pos_iff_ne_zero.2 (fun h0 => hne (by simp [h0]))
  simp only [hdiv]
  rw [finsum_laplacian_mul_eq G hsimple hsymm _ h hsupp]
  have hzero : ∀ x, (G.divOdometerLim σ v x).toReal * G.laplacian h x = 0 := by
    intro x
    by_cases hx : (G.divOdometerLim σ v x).toReal = 0
    · simp [hx]
    · have hpos : 0 < G.divOdometerLim σ v x := by
        refine pos_iff_ne_zero.2 (fun h0 => hx ?_)
        simp [h0]
      simp [hh x hpos]
  simp [hzero]

omit [DecidableEq V] in
/-- `l.twofamilies` (line 343): if `Δγ = σ - 1`, then `𝓕_σ = 𝓢_γ - γ`. -/
theorem divF_eq_image_superMajorants (σ γ : V → ℝ) (hγ : G.laplacian γ = σ - 1) :
    G.divF σ = (fun φ => φ - γ) '' G.superMajorants γ := by
  have hγx : ∀ x, G.laplacian γ x = σ x - 1 := fun x => congrFun hγ x
  ext f
  simp only [divF, superMajorants, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hf0, hf⟩
    refine ⟨f + γ, ⟨fun x => ?_, fun x => ?_⟩, funext fun x => ?_⟩
    · have h0 : 0 ≤ f x := hf0 x
      show γ x ≤ f x + γ x
      linarith
    · have h1 : σ x + G.laplacian f x ≤ 1 := hf x
      show G.laplacian (f + γ) x ≤ 0
      rw [divHM_laplacian_add, hγx]
      linarith
    · simp
  · rintro ⟨φ, ⟨hφγ, hφΔ⟩, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h0 : γ x ≤ φ x := hφγ x
      show 0 ≤ φ x - γ x
      linarith
    · have h1 : G.laplacian φ x ≤ 0 := hφΔ x
      show σ x + G.laplacian (φ - γ) x ≤ 1
      rw [divHM_laplacian_sub, hγx]
      linarith

end LaplacianGrowth.Digraph
