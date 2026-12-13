import LaplacianGrowth.Sandpile.RobustTest
import LaplacianGrowth.Sandpile.StabilizingToppling
import LaplacianGrowth.Sandpile.Stabilization
import LaplacianGrowth.Lattice.Properties

/-!
# Robust backgrounds on `ℤ^d` (`l.lemma:robust-criteria`)

`chapter-sandpile.tex` (book `65beea4`), lines 2087-2123. By the robust test it suffices to stabilize `η + k δ₀` for
every `k`. With `g_N(x) = (N - |x|_∞)^+` and `g = g_{n_1} + ⋯ + g_{n_k}` (`robustG`), `Δg_N(0) = -2d`, `Δg(0) = -2dk`,
and the sandpile `η + k δ₀ + Δg` is stable (`zd_robust_stable`); Corollary c.corollary:least-action-principle gives
stabilization with odometer at most `g` (`zd_robust_add_single`, through `stabilizes_of_isStable_toppleBy`, the remark
of lines 1270-1274, and `odometer_le_of_isStable_toppleBy`).
-/

namespace LaplacianGrowth

open Digraph

variable {d : ℕ}

/-! ### Adjacency counts and neighbour sums on `ℤ^d` -/

theorem zd_adj_eq_one {a b : Fin d → ℤ} (h : (zd d).Adj a b) : (zd d).adj a b = 1 := by
  unfold Digraph.adj
  obtain ⟨i, hi⟩ := h
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    exact (zd_isSimple d).2 a (hj.trans hi.symm)
  · rintro rfl
    exact hi

theorem zd_adj_eq_zero {a b : Fin d → ℤ} (h : ¬ (zd d).Adj a b) : (zd d).adj a b = 0 := by
  unfold Digraph.adj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  exact h ⟨j, hj⟩

theorem zd_adj_comm (a b : Fin d → ℤ) : (zd d).adj a b = (zd d).adj b a := by
  by_cases h : (zd d).Adj a b
  · rw [zd_adj_eq_one h, zd_adj_eq_one ((zd_isSymmetric d a b).1 h)]
  · rw [zd_adj_eq_zero h, zd_adj_eq_zero (fun h' => h ((zd_isSymmetric d a b).2 h'))]

theorem sum_two_int (d m : ℕ) (hm : m = 2 * d) (g : Fin m → ℤ) :
    ∑ k, g k = ∑ i : Fin d, (g ⟨i.val, by have := i.isLt; omega⟩ + g ⟨d + i.val, by have := i.isLt; omega⟩) := by
  subst hm
  have key : ∀ (n : ℕ) (hn : n = d + d) (g' : Fin n → ℤ), ∑ k, g' k =
      ∑ i : Fin d, (g' ⟨i.val, by have := i.isLt; omega⟩ + g' ⟨d + i.val, by have := i.isLt; omega⟩) := by
    rintro n rfl g'
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    rfl
  exact key (2 * d) (two_mul d) g

theorem sum_head_zd (F : (Fin d → ℤ) → ℤ) (w : Fin d → ℤ) :
    ∑ i : Fin ((zd d).deg w), F ((zd d).head w i) =
      ∑ i : Fin d, (F (w + Pi.single i 1) + F (w - Pi.single i 1)) := by
  refine (sum_two_int d ((zd d).deg w) rfl (fun k => F ((zd d).head w k))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]

/-- The discrete Laplacian of a `ℕ`-valued function on `ℤ^d`, as an integer. -/
def lapZ (g : (Fin d → ℤ) → ℕ) (w : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, ((g (w + Pi.single i 1) : ℤ) + (g (w - Pi.single i 1) : ℤ)) - 2 * d * (g w : ℤ)

/-- Toppling each `x` exactly `g x` times on `ℤ^d` changes `σ` by `Δ g`. -/
theorem toppleBy_zd (hd : 1 ≤ d) (σ : (zd d).Sandpile) (g : (Fin d → ℤ) → ℕ) (w : (zd d).NonSink) :
    (zd d).toppleBy σ (fun v => g v.1) w = σ w + lapZ g w.1 := by
  have hall : ∀ v : Fin d → ℤ, (zd d).deg v ≠ 0 := fun v => by show 2 * d ≠ 0; omega
  unfold Digraph.toppleBy
  have h1 : ∑ᶠ v : (zd d).NonSink, ((g v.1 : ℕ) : ℤ) * (((zd d).adj v.1 w.1 : ℕ) : ℤ) =
      ∑ᶠ v : Fin d → ℤ, ((g v : ℕ) : ℤ) * (((zd d).adj v w.1 : ℕ) : ℤ) :=
    finsum_comp_equiv (Equiv.subtypeUnivEquiv hall)
      (f := fun v : Fin d → ℤ => ((g v : ℕ) : ℤ) * (((zd d).adj v w.1 : ℕ) : ℤ))
  have h2 : ∑ᶠ v : Fin d → ℤ, ((g v : ℕ) : ℤ) * (((zd d).adj v w.1 : ℕ) : ℤ) =
      ∑ᶠ v : Fin d → ℤ, ((g v : ℕ) : ℤ) * (((zd d).adj w.1 v : ℕ) : ℤ) :=
    finsum_congr fun v => by rw [zd_adj_comm v w.1]
  rw [h1, h2, (zd d).finsum_mul_adj (fun v => ((g v : ℕ) : ℤ)) w.1, sum_head_zd (fun v => ((g v : ℕ) : ℤ))]
  have hdeg : (((zd d).deg w.1 : ℕ) : ℤ) = 2 * d := by
    show ((2 * d : ℕ) : ℤ) = 2 * d
    push_cast
    ring
  rw [hdeg]
  unfold lapZ
  ring

theorem lapZ_add (a b : (Fin d → ℤ) → ℕ) (w : Fin d → ℤ) :
    lapZ (fun x => a x + b x) w = lapZ a w + lapZ b w := by
  unfold lapZ
  have : ∑ i : Fin d, ((((a (w + Pi.single i 1) + b (w + Pi.single i 1) : ℕ) : ℤ)) +
      ((a (w - Pi.single i 1) + b (w - Pi.single i 1) : ℕ) : ℤ)) =
      ∑ i : Fin d, (((a (w + Pi.single i 1) : ℕ) : ℤ) + (a (w - Pi.single i 1) : ℕ)) +
      ∑ i : Fin d, (((b (w + Pi.single i 1) : ℕ) : ℤ) + (b (w - Pi.single i 1) : ℕ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [this]
  push_cast
  ring

theorem lapZ_zero (w : Fin d → ℤ) : lapZ (fun _ => 0) w = 0 := by simp [lapZ]

theorem lapZ_sum (g : ℕ → (Fin d → ℤ) → ℕ) (k : ℕ) (w : Fin d → ℤ) :
    lapZ (fun x => ∑ l ∈ Finset.range k, g l x) w = ∑ l ∈ Finset.range k, lapZ (g l) w := by
  induction k with
  | zero => simpa using lapZ_zero w
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    rw [lapZ_add (fun x => ∑ l ∈ Finset.range k, g l x) (g k) w, ih]

/-! ### The sup norm and the functions `g_N` -/

/-- The sup norm on `ℤ^d`, as a natural number. -/
def nrm (x : Fin d → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem nrm_le_iff {x : Fin d → ℤ} {N : ℕ} : nrm x ≤ N ↔ ∀ i, (x i).natAbs ≤ N := by
  simp [nrm, Finset.sup_le_iff]

theorem le_nrm (x : Fin d → ℤ) (i : Fin d) : (x i).natAbs ≤ nrm x :=
  Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

theorem exists_nrm_eq (hd : 1 ≤ d) (x : Fin d → ℤ) : ∃ j, nrm x = (x j).natAbs := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i => (x i).natAbs)
  exact ⟨j, hj⟩

/-- Points differing by at most one in every coordinate have sup norms differing by at most one. -/
theorem nrm_nbr {w u : Fin d → ℤ} (h : ∀ k, (u k - w k).natAbs ≤ 1) :
    nrm u ≤ nrm w + 1 ∧ nrm w ≤ nrm u + 1 := by
  constructor
  · rw [nrm_le_iff]
    intro k
    have := le_nrm w k
    have := h k
    omega
  · rw [nrm_le_iff]
    intro k
    have := le_nrm u k
    have := h k
    omega

theorem nrm_add_single (w : Fin d → ℤ) (i : Fin d) :
    nrm (w + Pi.single i 1) ≤ nrm w + 1 ∧ nrm w ≤ nrm (w + Pi.single i 1) + 1 := by
  refine nrm_nbr fun k => ?_
  by_cases hk : k = i <;> simp [hk]

theorem nrm_sub_single (w : Fin d → ℤ) (i : Fin d) :
    nrm (w - Pi.single i 1) ≤ nrm w + 1 ∧ nrm w ≤ nrm (w - Pi.single i 1) + 1 := by
  refine nrm_nbr fun k => ?_
  by_cases hk : k = i <;> simp [hk]

/-- The sup norm is `N` iff all coordinates are at most `N` in absolute value and one attains it. -/
theorem nrm_eq_iff (hd : 1 ≤ d) (x : Fin d → ℤ) (N : ℕ) :
    nrm x = N ↔ (∀ k, |x k| ≤ (N : ℤ)) ∧ ∃ k, |x k| = (N : ℤ) := by
  simp only [Int.abs_eq_natAbs]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_nrm_eq hd x
    refine ⟨fun k => ?_, j, ?_⟩
    · have := le_nrm x k
      omega
    · omega
  · rintro ⟨h1, k, hk⟩
    refine le_antisymm (nrm_le_iff.2 fun i => ?_) ?_
    · have := h1 i
      omega
    · have := le_nrm x k
      omega

/-- `g_N(x) = (N - |x|_∞)^+`. -/
def gN (N : ℕ) (x : Fin d → ℤ) : ℕ := N - nrm x

/-- Proof of `l.lemma:robust-criteria`, `65beea4` lines 2106-2111: `Δg_N(x) ≤ 0` when `|x|_∞ < N`. If `|x|_∞ < N`, every
neighbour has `|·|_∞ ≤ N`, so `g_N = N - |·|_∞` there. Each neighbour is then inward (`g_N` one more), outward (`g_N`
one less) or neither. Fix a coordinate `j` attaining `|x|_∞`. In direction `j` one neighbour is outward, and the other
is at most inward, so the pair contributes at most `0`: this is the printed cancellation when `j` is the only
maximal coordinate. In every other direction `i`, both neighbours keep the `j`-th coordinate, so neither is inward and
the pair contributes at most `0`: this is the printed "no inward contribution". The two printed cases (one maximal
coordinate or several) are therefore covered by one count, and only the printed conclusion `Δg_N(x) ≤ 0` is kept.
The bound also holds at `x = 0`, which the book treats separately (line 2106, `lapZ_gN_origin`). The proof uses it
only through `lapZ_gN_of_ne`, and the origin case of the proof uses `lapZ_gN_origin`. -/
theorem lapZ_gN_of_lt (hd : 1 ≤ d) {N : ℕ} {w : Fin d → ℤ} (h : nrm w < N) : lapZ (gN N) w ≤ 0 := by
  obtain ⟨j, hj⟩ := exists_nrm_eq hd w
  unfold lapZ
  have hterm : ∀ i : Fin d, ((gN N (w + Pi.single i 1) : ℕ) : ℤ) + (gN N (w - Pi.single i 1) : ℕ) ≤
      2 * (gN N w : ℕ) := by
    intro i
    have h1 := nrm_add_single w i
    have h2 := nrm_sub_single w i
    have e1 := le_nrm (w + Pi.single i 1) j
    have e2 := le_nrm (w - Pi.single i 1) j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at e1 e2
    have : ((gN N (w + Pi.single i 1) : ℕ) : ℤ) + (gN N (w - Pi.single i 1) : ℕ) ≤
        2 * (gN N w : ℕ) := by
      unfold gN
      split_ifs at e1 e2 <;> omega
    exact this
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hterm i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith [hsum]

/-- Proof of `l.lemma:robust-criteria`, `65beea4` lines 2112-2113: `Δg_N(x) = 0` when `|x|_∞ > N`. -/
theorem lapZ_gN_of_gt {N : ℕ} {w : Fin d → ℤ} (h : N < nrm w) : lapZ (gN N) w = 0 := by
  unfold lapZ
  have hterm : ∀ i : Fin d, gN N (w + Pi.single i 1) = 0 ∧ gN N (w - Pi.single i 1) = 0 := by
    intro i
    have h1 := nrm_add_single w i
    have h2 := nrm_sub_single w i
    unfold gN
    omega
  have hw : gN N w = 0 := by unfold gN; omega
  simp [hw, hterm]

theorem lapZ_gN_of_ne (hd : 1 ≤ d) {N : ℕ} {w : Fin d → ℤ} (h : nrm w ≠ N) : lapZ (gN N) w ≤ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact lapZ_gN_of_lt hd h
  · exact (lapZ_gN_of_gt h).le

/-- Proof of `l.lemma:robust-criteria`, `65beea4` lines 2111-2112: when `|x|_∞ = N`, at most one neighbour has positive
`g_N`, so `Δg_N(x) ≤ 1`. -/
theorem lapZ_gN_shell (hd : 1 ≤ d) {N : ℕ} {w : Fin d → ℤ} (h : nrm w = N) : lapZ (gN N) w ≤ 1 := by
  obtain ⟨j, hj⟩ := exists_nrm_eq hd w
  unfold lapZ
  have hw : gN N w = 0 := by unfold gN; omega
  have hoth : ∀ i : Fin d, i ≠ j → gN N (w + Pi.single i 1) = 0 ∧ gN N (w - Pi.single i 1) = 0 := by
    intro i hij
    have e1 := le_nrm (w + Pi.single i 1) j
    have e2 := le_nrm (w - Pi.single i 1) j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg (Ne.symm hij)] at e1 e2
    unfold gN
    omega
  have hjj : ((gN N (w + Pi.single j 1) : ℕ) : ℤ) + (gN N (w - Pi.single j 1) : ℕ) ≤ 1 := by
    have h1 := nrm_add_single w j
    have h2 := nrm_sub_single w j
    have e1 := le_nrm (w + Pi.single j 1) j
    have e2 := le_nrm (w - Pi.single j 1) j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at e1 e2
    unfold gN
    omega
  rw [Finset.sum_eq_single j]
  · rw [hw]
    simpa using hjj
  · intro i _ hij
    rw [(hoth i hij).1, (hoth i hij).2]
    simp
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

theorem nrm_zero : nrm (0 : Fin d → ℤ) = 0 := by simp [nrm]

/-- `chapter-sandpile.tex` line 2106 at `65beea4` (proof of `l.lemma:robust-criteria`): "We have `Δg_N(0) = -2d`",
for `N ≥ 1` (the origin has `g_N = N`, its `2d` neighbours `N - 1`). -/
theorem lapZ_gN_origin {N : ℕ} (hN : 1 ≤ N) : lapZ (gN N) (0 : Fin d → ℤ) = -(2 * d) := by
  unfold lapZ
  have hp : ∀ i : Fin d, nrm ((0 : Fin d → ℤ) + Pi.single i 1) = 1 := by
    intro i
    refine le_antisymm ?_ ?_
    · rw [nrm_le_iff]
      intro k
      by_cases hk : k = i <;> simp [hk]
    · have := le_nrm ((0 : Fin d → ℤ) + Pi.single i 1) i
      simpa using this
  have hm : ∀ i : Fin d, nrm ((0 : Fin d → ℤ) - Pi.single i 1) = 1 := by
    intro i
    refine le_antisymm ?_ ?_
    · rw [nrm_le_iff]
      intro k
      by_cases hk : k = i <;> simp [hk]
    · have := le_nrm ((0 : Fin d → ℤ) - Pi.single i 1) i
      simpa using this
  have e : ∀ i : Fin d, ((gN N ((0 : Fin d → ℤ) + Pi.single i 1) : ℕ) : ℤ) +
      (gN N ((0 : Fin d → ℤ) - Pi.single i 1) : ℕ) = 2 * ((N : ℤ) - 1) := by
    intro i
    unfold gN
    rw [hp i, hm i]
    have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    rw [this]
    ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((gN N (0 : Fin d → ℤ) : ℕ) : ℤ) = N := by unfold gN; rw [nrm_zero]; simp
  rw [this]
  ring

/-! ### The criterion -/

/-- FILL (the book uses it without comment at lines 2121-2122, `65beea4`): `g = g_{n_1} + ⋯ + g_{n_k}` is finitely
supported, as Corollary c.corollary:least-action-principle requires. -/
theorem finite_support_sum_gN (k : ℕ) (n : ℕ → ℕ) :
    (Function.support fun v : (zd d).NonSink => ∑ l ∈ Finset.range k, gN (n l) v.1).Finite := by
  set M : ℕ := ∑ l ∈ Finset.range k, n l with hM
  have hS : (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(M : ℤ)) M)).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  refine (hS.preimage Subtype.val_injective.injOn).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hlt : nrm v.1 < n l := by unfold gN at hne; omega
  have hle : n l ≤ M := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hl
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have := le_nrm v.1 i
  omega

/-- The function `g = g_{n_1} + ⋯ + g_{n_k}` of the proof of `l.lemma:robust-criteria` (`65beea4` line 2115). -/
def robustG (n : ℕ → ℕ) (k : ℕ) (x : Fin d → ℤ) : ℕ := ∑ l ∈ Finset.range k, gN (n l) x

/-- Proof of `l.lemma:robust-criteria`, `65beea4` lines 2115-2120: with `g = g_{n_1} + ⋯ + g_{n_k}`, "`Δg(0) = -2dk`. If
`|x|_∞ = n_j` for some `j ≤ k`, then only `g_{n_j}` can contribute positively, so `Δg(x) ≤ 1`, and elsewhere `Δg ≤ 0`",
hence `η + kδ₀ + Δg ≤ 2d - 1` everywhere: `η + kδ₀ + Δg` is stable. -/
theorem zd_robust_stable (hd : 1 ≤ d) (η : (Fin d → ℤ) → ℤ) (hη : (zd d).IsStable (zdSandpile η))
    (n : ℕ → ℕ) (hn0 : 1 ≤ n 0) (hn : StrictMono n)
    (hshell : ∀ x : Fin d → ℤ, ∀ i : ℕ, nrm x = n i → η x ≤ 2 * (d : ℤ) - 2) (k : ℕ) (v0 : (zd d).NonSink)
    (hv0 : v0.1 = 0) :
    (zd d).IsStable ((zd d).toppleBy (zdSandpile η + Pi.single v0 (k : ℤ)) fun v => robustG n k v.1) := by
  intro w
  have hdeg : ((zd d).deg w.1 : ℤ) = 2 * d := by
    show ((2 * d : ℕ) : ℤ) = 2 * d
    push_cast
    ring
  rw [toppleBy_zd hd, hdeg]
  have hlap : lapZ (robustG n k) w.1 = ∑ l ∈ Finset.range k, lapZ (gN (n l)) w.1 := lapZ_sum _ k _
  have hηw : η w.1 ≤ 2 * (d : ℤ) - 1 := by
    have := hη w
    have h2 : ((zd d).deg w.1 : ℤ) = 2 * d := hdeg
    have : η w.1 < 2 * d := by simpa [zdSandpile, h2] using this
    omega
  have hk0 : (0 : ℤ) ≤ k := by positivity
  by_cases hw : w.1 = 0
  · have hwv : w = v0 := Subtype.ext (hw.trans hv0.symm)
    -- line 2115: `Δg(0) = -2dk`, from `Δg_N(0) = -2d` (`lapZ_gN_origin`)
    have hsum : ∑ l ∈ Finset.range k, lapZ (gN (n l)) w.1 = -(2 * (d : ℤ) * k) := by
      have h2d : ∀ l ∈ Finset.range k, lapZ (gN (n l)) w.1 = -(2 * (d : ℤ)) := fun l _ => by
        rw [hw]
        exact lapZ_gN_origin (le_trans hn0 (hn.monotone (Nat.zero_le l)))
      rw [Finset.sum_congr rfl h2d, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hs : ((zdSandpile η + Pi.single v0 (k : ℤ) : (zd d).Sandpile) w) = η w.1 + k := by
      subst hwv
      simp [zdSandpile]
    rw [hs, hlap, hsum]
    -- line 2120: `η(0) + k - 2dk ≤ 2d - 1`
    have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  · have hs : ((zdSandpile η + Pi.single v0 (k : ℤ) : (zd d).Sandpile) w) = η w.1 := by
      have hne : w ≠ v0 := fun h => hw (by rw [h, hv0])
      simp [zdSandpile, Pi.single_eq_of_ne hne]
    rw [hs, hlap]
    by_cases hex : ∃ j ∈ Finset.range k, nrm w.1 = n j
    · obtain ⟨j, hj, hjn⟩ := hex
      have h1 := hshell w.1 j hjn
      have hsum : ∑ l ∈ Finset.range k, lapZ (gN (n l)) w.1 ≤ ∑ l ∈ Finset.range k, (if l = j then (1 : ℤ) else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hlj : l = j
        · subst hlj
          rw [if_pos rfl]
          exact lapZ_gN_shell hd hjn
        · rw [if_neg hlj]
          exact lapZ_gN_of_ne hd (fun h => hlj (hn.injective (h.symm.trans hjn)))
      rw [Finset.sum_ite_eq' (Finset.range k) j (fun _ => (1 : ℤ)), if_pos hj] at hsum
      omega
    · push Not at hex
      have hsum : ∑ l ∈ Finset.range k, lapZ (gN (n l)) w.1 ≤ 0 :=
        Finset.sum_nonpos fun l hl => lapZ_gN_of_ne hd (hex l hl)
      omega

/-- Proof of `l.lemma:robust-criteria`, `65beea4` lines 2121-2122: "By Corollary c.corollary:least-action-principle,
`η + kδ₀` stabilizes, with odometer at most `g`": `g` is a stabilizing toppling function (`zd_robust_stable`,
`finite_support_sum_gN`), so `η + kδ₀` stabilizes (`stabilizes_of_isStable_toppleBy`, the remark of lines 1270-1274),
and every legal toppling sequence from it has odometer at most `g` (`odometer_le_of_isStable_toppleBy`). -/
theorem zd_robust_add_single (hd : 1 ≤ d) (η : (Fin d → ℤ) → ℤ) (hη : (zd d).IsStable (zdSandpile η))
    (n : ℕ → ℕ) (hn0 : 1 ≤ n 0) (hn : StrictMono n)
    (hshell : ∀ x : Fin d → ℤ, ∀ i : ℕ, nrm x = n i → η x ≤ 2 * (d : ℤ) - 2) (k : ℕ) (v0 : (zd d).NonSink)
    (hv0 : v0.1 = 0) :
    (zd d).Stabilizes (zdSandpile η + Pi.single v0 (k : ℤ)) ∧
      ∀ ys : List (zd d).NonSink, (zd d).IsLegal (zdSandpile η + Pi.single v0 (k : ℤ)) ys →
        ∀ v : (zd d).NonSink, (zd d).odometer ys v ≤ robustG n k v.1 := by
  have hst := zd_robust_stable hd η hη n hn0 hn hshell k v0 hv0
  have hfin : (Function.support fun v : (zd d).NonSink => robustG n k v.1).Finite := finite_support_sum_gN k n
  exact ⟨(zd d).stabilizes_of_isStable_toppleBy _ _ hfin hst,
    fun ys hys v => (zd d).odometer_le_of_isStable_toppleBy _ _ hfin hst ys hys v⟩

/-- `l.lemma:robust-criteria` (`65beea4` lines 2087-2123): by Lemma l.lemma:robust-test(b) it suffices that `η + kδ₀`
stabilizes for every `k` (lines 2099-2100); it does, with odometer at most `g = g_{n_1} + ⋯ + g_{n_k}`
(`zd_robust_add_single`, lines 2115-2122). -/
theorem zd_robust_criteria (hd : 1 ≤ d) (η : (Fin d → ℤ) → ℤ) (hη : (zd d).IsStable (zdSandpile η))
    (n : ℕ → ℕ) (hn0 : 1 ≤ n 0) (hn : StrictMono n)
    (hshell : ∀ x : Fin d → ℤ, ∀ i : ℕ, nrm x = n i → η x ≤ 2 * (d : ℤ) - 2) :
    (zd d).IsRobust (zdSandpile η) := by
  have hall : ∀ v : Fin d → ℤ, (zd d).deg v ≠ 0 := fun v => by show 2 * d ≠ 0; omega
  let v0 : (zd d).NonSink := ⟨0, hall 0⟩
  rw [isRobust_iff_stabilizes_add_single (zd d) (zd_isStronglyConnected d) v0]
  exact fun k => (zd_robust_add_single hd η hη n hn0 hn hshell k v0 rfl).1

end LaplacianGrowth
