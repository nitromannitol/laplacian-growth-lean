import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Divisible.RandomWalkRep
import LaplacianGrowth.Divisible.RandomInitial
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.InfinitePi

/-!
# Random sandpiles on bounded-degree graphs (`chapter-divisible-sandpile.tex`, book `65beea4`, lines 1017-1110)

Lemma `l.divsand-universal-return` (book `65beea4` lines 1036-1088), in the printed order: for the truncated Green
function `h = 𝒢_{<n}(x, ·)`, `∑_v P_x{X_k = v} = 1` and `∑_v deg(v) h(v) = n` (sums over all of `V`, in `[0,∞]`), hence
`‖h‖² ≤ n M`; then `h` has finite support, `Δ h = P_x{X_n = ·} - δ_x`, hence energy at most `h(x)`, and along a simple path
from a maximizer to a site outside the support `M^3 ≤ 4 ‖h‖²`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.BoundedDegree

open Digraph DiracPlusOne

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- The vertices reachable from `w` in exactly `k` steps (a finite set, since degrees are finite). -/
def Rset : ℕ → V → Finset V
  | 0, w => {w}
  | k + 1, w => (Finset.univ.image (G.head w)).biUnion (Rset k)

theorem Rset_mono_head {k : ℕ} {w : V} (i : Fin (G.deg w)) : Rset G k (G.head w i) ⊆ Rset G (k + 1) w := by
  intro v hv
  simp only [Rset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨G.head w i, ⟨i, rfl⟩, hv⟩

theorem pj_eq_zero_of_not_mem (hdeg : ∀ x, 0 < G.deg x) (k : ℕ) :
    ∀ (w v : V), v ∉ Rset G k w → pj G k w v = 0 := by
  induction k with
  | zero =>
    intro w v hv
    rw [pj_zero, if_neg]
    intro h; exact hv (by simp [Rset, h])
  | succ k ih =>
    intro w v hv
    rw [pj_succ G k w v (hdeg w)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ih _ _ (fun h => hv (Rset_mono_head G i h)), mul_zero]

theorem sum_pj_Rset (hdeg : ∀ x, 0 < G.deg x) (k : ℕ) : ∀ w : V, ∑ v ∈ Rset G k w, pj G k w v = 1 := by
  induction k with
  | zero =>
    intro w
    simp [Rset, pj_zero]
  | succ k ih =>
    intro w
    have h1 : ∀ i : Fin (G.deg w), ∑ v ∈ Rset G (k + 1) w, pj G k (G.head w i) v = 1 := by
      intro i
      exact (Finset.sum_subset (Rset_mono_head G i)
        (fun v _ hv => pj_eq_zero_of_not_mem G hdeg k _ _ hv)).symm.trans (ih _)
    simp_rw [pj_succ G k w _ (hdeg w)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h1]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm]; exact ENNReal.mul_inv_cancel (by exact_mod_cast (hdeg w).ne') (ENNReal.natCast_ne_top _)

/-- `h = 𝒢_{<n}(x, ·) = ∑_{k<n} q_k`. -/
noncomputable def hh (n : ℕ) (x v : V) : ℝ := ∑ k ∈ Finset.range n, qj G x k v

omit [DecidableEq V] in
theorem greenLt_eq (n : ℕ) (x v : V) : G.greenLt n x v = hh G n x v := by
  unfold Digraph.greenLt hh qj pj
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inv_mul_eq_div]

/-- The support of `h`: the vertices reachable from `x` in fewer than `n` steps. -/
def Sset (n : ℕ) (x : V) : Finset V := (Finset.range n).biUnion fun k => Rset G k x

theorem Rset_subset_Sset {n k : ℕ} (hk : k < n) (x : V) : Rset G k x ⊆ Sset G n x := fun _ hv =>
  Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, hv⟩

theorem x_mem_Sset {n : ℕ} (hn : 1 ≤ n) (x : V) : x ∈ Sset G n x :=
  Rset_subset_Sset G (by omega : 0 < n) x (by simp [Rset])

omit [DecidableEq V] in
theorem qj_nonneg (o : V) (j : ℕ) (v : V) : 0 ≤ qj G o j v := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem hh_nonneg (n : ℕ) (x v : V) : 0 ≤ hh G n x v := Finset.sum_nonneg fun k _ => qj_nonneg G x k v

omit [DecidableEq V] in
theorem deg_mul_qj (hdeg : ∀ x, 0 < G.deg x) (o : V) (j : ℕ) (v : V) : (G.deg v : ℝ) * qj G o j v = (pj G j o v).toReal := by
  have hd : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast (hdeg v).ne'
  unfold qj; field_simp

/-! ### The second inequality (`chapter-divisible-sandpile.tex`, book `65beea4`, lines 1052-1055)

The sums of lines 1052-1055 run over all of `V`; they are taken in `[0,∞]`, where every family is summable, so no
support fact is used. The finite support (`hh_eq_zero`, lines 1055-1058) comes after, for the first inequality. -/

/-- Book `65beea4`, `chapter-divisible-sandpile.tex` line 1052: "Since `∑_v P_x{X_k=v}=1` for each `k`". The sum over
all `v ∈ V`, in `[0,∞]`. FILL (the book states it without proof): induction on `k` through the first step (`pj_succ`). -/
theorem tsum_pj (hdeg : ∀ x, 0 < G.deg x) (k : ℕ) : ∀ w : V, ∑' v, pj G k w v = 1 := by
  induction k with
  | zero =>
    intro w
    simp [pj_zero]
  | succ k ih =>
    intro w
    simp_rw [pj_succ G k w _ (hdeg w)]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp_rw [ENNReal.tsum_mul_left, ih, mul_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (hdeg w).ne') (ENNReal.natCast_ne_top _)

omit [DecidableEq V] in
/-- `deg(v) h(v) = ∑_{k<n} P_x{X_k = v}`, in `[0,∞]` (`deg_mul_qj` summed over `k < n`). -/
theorem deg_mul_hh (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x v : V) :
    (G.deg v : ℝ≥0∞) * ENNReal.ofReal (hh G n x v) = ∑ k ∈ Finset.range n, pj G k x v := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hh, Finset.mul_sum]
  simp_rw [deg_mul_qj G hdeg]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp_rw [ENNReal.ofReal_toReal (pj_ne_top G _ x v)]

/-- Book `65beea4` lines 1052-1053: "Since `∑_v P_x{X_k=v}=1` for each `k`, we have `∑_v deg(v)h(v)=n`." The sum over all
`v ∈ V`, in `[0,∞]`: `deg_mul_hh`, the exchange of `∑'_v` with `∑_{k<n}`, and `tsum_pj`. -/
theorem tsum_deg_hh (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x : V) :
    ∑' v, (G.deg v : ℝ≥0∞) * ENNReal.ofReal (hh G n x v) = n := by
  simp_rw [deg_mul_hh G hdeg]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [tsum_pj G hdeg]
  simp

/-- Book `65beea4` line 1053: "Hence `∑_v h(v) ≤ n`" (termwise, since `deg(v) ≥ 1`), in `[0,∞]`. -/
theorem tsum_hh_le (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x : V) : ∑' v, ENNReal.ofReal (hh G n x v) ≤ n := by
  rw [← tsum_deg_hh G hdeg n x]
  refine ENNReal.tsum_le_tsum fun v => ?_
  have h1 : (1 : ℝ≥0∞) ≤ G.deg v := by exact_mod_cast hdeg v
  calc ENNReal.ofReal (hh G n x v) = 1 * ENNReal.ofReal (hh G n x v) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- FILL: `h(v) ≤ n` for every `v` (one term of `tsum_hh_le`); so `h` is bounded above, and `M_n(x) = max_v h(v)`
(line 1039) bounds every value of `h`. -/
theorem hh_le (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x v : V) : hh G n x v ≤ n := by
  have := (ENNReal.le_tsum (f := fun v => ENNReal.ofReal (hh G n x v)) v).trans (tsum_hh_le G hdeg n x)
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at this

/-- Book `65beea4` lines 1053-1054: "`‖h‖_2^2 ≤ M_n(x)∑_v h(v) ≤ nM_n(x)`", in `[0,∞]`, for any `M` bounding `h`:
termwise `h(v)^2 ≤ M h(v)`, then `tsum_hh_le`. -/
theorem tsum_hh_sq_le (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x : V) {M : ℝ} (hM : ∀ v, hh G n x v ≤ M) :
    ∑' v, ENNReal.ofReal (hh G n x v ^ 2) ≤ ENNReal.ofReal M * ∑' v, ENNReal.ofReal (hh G n x v) ∧
      ENNReal.ofReal M * ∑' v, ENNReal.ofReal (hh G n x v) ≤ ENNReal.ofReal (n * M) := by
  have hM0 : 0 ≤ M := (hh_nonneg G n x x).trans (hM x)
  constructor
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun v => ?_
    rw [← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hh_nonneg G n x v, hM v])
  · rw [mul_comm (n : ℝ), ENNReal.ofReal_mul hM0, ENNReal.ofReal_natCast]
    gcongr
    exact tsum_hh_le G hdeg n x

/-- Book `65beea4` lines 1054-1055: "`‖h‖_2^2 ≤ … ≤ nM_n(x)`, which is the second inequality", for the real `tsum` of the
statement: the `[0,∞]` sum of `tsum_hh_sq_le` is finite, so the real `tsum` of `h^2` is its `toReal`
(`ENNReal.tsum_toReal_eq`). -/
theorem second_ineq (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x : V) {M : ℝ} (hM : ∀ v, hh G n x v ≤ M) :
    ∑' v, hh G n x v ^ 2 ≤ n * M := by
  obtain ⟨h1, h2⟩ := tsum_hh_sq_le G hdeg n x hM
  have hM0 : 0 ≤ M := (hh_nonneg G n x x).trans (hM x)
  have hto : ∀ v, (ENNReal.ofReal (hh G n x v ^ 2)).toReal = hh G n x v ^ 2 :=
    fun v => ENNReal.toReal_ofReal (sq_nonneg _)
  have heq := ENNReal.tsum_toReal_eq (fun v => ENNReal.ofReal_ne_top (r := hh G n x v ^ 2))
  simp_rw [hto] at heq
  rw [← heq]
  calc _ ≤ (ENNReal.ofReal (n * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h2)
    _ = n * M := ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hM0)

/-- `chapter-divisible-sandpile.tex` (book `65beea4`) lines 1055-1058, proof of `l.divsand-universal-return`: "Moreover
`h` has finite support: `h(v)=0` unless `v` is within graph distance `n-1` of `x`, since the walk cannot reach `v` before
time `n` otherwise, and there are finitely many such `v` because the degrees are bounded." Here: `h(v) = 0` unless `v` is
reached from `x` in fewer than `n` steps (`Sset`, a finite set since every vertex has finitely many neighbours). -/
theorem hh_eq_zero (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x v : V) (hv : v ∉ Sset G n x) : hh G n x v = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have : v ∉ Rset G k x := fun h => hv (Rset_subset_Sset G (Finset.mem_range.1 hk) x h)
  simp [qj, pj_eq_zero_of_not_mem G hdeg k x v this]

/-- `∑_v deg(v) h(v) = n`. -/
theorem sum_deg_hh (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x : V) :
    ∑ v ∈ Sset G n x, (G.deg v : ℝ) * hh G n x v = n := by
  unfold hh
  simp_rw [Finset.mul_sum, deg_mul_qj G hdeg]
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range n, ∑ v ∈ Sset G n x, (pj G k x v).toReal = 1 := by
    intro k hk
    have h1 : ∑ v ∈ Sset G n x, pj G k x v = 1 := by
      rw [← sum_pj_Rset G hdeg k x]
      exact (Finset.sum_subset (Rset_subset_Sset G (Finset.mem_range.1 hk) x)
        (fun v _ hv => pj_eq_zero_of_not_mem G hdeg k x v hv)).symm
    rw [← ENNReal.toReal_sum (fun v _ => pj_ne_top G k x v), h1]; simp
  rw [Finset.sum_congr rfl this]; simp

theorem lap_hh (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x v : V) :
    G.laplacian (hh G n x) v = (pj G n x v).toReal - if v = x then 1 else 0 := by
  have hh1 : hh G n x = fun v => 1 * ∑ k ∈ Finset.range n, qj G x k v := by funext v; simp [hh]
  rw [hh1, laplacian_sum_range]
  simp only [laplacian_qj G hs hsym hdeg]
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => qj G x j v) n, mul_sub, deg_mul_qj G hdeg,
    deg_mul_qj G hdeg]
  simp only [pj_zero, one_mul]
  by_cases h : v = x
  · subst h; simp
  · simp [h, Ne.symm h]

theorem card_nbrs (hs : G.IsSimple) (v : V) : (Digraph.Expl.nbrs G v).card = G.deg v := by
  rw [Digraph.Expl.nbrs, Finset.card_image_of_injective _ (hs.2 v)]; simp

theorem sum_head (hs : G.IsSimple) (g : V → ℝ) (v : V) : ∑ j : Fin (G.deg v), g (G.head v j) = ∑ w ∈ Digraph.Expl.nbrs G v, g w := by
  rw [Digraph.Expl.nbrs, Finset.sum_image (fun i _ j _ h => hs.2 v h)]

/-- Symmetric counting of a function supported in `S ⊆ T`, where `T` contains the neighbours of `S`. -/
theorem sum_nbrs_swap (hs : G.IsSimple) (hsym : G.IsSymmetric) (T : Finset V) (g : V → ℝ)
    (hg : ∀ w, g w ≠ 0 → w ∈ T ∧ Digraph.Expl.nbrs G w ⊆ T) :
    ∑ v ∈ T, ∑ w ∈ Digraph.Expl.nbrs G v, g w = ∑ v ∈ T, (G.deg v : ℝ) * g v := by
  classical
  have h1 : ∀ v ∈ T, ∑ w ∈ Digraph.Expl.nbrs G v, g w = ∑ w ∈ T, if w ∈ Digraph.Expl.nbrs G v then g w else 0 := by
    intro v _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    refine (Finset.sum_subset (Finset.inter_subset_right : T ∩ Digraph.Expl.nbrs G v ⊆ Digraph.Expl.nbrs G v) fun w hw hw' => ?_).symm
    by_contra hne
    exact hw' (Finset.mem_inter.2 ⟨(hg w hne).1, hw⟩)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : g w = 0
  · simp [hw]
  · have hT := hg w hw
    rw [← Finset.sum_filter]
    have : T.filter (fun v => w ∈ Digraph.Expl.nbrs G v) = Digraph.Expl.nbrs G w := by
      ext v
      simp only [Finset.mem_filter, Digraph.Expl.mem_nbrs]
      exact ⟨fun h => hsym _ _ |>.1 h.2 |> fun h' => h', fun h => ⟨hT.2 ((Digraph.Expl.mem_nbrs (G := G)).2 h), (hsym _ _).2 h⟩⟩
    rw [this, Finset.sum_const, card_nbrs G hs, nsmul_eq_mul]

theorem exists_inj_path (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (a u : V) :
    ∃ (L : ℕ) (p : ℕ → V), p 0 = a ∧ p L = u ∧ (∀ i < L, p (i + 1) ∈ Digraph.Expl.nbrs G (p i)) ∧ Set.InjOn p {i | i ≤ L} := by
  let H : SimpleGraph V := SimpleGraph.fromRel G.Adj
  have hreach : ∀ b, H.Reachable a b := by
    intro b
    induction hc a b with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b' c _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨i, hi⟩ := hbc
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun h => hs.1 b' i (hi.trans h.symm), Or.inl ⟨i, hi⟩⟩
  obtain ⟨q, hq⟩ := (hreach u).exists_isPath
  refine ⟨q.length, q.getVert, by simp, by simp, fun i hi => ?_, hq.getVert_injOn⟩
  have := q.adj_getVert_succ hi
  rw [SimpleGraph.fromRel_adj] at this
  rw [Digraph.Expl.mem_nbrs]
  rcases this.2 with h | h
  · exact h
  · exact (hsym _ _).1 h

/-- A finite set containing the support of `h` and the neighbours of the support. -/
def Tset (n : ℕ) (x : V) : Finset V := Sset G n x ∪ (Sset G n x).biUnion (Digraph.Expl.nbrs G)

theorem hh_support (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x w : V) (hw : hh G n x w ≠ 0) :
    w ∈ Tset G n x ∧ Digraph.Expl.nbrs G w ⊆ Tset G n x := by
  have hS : w ∈ Sset G n x := by
    by_contra h; exact hw (hh_eq_zero G hdeg n x w h)
  refine ⟨Finset.mem_union_left _ hS, fun u hu => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hS, hu⟩)⟩

theorem sq_support (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (x w : V) (hw : hh G n x w ^ 2 ≠ 0) :
    w ∈ Tset G n x ∧ Digraph.Expl.nbrs G w ⊆ Tset G n x := hh_support G hdeg n x w (fun h => hw (by rw [h]; norm_num))

theorem energy_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (n : ℕ) (hn : 1 ≤ n) (x : V) :
    ∑ v ∈ Tset G n x, ∑ w ∈ Digraph.Expl.nbrs G v, (hh G n x v - hh G n x w) ^ 2 ≤ 2 * hh G n x x := by
  set h := hh G n x with hhdef
  have hxT : x ∈ Tset G n x := Finset.mem_union_left _ (x_mem_Sset G hn x)
  have hswap := sum_nbrs_swap G hs hsym (Tset G n x) (fun w => h w ^ 2) (sq_support G hdeg n x)
  have h1 : ∀ v ∈ Tset G n x, ∑ w ∈ Digraph.Expl.nbrs G v, (h v - h w) ^ 2 =
      ∑ w ∈ Digraph.Expl.nbrs G v, h w ^ 2 + ((G.deg v : ℝ) * h v ^ 2 - 2 * (h v * ∑ w ∈ Digraph.Expl.nbrs G v, h w)) := by
    intro v _
    have : ∀ w ∈ Digraph.Expl.nbrs G v, (h v - h w) ^ 2 = h w ^ 2 + (h v ^ 2 - 2 * (h v * h w)) := fun w _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, card_nbrs G hs, nsmul_eq_mul, ← Finset.mul_sum]
  have hlap : ∀ v, G.laplacian h v = ∑ w ∈ Digraph.Expl.nbrs G v, h w - (G.deg v : ℝ) * h v := by
    intro v
    simp only [Digraph.laplacian, Finset.sum_sub_distrib, sum_head G hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hE : ∑ v ∈ Tset G n x, ∑ w ∈ Digraph.Expl.nbrs G v, (h v - h w) ^ 2 =
      ∑ v ∈ Tset G n x, 2 * (h v * (-(G.laplacian h v))) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hlap]; ring
  rw [hE]
  have hle : ∀ v ∈ Tset G n x, 2 * (h v * (-(G.laplacian h v))) ≤ if v = x then 2 * h v else 0 := by
    intro v _
    rw [lap_hh G hs hsym hdeg]
    have h0 : 0 ≤ h v := hh_nonneg G n x v
    have hp : 0 ≤ (pj G n x v).toReal := ENNReal.toReal_nonneg
    by_cases hvx : v = x
    · subst hvx; simp only [if_true]; nlinarith [mul_nonneg h0 hp]
    · simp only [hvx, if_false]; nlinarith [mul_nonneg h0 hp]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_ite_eq' (Tset G n x) x (fun v => 2 * h v), if_pos hxT]

/-- The energy at a vertex. -/
noncomputable def Fv (h : V → ℝ) (v : V) : ℝ := ∑ w ∈ Digraph.Expl.nbrs G v, (h v - h w) ^ 2

theorem Fv_nonneg (h : V → ℝ) (v : V) : 0 ≤ Fv G h v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Fv_eq_zero (hsym : G.IsSymmetric) (h : V → ℝ) (T : Finset V) (hT : ∀ w, h w ≠ 0 → w ∈ T ∧ Digraph.Expl.nbrs G w ⊆ T)
    (v : V) (hv : v ∉ T) : Fv G h v = 0 := by
  have h0 : h v = 0 := by by_contra hne; exact hv (hT v hne).1
  refine Finset.sum_eq_zero fun w hw => ?_
  have : h w = 0 := by
    by_contra hne
    exact hv ((hT w hne).2 ((Digraph.Expl.mem_nbrs (G := G)).2 ((hsym _ _).1 ((Digraph.Expl.mem_nbrs (G := G)).1 hw))))
  rw [h0, this]; norm_num

theorem Fv_ge_one {h : V → ℝ} {v a : V} (ha : a ∈ Digraph.Expl.nbrs G v) : (h v - h a) ^ 2 ≤ Fv G h v :=
  Finset.single_le_sum (f := fun w => (h v - h w) ^ 2) (fun _ _ => sq_nonneg _) ha

theorem Fv_ge_two {h : V → ℝ} {v a b : V} (ha : a ∈ Digraph.Expl.nbrs G v) (hb : b ∈ Digraph.Expl.nbrs G v) (hab : a ≠ b) :
    (h v - h a) ^ 2 + (h v - h b) ^ 2 ≤ Fv G h v := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => (h v - h w) ^ 2)
    (show ({a, b} : Finset V) ⊆ Digraph.Expl.nbrs G v by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
    (fun _ _ _ => sq_nonneg _)
  rwa [Finset.sum_pair hab] at this

theorem path_energy (hsym : G.IsSymmetric) (h : V → ℝ) (T : Finset V) (hT : ∀ w, h w ≠ 0 → w ∈ T ∧ Digraph.Expl.nbrs G w ⊆ T)
    {L : ℕ} {p : ℕ → V} (hp : ∀ i < L, p (i + 1) ∈ Digraph.Expl.nbrs G (p i)) (hinj : Set.InjOn p {i | i ≤ L}) :
    2 * ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) ^ 2 ≤ ∑ v ∈ T, Fv G h v := by
  set d : ℕ → ℝ := fun i => (h (p i) - h (p (i + 1))) ^ 2 with hd
  have hpb : ∀ i, 0 < i → i ≤ L → p (i - 1) ∈ Digraph.Expl.nbrs G (p i) := by
    intro i hi hiL
    have := hp (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi] at this
    exact (Digraph.Expl.mem_nbrs (G := G)).2 ((hsym _ _).1 ((Digraph.Expl.mem_nbrs (G := G)).1 this))
  have hg : ∀ i ∈ Finset.range (L + 1),
      ((if i < L then d i else 0) + (if 0 < i then d (i - 1) else 0)) ≤ Fv G h (p i) := by
    intro i hi
    have hiL : i ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have sq1 : (h (p i) - h (p (i + 1))) ^ 2 = d i := rfl
    have sq2 : ∀ j, (h (p (j + 1)) - h (p j)) ^ 2 = d j := fun j => by simp only [hd]; ring
    have he2 : ∀ i, 0 < i → (h (p i) - h (p (i - 1))) ^ 2 = d (i - 1) := by
      intro i hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simpa using sq2 j
    by_cases h1 : i < L <;> by_cases h2 : 0 < i
    · have a1 := hp i h1
      have a2 := hpb i h2 hiL
      have hne : p (i + 1) ≠ p (i - 1) := fun e => by
        have := hinj (show i + 1 ≤ L from h1) (show i - 1 ≤ L by omega) e
        omega
      have := Fv_ge_two G (h := h) a1 a2 hne
      have e2 := he2 i h2
      simpa [h1, h2, e2, sq1] using this
    · have := Fv_ge_one G (h := h) (hp i h1)
      simpa [h1, h2] using this
    · have a2 := hpb i h2 hiL
      have := Fv_ge_one G (h := h) a2
      have e2 := he2 i h2
      simpa [h1, h2, e2] using this
    · have : i = 0 := by omega
      subst this
      simp [h1, Fv_nonneg]
  have hsum : ∑ i ∈ Finset.range (L + 1), ((if i < L then d i else 0) + (if 0 < i then d (i - 1) else 0)) =
      2 * ∑ i ∈ Finset.range L, d i := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (fun i => if 0 < i then d (i - 1) else 0)]
    have e1 : ∑ i ∈ Finset.range L, (if i < L then d i else 0) = ∑ i ∈ Finset.range L, d i :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    have e2 : ∑ i ∈ Finset.range L, (if 0 < i + 1 then d (i + 1 - 1) else 0) = ∑ i ∈ Finset.range L, d i :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [e1, e2]; simp; ring
  have himg : ∑ i ∈ Finset.range (L + 1), Fv G h (p i) = ∑ v ∈ (Finset.range (L + 1)).image p, Fv G h v := by
    rw [Finset.sum_image]
    intro i hi j hj e
    exact hinj (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hj) e
  have hT' : ∑ v ∈ (Finset.range (L + 1)).image p, Fv G h v ≤ ∑ v ∈ T, Fv G h v := by
    calc ∑ v ∈ (Finset.range (L + 1)).image p, Fv G h v
        = ∑ v ∈ (Finset.range (L + 1)).image p ∩ T, Fv G h v := by
          refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
          exact Fv_eq_zero G hsym h T hT v (fun hvT => hv' (Finset.mem_inter.2 ⟨hv, hvT⟩))
      _ ≤ ∑ v ∈ T, Fv G h v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => Fv_nonneg G h v
  calc 2 * ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) ^ 2
      = ∑ i ∈ Finset.range (L + 1), ((if i < L then d i else 0) + (if 0 < i then d (i - 1) else 0)) := hsum.symm
    _ ≤ ∑ i ∈ Finset.range (L + 1), Fv G h (p i) := Finset.sum_le_sum hg
    _ ≤ ∑ v ∈ T, Fv G h v := himg ▸ hT'

omit [DecidableEq V] in
theorem path_cs (h : V → ℝ) (L : ℕ) (p : ℕ → V) (hu : h (p L) = 0) (E N2 : ℝ)
    (hE : ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) ^ 2 ≤ E)
    (hN : ∑ i ∈ Finset.range (L + 1), h (p i) ^ 2 ≤ N2) :
    h (p 0) ^ 4 ≤ E * (4 * N2) := by
  have htel : h (p 0) ^ 2 = ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) * (h (p i) + h (p (i + 1))) := by
    have := Finset.sum_range_sub' (fun i => h (p i) ^ 2) L
    rw [hu] at this
    rw [show h (p 0) ^ 2 = h (p 0) ^ 2 - 0 ^ 2 by ring, ← this]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L) (fun i => h (p i) - h (p (i + 1)))
    (fun i => h (p i) + h (p (i + 1)))
  have hs1 : ∑ i ∈ Finset.range L, (h (p i) + h (p (i + 1))) ^ 2 ≤ 4 * N2 := by
    have e1 : ∑ i ∈ Finset.range L, (h (p i) + h (p (i + 1))) ^ 2 ≤
        ∑ i ∈ Finset.range L, (2 * h (p i) ^ 2 + 2 * h (p (i + 1)) ^ 2) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (h (p i) - h (p (i + 1)))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e1
    have a1 : ∑ i ∈ Finset.range L, h (p i) ^ 2 ≤ N2 := by
      refine le_trans ?_ hN
      rw [Finset.sum_range_succ]; nlinarith [sq_nonneg (h (p L))]
    have a2 : ∑ i ∈ Finset.range L, h (p (i + 1)) ^ 2 ≤ N2 := by
      refine le_trans ?_ hN
      rw [Finset.sum_range_succ' (fun i => h (p i) ^ 2)]; nlinarith [sq_nonneg (h (p 0))]
    linarith
  have h0 : 0 ≤ ∑ i ∈ Finset.range L, (h (p i) + h (p (i + 1))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : 0 ≤ ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc h (p 0) ^ 4 = (h (p 0) ^ 2) ^ 2 := by ring
    _ ≤ _ := by rw [htel]; exact hcs
    _ ≤ E * (4 * N2) := mul_le_mul hE hs1 h0 (hE0.trans hE)

/-- The first inequality of `l.divsand-universal-return` (book `65beea4` lines 1060-1085), for `h = 𝒢_{<n}(x, ·)`:
a maximizer `v_0` of `h` (it exists since `h` has finite support, `hh_eq_zero`) and `h(v_0)^3 ≤ 4‖h‖_2^2`. -/
theorem core (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V] (n : ℕ) (hn : 1 ≤ n) (x : V) :
    ∃ v0, (∀ v, hh G n x v ≤ hh G n x v0) ∧ hh G n x v0 ^ 3 ≤ 4 * ∑' v, hh G n x v ^ 2 := by
  haveI : Nontrivial V := inferInstance
  have hdeg : ∀ x, 0 < G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  set h := hh G n x with hhdef
  obtain ⟨v0, hv0S, hv0⟩ := Finset.exists_max_image (Sset G n x) h ⟨x, x_mem_Sset G hn x⟩
  have hmax : ∀ v, h v ≤ h v0 := by
    intro v
    by_cases hv : v ∈ Sset G n x
    · exact hv0 v hv
    · rw [show h v = 0 from hh_eq_zero G hdeg n x v hv]; exact hh_nonneg G n x v0
  have hM0 : 0 ≤ h v0 := hh_nonneg G n x v0
  have hsupp := hh_support G hdeg n x
  have hN2 : ∑' v, h v ^ 2 = ∑ v ∈ Tset G n x, h v ^ 2 :=
    tsum_eq_sum fun v hv => by
      have : h v = 0 := by by_contra hne; exact hv (hsupp v hne).1
      rw [this]; norm_num
  refine ⟨v0, hmax, ?_⟩
  · rw [hN2]
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (Sset G n x)
    obtain ⟨L, p, hp0, hpL, hpn, hinj⟩ := exists_inj_path G hs hsym hc v0 u
    have hu0 : h (p L) = 0 := by rw [hpL]; exact hh_eq_zero G hdeg n x u hu
    have hE : ∑ i ∈ Finset.range L, (h (p i) - h (p (i + 1))) ^ 2 ≤ h x := by
      have h1 := path_energy G hsym h (Tset G n x) hsupp hpn hinj
      have h2 := energy_le G hs hsym hdeg n hn x
      change 2 * _ ≤ ∑ v ∈ Tset G n x, Fv G h v at h1
      change ∑ v ∈ Tset G n x, Fv G h v ≤ 2 * h x at h2
      linarith
    have hN : ∑ i ∈ Finset.range (L + 1), h (p i) ^ 2 ≤ ∑ v ∈ Tset G n x, h v ^ 2 := by
      rw [← Finset.sum_image (f := fun v => h v ^ 2) (s := Finset.range (L + 1)) (g := p)
        (fun i hi j hj e => hinj (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hj) e)]
      calc ∑ v ∈ (Finset.range (L + 1)).image p, h v ^ 2
          = ∑ v ∈ (Finset.range (L + 1)).image p ∩ Tset G n x, h v ^ 2 := by
            refine (Finset.sum_subset Finset.inter_subset_left fun v hv hv' => ?_).symm
            have : h v = 0 := by
              by_contra hne; exact hv' (Finset.mem_inter.2 ⟨hv, (hsupp v hne).1⟩)
            rw [this]; norm_num
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => sq_nonneg _
    have hcs := path_cs h L p hu0 (h v0) _ (hE.trans (hmax x)) hN
    rw [hp0] at hcs
    rcases hM0.eq_or_lt with h0 | hpos
    · rw [← h0]; have := Finset.sum_nonneg (fun v (_ : v ∈ Tset G n x) => sq_nonneg (h v)); simp; linarith
    · have : h v0 * h v0 ^ 3 ≤ h v0 * (4 * ∑ v ∈ Tset G n x, h v ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hpos

/-- Lemma `l.divsand-universal-return` (book `65beea4`, `chapter-divisible-sandpile.tex` lines 1036-1047, proof
1049-1088). The second inequality first (lines 1052-1055: `second_ineq`, with `M` the supremum of `h`, bounded by
`hh_le`), then the first (lines 1055-1085: `core`, which uses the finite support), then lines 1085-1087. -/
theorem universal_return (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (x : V) (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : M = ⨆ v, G.greenLt n x v) :
    (M ^ 3 ≤ 4 * ∑' v, G.greenLt n x v ^ 2 ∧ 4 * ∑' v, G.greenLt n x v ^ 2 ≤ 4 * n * M) ∧
      M ≤ 2 * Real.sqrt n ∧
      ∑ k ∈ Finset.range n, (driverLaw {ω | G.walkPath x ω k = x}).toReal ≤ 2 * D * Real.sqrt n := by
  haveI : Nontrivial V := inferInstance
  have hdeg : ∀ x, 0 < G.deg x := fun x => one_le_deg_of_isStronglyConnected G hc x
  have hg : ∀ v, G.greenLt n x v = hh G n x v := greenLt_eq G n x
  simp only [hg] at hM ⊢
  have hbdd : BddAbove (Set.range fun v => hh G n x v) := ⟨n, by rintro _ ⟨v, rfl⟩; exact hh_le G hdeg n x v⟩
  have hmax : ∀ v, hh G n x v ≤ M := fun v => hM ▸ le_ciSup hbdd v
  have h2 := second_ineq G hdeg n x hmax
  obtain ⟨v0, hmax0, h3⟩ := core G hs hsym hc n hn x
  have hMv : M = hh G n x v0 := le_antisymm (hM ▸ ciSup_le hmax0) (hmax v0)
  have hM0 : 0 ≤ M := hMv ▸ hh_nonneg G n x v0
  rw [← hMv] at h3
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM2 : M ≤ 2 * Real.sqrt n := by
    by_contra hlt
    push Not at hlt
    have hq : 4 * (n : ℝ) < M ^ 2 := by nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn']
    have hMpos : 0 < M := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    nlinarith [mul_pos hMpos (sub_pos.2 hq)]
  refine ⟨⟨h3, by linarith⟩, hM2, ?_⟩
  have hsum : ∑ k ∈ Finset.range n, (driverLaw {ω | G.walkPath x ω k = x}).toReal = G.deg x * hh G n x x := by
    unfold hh
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (deg_mul_qj G hdeg x k x).symm
  rw [hsum]
  have : (G.deg x : ℝ) ≤ D := by exact_mod_cast hD x
  calc (G.deg x : ℝ) * hh G n x x ≤ D * M := mul_le_mul this (hmax x) (hh_nonneg G n x x) (Nat.cast_nonneg D)
    _ ≤ D * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg D)
    _ = 2 * D * Real.sqrt n := by ring

/-! ### Part (a): the fixed-time payoff `Z_n` -/

/-- `Z_n(x) = ∑_v 𝒢_{<n}(x, v) (σ(v) - 1)`, the expected payoff of the walk stopped at the fixed time `n`. -/
noncomputable def Zn (n : ℕ) (x : V) (σ : V → ℝ) : ℝ := ∑ v ∈ Sset G n x, hh G n x v * (σ v - 1)

/-- `Z_n(x)` is the expected payoff `E_x[B_n]` of the walk stopped at time `n`. -/
theorem walkExp_const (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) (n : ℕ) (x : V) :
    G.walkExp x (fun p => ∑ k ∈ Finset.range n, (σ (p k) - 1) / G.deg (p k)) = Zn G n x σ := by
  have hdeg : ∀ v, 0 < G.deg v := fun v => one_le_deg_of_isStronglyConnected G hc v
  haveI := countable_of_isStronglyConnected G hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set g : V → ℝ := fun v => (σ v - 1) / G.deg v with hg
  have hae : ∀ k ∈ Finset.range n, (fun ω => g (G.walkPath x ω k)) =ᵐ[driverLaw]
      fun ω => ∑ v ∈ Sset G n x, g v * Set.indicator {ω | G.walkPath x ω k = v} (fun _ => (1 : ℝ)) ω := by
    intro k hk
    have hnull : driverLaw {ω | ¬ G.walkPath x ω k ∈ Sset G n x} = 0 := by
      have : {ω | ¬ G.walkPath x ω k ∈ Sset G n x} = ⋃ v : {v // v ∉ Sset G n x}, {ω | G.walkPath x ω k = v} := by
        ext ω; simp
      rw [this, measure_iUnion_null_iff]
      intro v
      have h0 := pj_eq_zero_of_not_mem G hdeg k x v.1 (fun h => v.2 (Rset_subset_Sset G (Finset.mem_range.1 hk) x h))
      exact h0
    filter_upwards [ae_iff.2 hnull] with ω hω
    rw [Finset.sum_eq_single (G.walkPath x ω k)]
    · simp
    · intro v _ hv; simp [Set.indicator, Ne.symm hv]
    · intro h; exact absurd hω h
  have hint : ∀ k ∈ Finset.range n, Integrable (fun ω => g (G.walkPath x ω k)) driverLaw := by
    intro k hk
    refine Integrable.congr ?_ (hae k hk).symm
    refine integrable_finsetSum _ fun v _ => ?_
    refine Integrable.const_mul ?_ _
    exact (integrable_const (1 : ℝ)).indicator (measurable_walkPath_apply G x k (measurableSet_singleton v))
  have hk : ∀ k ∈ Finset.range n, ∫ ω, g (G.walkPath x ω k) ∂driverLaw =
      ∑ v ∈ Sset G n x, g v * (pj G k x v).toReal := by
    intro k hk
    rw [integral_congr_ae (hae k hk), integral_finsetSum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : ∫ ω, Set.indicator {ω | G.walkPath x ω k = v} (fun _ => (1 : ℝ)) ω ∂driverLaw =
          driverLaw.real {ω | G.walkPath x ω k = v} :=
        integral_indicator_one (measurable_walkPath_apply G x k (measurableSet_singleton v))
      rw [integral_const_mul, h1]
      rfl
    · intro v _
      refine Integrable.const_mul ?_ _
      exact (integrable_const (1 : ℝ)).indicator (measurable_walkPath_apply G x k (measurableSet_singleton v))
  unfold Digraph.walkExp
  rw [integral_finsetSum _ hint, Finset.sum_congr rfl hk, Finset.sum_comm]
  unfold Zn hh qj
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hg]; ring

/-- `eq:divsand-fixed-time` (book lines 1022-1028): taking the constant stopping times `T = n` and `T = 0` in `t.rwrep`
(`parallelOdometer_eq_max_walkExp`) gives `U_n^σ(x) ≥ max {0, Z_n(x)}`. -/
theorem fixed_time (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) (n : ℕ) (x : V) :
    max 0 (Zn G n x σ) ≤ G.parallelOdometer σ n x := by
  have h := (parallelOdometer_eq_max_walkExp G hc σ x n).2
  refine max_le ?_ ?_
  · -- `T = 0`: the payoff is `B_0 = 0`
    have h0 := h (fun _ => 0) (fun p p' k hk _ => hk) (fun _ => Nat.zero_le n)
    simpa [Digraph.walkExp] using h0
  · -- `T = n`: the payoff is `E_x[B_n] = Z_n(x)`
    have hn := h (fun _ => n) (fun p p' k hk _ => hk) (fun _ => le_rfl)
    rwa [walkExp_const G hc σ n x] at hn

omit [DecidableEq V] in
/-- `u_∞^σ(x) ≥ U_n^σ(x)` for every `n` (`l.odometer-sup` (ii)). -/
theorem ofReal_odometer_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) (n : ℕ) (x : V) : ENNReal.ofReal (G.parallelOdometer σ n x) ≤ G.divOdometerInf σ x := by
  rw [← G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ x, G.procOdometer_parallelProc]
  exact le_iSup (fun k => ENNReal.ofReal (G.parallelOdometer σ k x)) n

/-- Book lines 1107-1109: `u_∞^σ(x) ≥ U_n^σ(x) ≥ Z_n(x)` for every `n`, by `l.odometer-sup` (ii) (`ofReal_odometer_le`) and
`eq:divsand-fixed-time` (`fixed_time`). -/
theorem ofReal_Zn_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) (n : ℕ) (x : V) : ENNReal.ofReal (Zn G n x σ) ≤ G.divOdometerInf σ x :=
  (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (fixed_time G hc σ n x))).trans
    (ofReal_odometer_le G hs hsym hc σ n x)

section Moments

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [DecidableEq V] in
theorem coord_ae_bound {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (v : V) : ∀ᵐ σ ∂(iidLaw V ν), |σ v| ≤ C :=
  (measurePreserving_eval_infinitePi (fun _ : V => ν) v).quasiMeasurePreserving.ae hC

omit [DecidableEq V] in
theorem coord_memLp {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (v : V) : MemLp (fun σ : V → ℝ => σ v) 2 (iidLaw V ν) :=
  MemLp.of_bound (measurable_pi_apply v).aestronglyMeasurable C
    ((coord_ae_bound ν hC v).mono fun σ h => by simpa [Real.norm_eq_abs] using h)

omit [DecidableEq V] in
theorem coord_integral (v : V) : ∫ σ, σ v ∂(iidLaw V ν) = ∫ s, s ∂ν := by
  have h := (measurePreserving_eval_infinitePi (fun _ : V => ν) v).map_eq
  calc ∫ σ, σ v ∂(iidLaw V ν) = ∫ y, y ∂(Measure.map (Function.eval v) (iidLaw V ν)) :=
        (integral_map (μ := iidLaw V ν) (φ := Function.eval v) (f := fun y : ℝ => y)
          (measurable_pi_apply v).aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ s, s ∂ν := by unfold iidLaw; rw [h]

omit [DecidableEq V] in
theorem weighted_moments {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) (S : Finset V) (a : V → ℝ) :
    MemLp (fun σ : V → ℝ => ∑ v ∈ S, a v * σ v) 2 (iidLaw V ν) ∧
      ∫ σ, ∑ v ∈ S, a v * σ v ∂(iidLaw V ν) = (∫ s, s ∂ν) * ∑ v ∈ S, a v ∧
      variance (fun σ : V → ℝ => ∑ v ∈ S, a v * σ v) (iidLaw V ν) ≤ C ^ 2 * ∑ v ∈ S, a v ^ 2 := by
  have hm : ∀ v ∈ S, MemLp (fun σ : V → ℝ => a v * σ v) 2 (iidLaw V ν) := fun v _ => (coord_memLp ν hC v).const_mul (a v)
  have hind : iIndepFun (fun (v : V) (σ : V → ℝ) => σ v) (iidLaw V ν) :=
    iIndepFun_infinitePi (P := fun _ : V => ν) (X := fun _ s => s) (fun _ => measurable_id)
  have hind' : iIndepFun (fun (v : V) (σ : V → ℝ) => a v * σ v) (iidLaw V ν) :=
    hind.comp (fun v s => a v * s) (fun v => measurable_const.mul measurable_id)
  have hvar : ∀ v, variance (fun σ : V → ℝ => a v * σ v) (iidLaw V ν) ≤ a v ^ 2 * C ^ 2 := by
    intro v
    rw [variance_const_mul]
    have : variance (fun σ : V → ℝ => σ v) (iidLaw V ν) ≤ C ^ 2 := by
      have := variance_le_sq_of_bounded (μ := iidLaw V ν) (a := -C) (b := C) (X := fun σ : V → ℝ => σ v)
        ((coord_ae_bound ν hC v).mono fun σ h => abs_le.1 h) (measurable_pi_apply v).aemeasurable
      calc _ ≤ _ := this
        _ = C ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  refine ⟨memLp_finsetSum S hm, ?_, ?_⟩
  · rw [integral_finsetSum S fun v hv => (hm v hv).integrable one_le_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, coord_integral ν v]; ring
  · have hfun : (fun σ : V → ℝ => ∑ v ∈ S, a v * σ v) = ∑ v ∈ S, fun σ : V → ℝ => a v * σ v := by
      funext σ; simp [Finset.sum_apply]
    rw [hfun, IndepFun.variance_sum hm (fun i _ j _ hij => hind'.indepFun hij), Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by rw [mul_comm]; exact hvar v

/-- Chebyshev (`chapter-divisible-sandpile.tex` lines 1096-1106 at `65beea4`), the limit in its `ε`-`N` form: when
`μ > 1`, for every `ε > 0` there is `N` with `P{Z_n(x) ≤ L} ≤ ε` for every `n ≥ N`. Here `N = ⌈max(1, 2L/κ, K²)⌉`,
`κ = (μ - 1)/deg_max`, `K = 8C²/(κ²ε)`: for `n ≥ N`, `E Z_n(x) - L ≥ κn/2` and `Var Z_n(x) ≤ 2C²n^{3/2} ≤ ε(κn/2)²`. -/
theorem tail_small (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) {μ : ℝ} (hμ : ∫ s, s ∂ν = μ) (h1 : 1 < μ)
    (x : V) (L ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, iidLaw V ν {σ | Zn G n x σ ≤ L} ≤ ENNReal.ofReal ε := by
  haveI : Nontrivial V := inferInstance
  have hdeg : ∀ v, 0 < G.deg v := fun v => one_le_deg_of_isStronglyConnected G hc v
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (hdeg x).trans_le (hD x)
  set κ : ℝ := (μ - 1) / D with hκ
  have hκpos : 0 < κ := div_pos (by linarith) (by linarith)
  set K : ℝ := 8 * C ^ 2 / (κ ^ 2 * ε) with hK
  refine ⟨⌈max (max 1 (2 * L / κ)) (K ^ 2)⌉₊, fun n hNn => ?_⟩
  have hn : max (max 1 (2 * L / κ)) (K ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hNn)
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnL : 2 * L / κ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnK : K ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hn1' : 1 ≤ n := by exact_mod_cast hn1
  set S := Sset G n x
  set a : V → ℝ := hh G n x with ha
  set A : ℝ := ∑ v ∈ S, a v with hA
  have hAn : (n : ℝ) / D ≤ A := by
    rw [div_le_iff₀ (by linarith), mul_comm]
    calc (n : ℝ) = ∑ v ∈ S, (G.deg v : ℝ) * a v := (sum_deg_hh G hdeg n x).symm
      _ ≤ ∑ v ∈ S, (D : ℝ) * a v := Finset.sum_le_sum fun v _ => by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD v) (hh_nonneg G n x v)
      _ = D * A := by rw [hA, Finset.mul_sum]
  obtain ⟨hmem, hint, hvar⟩ := weighted_moments ν hC S a
  -- bound on `∑ a²`
  have hQ : ∑ v ∈ S, a v ^ 2 ≤ n * (2 * Real.sqrt n) := by
    have hur := universal_return G hs hsym hc D hD x n hn1' _ rfl
    have htsum : ∑' v, G.greenLt n x v ^ 2 = ∑ v ∈ S, a v ^ 2 := by
      rw [tsum_eq_sum (s := S)]
      · exact Finset.sum_congr rfl fun v _ => by rw [greenLt_eq]
      · intro v hv; rw [greenLt_eq, show hh G n x v = 0 from hh_eq_zero G hdeg n x v hv]; norm_num
    rw [htsum] at hur
    obtain ⟨⟨_, h2⟩, h3, _⟩ := hur
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  -- Chebyshev
  set X : (V → ℝ) → ℝ := fun σ => ∑ v ∈ S, a v * σ v with hX
  have hEX : ∫ σ, X σ ∂(iidLaw V ν) = μ * A := by rw [hint, hμ]
  have hZ : ∀ σ, Zn G n x σ = X σ - A := by
    intro σ; simp only [Zn, hX, hA, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 ≤ sn := Real.sqrt_nonneg _
  have hsnsq : sn ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsnK : K ≤ sn := by
    have : |K| ≤ sn := by rw [hsn]; exact Real.abs_le_sqrt (by simpa [sq_abs] using hnK)
    exact (le_abs_self K).trans this
  have hc0 : κ * n / 2 ≤ (μ - 1) * A - L := by
    have h1' : κ * n ≤ (μ - 1) * A := by
      have : κ * n = (μ - 1) * ((n : ℝ) / D) := by rw [hκ]; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hAn (by linarith)
    have h2' : L ≤ κ * n / 2 := by
      have := (div_le_iff₀ hκpos).1 hnL
      linarith
    linarith
  set c : ℝ := (μ - 1) * A - L with hcdef
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc0
  have hsub : {σ | Zn G n x σ ≤ L} ⊆ {σ | c ≤ |X σ - ∫ σ, X σ ∂(iidLaw V ν)|} := by
    intro σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    rw [hEX, hZ] at *
    rw [← abs_neg, neg_sub]
    refine le_trans ?_ (le_abs_self _)
    rw [hcdef]; nlinarith
  have hcheb := meas_ge_le_variance_div_sq hmem hcpos
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_le_iff₀ (by positivity)]
  have hvarle : variance X (iidLaw V ν) ≤ C ^ 2 * (n * (2 * sn)) := hvar.trans (mul_le_mul_of_nonneg_left hQ (sq_nonneg C))
  have hK8 : 8 * C ^ 2 ≤ κ ^ 2 * ε * sn := by
    have hpos : 0 < κ ^ 2 * ε := by positivity
    have := (div_le_iff₀ hpos).1 hsnK
    linarith
  have hc2 : (κ * n / 2) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hc0 2
  have hnn : (n : ℝ) = sn ^ 2 := hsnsq.symm
  calc variance X (iidLaw V ν) ≤ C ^ 2 * (n * (2 * sn)) := hvarle
    _ ≤ ε * (κ * n / 2) ^ 2 := by
        rw [hnn]
        have h4 : 0 ≤ sn ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hK8 h4]
    _ ≤ ε * c ^ 2 := mul_le_mul_of_nonneg_left hc2 hε.le

/-- `chapter-divisible-sandpile.tex` line 1106 at `65beea4`: "By Chebyshev's inequality, `P{Z_n(x) ≤ L} → 0` as
`n → ∞`, for every `L`" (`tail_small` for each `ε`). -/
theorem tendsto_tail (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) {C : ℝ} (hC : ∀ᵐ s ∂ν, |s| ≤ C) {μ : ℝ} (hμ : ∫ s, s ∂ν = μ) (h1 : 1 < μ)
    (x : V) (L : ℝ) : Filter.Tendsto (fun n => iidLaw V ν {σ | Zn G n x σ ≤ L}) Filter.atTop (nhds 0) := by
  refine ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨N, hN⟩ := tail_small G ν hs hsym hc D hD hC hμ h1 x L r (ENNReal.ofReal_pos.1 hr0)
  exact ⟨N, fun n hn => (hN n hn).trans hr.le⟩

end Moments

/-- Part (a) of `t.divsand-bounded-degree` (book lines 1096-1110): if `μ > 1`, the sandpile explodes almost surely. -/
theorem explodes_of_one_lt (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hb : ∃ C : ℝ, ∀ᵐ s ∂ν, |s| ≤ C)
    (μ : ℝ) (hμ : ∫ s, s ∂ν = μ) (h1 : 1 < μ) : ∀ᵐ σ ∂(iidLaw V ν), ¬ G.DivStabilizes σ := by
  haveI : Nontrivial V := inferInstance
  obtain ⟨C, hC⟩ := hb
  obtain ⟨x⟩ : Nonempty V := inferInstance
  -- the bad set: `Z_n(x) ≤ L` for all `n`, for some natural number `L`
  have hnull : ∀ L : ℕ, iidLaw V ν (⋂ n : ℕ, {σ | Zn G n x σ ≤ L}) = 0 := by
    -- `P{Z_n(x) ≤ L for all n} ≤ P{Z_n(x) ≤ L}` for every `n`, and the right side tends to `0` (line 1106)
    intro L
    exact le_antisymm (ge_of_tendsto' (tendsto_tail G ν hs hsym hc D hD hC hμ h1 x L)
      fun n => measure_mono (Set.iInter_subset _ n)) zero_le
  have hN : iidLaw V ν (⋃ L : ℕ, ⋂ n : ℕ, {σ | Zn G n x σ ≤ L}) = 0 := measure_iUnion_null hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with σ hσ hst
  rw [G.divStabilizes_iff_nonempty hs hc] at hst
  obtain ⟨f, hf⟩ := hst
  have hle : G.divOdometerInf σ x ≤ ENNReal.ofReal (f x) := by
    unfold Digraph.divOdometerInf
    exact iInf₂_le f hf
  have hlt : G.divOdometerInf σ x < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  apply hσ
  obtain ⟨L, hL⟩ := exists_nat_ge (G.divOdometerInf σ x).toReal
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
  refine ⟨L, fun n => ?_⟩
  have h2 := ofReal_Zn_le G hs hsym hc σ n x
  have h3 : ENNReal.ofReal (Zn G n x σ) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc Zn G n x σ ≤ (ENNReal.ofReal (Zn G n x σ)).toReal := by
        rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    _ ≤ (G.divOdometerInf σ x).toReal := ENNReal.toReal_mono hlt.ne h2
    _ ≤ L := hL

end LaplacianGrowth.BoundedDegree
