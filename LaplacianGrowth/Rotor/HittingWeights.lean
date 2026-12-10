import LaplacianGrowth.Rotor.ActionFree
import LaplacianGrowth.Rotor.RowIdentity

/-!
# Rotor walk against a harmonic weight (proof of `p.hp`)

`chapter-rotor-basic.tex`, lines 207-234: weight a particle at `v` by `h(v)`, with `h` harmonic off `Z`. A move along
`(w, v)` changes the total weight by `h(v) - h(w)`; the departures from `w` come in blocks of `deg(w)` along every out-edge
(contributing zero), plus fewer than `deg(w)` departures along distinct out-edges, whose contribution is a subset sum of
numbers summing to zero, hence at most half their absolute sum.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- A subset sum of reals that sum to zero is at most half of their absolute sum (book lines 228-232). -/
theorem abs_sum_subset_le_half {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∑ i, a i = 0) (S : Finset ι) :
    |∑ i ∈ S, a i| ≤ (1 / 2) * ∑ i, |a i| := by
  have hpn : ∀ i, a i = max (a i) 0 - max (-a i) 0 := by
    intro i
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  have habs : ∀ i, |a i| = max (a i) 0 + max (-a i) 0 := by
    intro i
    rcases le_total 0 (a i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, max (a i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i, max (-a i) 0 := ⟨_, rfl⟩
  have hPN : P - N = 0 := by
    have h1 : ∑ i, a i = ∑ i, (max (a i) 0 - max (-a i) 0) :=
      Finset.sum_congr rfl fun i _ => hpn i
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hsumabs : (1 / 2) * ∑ i, |a i| = P := by
    simp only [habs, Finset.sum_add_distrib]
    linarith
  rw [hsumabs]
  have hup : ∑ i ∈ S, a i ≤ P := by
    have h1 : ∑ i ∈ S, a i ≤ ∑ i ∈ S, max (a i) 0 :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    have h2 : ∑ i ∈ S, max (a i) 0 ≤ ∑ i, max (a i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => le_max_right _ _
    linarith
  have hlo : -N ≤ ∑ i ∈ S, a i := by
    have h1 : ∑ i ∈ S, max (-a i) 0 ≤ ∑ i, max (-a i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => le_max_right _ _
    have h2 : ∑ i ∈ S, -max (-a i) 0 ≤ ∑ i ∈ S, a i :=
      Finset.sum_le_sum fun i _ => by linarith [le_max_left (-a i) 0]
    rw [Finset.sum_neg_distrib] at h2
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The weighted departure counts: the first `k` departures from `v` contribute the heads of their out-edges. -/
theorem hpW_nu_sum {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (f : V → ℝ) (k : ℕ) :
    ∑ x : V, (G.nu v r k x : ℝ) * f x = ∑ j ∈ Finset.range k, f (G.head v.1 ((finRotate _)^[j + 1] r)) := by
  induction k with
  | zero => simp [nu_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [nu_succ, add_mul, Finset.sum_add_distrib]

/-- Out-edges of `v` weighted by `f` at their heads: `∑_x a_{vx} f(x) = ∑_i f(head v i)`. -/
theorem hpW_adj_sum (v : V) (f : V → ℝ) :
    ∑ x : V, (G.adj v x : ℝ) * f x = ∑ i : Fin (G.deg v), f (G.head v i) := by
  simp only [adj, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- One vertex (book lines 212-234): after `n` departures from `v` with rotor `r`, the weight change
`∑_x nu x f(x) - n f(v)` is at most half the absolute out-edge differences at `v`. Full turns contribute zero by `hh`; the
remaining `m < deg v` departures use distinct out-edges, so their contribution is a subset sum. -/
theorem hpW_departures {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (f : V → ℝ)
    (hh : ∑ i : Fin (G.deg v.1), (f v.1 - f (G.head v.1 i)) = 0) (n : ℕ) :
    |∑ x : V, (G.nu v r n x : ℝ) * f x - (n : ℝ) * f v.1| ≤
      (1 / 2) * ∑ i : Fin (G.deg v.1), |f v.1 - f (G.head v.1 i)| := by
  have hd : 0 < G.deg v.1 := Fin.pos r
  haveI : NeZero (G.deg v.1) := ⟨hd.ne'⟩
  obtain ⟨q, m, hm, rfl⟩ : ∃ q m, m < G.deg v.1 ∧ n = G.deg v.1 * q + m :=
    ⟨n / G.deg v.1, n % G.deg v.1, Nat.mod_lt _ hd, (Nat.div_add_mod _ _).symm⟩
  have hnu : ∀ x : V, (G.nu v r (G.deg v.1 * q + m) x : ℝ) =
      (G.nu v r m x : ℝ) + (q : ℝ) * (G.adj v.1 x : ℝ) := by
    intro x
    rw [G.nu_deg_mul_add]
    push_cast
    ring
  have hdeg : ∑ i : Fin (G.deg v.1), f (G.head v.1 i) = (G.deg v.1 : ℝ) * f v.1 := by
    have h2 := hh
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    linarith
  have hzero : ∑ i : Fin (G.deg v.1), (f (G.head v.1 i) - f v.1) = 0 := by
    rw [Finset.sum_sub_distrib, hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_self]
  have hsum1 : ∑ x : V, (G.nu v r (G.deg v.1 * q + m) x : ℝ) * f x =
      ∑ j ∈ Finset.range m, f (G.head v.1 ((finRotate _)^[j + 1] r)) +
        (q : ℝ) * ∑ i : Fin (G.deg v.1), f (G.head v.1 i) := by
    simp only [hnu, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [← Finset.mul_sum, hpW_adj_sum, hpW_nu_sum]
  have hdep : ∑ j ∈ Finset.range m, (f (G.head v.1 ((finRotate _)^[j + 1] r)) - f v.1) =
      ∑ j ∈ Finset.range m, f (G.head v.1 ((finRotate _)^[j + 1] r)) - (m : ℝ) * f v.1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hkey : ∑ x : V, (G.nu v r (G.deg v.1 * q + m) x : ℝ) * f x -
      ((G.deg v.1 * q + m : ℕ) : ℝ) * f v.1 =
      ∑ j ∈ Finset.range m, (f (G.head v.1 ((finRotate _)^[j + 1] r)) - f v.1) := by
    rw [hsum1, hdep, hdeg]
    push_cast
    ring
  have hinj : Set.InjOn (fun j : ℕ => (finRotate _)^[j + 1] r) ((Finset.range m : Finset ℕ) : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    have h1 := Finset.mem_range.1 (Finset.mem_coe.1 hj1)
    have h2 := Finset.mem_range.1 (Finset.mem_coe.1 hj2)
    have hmod := count_mod_of_iterate_eq r (j1 + 1) (j2 + 1) heq
    rw [Nat.mod_eq_of_lt (show j1 + 1 < G.deg v.1 by omega),
      Nat.mod_eq_of_lt (show j2 + 1 < G.deg v.1 by omega)] at hmod
    omega
  have hsub : |∑ j ∈ Finset.range m, (f (G.head v.1 ((finRotate _)^[j + 1] r)) - f v.1)| ≤
      (1 / 2) * ∑ i : Fin (G.deg v.1), |f (G.head v.1 i) - f v.1| := by
    have h3 := abs_sum_subset_le_half (fun i => f (G.head v.1 i) - f v.1) hzero
      ((Finset.range m).image (fun j => (finRotate _)^[j + 1] r))
    rwa [Finset.sum_image hinj] at h3
  rw [hkey]
  refine le_trans hsub (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

open Classical in
/-- A sum over `V` of a function supported outside `Z`, read as a sum over the vertices outside `Z`. -/
theorem hpW_sum_dite {Z : Set V} (c : {v : V // v ∉ Z} → ℝ) (f : V → ℝ) :
    ∑ x : V, (if hx : x ∉ Z then c ⟨x, hx⟩ else 0) * f x = ∑ w : {v : V // v ∉ Z}, c w * f w.1 := by
  calc ∑ x : V, (if hx : x ∉ Z then c ⟨x, hx⟩ else 0) * f x
      = ∑ x ∈ Finset.univ.image (Subtype.val : {v : V // v ∉ Z} → V),
          (if hx : x ∉ Z then c ⟨x, hx⟩ else 0) * f x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        have hxZ : x ∈ Z := by
          by_contra hZ
          exact hx (Finset.mem_image.2 ⟨⟨x, hZ⟩, Finset.mem_univ _, rfl⟩)
        simp [hxZ]
    _ = ∑ w : {v : V // v ∉ Z}, (if hx : w.1 ∉ Z then c ⟨w.1, hx⟩ else 0) * f w.1 :=
        Finset.sum_image fun a _ b _ hab => Subtype.ext hab
    _ = ∑ w : {v : V // v ∉ Z}, c w * f w.1 :=
        Finset.sum_congr rfl fun w _ => by rw [dif_pos w.2]

open Classical in
/-- Book lines 207-234, for any `h` harmonic off `Z`: after a legal actuation list that ends stable, the total weight
`∑_v σ_final(v) h(v)` differs from the initial `∑_v σ(v) h(v)` by at most `(1/2) ∑_{w ∉ Z} ∑_i |h(w) - h(head w i)|`. -/
theorem abs_weight_final_sub_le (Z : Set V) (h : V → ℝ)
    (hh : ∀ w, w ∉ Z → ∑ i : Fin (G.deg w), (h w - h (G.head w i)) = 0) (σ : V → ℕ) (ρ : G.RotorConfig Z)
    (l : List {v : V // v ∉ Z}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l) :
    |∑ v, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * h v - ∑ v, (σ v : ℝ) * h v| ≤
      (1 / 2) * ∑ w : {w : V // w ∉ Z}, ∑ i : Fin (G.deg w.1), |h w.1 - h (G.head w.1 i)| := by
  -- the particle count at each vertex after `l` (`actuateList_σ`, cast to ℝ)
  have hcount : ∀ x : V, ((G.actuateList ⟨σ, ρ⟩ l).σ x : ℝ) = (σ x : ℝ) -
      (if hx : x ∉ Z then ((l.count ⟨x, hx⟩ : ℕ) : ℝ) else 0) +
        ∑ v ∈ l.toFinset, ((G.nu v (ρ v) (l.count v) x : ℕ) : ℝ) := by
    intro x
    have h' := G.actuateList_σ (⟨σ, ρ⟩ : G.PRState Z) l hl x
    split_ifs at h' ⊢ <;> exact_mod_cast h'
  -- the change of weight, vertex by vertex
  have hfirst : ∑ v, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * h v - ∑ v, (σ v : ℝ) * h v =
      ∑ x : V, (-(if hx : x ∉ Z then ((l.count ⟨x, hx⟩ : ℕ) : ℝ) else 0) * h x +
        ∑ v ∈ l.toFinset, (G.nu v (ρ v) (l.count v) x : ℝ) * h x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcount x, add_mul, Finset.sum_mul]
    ring
  -- the departures, summed over the vertices outside `Z` (a vertex not in `l` has no departures)
  have hswap : ∑ x : V, ∑ v ∈ l.toFinset, (G.nu v (ρ v) (l.count v) x : ℝ) * h x =
      ∑ v : {v : V // v ∉ Z}, ∑ x : V, (G.nu v (ρ v) (l.count v) x : ℝ) * h x := by
    rw [Finset.sum_comm]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hc : l.count v = 0 := List.count_eq_zero.2 fun h' => hv (List.mem_toFinset.2 h')
    simp [hc, G.nu_zero]
  -- the particles removed from each vertex
  have hdite : ∑ x : V, -(if hx : x ∉ Z then ((l.count ⟨x, hx⟩ : ℕ) : ℝ) else 0) * h x =
      -∑ w : {v : V // v ∉ Z}, ((l.count w : ℕ) : ℝ) * h w.1 := by
    have hneg : ∀ x : V, -(if hx : x ∉ Z then ((l.count ⟨x, hx⟩ : ℕ) : ℝ) else 0) * h x =
        (if hx : x ∉ Z then -((l.count ⟨x, hx⟩ : ℕ) : ℝ) else 0) * h x := by
      intro x
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => hneg x, hpW_sum_dite (fun w => -((l.count w : ℕ) : ℝ)) h]
    simp [neg_mul, Finset.sum_neg_distrib]
  have hD : ∑ v, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * h v - ∑ v, (σ v : ℝ) * h v =
      ∑ v : {v : V // v ∉ Z}, (∑ x : V, (G.nu v (ρ v) (l.count v) x : ℝ) * h x -
        ((l.count v : ℕ) : ℝ) * h v.1) := by
    rw [hfirst, Finset.sum_add_distrib, hdite, hswap, Finset.sum_sub_distrib]
    ring
  rw [hD]
  calc |∑ v : {v : V // v ∉ Z}, (∑ x : V, (G.nu v (ρ v) (l.count v) x : ℝ) * h x -
        ((l.count v : ℕ) : ℝ) * h v.1)|
      ≤ ∑ v : {v : V // v ∉ Z}, |∑ x : V, (G.nu v (ρ v) (l.count v) x : ℝ) * h x -
          ((l.count v : ℕ) : ℝ) * h v.1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : {v : V // v ∉ Z}, (1 / 2) * ∑ i : Fin (G.deg v.1), |h v.1 - h (G.head v.1 i)| :=
        Finset.sum_le_sum fun v _ => G.hpW_departures v (ρ v) h (hh v.1 v.2) (l.count v)
    _ = (1 / 2) * ∑ w : {w : V // w ∉ Z}, ∑ i : Fin (G.deg w.1), |h w.1 - h (G.head w.1 i)| := by
      rw [Finset.mul_sum]

end LaplacianGrowth.Digraph
