import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs
import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Potential.GreenAsymptoticsSymmetry

/-!
# External DLA in dimension `d ≥ 3`: `l.hd-ancestral` and `eq:hd-one-step`

`chapter-external-dla.tex` (book pin `65beea4`), lines 872-943. Line numbers are lines of that file.

* The times `T_r` (lines 872-878).
  - `supNormZ_le_add_one_of_adj`: one step changes the maximum norm by at most one (line 902; also behind "each new
    site is a neighbor of the cluster", line 875).
  - `supNormZ_lt_of_isZdConnected` (FILL, the discrete intermediate values behind lines 875-877): a connected set
    containing `0` with no site of maximum norm `r` has all its sites of maximum norm less than `r`.
  - `maxNormTime_le_cube`, `maxNormTime_ne_top` (lines 876-878): the `T_r` sites of `𝒳_{T_r - 1}` lie in a cube of
    `(2r - 1)^d` sites, so `T_r ≤ (2r - 1)^d` and `T_r < ∞`. This is the finiteness of `T_r`, written with the book's cube.
  - `supNormZ_le_of_mem_maxNormTime` (lines 875-876): no site of `𝒳_{T_r}` has maximum norm larger than `r`.
  - `exists_ancestral_path` (lines 878-883): a nearest-neighbour path from `0` to `w ∈ 𝒳_n` whose sites were added in
    increasing order of time.
* `l.hd-ancestral` (statement lines 888-896, proof lines 898-909).
  - `exists_hd_ancestral_path` (lines 899-906): the path `(v_0, …, v_r)` and the times `t_1 < ⋯ < t_r`, for every
    growth process and every outcome.
  - `card_sdiff_zdCube_le`, `hd_ancestral_paths_count` (lines 906-908): the count of the paths with `|v_0|_∞ = r`.
  - `hd_ancestral`: the body of the frozen statement `Book.Statement.l_hd_ancestral`, with `C = 2d · 3^{d-1}` (FILL:
    `2r + 1 ≤ 3r`).
* `eq:hd-one-step` (lines 933-943).
  - `hitTime_closure_eq_hitTime_outerBoundary` (lines 787-790): a walk started outside `Ā = A ∪ ∂A` hits `Ā` and `∂A`
    at the same time.
  - `hd_dla_law` (`eq:hd-dla-law`, lines 790-796), from `p.hd-harmonic`(b); `zdEsc_closure_of_mem` (lines 797-798):
    `esc_Ā` vanishes on `A`.
  - `condProb_eq_esc_div_cap`: almost surely `P{Z_{n+1} = v | 𝓕_n} = esc_{𝒳̄_n}(v)/cap(𝒳̄_n)` for every site `v`
    (`eq:hd-dla-law` on `∂𝒳_n`; FILL: off `∂𝒳_n` both sides vanish).
  - `hd_one_step` (`eq:hd-one-step`, display lines 935-940; the inequality from `esc ≤ 1`, line 941; the equality from
    `eq:hd-last-exit` at `y = x`, lines 941-943). FILL: the conditional expectation of `𝒢(x - Z_{n+1})` is the finite
    sum `∑_z 𝒢(x - z) P{Z_{n+1} = z | 𝓕_n}` over the cube of sites of maximum norm at most `n + 1`, and `𝒢` is even
    (line 706).

`p.hd-harmonic` (lines 726-742) is taken as a hypothesis `hH`, stated with the exact body of the frozen statement
`Book.Statement.p_hd_harmonic` (the library does not import the book layer). `l.hd-ancestral` is pathwise and uses
neither `p.hd-harmonic` nor `p.hd-capacity-diameter`.

The main results (`maxNormTime_le_cube`, `maxNormTime_ne_top`, `supNormZ_le_of_mem_maxNormTime`,
`exists_ancestral_path`, `exists_hd_ancestral_path`, `hd_ancestral_paths_count`, `hd_ancestral`,
`condProb_eq_esc_div_cap`, `hd_one_step`) are in `LaplacianGrowth.ExternalDLA`; the auxiliary lemmas, including the
form of `eq:hd-dla-law` used here (`hd_dla_law`), are in `LaplacianGrowth.ExternalDLA.HighDimAncestral`.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

namespace HighDimAncestral

/-! ### The maximum norm along nearest-neighbour steps -/

/-- One step of `ℤ^d` changes each coordinate by at most one. -/
theorem abs_coord_sub_le_one_of_adj {x y : Fin d → ℤ} (h : (zd d).Adj x y) (k : Fin d) : |y k - x k| ≤ 1 := by
  obtain ⟨j, hj, hl⟩ := (Digraph.adj_iff_coord (zd d) (zd_adj_iff d) x y).1 h
  by_cases hk : k = j
  · subst hk; rw [abs_sub_comm]; exact hj.le
  · rw [hl k hk]; simp

/-- "Each step changes the maximum norm by at most one" (line 902): a step of `ℤ^d` raises `|·|_∞` by at most one. -/
theorem supNormZ_le_add_one_of_adj {x y : Fin d → ℤ} (h : (zd d).Adj x y) :
    Digraph.supNormZ y ≤ Digraph.supNormZ x + 1 := by
  rw [Digraph.supNormZ_le_iff]
  intro i
  have h1 := abs_coord_sub_le_one_of_adj h i
  have h2 : |x i| ≤ (Digraph.supNormZ x : ℤ) := Digraph.supNormZ_le_iff.1 le_rfl i
  have h3 := abs_sub_abs_le_abs_sub (y i) (x i)
  push_cast
  linarith

/-- `|0|_∞ = 0`. -/
theorem supNormZ_zero : Digraph.supNormZ (0 : Fin d → ℤ) = 0 :=
  le_antisymm (Digraph.supNormZ_le_iff.2 fun i => by simp) (Nat.zero_le _)

/-- The cube `{|x|_∞ ≤ k}` is `zdCube d 0 k`, a cube of `(2k + 1)^d` sites. -/
theorem mem_zdCube_zero_iff {k : ℕ} {x : Fin d → ℤ} : x ∈ zdCube d 0 k ↔ Digraph.supNormZ x ≤ k := by
  rw [mem_zdCube, Digraph.supNormZ_le_iff]
  simp

/-- FILL (discrete intermediate values on a connected set): along a nearest-neighbour path in a connected set `K`, a
function that rises by at most one per step takes every integer value between its values at two sites of `K`. -/
theorem exists_eq_of_isZdConnected {K : Set (Fin d → ℤ)} (hK : IsZdConnected K) (f : (Fin d → ℤ) → ℤ)
    (hf : ∀ x y, (zd d).Adj x y → f y ≤ f x + 1) {u w : Fin d → ℤ} (hu : u ∈ K) (hw : w ∈ K) {m : ℤ}
    (hum : f u ≤ m) (hmw : m ≤ f w) : ∃ x ∈ K, f x = m := by
  obtain ⟨p⟩ := hK.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  suffices H : ∀ (a b : K) (_ : ((zdGraph d).induce K).Walk a b), f a ≤ m → m ≤ f b → ∃ x ∈ K, f x = m from
    H _ _ p hum hmw
  intro a b q
  induction q with
  | nil => intro h1 h2; exact ⟨_, Subtype.prop _, le_antisymm h1 h2⟩
  | @cons a' c b' hadj q ih =>
    intro h1 h2
    by_cases hc : f c ≤ m
    · exact ih hc h2
    · have h3 := hf a' c hadj
      exact ⟨a', a'.2, by omega⟩

/-- FILL (lines 875-877, "each new site is a neighbor of the cluster"): if a connected set containing `0` has no site
of maximum norm `r`, then all its sites have maximum norm less than `r`. -/
theorem supNormZ_lt_of_isZdConnected {K : Set (Fin d → ℤ)} (hK : IsZdConnected K) (h0 : (0 : Fin d → ℤ) ∈ K)
    {r : ℕ} (hr : ∀ x ∈ K, Digraph.supNormZ x ≠ r) {x : Fin d → ℤ} (hx : x ∈ K) : Digraph.supNormZ x < r := by
  by_contra hxr
  obtain ⟨y, hy, hyr⟩ := exists_eq_of_isZdConnected hK (fun x => (Digraph.supNormZ x : ℤ))
    (fun x y hxy => by exact_mod_cast supNormZ_le_add_one_of_adj hxy) h0 hx (m := r)
    (by rw [supNormZ_zero]; exact_mod_cast Nat.zero_le r) (by exact_mod_cast not_lt.1 hxr)
  exact hr y hy (by exact_mod_cast hyr)

end HighDimAncestral

open HighDimAncestral

/-! ### The times `T_r` and the ancestral paths of a growth process (lines 872-883) -/

section Growth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

namespace HighDimAncestral

/-- The site added at time `n + 1` (line 878: "added at time `t` if it equals `Z_t`") is in `𝒳_{n+1}`. -/
theorem Z_succ_mem_X (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) : Z (n + 1) ω ∈ X (n + 1) ω := by
  rw [h.X_succ]
  exact Finset.mem_insert_self _ _

/-- The sites of `𝒳_n` have maximum norm at most `n` (each new site is a neighbour of the cluster, line 875). -/
theorem supNormZ_le_of_mem (h : IsGrowthProcess μ X Z) {n : ℕ} {ω : Ω} {x : Fin d → ℤ} (hx : x ∈ X n ω) :
    Digraph.supNormZ x ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [h.X_zero, Finset.mem_singleton] at hx
    rw [hx, supNormZ_zero]
  | succ n ih =>
    rw [h.X_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · obtain ⟨-, y, hy, hadj⟩ := h.Z_mem_outerBoundary n ω
      have := ih (Finset.mem_coe.1 hy)
      have := supNormZ_le_add_one_of_adj hadj
      omega
    · exact (ih hx).trans (Nat.le_succ n)

end HighDimAncestral

/-- Lines 876-878: the `T_r` sites of `𝒳_{T_r - 1}` lie in a cube of `(2r - 1)^d` sites, so `T_r ≤ (2r - 1)^d`. As long
as `𝒳_n` has no site of maximum norm `r`, its `n + 1` sites have maximum norm at most `r - 1`
(`supNormZ_lt_of_isZdConnected`), so `n + 1 ≤ (2r - 1)^d`. -/
theorem maxNormTime_le_cube (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) :
    maxNormTime (fun n => X n ω) r ≤ ((2 * r - 1) ^ d : ℕ) := by
  by_contra hlt
  rw [not_le] at hlt
  have hno : ∀ x ∈ (X ((2 * r - 1) ^ d) ω : Set (Fin d → ℤ)), Digraph.supNormZ x ≠ r := fun x hx hxr =>
    absurd (maxNormTime_le (X := fun n => X n ω) ⟨x, hx, hxr⟩) (not_le.2 hlt)
  have hsub : X ((2 * r - 1) ^ d) ω ⊆ zdCube d 0 (r - 1) := by
    intro x hx
    have := supNormZ_lt_of_isZdConnected (h.isZdConnected _ ω) (h.zero_mem _ ω) hno hx
    rw [mem_zdCube_zero_iff]
    omega
  have hcard := Finset.card_le_card hsub
  rw [h.card, card_zdCube, show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at hcard
  omega

/-- `T_r < ∞` for every growth process and every outcome (lines 876-878; for `r = 0`, `T_0 = 0`). -/
theorem maxNormTime_ne_top (h : IsGrowthProcess μ X Z) (ω : Ω) (r : ℕ) : maxNormTime (fun n => X n ω) r ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ne_top_of_le_ne_top (ENat.coe_ne_top 0)
      (maxNormTime_le (X := fun n => X n ω) (n := 0) ⟨0, h.zero_mem 0 ω, supNormZ_zero⟩)
  · exact ne_top_of_le_ne_top (ENat.coe_ne_top _) (maxNormTime_le_cube h ω hr)

/-- Lines 875-876: no site of `𝒳_{T_r}` has maximum norm larger than `r`. The sites of `𝒳_{T_r - 1}` have maximum norm
less than `r` (`supNormZ_lt_of_isZdConnected`), and the new site `Z_{T_r}` is a neighbour of one of them. -/
theorem supNormZ_le_of_mem_maxNormTime (h : IsGrowthProcess μ X Z) (ω : Ω) (r : ℕ) {x : Fin d → ℤ}
    (hx : x ∈ X (maxNormTime (fun n => X n ω) r).toNat ω) : Digraph.supNormZ x ≤ r := by
  obtain ⟨-, hmin⟩ := exists_supNormZ_eq_maxNormTime (maxNormTime_ne_top h ω r)
  generalize (maxNormTime (fun n => X n ω) r).toNat = m at hx hmin
  cases m with
  | zero =>
    rw [h.X_zero, Finset.mem_singleton] at hx
    rw [hx, supNormZ_zero]
    exact Nat.zero_le r
  | succ k =>
    have hk : ∀ y ∈ (X k ω : Set (Fin d → ℤ)), Digraph.supNormZ y ≠ r := hmin k (Nat.lt_succ_self k)
    rw [h.X_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · obtain ⟨-, y, hy, hadj⟩ := h.Z_mem_outerBoundary k ω
      have := supNormZ_lt_of_isZdConnected (h.isZdConnected k ω) (h.zero_mem k ω) hk hy
      have := supNormZ_le_add_one_of_adj hadj
      omega
    · exact (supNormZ_lt_of_isZdConnected (h.isZdConnected k ω) (h.zero_mem k ω) hk hx).le

/-- Lines 878-883: each site of `𝒳_n` other than `0` was added next to an earlier site, so moving from `w ∈ 𝒳_n` to an
earlier neighbour, and repeating, gives a nearest-neighbour path `p_0 = 0, …, p_L = w` whose sites were added in
increasing order of time: `p_j` is added at time `τ_j` (`Z_{τ_j} = p_j`) for `1 ≤ j ≤ L`, with `τ` strictly increasing
and `τ_L ≤ n`. The path is built by induction on `n`, appending the new site `Z_{n+1}` to the path of the earlier
neighbour to which it attached. -/
theorem exists_ancestral_path (h : IsGrowthProcess μ X Z) (ω : Ω) (n : ℕ) {w : Fin d → ℤ} (hw : w ∈ X n ω) :
    ∃ (L : ℕ) (p : ℕ → Fin d → ℤ) (τ : ℕ → ℕ), p 0 = 0 ∧ p L = w ∧ (∀ j < L, (zd d).Adj (p j) (p (j + 1))) ∧
      StrictMono τ ∧ τ L ≤ n ∧ ∀ j, 1 ≤ j → j ≤ L → Z (τ j) ω = p j := by
  induction n generalizing w with
  | zero =>
    rw [h.X_zero, Finset.mem_singleton] at hw
    subst hw
    exact ⟨0, fun _ => 0, id, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), strictMono_id, le_rfl,
      fun j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    rw [h.X_succ, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · obtain ⟨-, x, hx, hadj⟩ := h.Z_mem_outerBoundary n ω
      obtain ⟨L, p, τ, hp0, hpL, hpadj, hτ, hτL, hZ⟩ := ih (Finset.mem_coe.1 hx)
      refine ⟨L + 1, fun j => if j ≤ L then p j else Z (n + 1) ω, fun j => if j ≤ L then τ j else n + (j - L),
        ?_, ?_, fun j hj => ?_, strictMono_nat_of_lt_succ fun j => ?_, ?_, fun j h1 h2 => ?_⟩
      · simp only [if_pos (Nat.zero_le L), hp0]
      · simp only [if_neg (show ¬ L + 1 ≤ L by omega)]
      · show (zd d).Adj (if j ≤ L then p j else Z (n + 1) ω) (if j + 1 ≤ L then p (j + 1) else Z (n + 1) ω)
        split_ifs with h1 h2 h2
        · exact hpadj j (by omega)
        · obtain rfl : j = L := by omega
          rw [hpL]
          exact hadj
        · omega
        · omega
      · show (if j ≤ L then τ j else n + (j - L)) < (if j + 1 ≤ L then τ (j + 1) else n + (j + 1 - L))
        split_ifs with h1 h2 h2
        · exact hτ (Nat.lt_succ_self j)
        · obtain rfl : j = L := by omega
          omega
        · omega
        · omega
      · simp only [if_neg (show ¬ L + 1 ≤ L by omega)]
        omega
      · show Z (if j ≤ L then τ j else n + (j - L)) ω = if j ≤ L then p j else Z (n + 1) ω
        split_ifs with h3
        · exact hZ j h1 h3
        · obtain rfl : j = L + 1 := by omega
          rw [show n + (L + 1 - L) = n + 1 by omega]
    · obtain ⟨L, p, τ, hp0, hpL, hpadj, hτ, hτL, hZ⟩ := ih hw
      exact ⟨L, p, τ, hp0, hpL, hpadj, hτ, hτL.trans (Nat.le_succ n), hZ⟩

/-- `l.hd-ancestral`, the path (statement lines 889-893, proof lines 899-906), for every growth process and every
outcome. At time `T_{2r}` the cluster contains a site `w` with `|w|_∞ = 2r` (line 899); on an ancestral path from `0` to
`w` (`exists_ancestral_path`, line 900), `v_0` is the last site of maximum norm at most `r` (lines 900-901, the index
`J` below). Each step changes the maximum norm by at most one, so `|v_0|_∞ = r` and at least `r` sites follow `v_0`
(lines 902-903); `v_1, …, v_r` are the first `r` of them (lines 903-904). Their maximum norms exceed `r`, so they are not
in `𝒳_{T_r}` (`supNormZ_le_of_mem_maxNormTime`), and they were added after time `T_r`, in order, by time `T_{2r}`
(lines 904-906). -/
theorem exists_hd_ancestral_path (h : IsGrowthProcess μ X Z) {r : ℕ} (hr : 1 ≤ r) (ω : Ω) :
    ∃ v : Fin (r + 1) → Fin d → ℤ, (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧
      Digraph.supNormZ (v 0) = r ∧ (∀ i : Fin r, r < Digraph.supNormZ (v i.succ)) ∧
      ∃ t : Fin r → ℕ, StrictMono t ∧
        (∀ i, maxNormTime (fun n => X n ω) r < t i ∧ (t i : ℕ∞) ≤ maxNormTime (fun n => X n ω) (2 * r)) ∧
        ∀ i, Z (t i) ω = v i.succ := by
  -- line 899: a site `w ∈ 𝒳_{T_{2r}}` with `|w|_∞ = 2r`
  have h2r := maxNormTime_ne_top h ω (2 * r)
  obtain ⟨⟨w, hw, hw2r⟩, -⟩ := exists_supNormZ_eq_maxNormTime h2r
  -- line 900: a path from `0` to `w` whose sites were added in order
  obtain ⟨L, p, τ, hp0, hpL, hpadj, hτ, hτL, hZ⟩ := exists_ancestral_path h ω _ hw
  have hstep : ∀ j < L, Digraph.supNormZ (p (j + 1)) ≤ Digraph.supNormZ (p j) + 1 :=
    fun j hj => supNormZ_le_add_one_of_adj (hpadj j hj)
  -- lines 900-901: `v_0 = p_J` is the last site of maximum norm at most `r`
  set J := Nat.findGreatest (fun j => Digraph.supNormZ (p j) ≤ r) L with hJdef
  have hJL : J ≤ L := Nat.findGreatest_le L
  have hJ : Digraph.supNormZ (p J) ≤ r :=
    Nat.findGreatest_spec (P := fun j => Digraph.supNormZ (p j) ≤ r) (Nat.zero_le L)
      (by simp only [hp0, supNormZ_zero]; exact Nat.zero_le r)
  have hgt : ∀ j, J < j → j ≤ L → r < Digraph.supNormZ (p j) := fun j hJj hjL =>
    not_le.1 (Nat.findGreatest_is_greatest (P := fun j => Digraph.supNormZ (p j) ≤ r) hJj hjL)
  have hJL' : J < L := by
    rcases eq_or_lt_of_le hJL with hJL' | hJL'
    · rw [hJL', hpL, hw2r] at hJ
      omega
    · exact hJL'
  -- line 902: `|v_0|_∞ = r`
  have hJr : Digraph.supNormZ (p J) = r := by
    have := hgt (J + 1) (by omega) (by omega)
    have := hstep J hJL'
    omega
  -- lines 902-903: at least `r` sites follow `v_0`
  have hgrow : ∀ k, J + k ≤ L → Digraph.supNormZ (p (J + k)) ≤ r + k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.add_zero, hJr, Nat.add_zero]
    | succ k ihk =>
      intro hk
      have := hstep (J + k) (by omega)
      have := ihk (by omega)
      rw [← Nat.add_assoc]
      omega
  have hJrL : J + r ≤ L := by
    have := hgrow (L - J) (by omega)
    rw [show J + (L - J) = L by omega, hpL, hw2r] at this
    omega
  have hT2r : maxNormTime (fun n => X n ω) (2 * r) =
      ((maxNormTime (fun n => X n ω) (2 * r)).toNat : ℕ∞) := (ENat.coe_toNat h2r).symm
  have hTr := maxNormTime_ne_top h ω r
  -- lines 903-906: `v_i = p_{J+i}`, added at time `t_i = τ_{J+i}`
  refine ⟨fun i => p (J + i.val), fun i => ?_, ?_, fun i => ?_, fun i => τ (J + i.val + 1), fun a b hab => ?_,
    fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · have hi := i.2
    show (zd d).Adj (p (J + i.castSucc.val)) (p (J + i.succ.val))
    rw [Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc]
    exact hpadj _ (by omega)
  · show Digraph.supNormZ (p (J + (0 : Fin (r + 1)).val)) = r
    rw [Fin.val_zero, Nat.add_zero]
    exact hJr
  · have hi := i.2
    show r < Digraph.supNormZ (p (J + i.succ.val))
    rw [Fin.val_succ]
    exact hgt _ (by omega) (by omega)
  · have hab' : a.val < b.val := hab
    exact hτ (by omega)
  · -- `v_{i+1}` has maximum norm larger than `r`, so it is not in `𝒳_{T_r}`: it was added after time `T_r`
    have hi := i.2
    by_contra hle
    rw [not_lt, ← ENat.coe_toNat hTr] at hle
    have hle' : τ (J + i.val + 1) ≤ (maxNormTime (fun n => X n ω) r).toNat := by exact_mod_cast hle
    have hpos : τ 0 < τ (J + i.val + 1) := hτ (by omega)
    obtain ⟨b, hb⟩ : ∃ b, τ (J + i.val + 1) = b + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hmem : p (J + i.val + 1) ∈ X (τ (J + i.val + 1)) ω := by
      rw [← hZ (J + i.val + 1) (by omega) (by omega), hb]
      exact Z_succ_mem_X h b ω
    have hmem' : p (J + i.val + 1) ∈ X (maxNormTime (fun n => X n ω) r).toNat ω :=
      h.monotone_X ω hle' hmem
    have h1 := supNormZ_le_of_mem_maxNormTime h ω r hmem'
    have h2 := hgt (J + i.val + 1) (by omega) (by omega)
    omega
  · -- added by time `T_{2r}`
    have hi := i.2
    rw [hT2r]
    exact_mod_cast (hτ.monotone (show J + i.val + 1 ≤ L by omega)).trans hτL
  · have hi := i.2
    show Z (τ (J + i.val + 1)) ω = p (J + i.succ.val)
    rw [Fin.val_succ, ← Nat.add_assoc]
    exact hZ _ (by omega) (by omega)

end Growth

/-! ### The count of the paths (lines 906-908) -/

namespace HighDimAncestral

/-- The sites of maximum norm `r ≥ 1` are those of the cube `{|x|_∞ ≤ r}` outside the cube `{|x|_∞ ≤ r - 1}`. -/
theorem mem_zdCube_sdiff_iff {r : ℕ} (hr : 1 ≤ r) {x : Fin d → ℤ} :
    x ∈ zdCube d 0 r \ zdCube d 0 (r - 1) ↔ Digraph.supNormZ x = r := by
  rw [Finset.mem_sdiff, mem_zdCube_zero_iff, mem_zdCube_zero_iff]
  omega

/-- Lines 906-907: there are `(2r + 1)^d - (2r - 1)^d ≤ 2d (2r + 1)^{d-1}` sites of maximum norm `r ≥ 1`. -/
theorem card_sdiff_zdCube_le {r : ℕ} (hr : 1 ≤ r) :
    ((zdCube d 0 r \ zdCube d 0 (r - 1)).card : ℝ) ≤ 2 * d * (2 * r + 1) ^ (d - 1) := by
  have hsub : zdCube d 0 (r - 1) ⊆ zdCube d 0 r := fun x hx => by
    rw [mem_zdCube_zero_iff] at hx ⊢
    omega
  have hle : (2 * (r - 1) + 1) ^ d ≤ (2 * r + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  rw [Finset.card_sdiff_of_subset hsub, card_zdCube, card_zdCube, Nat.cast_sub hle]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcast : ((2 * (r - 1) + 1 : ℕ) : ℝ) = 2 * r - 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr]
    push_cast
    ring
  rw [Nat.cast_pow, Nat.cast_pow, hcast]
  push_cast
  -- `a^d - b^d ≤ |a - b| d max(|a|, |b|)^{d-1}` with `a = 2r + 1`, `b = 2r - 1`
  have key := abs_pow_sub_pow_le (a := (2 * r + 1 : ℝ)) (b := 2 * r - 1) (n := d)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * r - 1),
    max_eq_left (by linarith), show (2 * r + 1 : ℝ) - (2 * r - 1) = 2 by ring, abs_two] at key
  calc (2 * r + 1 : ℝ) ^ d - (2 * r - 1) ^ d ≤ |(2 * r + 1 : ℝ) ^ d - (2 * r - 1) ^ d| := le_abs_self _
    _ ≤ 2 * d * (2 * r + 1) ^ (d - 1) := key

/-- A step of `ℤ^d` from `x` to `y` has `y - x` among the `2d` heads of the out-edges at `0`. -/
theorem sub_mem_steps_of_adj {x y : Fin d → ℤ} (h : (zd d).Adj x y) :
    y - x ∈ (Finset.univ : Finset (Fin (2 * d))).image fun k : Fin (2 * d) => (zd d).head 0 k := by
  obtain ⟨k, rfl⟩ := h
  have hk : k.val < 2 * d := k.isLt
  refine Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩
  show (if h : k.val < d then (0 : Fin d → ℤ) + Pi.single ⟨k.val, h⟩ 1
      else 0 - Pi.single ⟨k.val - d, by omega⟩ 1) =
    (if h : k.val < d then x + Pi.single ⟨k.val, h⟩ 1 else x - Pi.single ⟨k.val - d, by omega⟩ 1) - x
  split_ifs <;> simp

end HighDimAncestral

/-- `l.hd-ancestral`, the count (statement lines 893-895, proof lines 906-908): the nearest-neighbour paths
`(v_0, …, v_r)` with `|v_0|_∞ = r` form a finite set of at most `2d (2r + 1)^{d-1} (2d)^r` elements: `v_0` has at most
`(2r + 1)^d - (2r - 1)^d ≤ 2d (2r + 1)^{d-1}` choices (`card_sdiff_zdCube_le`), and each later site at most `2d`. A path
is determined by `v_0` and its steps `v_{i+1} - v_i`, each among the `2d` steps of `ℤ^d`. -/
theorem hd_ancestral_paths_count {r : ℕ} (hr : 1 ≤ r) :
    {v : Fin (r + 1) → Fin d → ℤ |
        (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.Finite ∧
      ({v : Fin (r + 1) → Fin d → ℤ |
          (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.ncard : ℝ) ≤
        2 * d * (2 * r + 1) ^ (d - 1) * (2 * d) ^ r := by
  set S := {v : Fin (r + 1) → Fin d → ℤ |
    (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r} with hS
  set D := (Finset.univ : Finset (Fin (2 * d))).image fun k : Fin (2 * d) => (zd d).head 0 k with hD
  set T := (zdCube d 0 r \ zdCube d 0 (r - 1)) ×ˢ Fintype.piFinset fun _ : Fin r => D with hT
  let f : (Fin (r + 1) → Fin d → ℤ) → (Fin d → ℤ) × (Fin r → Fin d → ℤ) :=
    fun v => (v 0, fun i => v i.succ - v i.castSucc)
  have hmaps : ∀ v ∈ S, f v ∈ (T : Set ((Fin d → ℤ) × (Fin r → Fin d → ℤ))) := by
    rintro v ⟨hadj, h0⟩
    exact Finset.mem_product.2 ⟨(mem_zdCube_sdiff_iff hr).2 h0,
      Fintype.mem_piFinset.2 fun i => sub_mem_steps_of_adj (hadj i)⟩
  have hinj : Set.InjOn f S := by
    intro v _ v' _ hvv'
    simp only [f, Prod.mk.injEq] at hvv'
    obtain ⟨h0, hs⟩ := hvv'
    funext i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have := congrFun hs i
      rw [ih] at this
      exact sub_left_injective this
  refine ⟨Set.Finite.of_injOn hmaps hinj T.finite_toSet, ?_⟩
  have hcard := Set.ncard_le_ncard_of_injOn f hmaps hinj T.finite_toSet
  rw [Set.ncard_coe_finset, hT, Finset.card_product, Fintype.card_piFinset_const] at hcard
  have hDcard : D.card ≤ 2 * d :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hDcard' : (D.card : ℝ) ≤ 2 * d := by exact_mod_cast hDcard
  calc (S.ncard : ℝ) ≤ ((zdCube d 0 r \ zdCube d 0 (r - 1)).card * D.card ^ r : ℕ) := by exact_mod_cast hcard
    _ = ((zdCube d 0 r \ zdCube d 0 (r - 1)).card : ℝ) * (D.card : ℝ) ^ r := by push_cast; ring
    _ ≤ 2 * d * (2 * r + 1) ^ (d - 1) * (2 * d) ^ r :=
      mul_le_mul (card_sdiff_zdCube_le hr) (pow_le_pow_left₀ (by positivity) hDcard' r) (by positivity)
        (by positivity)

/-- `l.hd-ancestral` (lines 888-896, proof lines 898-909): the body of the frozen statement
`Book.Statement.l_hd_ancestral`. The path is `exists_hd_ancestral_path` (external DLA is a growth process; the proof is
pathwise), and the count is `hd_ancestral_paths_count` with `C = 2d · 3^{d-1}` (FILL: `2r + 1 ≤ 3r` for `r ≥ 1`). -/
theorem hd_ancestral : ∀ d : ℕ, 3 ≤ d →
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf d) μ X Z → ∀ r : ℕ, 1 ≤ r → ∀ ω : Ω,
        ∃ v : Fin (r + 1) → Fin d → ℤ, (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧
          Digraph.supNormZ (v 0) = r ∧ (∀ i : Fin r, r < Digraph.supNormZ (v i.succ)) ∧
          ∃ t : Fin r → ℕ, StrictMono t ∧
            (∀ i, maxNormTime (fun n => X n ω) r < t i ∧ (t i : ℕ∞) ≤ maxNormTime (fun n => X n ω) (2 * r)) ∧
            ∀ i, Z (t i) ω = v i.succ) ∧
    ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
      {v : Fin (r + 1) → Fin d → ℤ |
          (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.Finite ∧
        ({v : Fin (r + 1) → Fin d → ℤ |
            (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.ncard : ℝ) ≤
          C * (r : ℝ) ^ (d - 1) * (2 * d : ℝ) ^ r := by
  intro d _
  refine ⟨fun Ω _ μ X Z h r hr ω => exists_hd_ancestral_path h.toIsGrowthProcess hr ω, 2 * d * 3 ^ (d - 1),
    fun r hr => ?_⟩
  obtain ⟨hfin, hcard⟩ := hd_ancestral_paths_count (d := d) hr
  refine ⟨hfin, hcard.trans ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (2 * r + 1 : ℝ) ^ (d - 1) ≤ 3 ^ (d - 1) * (r : ℝ) ^ (d - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc 2 * (d : ℝ) * (2 * r + 1) ^ (d - 1) * (2 * d) ^ r ≤ 2 * d * (3 ^ (d - 1) * (r : ℝ) ^ (d - 1)) * (2 * d) ^ r := by
        gcongr
    _ = 2 * d * 3 ^ (d - 1) * (r : ℝ) ^ (d - 1) * (2 * d : ℝ) ^ r := by ring

/-! ### `eq:hd-dla-law` and `eq:hd-one-step` (lines 787-798 and 933-943) -/

namespace HighDimAncestral

/-- Lines 787-790: a nearest-neighbour path started outside the closure `Ā = A ∪ ∂A` can enter `Ā` only through `∂A`,
so it hits `Ā` and `∂A` at the same time (and so at the same site). -/
theorem hitTime_closure_eq_hitTime_outerBoundary {A : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ}
    (h0 : p 0 ∉ A ∪ (zd d).outerBoundary A) (hstep : ∀ j, (zd d).Adj (p j) (p (j + 1))) :
    Digraph.hitTime (A ∪ (zd d).outerBoundary A) p = Digraph.hitTime ((zd d).outerBoundary A) p := by
  apply le_antisymm
  · by_cases htop : Digraph.hitTime ((zd d).outerBoundary A) p = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ htop
      rw [hjeq]
      exact Digraph.hitT_le_of_mem _ _ j (Or.inr hj)
  · by_cases htop : Digraph.hitTime (A ∪ (zd d).outerBoundary A) p = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ htop
      have hmin := ((Digraph.hitT_eq_nat_iff _ p j).1 hjeq).2
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := by
        rcases j with _ | k
        · exact absurd hj h0
        · exact ⟨k, rfl⟩
      rw [hjeq]
      refine Digraph.hitT_le_of_mem _ _ (k + 1) ?_
      rcases hj with hA | hB
      · exfalso
        have hk := hmin k (Nat.lt_succ_self k)
        exact hk (Or.inr ⟨fun hkA => hk (Or.inl hkA), p (k + 1), hA, ((zd_isSymmetric d) _ _).1 (hstep k)⟩)
      · exact hB

/-- `eq:hd-dla-law` (lines 787-796), from `p.hd-harmonic` (the hypothesis `hH`, the body of the frozen statement): for a
finite nonempty `A ⊂ ℤ^d` and `z ∈ ∂A`, `H_A(z) = ℋ_{∂A}(z) = ℋ_Ā(z) = esc_Ā(z)/cap(Ā)`, where `Ā = A ∪ ∂A`. From outside
`Ā` a walk hits `Ā` and `∂A` at the same time (`hitTime_closure_eq_hitTime_outerBoundary`), so the two normalized
hitting probabilities agree for all `y` outside the finite set `Ā`, and the limit is `p.hd-harmonic`(b) for `K = Ā`. -/
theorem hd_dla_law
    (hH : ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
          1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
        ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
          (𝓝 (zdEsc d K x / zdCap d K)))
    (hd : 3 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty) {z : Fin d → ℤ}
    (hz : z ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))) :
    zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) z =
        zdHarmonicMeasureInf d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z ∧
      zdHarmonicMeasureInf d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z =
        zdEsc d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z /
          zdCap d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) := by
  have hd1 : 1 ≤ d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  set K : Set (Fin d → ℤ) := (A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ)) with hKdef
  have hKfin : K.Finite := A.finite_toSet.union (BallExit.outerBoundary_finite _ A.finite_toSet)
  have hKne : hKfin.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨a, hKfin.mem_toFinset.2 (Or.inl ha)⟩
  obtain ⟨-, hb⟩ := hH d hd hKfin.toFinset hKne
  have hlimK := hb z (hKfin.mem_toFinset.2 (Or.inr hz))
  rw [hKfin.coe_toFinset] at hlimK
  -- from outside `Ā` the hitting problems of `Ā` and `∂A` agree (lines 787-790)
  have hev : ∀ᶠ y in cofinite, zdHitProb d K y z / zdHitFiniteProb d K y =
      zdHitProb d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) y z /
        zdHitFiniteProb d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) y := by
    filter_upwards [hKfin.eventually_cofinite_notMem] with y hy
    have hpath : ∀ ω, Digraph.hitTime K ((zd d).walkPath y ω) =
        Digraph.hitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) ((zd d).walkPath y ω) :=
      fun ω => hitTime_closure_eq_hitTime_outerBoundary (p := (zd d).walkPath y ω) hy (ExitDistribution.walkPath_adj hd1 y ω)
    simp only [zdHitProb, zdHitFiniteProb, hpath]
  have hlimB := hlimK.congr' hev
  unfold zdHarmonicMeasureInf
  exact ⟨hlimB.limUnder_eq.trans hlimK.limUnder_eq.symm, hlimK.limUnder_eq⟩

/-- Lines 797-798: every neighbour of a site of `A` lies in `Ā = A ∪ ∂A`, so `esc_Ā` vanishes on `A`. -/
theorem zdEsc_closure_of_mem (hd : 1 ≤ d) {A : Set (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ A) :
    zdEsc d (A ∪ (zd d).outerBoundary A) x = 0 := by
  rw [zdEsc_of_mem (Or.inl hx)]
  have h : {ω | Digraph.returnTime (A ∪ (zd d).outerBoundary A) ((zd d).walkPath x ω) = ⊤} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rw [Digraph.returnTime_eq_top_iff]
    intro hall
    apply hall 1 le_rfl
    have hadj : (zd d).Adj x ((zd d).walkPath x ω (0 + 1)) := ExitDistribution.walkPath_adj hd x ω 0
    by_cases h1 : (zd d).walkPath x ω 1 ∈ A
    · exact Or.inl h1
    · exact Or.inr ⟨h1, x, hx, hadj⟩
  rw [h, measure_empty, ENNReal.toReal_zero]

end HighDimAncestral

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- `eq:hd-dla-law` for external DLA, read at every site (lines 787-798): almost surely, for every site `v`,
`P{Z_{n+1} = v | 𝓕_n} = esc_{𝒳̄_n}(v)/cap(𝒳̄_n)`. For `v ∈ ∂𝒳_n` this is the law of external DLA (line 787) and
`eq:hd-dla-law`. FILL: for `v ∉ ∂𝒳_n` both sides vanish, the left side because `Z_{n+1} ∈ ∂𝒳_n` and `{v ∈ ∂𝒳_n}` is an
event of `𝓕_n`, the right side because `esc_{𝒳̄_n}` vanishes off `𝒳̄_n` and on `𝒳_n` (lines 797-798). -/
theorem condProb_eq_esc_div_cap
    (hH : ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
          1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
        ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
          (𝓝 (zdEsc d K x / zdCap d K)))
    (hd : 3 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ v : Fin d → ℤ, (μ⟦Z (n + 1) ⁻¹' {v} | growthSigma X n⟧) ω =
      zdEsc d ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) v /
        zdCap d ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) := by
  haveI := h.isProbabilityMeasure
  -- FILL: off `∂𝒳_n` the conditional probability vanishes
  have hoff : ∀ v : Fin d → ℤ, ∀ᵐ ω ∂μ, v ∉ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)) →
      (μ⟦Z (n + 1) ⁻¹' {v} | growthSigma X n⟧) ω = 0 := by
    intro v
    set E : Set Ω := {ω | v ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))} with hEdef
    have hE : MeasurableSet[growthSigma X n] E :=
      measurable_growthSigma X le_rfl
        (Set.to_countable {A : Finset (Fin d → ℤ) | v ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))}).measurableSet
    have hs : MeasurableSet (Z (n + 1) ⁻¹' {v}) := h.measurable_Z n (measurableSet_singleton v)
    have hSE : Z (n + 1) ⁻¹' {v} ⊆ E := by
      intro ω hω
      have hZv : Z (n + 1) ω = v := hω
      show v ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))
      rw [← hZv]
      exact h.Z_mem_outerBoundary n ω
    have hind : (Z (n + 1) ⁻¹' {v}).indicator (fun _ => (1 : ℝ)) =
        E.indicator ((Z (n + 1) ⁻¹' {v}).indicator fun _ => (1 : ℝ)) := by
      rw [Set.indicator_indicator, Set.inter_eq_right.2 hSE]
    have hce := condExp_indicator (μ := μ) ((integrable_const (1 : ℝ)).indicator hs) hE
    rw [← hind] at hce
    filter_upwards [hce] with ω hω hvω
    rw [hω, Set.indicator_of_notMem (show ω ∉ E from hvω)]
  filter_upwards [h.condProb_eq n, ae_all_iff.2 hoff] with ω hlaw hzero v
  have hA : (X n ω).Nonempty := ⟨0, h.zero_mem n ω⟩
  by_cases hv : v ∈ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))
  · rw [hlaw v hv]
    exact (hd_dla_law hH hd hA hv).1.trans (hd_dla_law hH hd hA hv).2
  · rw [hzero v hv]
    by_cases hvA : v ∈ (X n ω : Set (Fin d → ℤ))
    · rw [zdEsc_closure_of_mem (by omega) hvA, zero_div]
    · rw [zdEsc_of_notMem (fun h' => h'.elim hvA hv), zero_div]

/-- `eq:hd-one-step` (lines 933-943): for external DLA on `ℤ^d`, `d ≥ 3`, every `n ≥ 0`, every site `v` and every
`x ∈ 𝒳_n`, `P{Z_{n+1} = v | 𝓕_n} ≤ 1/cap(𝒳̄_n) = 2d E[𝒢(x - Z_{n+1}) | 𝓕_n]`, almost surely (conditional
expectations are defined up to a null set). The inequality follows from `esc_{𝒳̄_n} ≤ 1` (line 941) and
`condProb_eq_esc_div_cap`. The equality is `eq:hd-last-exit` at the site `y = x` of `𝒳̄_n`, where its left side equals
one (lines 941-943): `2d E[𝒢(x - Z_{n+1}) | 𝓕_n] = 2d ∑_z 𝒢(x - z) esc_{𝒳̄_n}(z)/cap(𝒳̄_n)` (FILL: the conditional
expectation is a finite sum over the cube of sites of maximum norm at most `n + 1`, which contains `𝒳̄_n`), and
`2d ∑_{z ∈ 𝒳̄_n} 𝒢(z - x) esc_{𝒳̄_n}(z) = P_x{τ_{𝒳̄_n} < ∞} = 1` with `𝒢` even (line 706). `p.hd-harmonic` is the
hypothesis `hH`, the body of the frozen statement. -/
theorem hd_one_step
    (hH : ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
          1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
        ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
          (𝓝 (zdEsc d K x / zdCap d K)))
    (hd : 3 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) (n : ℕ) :
    ∀ᵐ ω ∂μ, (∀ v : Fin d → ℤ, (μ⟦Z (n + 1) ⁻¹' {v} | growthSigma X n⟧) ω ≤
        1 / zdCap d ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)))) ∧
      ∀ x ∈ X n ω, 1 / zdCap d ((X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) =
        2 * d * (μ[fun ω' => zdGreen d (x - Z (n + 1) ω') | growthSigma X n]) ω := by
  haveI := h.isProbabilityMeasure
  have hd1 : 1 ≤ d := by omega
  have hZB : ∀ ω, Z (n + 1) ω ∈ zdCube d 0 (n + 1) := fun ω =>
    mem_zdCube_zero_iff.2 (supNormZ_le_of_mem h.toIsGrowthProcess (Z_succ_mem_X h.toIsGrowthProcess n ω))
  -- FILL: `E[𝒢(x - Z_{n+1}) | 𝓕_n] = ∑_z 𝒢(x - z) P{Z_{n+1} = z | 𝓕_n}`, `z` over the cube `{|z|_∞ ≤ n + 1}`
  have hsum : ∀ x : Fin d → ℤ, ∀ᵐ ω ∂μ, (μ[fun ω' => zdGreen d (x - Z (n + 1) ω') | growthSigma X n]) ω =
      ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) * (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω := by
    intro x
    have hfun : (fun ω' => zdGreen d (x - Z (n + 1) ω')) =
        ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) • (Z (n + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ) := by
      funext ω'
      rw [Finset.sum_apply, Finset.sum_eq_single (Z (n + 1) ω')]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · intro hnot
        exact absurd (hZB ω') hnot
    have hint : ∀ z ∈ zdCube d 0 (n + 1),
        Integrable (zdGreen d (x - z) • (Z (n + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) μ :=
      fun z _ => ((integrable_const (1 : ℝ)).indicator (h.measurable_Z n (measurableSet_singleton z))).smul _
    filter_upwards [condExp_finsetSum hint (growthSigma X n),
      ae_all_iff.2 fun z => condExp_smul (μ := μ) (zdGreen d (x - z))
        ((Z (n + 1) ⁻¹' {z}).indicator fun _ => (1 : ℝ)) (growthSigma X n)] with ω h1 h2
    rw [hfun, h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [h2 z]
    rfl
  filter_upwards [condProb_eq_esc_div_cap hH hd h n, ae_all_iff.2 hsum] with ω hP hS
  set K := (X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)) with hKdef
  refine ⟨fun v => ?_, fun x hx => ?_⟩
  · -- the inequality: `esc ≤ 1` (line 941)
    rw [hP v]
    exact div_le_div_of_nonneg_right (zdEsc_le_one K v) (zdCap_nonneg K)
  · -- the equality: `eq:hd-last-exit` at `y = x` (lines 941-943)
    have hKfin : K.Finite := (X n ω).finite_toSet.union (BallExit.outerBoundary_finite _ (X n ω).finite_toSet)
    have hxK : x ∈ K := Or.inl hx
    obtain ⟨⟨ha, -⟩, -⟩ := hH d hd hKfin.toFinset ⟨x, hKfin.mem_toFinset.2 hxK⟩
    have hax := ha x
    rw [hKfin.coe_toFinset, zdHitFiniteProb_of_mem hxK] at hax
    have hKB : hKfin.toFinset ⊆ zdCube d 0 (n + 1) := by
      intro z hz
      rw [mem_zdCube_zero_iff]
      rcases hKfin.mem_toFinset.1 hz with hzX | ⟨-, y, hy, hadj⟩
      · exact (supNormZ_le_of_mem h.toIsGrowthProcess hzX).trans (Nat.le_succ n)
      · have := supNormZ_le_of_mem h.toIsGrowthProcess (Finset.mem_coe.1 hy)
        have := supNormZ_le_add_one_of_adj hadj
        omega
    have hsumKB : ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) * zdEsc d K z =
        ∑ z ∈ hKfin.toFinset, zdGreen d (z - x) * zdEsc d K z := by
      calc ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) * zdEsc d K z =
            ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (z - x) * zdEsc d K z :=
          Finset.sum_congr rfl fun z _ => by rw [← zdGreen_neg hd1 (z - x), neg_sub]
        _ = ∑ z ∈ hKfin.toFinset, zdGreen d (z - x) * zdEsc d K z :=
          (Finset.sum_subset hKB fun z _ hz => by
            rw [zdEsc_of_notMem (fun h' => hz (hKfin.mem_toFinset.2 h')), mul_zero]).symm
    rw [hS x]
    calc 1 / zdCap d K = (2 * d * ∑ z ∈ hKfin.toFinset, zdGreen d (z - x) * zdEsc d K z) / zdCap d K := by
          rw [← hax]
      _ = 2 * d * ((∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) * zdEsc d K z) / zdCap d K) := by
          rw [hsumKB, mul_div_assoc]
      _ = 2 * d * ∑ z ∈ zdCube d 0 (n + 1), zdGreen d (x - z) * (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω := by
          rw [Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hP z, mul_div_assoc]

end Law

end LaplacianGrowth.ExternalDLA
