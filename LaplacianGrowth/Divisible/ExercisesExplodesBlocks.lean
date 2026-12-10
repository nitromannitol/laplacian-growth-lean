import LaplacianGrowth.Divisible.ExercisesExplodesSim

/-!
# A thorough toppling sequence along which `σ_k(0)` does not converge (`x.explodesbutlimitexists` (d))

`chapter-solutions.tex` (pin `65beea4`), lines 4583-4598, for `σ = 1 + δ_0` on `ℤ`. "Topple the origin once"
(line 4583): the excess is `gO 0 1`, on the odd sites, with mass `1`. A block from an excess `g` of mass `1` on the odd
sites: `nr g` rounds of the walk killed at the origin (`rounds_sim`), with `nr g` even and so large that the origin
has received more than `1/2` ("by recurrence, after finitely many rounds the mass at the origin is strictly greater
than `3/2`; continue for one more round if needed so that the number of rounds is even", lines 4588-4591: `nr_spec`),
then the origin (`block_sim`); the new excess is again on the odd sites with mass `1` (`st_good`), "so the construction
can be repeated". The intervals `[-Rb b, Rb b]` contain the support during block `b` and increase to `ℤ`
(lines 4593-4595), so the sequence `explSeqD` is thorough (`explD_thorough`), and `σ_k(0)` is `1` right after each
toppling of the origin and above `3/2` right before the next one (`explD_not_tendsto`).
-/

open Filter Topology

namespace LaplacianGrowth.Explodes

open Digraph Polya
open scoped Classical

/-- The first `j` rounds on `[-R, R]`, the excess of round `i` on the class `a + p + i` even. -/
def roundsList (R : ℕ) (p : ℤ) : ℕ → List ℤ
  | 0 => []
  | j + 1 => roundsList R p j ++ rnd R (p + j)

/-- `j` rounds of the walk killed at the origin (solution lines 4586-4589). -/
theorem rounds_sim {g : ℤ → ℝ} {M R : ℕ} {p : ℤ} (hg : Good g M p) (h : ℝ) (j : ℕ) (hj : M + j ≤ R) :
    (roundsList R p j).foldl tp (cfg g h) = cfg (kup^[j] g) (h + hr g j) := by
  induction j with
  | zero => simp [roundsList, hr]
  | succ j ih =>
    rw [roundsList, List.foldl_append, ih (by omega), round_sim (hg.iter j) (by omega), Function.iterate_succ_apply',
      hr]
    congr 1
    ring

theorem mem_roundsList (R : ℕ) (p a : ℤ) (h : a ∈ rnd R p) : ∀ j, 1 ≤ j → a ∈ roundsList R p j
  | 0, h0 => absurd h0 (by norm_num)
  | j + 1, _ => by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simpa [roundsList] using h
    · exact List.mem_append_left _ (mem_roundsList R p a h j hj)

/-- The number of rounds of a block: the least even number after which less than `1/2` of the mass is left. -/
noncomputable def nr (g : ℤ → ℝ) : ℕ := if h : ∃ m, mass (kup^[2 * m] g) < 1 / 2 then 2 * Nat.find h else 0

/-- Recurrence (solution lines 4588-4591): an even number `nr g ≥ 2` of rounds leaves less than `1/2` of the mass. -/
theorem nr_spec {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (hm : mass g = 1) :
    mass (kup^[nr g] g) < 1 / 2 ∧ ∃ m, 1 ≤ m ∧ nr g = 2 * m := by
  have hev : ∀ᶠ r in atTop, mass (kup^[r] g) < 1 / 2 :=
    (tendsto_order.1 (mass_iter_tendsto hg)).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hex : ∃ m, mass (kup^[2 * m] g) < 1 / 2 := ⟨N, hN _ (by omega)⟩
  have hspec := Nat.find_spec hex
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    rw [h0'] at hspec
    simp only [mul_zero, Function.iterate_zero_apply, hm] at hspec
    norm_num at hspec
  unfold nr
  rw [dif_pos hex]
  exact ⟨hspec, Nat.find hex, hpos, rfl⟩

/-- The excess off the origin at the start of block `b`, and a bound on its support. -/
noncomputable def st : ℕ → (ℤ → ℝ) × ℕ
  | 0 => (gO 0 1, 1)
  | b + 1 => (gO (kup^[nr (st b).1] (st b).1) (hr (st b).1 (nr (st b).1)), (st b).2 + nr (st b).1 + 1)

/-- At the start of each block the excess is on the odd sites, with mass `1` ("the construction can be repeated",
solution lines 4591-4593). -/
theorem st_good (b : ℕ) : Good (st b).1 (st b).2 1 ∧ mass (st b).1 = 1 := by
  induction b with
  | zero =>
    have h0 : Good (0 : ℤ → ℝ) 0 1 := ⟨rfl, fun _ => le_refl 0, fun a ha => absurd rfl ha⟩
    refine ⟨h0.origin (by norm_num) zero_le_one, ?_⟩
    show mass (gO 0 1) = 1
    rw [mass_gO h0]
    simp [mass]
  | succ b ih =>
    obtain ⟨hg, hm⟩ := ih
    obtain ⟨-, m, -, hrm⟩ := nr_spec hg hm
    have hgi := (hg.iter (nr (st b).1)).par 1 (by rw [hrm]; push_cast; omega)
    refine ⟨hgi.origin (by norm_num) (hr_nonneg hg _), ?_⟩
    show mass (gO (kup^[nr (st b).1] (st b).1) (hr (st b).1 (nr (st b).1))) = 1
    rw [mass_gO hgi, add_comm, hr_add_mass hg, hm]

/-- The radius of the interval of block `b`: it contains the support during the block, and it is at least `b`. -/
noncomputable def Rb (b : ℕ) : ℕ := (st b).2 + nr (st b).1 + b + 1

/-- The topplings of block `b`: its rounds, then the origin. -/
noncomputable def blk (b : ℕ) : List ℤ := roundsList (Rb b) 1 (nr (st b).1) ++ [0]

/-- The rounds of block `b` (solution lines 4586-4591). -/
theorem block_rounds (b : ℕ) :
    (roundsList (Rb b) 1 (nr (st b).1)).foldl tp (cfg (st b).1 0) =
      cfg (kup^[nr (st b).1] (st b).1) (hr (st b).1 (nr (st b).1)) := by
  rw [rounds_sim (st_good b).1 0 _ (by unfold Rb; omega), zero_add]

/-- Block `b` leads to the excess `(st (b + 1)).1` with the origin at mass `1`. -/
theorem block_sim (b : ℕ) : (blk b).foldl tp (cfg (st b).1 0) = cfg (st (b + 1)).1 0 := by
  rw [blk, List.foldl_append, block_rounds, List.foldl_cons, List.foldl_nil,
    origin_sim _ _ (hr_nonneg (st_good b).1 _)]
  rfl

/-- The start of block `b`; the origin is toppled at time `0`. -/
noncomputable def T : ℕ → ℕ
  | 0 => 1
  | b + 1 => T b + (blk b).length

theorem T_succ (b : ℕ) : T (b + 1) = T b + (blk b).length := rfl

theorem T_ge (b : ℕ) : b + 1 ≤ T b := by
  induction b with
  | zero => exact le_refl 1
  | succ b ih =>
    rw [T_succ]
    have : 1 ≤ (blk b).length := by simp [blk]
    omega

theorem T_mono : Monotone T := monotone_nat_of_le_succ fun b => by rw [T_succ]; omega

/-- The toppling sequence of (d), as sites of `ℤ`: the origin, then the blocks one after another. -/
noncomputable def explSeqD (k : ℕ) : ℤ :=
  if k = 0 then 0 else
    if h : ∃ b, k < T (b + 1) then (blk (Nat.find h)).getD (k - T (Nat.find h)) 0 else 0

theorem explSeqD_eq (b i : ℕ) (hi : i < (blk b).length) : explSeqD (T b + i) = (blk b)[i] := by
  have hk : T b + i ≠ 0 := by have := T_ge b; omega
  have hex : ∃ b', T b + i < T (b' + 1) := ⟨b, by rw [T_succ]; omega⟩
  have hfind : Nat.find hex = b := by
    apply le_antisymm
    · exact Nat.find_min' hex (by rw [T_succ]; omega)
    · by_contra hlt
      push Not at hlt
      have h1 := Nat.find_spec hex
      have h2 : T (Nat.find hex + 1) ≤ T b := T_mono (by omega)
      omega
  unfold explSeqD
  rw [if_neg hk, dif_pos hex, hfind, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi]

section Config

/-- The configurations at the starts of the blocks: excess `(st b).1` off the origin, mass `1` at the origin. -/
theorem explD_config_T (b : ℕ) :
    (zd 1).divConfig (diracPlusOne 0 1) (fun n => ExercisesLine.site (explSeqD n)) (T b) = cfg (st b).1 0 := by
  induction b with
  | zero =>
    show (zd 1).divTopple (diracPlusOne 0 1) (ExercisesLine.site (explSeqD 0)) = _
    rw [show explSeqD 0 = 0 from if_pos rfl, dirac_eq_cfg]
    exact origin_sim 0 1 zero_le_one
  | succ b ih =>
    rw [T_succ, config_list _ explSeqD (T b) (blk b) fun i hi => explSeqD_eq b i hi, ih, block_sim]

/-- Right before the toppling of the origin that ends block `b`, the mass at the origin exceeds `3/2` (solution lines
4588-4589). -/
theorem explD_config_before (b : ℕ) :
    3 / 2 < (zd 1).divConfig (diracPlusOne 0 1) (fun n => ExercisesLine.site (explSeqD n))
      (T b + (roundsList (Rb b) 1 (nr (st b).1)).length) 0 := by
  have hs : ∀ i (hi : i < (roundsList (Rb b) 1 (nr (st b).1)).length),
      explSeqD (T b + i) = (roundsList (Rb b) 1 (nr (st b).1))[i] := fun i hi => by
    rw [explSeqD_eq b i (by simp [blk]; omega)]
    simp only [blk]
    exact List.getElem_append_left hi
  rw [config_list _ explSeqD (T b) _ hs, explD_config_T, block_rounds, cfg_origin]
  obtain ⟨hg, hm⟩ := st_good b
  have h1 := hr_add_mass hg (nr (st b).1)
  have h2 := (nr_spec hg hm).1
  linarith

end Config

/-- (d): the toppling sequence is thorough (solution lines 4593-4597): every site `a` lies in the interval of block
`b ≥ |a|`, and the origin is toppled at the end of every block. -/
theorem explD_thorough : IsThorough fun n => ExercisesLine.site (explSeqD n) := by
  intro x
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  set a := x 0 with ha
  set b := N + a.natAbs with hb
  have hab := Int.natAbs_eq a
  have key : a ∈ blk b := by
    unfold blk
    by_cases ha0 : a = 0
    · rw [ha0]
      exact List.mem_append_right _ (List.mem_singleton_self 0)
    · refine List.mem_append_left _ (mem_roundsList _ 1 a ?_ _ ?_)
      · have hR : b + 1 ≤ Rb b := by unfold Rb; omega
        unfold rnd
        rw [List.mem_append, mem_cls, mem_cls]
        omega
      · obtain ⟨-, m, hm1, hm⟩ := nr_spec (st_good b).1 (st_good b).2
        omega
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 key
  refine ⟨T b + i, ?_, ?_⟩
  · show ExercisesLine.site (explSeqD (T b + i)) = x
    rw [explSeqD_eq b i hi, hia]
    exact zs_eta x
  · have := T_ge b
    omega

/-- (d): `σ_k(0)` does not converge (solution lines 4596-4598): it is `1` at the start of each block and above `3/2`
right before the end of each block. -/
theorem explD_not_tendsto :
    ¬ ∃ L : ℝ, Tendsto (fun k => (zd 1).divConfig (diracPlusOne 0 1) (fun n => ExercisesLine.site (explSeqD n)) k 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hT : Tendsto T atTop atTop := tendsto_atTop_mono (fun b => (Nat.le_succ b).trans (T_ge b)) tendsto_id
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 L) := (hL.comp hT).congr fun b => by
    show (zd 1).divConfig _ _ (T b) 0 = 1
    rw [explD_config_T, cfg_origin, add_zero]
  have hL1 : L = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hU : Tendsto (fun b => T b + (roundsList (Rb b) 1 (nr (st b).1)).length) atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_add_right _ _) hT
  have h2 : 3 / 2 ≤ L := ge_of_tendsto' (hL.comp hU) fun b => (explD_config_before b).le
  linarith

end LaplacianGrowth.Explodes
