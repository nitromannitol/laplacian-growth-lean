import LaplacianGrowth.Rotor.MirrorCoupling
import LaplacianGrowth.Rotor.FirstRepeatedEdge
import LaplacianGrowth.Rotor.CircuitBasic

/-!
# Half-cycles, the sides of a mirror, facts on the directed lattices

Moved unchanged from `LaplacianGrowth.Rotor.CycleLemma`, which imports this file. Sections: Steps between neighbours,
and the component of a step; The sides of the mirror `e_v`; Facts on the directed lattices.
-/

namespace LaplacianGrowth

/-- The point of `ℝ^2` of a vertex of `ℤ^2`. -/
def ptR (x : Fin 2 → ℤ) : ℝ × ℝ := ((x 0 : ℝ), (x 1 : ℝ))

namespace HalfCycle

/-- The midpoint vertex `v` of `ℤ^2` of the `i`-th edge (`e_v`). -/
def cen (Λ : HalfCycle) (i : Fin Λ.len) : Fin 2 → ℤ := halfMid (Λ.vtx i) (Λ.vtx (finRotate Λ.len i))

/-- Points of the curve: on the `i`-th edge, at signed distance `s ≤ 1/2` from its midpoint along the direction `(e1, e2)`,
`e1, e2 = ±1`; `e1 = e2` exactly when the edge goes along `(1, 1)`. -/
theorem curve_point (Λ : HalfCycle) {z : ℝ × ℝ} (hz : z ∈ Λ.curve) :
    ∃ (i : Fin Λ.len) (s : ℝ) (e1 e2 : ℤ), |s| ≤ 1 / 2 ∧ (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
      (e1 = e2 ↔ eDiag (Λ.cen i) = true) ∧ z.1 = ((Λ.cen i 0 : ℤ) : ℝ) + s * e1 ∧
        z.2 = ((Λ.cen i 1 : ℤ) : ℝ) + s * e2 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hi
  have hadj := Λ.adj i
  have hdir := halfAdj_dir hadj
  have hc : Λ.cen i = halfMid (Λ.vtx i) (Λ.vtx (finRotate Λ.len i)) := rfl
  obtain ⟨h1, h2, h3, h4⟩ := hadj
  generalize Λ.vtx i = p at *
  generalize Λ.vtx (finRotate Λ.len i) = q at *
  have c1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 h3
  have c2 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 h4
  have hk0 : 2 * (Λ.cen i 0) = p.1 + q.1 + 1 := by
    rw [hc]; simp only [halfMid, Matrix.cons_val_zero]; omega
  have hk1 : 2 * (Λ.cen i 1) = p.2 + q.2 + 1 := by
    rw [hc]; simp [halfMid]; omega
  have r0 : (2 : ℝ) * ((Λ.cen i 0 : ℤ) : ℝ) = p.1 + q.1 + 1 := by exact_mod_cast hk0
  have r1 : (2 : ℝ) * ((Λ.cen i 1 : ℤ) : ℝ) = p.2 + q.2 + 1 := by exact_mod_cast hk1
  obtain rfl : a = 1 - b := by linarith
  refine ⟨i, b - 1 / 2, q.1 - p.1, q.2 - p.2, ?_, by omega, by omega, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · simp only [eDiag, decide_eq_true_eq]
    have : (Λ.cen i 0 + Λ.cen i 1) % 2 = 1 ↔ (p.1 - q.1 = p.2 - q.2) := by
      rw [hc]
      exact hdir.symm
    rw [this]; omega
  · simp only [halfPt, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; linear_combination (-1 / 2 : ℝ) * r0
  · simp only [halfPt, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; push_cast; linear_combination (-1 / 2 : ℝ) * r1

theorem zero_of_int_abs {s : ℝ} (e : ℤ) (he : e = 1 ∨ e = -1) (hs : |s| ≤ 1 / 2) (m : ℤ) (hm : (m : ℝ) = s * e) :
    s = 0 := by
  have hb : |s * (e : ℝ)| ≤ 1 / 2 := by rcases he with rfl | rfl <;> simpa using hs
  rw [abs_le] at hb
  have h1 : m < 1 := by
    have : (m : ℝ) < 1 := by linarith
    exact_mod_cast this
  have h2 : -1 < m := by
    have : (-1 : ℝ) < m := by linarith
    exact_mod_cast this
  have : m = 0 := by omega
  subst this
  rcases he with rfl | rfl <;> simp at hm <;> linarith

/-- A point of the curve with an integer coordinate is the midpoint `e_v` of an edge, `v` a vertex of `ℤ^2`. -/
theorem eq_cen_of_int (Λ : HalfCycle) {z : ℝ × ℝ} (hz : z ∈ Λ.curve) (h : (∃ n : ℤ, z.1 = n) ∨ ∃ n : ℤ, z.2 = n) :
    ∃ i, z = ptR (Λ.cen i) := by
  obtain ⟨i, s, e1, e2, hs, he1, he2, -, hz1, hz2⟩ := Λ.curve_point hz
  have hs0 : s = 0 := by
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact zero_of_int_abs e1 he1 hs (n - Λ.cen i 0) (by push_cast; linarith)
    · exact zero_of_int_abs e2 he2 hs (n - Λ.cen i 1) (by push_cast; linarith)
  refine ⟨i, Prod.ext ?_ ?_⟩
  · simp [ptR, hz1, hs0]
  · simp [ptR, hz2, hs0]

end HalfCycle

/-! ### Steps between neighbours, and the component of a step -/

/-- `a` and `b` are neighbours in `ℤ^2`. -/
def AdjZ (a b : Fin 2 → ℤ) : Prop := |b 0 - a 0| + |b 1 - a 1| = 1

theorem adjZ_cases {a b : Fin 2 → ℤ} (h : AdjZ a b) :
    ((b 0 - a 0 = 1 ∨ b 0 - a 0 = -1) ∧ b 1 = a 1) ∨ ((b 1 - a 1 = 1 ∨ b 1 - a 1 = -1) ∧ b 0 = a 0) := by
  unfold AdjZ at h
  rcases abs_cases (b 0 - a 0) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (b 1 - a 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

theorem AdjZ.symm {a b : Fin 2 → ℤ} (h : AdjZ a b) : AdjZ b a := by
  unfold AdjZ at *
  rw [abs_sub_comm (a 0), abs_sub_comm (a 1)]
  exact h

/-- The point `a + τ (b - a)` of the segment from `a` to `b`. -/
def stepPt (a b : Fin 2 → ℤ) (τ : ℝ) : ℝ × ℝ :=
  ((a 0 : ℝ) + τ * ((b 0 : ℝ) - a 0), (a 1 : ℝ) + τ * ((b 1 : ℝ) - a 1))

theorem stepPt_zero (a b : Fin 2 → ℤ) : stepPt a b 0 = ptR a := by simp [stepPt, ptR]

theorem continuous_stepPt (a b : Fin 2 → ℤ) : Continuous (stepPt a b) := by
  unfold stepPt; fun_prop

namespace HalfCycle

/-- The component of `ℝ² ∖ Λ.curve` of the open unit segment of the step from `a` to `b` (its midpoint). -/
noncomputable def stepComp (Λ : HalfCycle) (a b : Fin 2 → ℤ) : Set (ℝ × ℝ) :=
  connectedComponentIn Λ.curveᶜ (stepPt a b (1 / 2))

theorem stepComp_comm (Λ : HalfCycle) (a b : Fin 2 → ℤ) : Λ.stepComp b a = Λ.stepComp a b := by
  unfold stepComp
  congr 1
  ext <;> simp [stepPt] <;> ring

theorem no_int_between {τ : ℝ} (n : ℤ) (h0 : 0 < τ) (h1 : τ < 1) (h : τ = n) : False := by
  have a1 : (0 : ℝ) < n := h ▸ h0
  have a2 : (n : ℝ) < 1 := h ▸ h1
  have b1 : 0 < n := by exact_mod_cast a1
  have b2 : n < 1 := by exact_mod_cast a2
  omega

/-- The open unit segment of a step misses the curve (`e_v` meets the lines of `ℤ^2` only at `v`). -/
theorem stepPt_notMem (Λ : HalfCycle) {a b : Fin 2 → ℤ} (hab : AdjZ a b) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    stepPt a b τ ∉ Λ.curve := by
  intro hz
  rcases adjZ_cases hab with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · obtain ⟨i, hi⟩ := Λ.eq_cen_of_int hz (Or.inr ⟨a 1, by simp [stepPt, hb]⟩)
    have h := congrArg Prod.fst hi
    simp only [stepPt, ptR] at h
    rcases hd with hd | hd
    · have : ((b 0 : ℤ) : ℝ) - a 0 = 1 := by exact_mod_cast hd
      rw [this] at h
      exact no_int_between (Λ.cen i 0 - a 0) h0 h1 (by push_cast; linarith)
    · have : ((b 0 : ℤ) : ℝ) - a 0 = -1 := by exact_mod_cast hd
      rw [this] at h
      exact no_int_between (a 0 - Λ.cen i 0) h0 h1 (by push_cast; linarith)
  · obtain ⟨i, hi⟩ := Λ.eq_cen_of_int hz (Or.inl ⟨a 0, by simp [stepPt, hb]⟩)
    have h := congrArg Prod.snd hi
    simp only [stepPt, ptR] at h
    rcases hd with hd | hd
    · have : ((b 1 : ℤ) : ℝ) - a 1 = 1 := by exact_mod_cast hd
      rw [this] at h
      exact no_int_between (Λ.cen i 1 - a 1) h0 h1 (by push_cast; linarith)
    · have : ((b 1 : ℤ) : ℝ) - a 1 = -1 := by exact_mod_cast hd
      rw [this] at h
      exact no_int_between (a 1 - Λ.cen i 1) h0 h1 (by push_cast; linarith)

/-- All the points of the open unit segment of a step lie in the component `stepComp`. -/
theorem comp_stepPt (Λ : HalfCycle) {a b : Fin 2 → ℤ} (hab : AdjZ a b) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    connectedComponentIn Λ.curveᶜ (stepPt a b τ) = Λ.stepComp a b := by
  have hS : stepPt a b '' Set.Ioo 0 1 ⊆ Λ.curveᶜ := by
    rintro _ ⟨σ, ⟨hσ0, hσ1⟩, rfl⟩
    exact Λ.stepPt_notMem hab hσ0 hσ1
  have hpre : IsPreconnected (stepPt a b '' Set.Ioo 0 1) :=
    isPreconnected_Ioo.image _ (continuous_stepPt a b).continuousOn
  have hsub := hpre.subset_connectedComponentIn ⟨τ, ⟨h0, h1⟩, rfl⟩ hS
  have hmem : stepPt a b (1 / 2) ∈ connectedComponentIn Λ.curveᶜ (stepPt a b τ) :=
    hsub ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact connectedComponentIn_eq hmem

/-- The component of the start point `a` of a step, if `a` is off the curve, is the component of the step. -/
theorem comp_start (Λ : HalfCycle) {a b : Fin 2 → ℤ} (hab : AdjZ a b) (ha : ptR a ∉ Λ.curve) :
    connectedComponentIn Λ.curveᶜ (ptR a) = Λ.stepComp a b := by
  have hS : stepPt a b '' Set.Ico 0 1 ⊆ Λ.curveᶜ := by
    rintro _ ⟨σ, ⟨hσ0, hσ1⟩, rfl⟩
    rcases hσ0.eq_or_lt with rfl | hσ
    · rw [stepPt_zero]; exact ha
    · exact Λ.stepPt_notMem hab hσ hσ1
  have hpre : IsPreconnected (stepPt a b '' Set.Ico 0 1) :=
    isPreconnected_Ico.image _ (continuous_stepPt a b).continuousOn
  have hsub := hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_lt_one⟩, stepPt_zero a b⟩ hS
  have hmem : stepPt a b (1 / 2) ∈ connectedComponentIn Λ.curveᶜ (ptR a) :=
    hsub ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact connectedComponentIn_eq hmem

theorem comp_end (Λ : HalfCycle) {a b : Fin 2 → ℤ} (hab : AdjZ a b) (hb : ptR b ∉ Λ.curve) :
    connectedComponentIn Λ.curveᶜ (ptR b) = Λ.stepComp a b := by
  rw [← Λ.stepComp_comm]
  exact Λ.comp_start hab.symm hb

end HalfCycle

/-! ### The sides of the mirror `e_v` -/

/-- The side of the line of `e_v` of a direction `d`: `d 0 - d 1` if `e_v` goes along `(1, 1)`, `d 0 + d 1` if along `(1, -1)`. The
four neighbours of `v` are split in two by the sign of this value. -/
def sideZ (v d : Fin 2 → ℤ) : ℤ := if eDiag v = true then d 0 - d 1 else d 0 + d 1

/-- The same value for a vector of `ℝ^2`. -/
def mirrorSideR (v : Fin 2 → ℤ) (p : ℝ × ℝ) : ℝ := if eDiag v = true then p.1 - p.2 else p.1 + p.2

theorem sideZ_unit {v u : Fin 2 → ℤ} (h : AdjZ v u) : sideZ v (u - v) = 1 ∨ sideZ v (u - v) = -1 := by
  unfold sideZ
  simp only [Pi.sub_apply]
  rcases adjZ_cases h with ⟨hd, hb⟩ | ⟨hd, hb⟩ <;> split_ifs <;> omega

theorem adjZ_real {v u : Fin 2 → ℤ} (h : AdjZ v u) : |(u 0 : ℝ) - v 0| ≤ 1 ∧ |(u 1 : ℝ) - v 1| ≤ 1 := by
  have c0 : (u 0 : ℝ) - v 0 = ((u 0 - v 0 : ℤ) : ℝ) := by push_cast; ring
  have c1 : (u 1 : ℝ) - v 1 = ((u 1 - v 1 : ℤ) : ℝ) := by push_cast; ring
  rw [c0, c1]
  rcases adjZ_cases h with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have : u 1 - v 1 = 0 := by omega
    rw [this]; rcases hd with hd | hd <;> rw [hd] <;> norm_num
  · have : u 0 - v 0 = 0 := by omega
    rw [this]; rcases hd with hd | hd <;> rw [hd] <;> norm_num

theorem abs_int_add {m : ℤ} (hm : m ≠ 0) {x : ℝ} (hx : |x| ≤ 1 / 2) : 1 / 2 ≤ |(m : ℝ) + x| := by
  rw [abs_le] at hx
  rcases lt_or_gt_of_ne hm with h | h
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [abs_of_neg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    rw [abs_of_pos (by linarith)]; linarith

namespace HalfCycle

/-- Near the midpoint `v` of an edge the curve is the line of `e_v` alone: a point of the curve within `ℓ∞`-distance `1/2` of `v`
has side value `0` (the other edges are at distance at least `1/2` from `v`). -/
theorem local_line (Λ : HalfCycle) (v : Fin 2 → ℤ) {z : ℝ × ℝ} (hz : z ∈ Λ.curve) (h1 : |z.1 - v 0| < 1 / 2)
    (h2 : |z.2 - v 1| < 1 / 2) : mirrorSideR v (z.1 - v 0, z.2 - v 1) = 0 := by
  obtain ⟨i, s, e1, e2, hs, he1, he2, hee, hz1, hz2⟩ := Λ.curve_point hz
  have hb1 : |s * (e1 : ℝ)| ≤ 1 / 2 := by rcases he1 with rfl | rfl <;> simpa using hs
  have hb2 : |s * (e2 : ℝ)| ≤ 1 / 2 := by rcases he2 with rfl | rfl <;> simpa using hs
  have hc : Λ.cen i = v := by
    rw [DirectedLattice.ext2]
    constructor
    · by_contra hne
      have := abs_int_add (sub_ne_zero.2 hne) hb1
      push_cast at this
      have e : ((Λ.cen i 0 : ℤ) : ℝ) - v 0 + s * e1 = z.1 - v 0 := by rw [hz1]; ring
      rw [e] at this
      linarith
    · by_contra hne
      have := abs_int_add (sub_ne_zero.2 hne) hb2
      push_cast at this
      have e : ((Λ.cen i 1 : ℤ) : ℝ) - v 1 + s * e2 = z.2 - v 1 := by rw [hz2]; ring
      rw [e] at this
      linarith
  subst hc
  unfold mirrorSideR
  split_ifs with hd
  · have := hee.2 hd
    rw [hz1, hz2, this]; ring
  · have hne : e1 ≠ e2 := fun h => hd (hee.1 h)
    have : e2 = -e1 := by rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp_all
    rw [hz1, hz2, this]; push_cast; ring

/-- The two neighbours `u, w` of a vertex `v` on the same side of the line of `e_v` give steps `v → u`, `v → w` in the same
component of `ℝ² ∖ Λ.curve`: a small half-disc at `v` misses the curve. -/
theorem stepComp_germ (Λ : HalfCycle) {v u w : Fin 2 → ℤ} (hu : AdjZ v u) (hw : AdjZ v w)
    (h : sideZ v (u - v) = sideZ v (w - v)) : Λ.stepComp v u = Λ.stepComp v w := by
  have e1 : connectedComponentIn Λ.curveᶜ (stepPt v u (1 / 4)) = Λ.stepComp v u :=
    Λ.comp_stepPt hu (by norm_num) (by norm_num)
  have e2 : connectedComponentIn Λ.curveᶜ (stepPt v w (1 / 4)) = Λ.stepComp v w :=
    Λ.comp_stepPt hw (by norm_num) (by norm_num)
  rw [← e1, ← e2]
  obtain ⟨hu0, hu1⟩ := adjZ_real hu
  obtain ⟨hw0, hw1⟩ := adjZ_real hw
  rw [abs_le] at hu0 hu1 hw0 hw1
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ((sideZ v (u - v) : ℤ) : ℝ) := ⟨_, rfl⟩
  have hS : S = 1 ∨ S = -1 := by
    rcases sideZ_unit hu with h' | h' <;> rw [hSdef, h'] <;> simp
  have hSw : S = ((sideZ v (w - v) : ℤ) : ℝ) := by rw [hSdef, h]
  have hSu : (if eDiag v = true then ((u 0 : ℝ) - v 0) - ((u 1 : ℝ) - v 1) else ((u 0 : ℝ) - v 0) + ((u 1 : ℝ) - v 1)) =
      S := by
    rw [hSdef]; unfold sideZ; split_ifs <;> push_cast <;> simp
  have hSw' : (if eDiag v = true then ((w 0 : ℝ) - v 0) - ((w 1 : ℝ) - v 1) else ((w 0 : ℝ) - v 0) + ((w 1 : ℝ) - v 1)) =
      S := by
    rw [hSw]; unfold sideZ; split_ifs <;> push_cast <;> simp
  have hseg : segment ℝ (stepPt v u (1 / 4)) (stepPt v w (1 / 4)) ⊆ Λ.curveᶜ := by
    rintro q ⟨l1, l2, hl1, hl2, hl, hqe⟩ hq
    have hl2' : l2 = 1 - l1 := by linarith
    subst hl2'
    have hq1 : q.1 - v 0 = l1 / 4 * ((u 0 : ℝ) - v 0) + (1 - l1) / 4 * ((w 0 : ℝ) - v 0) := by
      rw [← hqe]; simp only [stepPt, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    have hq2 : q.2 - v 1 = l1 / 4 * ((u 1 : ℝ) - v 1) + (1 - l1) / 4 * ((w 1 : ℝ) - v 1) := by
      rw [← hqe]; simp only [stepPt, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    have hl1' : l1 ≤ 1 := by linarith
    have key := Λ.local_line v hq
      (by
        rw [hq1, abs_lt]; constructor <;> nlinarith)
      (by
        rw [hq2, abs_lt]; constructor <;> nlinarith)
    unfold mirrorSideR at key
    simp only [] at key
    rw [hq1, hq2] at key
    by_cases hd : eDiag v = true
    · simp only [hd, if_true] at key hSu hSw'
      have : S / 4 = 0 := by linear_combination key - (l1 / 4) * hSu - ((1 - l1) / 4) * hSw'
      rcases hS with hS | hS <;> linarith
    · simp only [hd, Bool.false_eq_true, if_false] at key hSu hSw'
      have : S / 4 = 0 := by linear_combination key - (l1 / 4) * hSu - ((1 - l1) / 4) * hSw'
      rcases hS with hS | hS <;> linarith
  have hpre : IsPreconnected (segment ℝ (stepPt v u (1 / 4)) (stepPt v w (1 / 4))) :=
    (convex_segment _ _).isPreconnected
  have hmem := hpre.subset_connectedComponentIn (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
  exact connectedComponentIn_eq hmem

end HalfCycle

/-! ### Facts on the directed lattices -/

set_option linter.unusedSimpArgs false

namespace DirectedLattice

open Relation

local macro "fin_omega" : tactic =>
  `(tactic| ((try split_ifs) <;> (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *) <;> omega))

theorem head_adjZ (L : DirectedLattice) (v : Fin 2 → ℤ) (i : Fin 2) : AdjZ v (L.digraph.head v i) := by
  unfold AdjZ
  cases L <;> fin_cases i <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> split_ifs <;> simp

/-- The two in-edges of a vertex `v` of the lattice come from the two sides of the line of `e_v` (`chapter-rotor-basic.tex` line
1452-1453: "the two incoming edges to `v` are on opposite sides of the mirror"). -/
theorem in_side_ne (L : DirectedLattice) {u1 u2 v : Fin 2 → ℤ} {i1 i2 : Fin 2} (h1 : L.digraph.head u1 i1 = v)
    (h2 : L.digraph.head u2 i2 = v) (hne : u1 ≠ u2) : sideZ v (u1 - v) ≠ sideZ v (u2 - v) := by
  subst h1
  have e0 := congrFun h2 0
  have e1 := congrFun h2 1
  have hne' : u1 0 ≠ u2 0 ∨ u1 1 ≠ u2 1 := by
    by_contra hc; push Not at hc; exact hne ((ext2 _ _).2 hc)
  clear hne h2
  cases L <;> fin_cases i1 <;> fin_cases i2 <;>
    simp [digraph, sideZ, eDiag, Matrix.vecHead, Matrix.vecTail] at e0 e1 ⊢ <;> split_ifs at e0 e1 ⊢ <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *) <;> omega

/-- The mirror keeps the walker on the side of the line of `e_v` from which it came (`chapter-rotor-basic.tex` lines 1450-1451). -/
theorem sideZ_reflect (v δ : Fin 2 → ℤ) : sideZ v (-δ) = sideZ v (reflectAlong (eDiag v) δ) := by
  unfold sideZ reflectAlong
  cases hd : eDiag v <;> simp [hd] <;> ring

theorem adj_iff (L : DirectedLattice) (a b : Fin 2 → ℤ) : L.digraph.Adj a b ↔ ∃ i : Fin 2, L.digraph.head a i = b := Iff.rfl

local macro "fin_omega" : tactic =>
  `(tactic| (fin_omega))

local macro "adj_tac" : tactic =>
  `(tactic| (rw [adj_iff]
             first
             | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega)
             | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega)))

theorem man_E (v : Fin 2 → ℤ) : manhattan.digraph.Reaches v (v + ![1, 0]) := by
  by_cases hy : v 1 % 2 = 0
  · exact ReflTransGen.single (by adj_tac)
  · by_cases hx : v 0 % 2 = 0
    · exact ReflTransGen.head (b := v + ![0, -1]) (by adj_tac)
        (ReflTransGen.head (b := v + ![1, -1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
    · exact ReflTransGen.head (b := v + ![0, 1]) (by adj_tac)
        (ReflTransGen.head (b := v + ![1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))

theorem man_W (v : Fin 2 → ℤ) : manhattan.digraph.Reaches v (v + ![-1, 0]) := by
  by_cases hy : v 1 % 2 = 0
  · by_cases hx : v 0 % 2 = 0
    · exact ReflTransGen.head (b := v + ![0, -1]) (by adj_tac)
        (ReflTransGen.head (b := v + ![-1, -1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
    · exact ReflTransGen.head (b := v + ![0, 1]) (by adj_tac)
        (ReflTransGen.head (b := v + ![-1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
  · exact ReflTransGen.single (by adj_tac)

theorem man_N (v : Fin 2 → ℤ) : manhattan.digraph.Reaches v (v + ![0, 1]) := by
  by_cases hx : v 0 % 2 = 0
  · by_cases hy : v 1 % 2 = 0
    · exact ReflTransGen.head (b := v + ![1, 0]) (by adj_tac)
        (ReflTransGen.head (b := v + ![1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
    · exact ReflTransGen.head (b := v + ![-1, 0]) (by adj_tac)
        (ReflTransGen.head (b := v + ![-1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
  · exact ReflTransGen.single (by adj_tac)

theorem man_S (v : Fin 2 → ℤ) : manhattan.digraph.Reaches v (v + ![0, -1]) := by
  by_cases hx : v 0 % 2 = 0
  · exact ReflTransGen.single (by adj_tac)
  · by_cases hy : v 1 % 2 = 0
    · exact ReflTransGen.head (b := v + ![1, 0]) (by adj_tac)
        (ReflTransGen.head (b := v + ![1, -1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
    · exact ReflTransGen.head (b := v + ![-1, 0]) (by adj_tac)
        (ReflTransGen.head (b := v + ![-1, -1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))

theorem f_E (v : Fin 2 → ℤ) : fLattice.digraph.Reaches v (v + ![1, 0]) := by
  by_cases h : (v 0 + v 1) % 2 = 0
  · exact ReflTransGen.head (b := v + ![0, 1]) (by adj_tac)
      (ReflTransGen.head (b := v + ![1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
  · exact ReflTransGen.single (by adj_tac)

theorem f_W (v : Fin 2 → ℤ) : fLattice.digraph.Reaches v (v + ![-1, 0]) := by
  by_cases h : (v 0 + v 1) % 2 = 0
  · exact ReflTransGen.head (b := v + ![0, 1]) (by adj_tac)
      (ReflTransGen.head (b := v + ![-1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))
  · exact ReflTransGen.single (by adj_tac)

theorem f_N (v : Fin 2 → ℤ) : fLattice.digraph.Reaches v (v + ![0, 1]) := by
  by_cases h : (v 0 + v 1) % 2 = 0
  · exact ReflTransGen.single (by adj_tac)
  · exact ReflTransGen.head (b := v + ![1, 0]) (by adj_tac)
      (ReflTransGen.head (b := v + ![1, 1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))

theorem f_S (v : Fin 2 → ℤ) : fLattice.digraph.Reaches v (v + ![0, -1]) := by
  by_cases h : (v 0 + v 1) % 2 = 0
  · exact ReflTransGen.single (by adj_tac)
  · exact ReflTransGen.head (b := v + ![1, 0]) (by adj_tac)
      (ReflTransGen.head (b := v + ![1, -1]) (by adj_tac) (ReflTransGen.single (by adj_tac)))

theorem reaches_nsmul (G : Digraph (Fin 2 → ℤ)) (d : Fin 2 → ℤ) (h : ∀ v, G.Reaches v (v + d)) (n : ℕ) (v : Fin 2 → ℤ) :
    G.Reaches v (v + n • d) := by
  induction n with
  | zero => rw [zero_smul, add_zero]; exact ReflTransGen.refl
  | succ n ih =>
    have := (ih).trans (h (v + n • d))
    rwa [add_assoc, ← succ_nsmul] at this

theorem isStronglyConnected_of_units (G : Digraph (Fin 2 → ℤ)) (hE : ∀ v, G.Reaches v (v + ![1, 0]))
    (hW : ∀ v, G.Reaches v (v + ![-1, 0])) (hN : ∀ v, G.Reaches v (v + ![0, 1])) (hS : ∀ v, G.Reaches v (v + ![0, -1])) :
    G.IsStronglyConnected := by
  have hx : ∀ (k : ℤ) v, G.Reaches v (v + ![k, 0]) := by
    intro k v
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · have := reaches_nsmul G _ hE n v
      convert this using 2; ext j; fin_cases j <;> simp
    · have := reaches_nsmul G _ hW n v
      convert this using 2; ext j; fin_cases j <;> simp
  have hy : ∀ (k : ℤ) v, G.Reaches v (v + ![0, k]) := by
    intro k v
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · have := reaches_nsmul G _ hN n v
      convert this using 2; ext j; fin_cases j <;> simp
    · have := reaches_nsmul G _ hS n v
      convert this using 2; ext j; fin_cases j <;> simp
  intro v w
  have := (hx (w 0 - v 0) v).trans (hy (w 1 - v 1) _)
  have h2 : v + ![w 0 - v 0, 0] + ![0, w 1 - v 1] = w := by
    ext j; fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]
  rw [h2] at this
  exact this

theorem inNbr_exists (L : DirectedLattice) (v : Fin 2 → ℤ) (i : Fin 2) : ∃ u, L.digraph.head u i = v := by
  cases L <;> fin_cases i
  · exact ⟨v - ![if v 1 % 2 = 0 then 1 else -1, 0], by
      funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨v - ![0, if v 0 % 2 = 0 then -1 else 1], by
      funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail]⟩
  · by_cases h : (v 0 + v 1) % 2 = 0
    · exact ⟨v - ![1, 0], by
        funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega⟩
    · exact ⟨v - ![0, 1], by
        funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega⟩
  · by_cases h : (v 0 + v 1) % 2 = 0
    · exact ⟨v + ![1, 0], by
        funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega⟩
    · exact ⟨v + ![0, 1], by
        funext j; fin_cases j <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] <;> fin_omega⟩

theorem head_inj (L : DirectedLattice) {u u' : Fin 2 → ℤ} {i : Fin 2} (h : L.digraph.head u i = L.digraph.head u' i) :
    u = u' := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  rw [ext2]
  cases L <;> fin_cases i <;> simp [digraph, Matrix.vecHead, Matrix.vecTail] at e0 e1 <;> split_ifs at e0 e1 <;>
    (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at *) <;> omega

theorem isEulerianLF (L : DirectedLattice) : L.digraph.IsEulerianLF := by
  refine ⟨?_, fun v => ?_⟩
  · cases L
    · exact isStronglyConnected_of_units _ man_E man_W man_N man_S
    · exact isStronglyConnected_of_units _ f_E f_W f_N f_S
  · let f : {p : (u : Fin 2 → ℤ) × Fin (L.digraph.deg u) // L.digraph.head p.1 p.2 = v} → Fin 2 := fun p => p.1.2
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, i⟩, hp⟩ ⟨⟨u', j⟩, hq⟩ (hij : i = j)
        subst hij
        have : u = u' := L.head_inj (hp.trans hq.symm)
        subst this
        rfl
      · intro i
        obtain ⟨u, hu⟩ := L.inNbr_exists v i
        exact ⟨⟨⟨u, i⟩, hu⟩, rfl⟩
    rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
end DirectedLattice

end LaplacianGrowth
