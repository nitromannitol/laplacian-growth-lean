import LaplacianGrowth.Rotor.SquareCyclesLaws

open MeasureTheory ProbabilityTheory Filter

namespace LaplacianGrowth.SquareCycles

/-! ### Part F: bits, edges, cycles -/

section Bits

open Percolation SquareTrap

/-- A bit: the vertex it belongs to, whether its direction is vertical, whether it is positive (north, east). -/
abbrev Bit : Type := (Vtx × Bool) × Bool

/-- The direction of a bit: north, east, south, west. -/
def dirIdx (vert pos : Bool) : Fin 4 := if vert then (if pos then 0 else 2) else (if pos then 1 else 3)

/-- The head of the oriented edge of a bit. -/
def headV (b : Bit) : Vtx := toV (ofV b.1.1 + dir (dirIdx b.1.2 b.2))

/-- The bit of the oriented edge from `u` to `v`. -/
def bitOf (u v : Vtx) : Bit := ((u, decide (u.1 = v.1)), decide (0 < (v.1 - u.1) + (v.2 - u.2)))

theorem headV_bitOf {u v : Vtx} (h : VAdj u v) : headV (bitOf u v) = v := by
  obtain ⟨a, w⟩ := u
  obtain ⟨a', w'⟩ := v
  unfold VAdj at h
  dsimp only at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · subst h1; subst h2
    simp [headV, bitOf, dirIdx, dir, toV, ofV]
  · subst h1; subst h2
    simp [headV, bitOf, dirIdx, dir, toV, ofV]
  · subst h1; subst h2
    simp [headV, bitOf, dirIdx, dir, toV, ofV]
  · subst h1; subst h2
    simp [headV, bitOf, dirIdx, dir, toV, ofV]

/-- The pairing of the bits by their edge: the two orientations of an edge. -/
def e1 : Bit ≃ Edge × Bool where
  toFun b := (((if b.2 then b.1.1 else (b.1.1.1 - (if b.1.2 then 0 else 1), b.1.1.2 - (if b.1.2 then 1 else 0))),
    !b.1.2), b.2)
  invFun q := (((if q.2 then q.1.1 else (q.1.1.1 + (if q.1.2 then 1 else 0), q.1.1.2 + (if q.1.2 then 0 else 1))),
    !q.1.2), q.2)
  left_inv := by
    rintro ⟨⟨⟨a, w⟩, vert⟩, pos⟩
    cases vert <;> cases pos <;> simp
  right_inv := by
    rintro ⟨⟨⟨a, w⟩, h⟩, s⟩
    cases h <;> cases s <;> simp

theorem e1_edge (b : Bit) : (e1 b).1 = edgeOf b.1.1 (headV b) := by
  obtain ⟨⟨⟨a, w⟩, vert⟩, pos⟩ := b
  cases vert <;> cases pos <;>
    simp [e1, headV, edgeOf, dirIdx, dir, toV, ofV] <;> omega

/-- The bit of the direction `(vert, pos)` at a vertex with rotor `r`: the out-edge is in position `1` or `4`. -/
def siteBit (r : Fin 4) (vert pos : Bool) : Bool :=
  decide (posOf r (dirIdx vert pos) = 1 ∨ posOf r (dirIdx vert pos) = 4)

/-- With the rotor of the Gray code of two fair bits, the position-1/4 bits are the complementary pairs. -/
theorem siteBit_hSite (f : Bool → Bool) (vert pos : Bool) : siteBit (hSite f) vert pos = xor (f vert) pos := by
  revert f vert pos; decide

/-- The bit configuration of a rotor configuration (`ρ' u` is the rotor at the vertex `u`). -/
def Φ' (ρ' : Vtx → Fin 4) (b : Bit) : Bool := siteBit (ρ' b.1.1) b.1.2 b.2

theorem measurableSet_EvC' {P : Type*} [Countable P] [DecidableEq P] (𝒞 : Set (Finset (P × Bool))) :
    MeasurableSet {κ : P → St | EvC' 𝒞 κ} := by
  have : {κ : P → St | EvC' 𝒞 κ} = ⋃ c ∈ 𝒞, ⋂ i ∈ c, {κ | κ i.1 i.2 = true} := by
    ext κ; simp [EvC']
  rw [this]
  refine MeasurableSet.biUnion (Set.to_countable 𝒞) fun c _ => Finset.measurableSet_biInter c fun i _ => ?_
  have hm : Measurable (fun κ : P → St => κ i.1 i.2) :=
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  exact hm (measurableSet_singleton true)

/-- Step 1 of the book, the two replacements (`chapter-rotor-basic.tex` lines 2023-2046), as an inequality between laws: the probability that some
cylinder of bits has all its bits open in critical percolation (each open bond oriented both ways) is at most the probability that
it has all its bits retained by the position-1/4 edges of uniform rotors, whenever each cylinder uses at most one bit of each edge
and at most one bit of each pair of opposite directions at a vertex. -/
theorem prob_bound (𝒞 : Set (Finset Bit)) (h2 : ∀ c ∈ 𝒞, Transv c)
    (h1 : ∀ c ∈ 𝒞, ∀ i ∈ c, ∀ j ∈ c, (e1 i).1 = (e1 j).1 → i = j) :
    Percolation.percLaw (1 / 2) {ω | ∃ c ∈ 𝒞, ∀ i ∈ c, ω (e1 i).1 = true} ≤
      Measure.infinitePi (fun _ : Vtx => uniformLaw 4) {ρ' | ∃ c ∈ 𝒞, ∀ i ∈ c, Φ' ρ' i = true} := by
  classical
  set 𝒞₁ : Set (Finset (Edge × Bool)) := (fun c => c.image e1) '' 𝒞 with h𝒞₁
  have T1 : ∀ c ∈ 𝒞₁, Transv c := by
    rintro _ ⟨c, hc, rfl⟩ i' hi' j' hj' hij
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    exact congrArg e1 (h1 c hc i hi j hj hij)
  -- identical bits
  have A : Percolation.percLaw (1 / 2) {ω | ∃ c ∈ 𝒞, ∀ i ∈ c, ω (e1 i).1 = true} ≤
      Measure.infinitePi (fun _ : Edge => τId) {κ | EvC' 𝒞₁ κ} := by
    rw [← id_law]
    have hdup : Measurable (fun (ω : Edge → Bool) (p : Edge) => fun _ : Bool => ω p) :=
      measurable_pi_lambda _ fun p => (Measurable.of_discrete (f := fun b : Bool => fun _ : Bool => b)).comp (measurable_pi_apply p)
    refine le_trans (measure_mono ?_) (Measure.le_map_apply hdup.aemeasurable _)
    rintro ω ⟨c, hc, hω⟩
    exact ⟨c.image e1, ⟨c, hc, rfl⟩, fun i' hi' => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
      exact hω i hi⟩
  have B := (chain 𝒞₁ T1).1
  -- independent bits
  have hm1 : MeasurableSet {β : Bit → Bool | ∃ c ∈ 𝒞, ∀ i ∈ c, β i = true} := by
    have : {β : Bit → Bool | ∃ c ∈ 𝒞, ∀ i ∈ c, β i = true} = ⋃ c ∈ 𝒞, ⋂ i ∈ c, {β | β i = true} := by
      ext β; simp
    rw [this]
    refine MeasurableSet.biUnion (Set.to_countable 𝒞) fun c _ => Finset.measurableSet_biInter c fun i _ => ?_
    have hm : Measurable (fun β : Bit → Bool => β i) := measurable_pi_apply i
    exact hm (measurableSet_singleton true)
  have C1 : Measure.infinitePi (fun _ : Edge => τInd) {κ | EvC' 𝒞₁ κ} =
      Measure.infinitePi (fun _ : Bit => bernoulliLaw (1 / 2)) {β | ∃ c ∈ 𝒞, ∀ i ∈ c, β i = true} := by
    rw [← ind_law e1, Measure.map_apply (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)
      (measurableSet_EvC' 𝒞₁)]
    congr 1
    ext β
    simp only [Set.mem_preimage, Set.mem_setOf_eq, EvC', h𝒞₁, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
      exact ⟨c, hc, fun i hi => by simpa using h (e1 i) (Finset.mem_image_of_mem _ hi)⟩
    · rintro ⟨c, hc, h⟩
      refine ⟨_, ⟨c, hc, rfl⟩, fun i' hi' => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
      simpa using h i hi
  have C2 : Measure.infinitePi (fun _ : Vtx × Bool => τInd) {κ | EvC' 𝒞 κ} =
      Measure.infinitePi (fun _ : Bit => bernoulliLaw (1 / 2)) {β | ∃ c ∈ 𝒞, ∀ i ∈ c, β i = true} := by
    rw [← ind_law (Equiv.refl Bit), Measure.map_apply (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)
      (measurableSet_EvC' 𝒞)]
    rfl
  have D := (chain 𝒞 h2).2
  -- complementary bits
  have hxor : Measurable (fun (ω : Vtx × Bool → Bool) (p : Vtx × Bool) => fun s : Bool => xor (ω p) s) :=
    measurable_pi_lambda _ fun p => (Measurable.of_discrete (f := fun b : Bool => fun s : Bool => xor b s)).comp (measurable_pi_apply p)
  rw [← comp_law, Measure.map_apply hxor (measurableSet_EvC' 𝒞)] at D
  refine A.trans (B.trans ?_)
  rw [C1]; rw [← C2]
  refine D.trans ?_
  rw [← rotor_law]
  have hθ : Measurable (fun (ω : Vtx × Bool → Bool) (u : Vtx) => hSite (fun s => ω (u, s))) :=
    measurable_pi_lambda _ fun u => (Measurable.of_discrete (f := fun g : Bool → Bool => hSite g)).comp
      (measurable_pi_lambda _ fun s => measurable_pi_apply (u, s))
  refine le_trans (le_of_eq ?_) (Measure.le_map_apply hθ.aemeasurable _)
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq, EvC', Φ', siteBit_hSite]

end Bits

/-! ### Part G: cycles, reversal and orientation -/

section Cycles

open Percolation SquareTrap

theorem finRotate_rev_rot {n : ℕ} (k : Fin n) : finRotate n (Fin.rev (finRotate n k)) = Fin.rev k := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    have hk := k.isLt
    apply Fin.ext
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

/-- The reversed cycle. -/
def revC (C : LatCycle) : LatCycle where
  len := C.len
  vtx k := C.vtx (Fin.rev k)
  three_le := C.three_le
  injective := C.injective.comp Fin.rev_injective
  adj k := by
    have h := C.adj (Fin.rev (finRotate C.len k))
    rw [finRotate_rev_rot] at h
    exact vadj_symm h

theorem revC_se (C : LatCycle) (k : Fin C.len) : (revC C).se k = C.se (Fin.rev (finRotate C.len k)) := by
  unfold LatCycle.se
  show edgeOf (C.vtx (Fin.rev k)) (C.vtx (Fin.rev (finRotate C.len k))) = _
  have h := C.adj (Fin.rev (finRotate C.len k))
  rw [finRotate_rev_rot] at h
  rw [← Percolation.edgeOf_comm h, finRotate_rev_rot]

theorem inn_revC (C : LatCycle) (a w : ℤ) : (revC C).inn a w = C.inn a w := by
  unfold LatCycle.inn
  have := Equiv.sum_comp ((finRotate C.len).trans (Fin.revPerm))
    (fun j : Fin C.len => if ((C.se j).2 = true ∧ (C.se j).1.1 = a ∧ w < (C.se j).1.2) then (1 : ZMod 2) else 0)
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [revC_se, Equiv.trans_apply, Fin.revPerm_apply]

theorem sqc_revC (C : LatCycle) (x : Fin 2 → ℤ) (d : Fin 4) : sqc (revC C) x d = sqc C x d := by
  simp only [sqc, inn_revC]

theorem curve_revC_subset (C : LatCycle) : (revC C).curve ⊆ C.curve := by
  intro z hz
  unfold LatCycle.curve at hz ⊢
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
  refine Set.mem_iUnion.2 ⟨Fin.rev (finRotate C.len k), ?_⟩
  rw [finRotate_rev_rot]
  rw [segment_symm]
  exact hk

theorem isOpenFor_revC {C : LatCycle} {ω : Config} (h : C.IsOpenFor ω) : (revC C).IsOpenFor ω := by
  intro k
  have this : ω (C.se (Fin.rev (finRotate C.len k))) = true := h _
  rw [← revC_se] at this
  exact this

/-- The cycle is clockwise: the square on the right of one of its steps has the colour `1` (the field `cw` of `SquareTrap.IsTrap`). -/
def CW (C : LatCycle) : Prop :=
  ∃ i : Fin C.len, ∃ d : Fin 4, squareClockwise.head (ofV (C.vtx i)) d = ofV (C.vtx (finRotate C.len i)) ∧
    sqc C (ofV (C.vtx i)) d = 1

theorem exists_dir_of_vadj {p q : Vtx} (h : VAdj p q) : ∃ d : Fin 4, ofV q = ofV p + dir d := by
  obtain ⟨a, w⟩ := p
  obtain ⟨a', w'⟩ := q
  unfold VAdj at h
  dsimp only at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · refine ⟨1, ?_⟩; subst h1; subst h2; funext i; fin_cases i <;> simp [ofV, dir]
  · refine ⟨3, ?_⟩; subst h1; subst h2; funext i; fin_cases i <;> simp [ofV, dir]
  · refine ⟨0, ?_⟩; subst h1; subst h2; funext i; fin_cases i <;> simp [ofV, dir]
  · refine ⟨2, ?_⟩; subst h1; subst h2; funext i; fin_cases i <;> simp [ofV, dir]

/-- One of the two orientations of a cycle is clockwise (FILL: the book does not state this; the colours on the two sides of a
cycle edge differ, `sqc_flip`). -/
theorem cw_or_rev (C : LatCycle) : CW C ∨ CW (revC C) := by
  have hpos : 0 < C.len := by have := C.three_le; omega
  let i0 : Fin C.len := ⟨0, hpos⟩
  obtain ⟨d, hd⟩ := exists_dir_of_vadj (C.adj i0)
  by_cases h : sqc C (ofV (C.vtx i0)) d = 1
  · left; exact ⟨i0, d, by rw [head_eq]; exact hd.symm, h⟩
  · right
    have hs : sqc C (ofV (C.vtx i0)) (d - 1) + sqc C (ofV (C.vtx i0)) d = 1 := by
      rw [sqc_flip]
      have : edgeOf (toV (ofV (C.vtx i0))) (toV (ofV (C.vtx i0) + dir d)) = C.se i0 := by
        rw [← hd]; simp [LatCycle.se]
      rw [this]; exact mcnt_se C i0
    have h0 : sqc C (ofV (C.vtx i0)) d = 0 := by
      revert h; generalize sqc C (ofV (C.vtx i0)) d = t; revert t; decide
    have h1 : sqc C (ofV (C.vtx i0)) (d - 1) = 1 := by rw [h0, add_zero] at hs; exact hs
    refine ⟨Fin.rev (finRotate C.len i0), (d + 2 : Fin 4), ?_, ?_⟩
    · show squareClockwise.head (ofV (C.vtx (Fin.rev (Fin.rev (finRotate C.len i0))))) (d + 2 : Fin 4) =
        ofV (C.vtx (Fin.rev (finRotate C.len (Fin.rev (finRotate C.len i0)))))
      rw [Fin.rev_rev, finRotate_rev_rot, Fin.rev_rev]
      exact head_back (x := ofV (C.vtx i0)) (y := ofV (C.vtx (finRotate C.len i0))) (e := d) (by rw [head_eq]; exact hd.symm)
    · rw [sqc_revC]
      show sqc C (ofV (C.vtx (Fin.rev (Fin.rev (finRotate C.len i0))))) (d + 2 : Fin 4) = 1
      rw [Fin.rev_rev, hd]
      have := sqc_shift C (ofV (C.vtx i0) + dir d) (d + 2)
      rw [dir_add_two, add_neg_cancel_right] at this
      rw [← this]
      have e : ∀ d : Fin 4, d + 2 + 1 = d - 1 := by decide
      rw [e d]; exact h1

/-- The percolation input of Step 1 (`chapter-rotor-basic.tex` at 65beea4, lines 2018-2021: "Let `δ > 0` be the constant of `t.layer`, which
does not depend on `j`"): for every `ℓ ≥ 1`, with probability at least `δ`, there is an open simple cycle of `ℤ²` in the shell
`ℓ < |u| + |v| < 3ℓ` (the image of the annulus under the affine map of lines 2006-2013) with odd ray parity at the origin. It is taken from
Steps 7 and 8 of the solution of `x.percolation-annulus-cycle`, which prove `t.layer` (`Percolation.latticeLayer_odd_all`), in the form
"odd ray parity at the origin" in place of the conclusion "surrounds the origin" of `t.layer`: Step 2 uses the inside of the cycle, and the
library has the passage from parity to "surrounds" (`LatCycle.surrounds_of_odd`) but not the converse. The exchange of open and closed bonds is the identity in the encoding of the statement of `t.layer`
(closed bonds are the `true` bits of a fair configuration).

DIFFERENCE OF FORM (E-067): the cycle of `t.layer` at line 2018-2021 is taken from the printed proof of `t.layer` (Steps 7-8, `latticeLayer_odd_all`), whose cycles have odd ray parity at the origin (line 5273). -/
theorem layer_odd : ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ENNReal.ofReal δ ≤ percLaw (1 / 2)
    {ω | ∃ C : LatCycle, C.IsOpenFor ω ∧ C.inn 0 0 = 1 ∧
      ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  obtain ⟨δ, hδ, h⟩ := latticeLayer_odd_all
  exact ⟨δ, hδ, fun ℓ hℓ => (h ℓ hℓ).trans (measure_mono fun ω ⟨C, h1, _, h3, h4⟩ => ⟨C, h1, h3, h4⟩)⟩

/-- A cycle of the annulus `ℓ < |u| + |v| < 3ℓ`, with odd ray parity at the origin, traversed clockwise. -/
def Good (ℓ : ℕ) (C : LatCycle) : Prop :=
  C.inn 0 0 = 1 ∧ (∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ) ∧ CW C

/-- The bits of the oriented edges of a cycle. -/
def cyc (C : LatCycle) : Finset Bit :=
  Finset.univ.image fun i => bitOf (C.vtx i) (C.vtx (finRotate C.len i))

theorem mem_cyc {C : LatCycle} {b : Bit} : b ∈ cyc C ↔ ∃ i, bitOf (C.vtx i) (C.vtx (finRotate C.len i)) = b := by
  simp [cyc]

theorem cyc_transv (C : LatCycle) : Transv (cyc C) := by
  intro i hi j hj hij
  obtain ⟨a, rfl⟩ := mem_cyc.1 hi
  obtain ⟨b, rfl⟩ := mem_cyc.1 hj
  have h : C.vtx a = C.vtx b := congrArg (fun q => q.1) hij
  rw [C.injective h]

theorem cyc_edge_inj (C : LatCycle) : ∀ i ∈ cyc C, ∀ j ∈ cyc C, (e1 i).1 = (e1 j).1 → i = j := by
  intro i hi j hj hij
  obtain ⟨a, rfl⟩ := mem_cyc.1 hi
  obtain ⟨b, rfl⟩ := mem_cyc.1 hj
  rw [e1_edge, e1_edge, headV_bitOf (C.adj a), headV_bitOf (C.adj b)] at hij
  have : C.se a = C.se b := hij
  rw [se_inj C this]

theorem exists_good {ℓ : ℕ} {ω : Config} {C : LatCycle} (hC : C.IsOpenFor ω) (h0 : C.inn 0 0 = 1)
    (hs : ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ) :
    ∃ C' : LatCycle, Good ℓ C' ∧ C'.IsOpenFor ω := by
  rcases cw_or_rev C with h | h
  · exact ⟨C, ⟨h0, hs, h⟩, hC⟩
  · exact ⟨revC C, ⟨by rw [inn_revC]; exact h0, fun z hz => hs z (curve_revC_subset C hz), h⟩, isOpenFor_revC hC⟩

/-- The cylinders of bits of the good cycles of the annulus of scale `ℓ`. -/
def Fam (ℓ : ℕ) : Set (Finset Bit) := {c | ∃ C : LatCycle, Good ℓ C ∧ c = cyc C}

/-- The event of the rotors that some good cycle has all its bits retained. -/
def Yev (ℓ : ℕ) : Set (Vtx → Fin 4) := {ρ' | ∃ c ∈ Fam ℓ, ∀ i ∈ c, Φ' ρ' i = true}

theorem percolation_le (ℓ : ℕ) :
    percLaw (1 / 2) {ω | ∃ C : LatCycle, C.IsOpenFor ω ∧ C.inn 0 0 = 1 ∧
      ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} ≤
    Measure.infinitePi (fun _ : Vtx => uniformLaw 4) (Yev ℓ) := by
  refine le_trans (measure_mono ?_) (prob_bound (Fam ℓ)
    (by rintro _ ⟨C, -, rfl⟩; exact cyc_transv C) (by rintro _ ⟨C, -, rfl⟩; exact cyc_edge_inj C))
  rintro ω ⟨C, hC, h0, hs⟩
  obtain ⟨C', hg, ho⟩ := exists_good hC h0 hs
  refine ⟨cyc C', ⟨C', hg, rfl⟩, fun i hi => ?_⟩
  obtain ⟨a, rfl⟩ := mem_cyc.1 hi
  rw [e1_edge, headV_bitOf (C'.adj a)]
  exact ho a

end Cycles

/-! ### Part H: independence over the disjoint annuli, Borel-Cantelli, the rotors of `squareClockwise` -/

section Final

open Percolation SquareTrap Filter

/-- The vertices whose point `(a - 1/2, w)` lies in the annulus `ℓ < |u| + |v| < 3ℓ`. -/
def Tset (ℓ : ℝ) : Set Vtx := {u | ℓ < |(u.1 : ℝ) - 1 / 2| + |(u.2 : ℝ)| ∧ |(u.1 : ℝ) - 1 / 2| + |(u.2 : ℝ)| < 3 * ℓ}

theorem vtx_mem_Tset {ℓ : ℕ} {C : LatCycle} (h : Good ℓ C) (i : Fin C.len) : C.vtx i ∈ Tset ℓ := by
  have hz : LatCycle.pt (C.vtx i) ∈ C.curve := Set.mem_iUnion.2 ⟨i, left_mem_segment ℝ _ _⟩
  simpa [LatCycle.pt, Tset] using h.2.1 _ hz

/-- The σ-algebra of the rotors generated by the vertices of `S`. -/
abbrev Msig (S : Set Vtx) : MeasurableSpace (Vtx → Fin 4) :=
  ⨆ v ∈ S, MeasurableSpace.comap (fun ρ : Vtx → Fin 4 => ρ v) inferInstance

theorem Msig_mono {S S' : Set Vtx} (h : S ⊆ S') : Msig S ≤ Msig S' :=
  iSup₂_le fun v hv => le_iSup₂ (f := fun v (_ : v ∈ S') =>
    MeasurableSpace.comap (fun ρ : Vtx → Fin 4 => ρ v) inferInstance) v (h hv)

theorem Msig_le (S : Set Vtx) : Msig S ≤ (inferInstance : MeasurableSpace (Vtx → Fin 4)) :=
  iSup₂_le fun v _ => (measurable_pi_apply v).comap_le

/-- Uniform rotors on `ℤ²`, indexed by `Vtx`. -/
noncomputable abbrev Rlaw : Measure (Vtx → Fin 4) := Measure.infinitePi fun _ : Vtx => uniformLaw 4

instance : IsProbabilityMeasure (uniformLaw 4) := uniformLaw_isProb 4 (by norm_num)

theorem iIndep_coords :
    iIndep (fun v : Vtx => MeasurableSpace.comap (fun ρ : Vtx → Fin 4 => ρ v) inferInstance) Rlaw := by
  have := iIndepFun_infinitePi (P := fun _ : Vtx => uniformLaw 4) (X := fun _ (k : Fin 4) => k)
    (fun _ => measurable_id)
  exact (iIndepFun_iff_iIndep _ _ _).1 this

theorem iIndepSet_of_disjoint {ι : Type*} (E : ι → Set (Vtx → Fin 4)) (T : ι → Set Vtx)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hE : ∀ j, MeasurableSet[Msig (T j)] (E j)) : iIndepSet E Rlaw := by
  classical
  have hmeas : ∀ j, MeasurableSet (E j) := fun j => Msig_le _ _ (hE j)
  rw [iIndepSet_iff_meas_biInter hmeas]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    have hind := indep_iSup_of_disjoint (fun v => (measurable_pi_apply v).comap_le) iIndep_coords
      (S := T a) (T := ⋃ i ∈ s, T i) (Set.disjoint_iUnion₂_right.2 fun i hi => hT a i (fun h => ha (h ▸ hi)))
    rw [Indep_iff] at hind
    have hF : MeasurableSet[Msig (⋃ i ∈ s, T i)] (⋂ i ∈ s, E i) :=
      Finset.measurableSet_biInter s fun i hi => Msig_mono (Set.subset_biUnion_of_mem (Finset.mem_coe.2 hi)) _ (hE i)
    rw [hind (E a) _ (hE a) hF, ih]

theorem measurableSet_Yev (ℓ : ℕ) : MeasurableSet[Msig (Tset ℓ)] (Yev ℓ) := by
  have : Yev ℓ = ⋃ c ∈ Fam ℓ, ⋂ i ∈ c, {ρ' | Φ' ρ' i = true} := by ext; simp [Yev]
  rw [this]
  refine @MeasurableSet.biUnion _ _ (Msig (Tset ℓ)) _ _ (Set.to_countable _) fun c hc =>
    @Finset.measurableSet_biInter _ _ (Msig (Tset ℓ)) _ _ fun i hi => ?_
  obtain ⟨C, hC, rfl⟩ := hc
  obtain ⟨a, rfl⟩ := mem_cyc.1 hi
  have hv : C.vtx a ∈ Tset ℓ := vtx_mem_Tset hC a
  have h1 : MeasurableSet[MeasurableSpace.comap (fun ρ' : Vtx → Fin 4 => ρ' (C.vtx a)) inferInstance]
      {ρ' : Vtx → Fin 4 | Φ' ρ' (bitOf (C.vtx a) (C.vtx (finRotate C.len a))) = true} :=
    (comap_measurable (fun ρ' : Vtx → Fin 4 => ρ' (C.vtx a)))
      (MeasurableSet.of_discrete (s := {r : Fin 4 | siteBit r (bitOf (C.vtx a) (C.vtx (finRotate C.len a))).1.2
        (bitOf (C.vtx a) (C.vtx (finRotate C.len a))).2 = true}))
  exact (le_iSup₂ (f := fun v (_ : v ∈ Tset ℓ) =>
    MeasurableSpace.comap (fun ρ : Vtx → Fin 4 => ρ v) inferInstance) _ hv) _ h1

theorem measurableSet_Yev' (ℓ : ℕ) : MeasurableSet (Yev ℓ) := Msig_le _ _ (measurableSet_Yev ℓ)

theorem disjoint_Tset {j j' : ℕ} (h : j ≠ j') : Disjoint (Tset ((9 ^ (j + 1) : ℕ) : ℝ)) (Tset ((9 ^ (j' + 1) : ℕ) : ℝ)) := by
  wlog hlt : j < j' generalizing j j'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]
  intro u hu hu'
  have h1 : 3 * (9 ^ (j + 1) : ℕ) ≤ 9 ^ (j' + 1) := by
    calc 3 * 9 ^ (j + 1) ≤ 9 * 9 ^ (j + 1) := by omega
      _ = 9 ^ (j + 2) := by ring
      _ ≤ 9 ^ (j' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 * ((9 ^ (j + 1) : ℕ) : ℝ) ≤ ((9 ^ (j' + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  linarith [hu.2, hu'.1]

theorem ae_frequently_Yev : ∀ᵐ ρ' ∂(Rlaw), ∃ᶠ j in atTop, ρ' ∈ Yev (9 ^ (j + 1)) := by
  obtain ⟨δ, hδ, hlay⟩ := layer_odd
  have hbound : ∀ j : ℕ, ENNReal.ofReal δ ≤ Rlaw (Yev (9 ^ (j + 1))) := by
    intro j
    refine (hlay (9 ^ (j + 1)) ?_).trans (percolation_le _)
    exact Nat.one_le_pow _ _ (by norm_num)
  have hind : iIndepSet (fun j : ℕ => Yev (9 ^ (j + 1))) Rlaw :=
    iIndepSet_of_disjoint _ (fun j => Tset ((9 ^ (j + 1) : ℕ) : ℝ)) (fun _ _ h => disjoint_Tset h)
      fun j => measurableSet_Yev _
  have hsum : ∑' j, Rlaw (Yev (9 ^ (j + 1))) = ⊤ := by
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne']
    exact ENNReal.tsum_le_tsum hbound
  have hlim := measure_limsup_eq_one (fun j => measurableSet_Yev' (9 ^ (j + 1))) hind hsum
  have hset : {ω : Vtx → Fin 4 | ∃ᶠ j in atTop, ω ∈ Yev (9 ^ (j + 1))} = limsup (fun j => Yev (9 ^ (j + 1))) atTop := by
    ext ω
    exact Filter.mem_limsup_iff_frequently_mem.symm
  have hset2 : {ω : Vtx → Fin 4 | ∃ᶠ j in atTop, ω ∈ Yev (9 ^ (j + 1))} =
      ⋂ N : ℕ, ⋃ j : ℕ, ⋃ (_ : N ≤ j), Yev (9 ^ (j + 1)) := by
    ext ω
    simp [Filter.frequently_atTop]
  have hmeas : MeasurableSet (limsup (fun j => Yev (9 ^ (j + 1))) atTop) := by
    rw [← hset, hset2]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Yev' _
  rw [ae_iff]
  have : {ω : Vtx → Fin 4 | ¬ ∃ᶠ j in atTop, ω ∈ Yev (9 ^ (j + 1))} = (limsup (fun j => Yev (9 ^ (j + 1))) atTop)ᶜ := by
    rw [← hset]; rfl
  rw [this, prob_compl_eq_zero_iff hmeas, hlim]

/-- The vertices of `squareClockwise` as vertices of `ℤ²`. -/
def eV : {v : Fin 2 → ℤ // v ∉ (∅ : Set (Fin 2 → ℤ))} ≃ Vtx where
  toFun v := toV v.1
  invFun u := ⟨ofV u, Set.notMem_empty _⟩
  left_inv v := Subtype.ext (ofV_toV v.1)
  right_inv _ := rfl

/-- The rotors indexed by `Vtx`. -/
noncomputable def Ξ : MeasurableEquiv (squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ))) (Vtx → Fin 4) :=
  MeasurableEquiv.piCongrLeft (fun _ : Vtx => Fin 4) eV

theorem Ξ_apply (ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ))) (u : Vtx) :
    Ξ ρ u = ρ ⟨ofV u, Set.notMem_empty _⟩ := rfl

theorem Ξ_measurePreserving : MeasurePreserving Ξ squareClockwise.uniformRotorLaw Rlaw :=
  ⟨Ξ.measurable, Measure.infinitePi_map_piCongrLeft (X := fun _ : Vtx => Fin 4) (μ := fun _ => uniformLaw 4) eV⟩

theorem trap_of_Yev {ℓ : ℕ} {ρ : squareClockwise.RotorConfig (∅ : Set (Fin 2 → ℤ))} (h : Ξ ρ ∈ Yev ℓ) :
    ∃ C : LatCycle, IsTrap ρ C ∧ C.inn 0 0 = 1 ∧ ∀ z ∈ C.curve, (ℓ : ℝ) < |z.1| + |z.2| := by
  obtain ⟨c, ⟨C, hC, rfl⟩, hbits⟩ := h
  refine ⟨C, ⟨fun i => ?_, hC.2.2⟩, hC.1, fun z hz => (hC.2.1 z hz).1⟩
  have hb := hbits _ (mem_cyc.2 ⟨i, rfl⟩)
  set b := bitOf (C.vtx i) (C.vtx (finRotate C.len i)) with hbdef
  refine ⟨dirIdx b.1.2 b.2, ?_, ?_⟩
  · have h1 := headV_bitOf (C.adj i)
    have h2 : ofV (headV b) = ofV (C.vtx (finRotate C.len i)) := by rw [hbdef, h1]
    rw [head_eq]
    have h3 : headV b = toV (ofV (C.vtx i) + dir (dirIdx b.1.2 b.2)) := rfl
    rw [h3, ofV_toV] at h2
    exact h2
  · unfold Φ' siteBit at hb
    rw [Ξ_apply] at hb
    exact of_decide_eq_true hb

/-- **Step 1 of `t.square-recurrence`** (`chapter-rotor-basic.tex` at 65beea4, lines 2005-2048): almost surely, for arbitrarily large `ℓ`,
there is a clockwise cycle of position-1/4 edges, with odd ray parity at the origin, whose curve lies outside the diamond `|u| + |v| ≤ ℓ`.
The annuli are those of lines 2014-2018, `ccube(0, 3·9^j) ∖ ccube(0, 9^j)` for `j ≥ 1`: here `ℓ = 9^(j+1)` for `j ≥ 0`. -/
theorem ae_annulusCycles : ∀ᵐ ρ ∂squareClockwise.uniformRotorLaw, AnnulusCycles ρ := by
  filter_upwards [Ξ_measurePreserving.quasiMeasurePreserving.ae ae_frequently_Yev] with ρ hρ
  intro N
  obtain ⟨j, hjρ, hj⟩ := (hρ.and_eventually (Filter.eventually_ge_atTop N)).exists
  refine ⟨9 ^ (j + 1), ?_, trap_of_Yev hjρ⟩
  calc N ≤ j := hj
    _ ≤ 9 ^ (j + 1) := (Nat.lt_pow_self (by norm_num)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

end Final

end LaplacianGrowth.SquareCycles
