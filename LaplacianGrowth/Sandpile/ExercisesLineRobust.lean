import LaplacianGrowth.Sandpile.ZeroOneRobust
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# The robust zero-one backgrounds on `ℤ` (exercise `x.sandpile.robust`)

`chapter-sandpile.tex`, lines 2521-2532; solution `chapter-solutions.tex`, lines 4209-4235 ("S"). Heights are indexed by
`ℤ` as in `Sandpile.ZeroOneRobust` (`zlift`, `zpt`, `zδ`).

* `move_grain_explicit` (S 4210-4213, the proof of `E.zero-one-robust`, `chapter-sandpile.tex` 1296-1310): if `p < v < q`
  are the nearest zeros of a zero-one sandpile on the two sides of `v`, then one more grain at `v` stabilizes to
  `σ + δ_p + δ_q - δ_{p+q-v}`.
* `stabilizesTo_interval` (S 4213-4218): `(𝟙_{[x,y]} + δ_v)° = 𝟙_{[x-1,y+1]} - δ_{x+y-v}`.
* `isRobust_of_zgood` (S 4222-4223): zeros unbounded above and below give a robust sandpile.
* `toppleList_zpt`, `not_isStable_of_ones_right`, `not_stabilizes_of_ones_right` (S 4225-4234): if the zeros are
  bounded above, one more grain at a suitable site does not stabilize.
* `zneg`, `toppleList_zneg`, `not_stabilizes_of_ones_left` (S 4225-4227): the same when the zeros are bounded below, by
  the symmetry `x ↦ -x`.
* `isRobust_iff` (S 4220-4234): part (b).
-/

namespace LaplacianGrowth.ExercisesLine

open LaplacianGrowth Digraph

/-! ### Part (a) -/

/-- S 4210-4213 (the proof of `E.zero-one-robust`): let `f` be a zero-one sandpile on `ℤ` with `f(p) = f(q) = 0` and
`f = 1` strictly between `p` and `q`, and let `p ≤ v < q`. Then `f + δ_v` is taken by a sequence of legal topplings to
`f + δ_p + δ_q - δ_{p+q-v}`. Induction on `v - p`, with the book's sweeps: toppling `v, v+1, …, q-1` gives
`f + δ_{v-1} + δ_q - δ_{q-1}` (the library `sweep`), a sandpile of the same kind for `p`, `q - 1` and the grain at
`v - 1`; when the grain is at the zero `p` nothing topples. -/
theorem move_grain_explicit (n : ℕ) : ∀ (f : ℤ → ℤ) (v p q : ℤ), p + n = v → v < q → f p = 0 → f q = 0 →
    (∀ w, p < w → w < q → f w = 1) →
    ∃ l, (zd 1).IsLegal (zlift (f + zδ v)) l ∧
      (zd 1).toppleList (zlift (f + zδ v)) l = zlift (f + zδ p + zδ q - zδ (p + q - v)) := by
  induction n with
  | zero =>
    intro f v p q hv _ _ _ _
    refine ⟨[], trivial, ?_⟩
    rw [toppleList_nil]
    congr 1
    funext b
    simp only [Pi.add_apply, Pi.sub_apply, zδ]
    push_cast at hv
    split_ifs <;> omega
  | succ n ih =>
    intro f v p q hv hvq hp hq h1
    push_cast at hv
    have hk : v + ((q - v).toNat : ℤ) = q := by omega
    obtain ⟨hl, hr⟩ := sweep (q - v).toNat v f fun i hi => h1 (v + i) (by omega) (by omega)
    have hq1 := h1 (q - 1) (by omega) (by omega)
    have e : f + zδ (v - 1) + zδ (v + ((q - v).toNat : ℤ)) - zδ (v + ((q - v).toNat : ℤ) - 1)
        = (f + zδ q - zδ (q - 1)) + zδ (v - 1) := by
      rw [hk]
      funext b
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    obtain ⟨l', hl', hr'⟩ := ih (f + zδ q - zδ (q - 1)) (v - 1) p (q - 1) (by omega) (by omega)
      (by
        simp only [Pi.add_apply, Pi.sub_apply, zδ]
        split_ifs <;> omega)
      (by
        simp only [Pi.add_apply, Pi.sub_apply, zδ]
        split_ifs <;> omega)
      (fun w hw1 hw2 => by
        have := h1 w hw1 (by omega)
        simp only [Pi.add_apply, Pi.sub_apply, zδ]
        split_ifs <;> omega)
    rw [e] at hr
    refine ⟨sw v (q - v).toNat ++ l', (isLegal_append (zd 1) _ _ _).2 ⟨hl, by rw [hr]; exact hl'⟩, ?_⟩
    rw [toppleList_append, hr, hr']
    congr 1
    funext b
    simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega

/-- `x.sandpile.robust` (a) (S 4210-4218): for integers `x ≤ v ≤ y`, the stabilization of `𝟙_{[x,y]} + δ_v` is
`𝟙_{[x-1,y+1]} - δ_{x+y-v}`: the nearest zeros of `𝟙_{[x,y]}` on the two sides of `v` are `p = x - 1` and `q = y + 1`
(`move_grain_explicit`). -/
theorem stabilizesTo_interval (x y v : ℤ) (hxv : x ≤ v) (hvy : v ≤ y) :
    (zd 1).StabilizesTo
      (zdSandpile fun z => (if x ≤ z 0 ∧ z 0 ≤ y then 1 else 0) + if z 0 = v then 1 else 0)
      (zdSandpile fun z => (if x - 1 ≤ z 0 ∧ z 0 ≤ y + 1 then 1 else 0) - if z 0 = x + y - v then 1 else 0) := by
  obtain ⟨l, hl, hr⟩ := move_grain_explicit (v - (x - 1)).toNat (fun k => if x ≤ k ∧ k ≤ y then 1 else 0) v (x - 1)
    (y + 1) (by omega) (by omega) (by rw [if_neg (by omega)]) (by rw [if_neg (by omega)])
    (fun w hw1 hw2 => by rw [if_pos (by omega)])
  have e1 : (zdSandpile fun z => (if x ≤ z 0 ∧ z 0 ≤ y then 1 else 0) + if z 0 = v then 1 else 0)
      = zlift ((fun k => if x ≤ k ∧ k ≤ y then 1 else 0) + zδ v) := rfl
  have e2 : (zdSandpile fun z => (if x - 1 ≤ z 0 ∧ z 0 ≤ y + 1 then 1 else 0) - if z 0 = x + y - v then 1 else 0)
      = zlift ((fun k => if x ≤ k ∧ k ≤ y then 1 else 0) + zδ (x - 1) + zδ (y + 1) - zδ (x - 1 + (y + 1) - v)) := by
    funext w
    show ((if x - 1 ≤ w.1 0 ∧ w.1 0 ≤ y + 1 then 1 else 0) - if w.1 0 = x + y - v then 1 else 0 : ℤ)
      = ((fun k => if x ≤ k ∧ k ≤ y then 1 else 0) + zδ (x - 1) + zδ (y + 1) - zδ (x - 1 + (y + 1) - v) : ℤ → ℤ) (w.1 0)
    simp only [Pi.add_apply, Pi.sub_apply, zδ]
    split_ifs <;> omega
  refine ⟨l, e1 ▸ hl, fun w => ?_, ?_⟩
  · show ((if x - 1 ≤ w.1 0 ∧ w.1 0 ≤ y + 1 then 1 else 0) - if w.1 0 = x + y - v then 1 else 0 : ℤ)
      < ((zd 1).deg w : ℤ)
    rw [zdeg_eq]
    split_ifs <;> omega
  · rw [e1, e2]
    exact hr

/-! ### Part (b): zeros unbounded in both directions -/

/-- S 4222-4223 (the proof of `E.zero-one-robust`): a zero-one sandpile on `ℤ` whose zeros are unbounded above and below
is robust (the library `add_grains`). -/
theorem isRobust_of_zgood (σ : (zd 1).Sandpile) (hgood : ZGood fun k => σ (zpt k)) : (zd 1).IsRobust σ := by
  intro ξ hξ hfin
  have e : σ + ξ = zlift ((fun k => σ (zpt k)) + fun k => ξ (zpt k)) := by
    rw [zlift_add, zlift_eq, zlift_eq]
  rw [e]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∀ k, ξ (zpt k) ≠ 0 → k ∈ s := by
    have : {k : ℤ | ξ (zpt k) ≠ 0}.Finite :=
      Set.Finite.preimage (f := zpt) (fun a _ b _ h => zpt_inj h) hfin
    exact ⟨this.toFinset, fun k hk => this.mem_toFinset.2 hk⟩
  obtain ⟨l, hl, hst⟩ := add_grains _ (fun k => ξ (zpt k)) s (fun k => hξ (zpt k)) hs rfl _ hgood
  exact ⟨l, hl, hst⟩

/-! ### Part (b): zeros bounded above or below -/

/-- The height at the site `k` after the topplings of `l`: the initial height, plus the topplings of the two neighbours,
minus twice the topplings of `k` (the library `toppleList_apply` on `ℤ`). -/
theorem toppleList_zpt (τ : (zd 1).Sandpile) (l : List (zd 1).NonSink) (k : ℤ) :
    (zd 1).toppleList τ l (zpt k)
      = τ (zpt k) + l.count (zpt (k - 1)) + l.count (zpt (k + 1)) - 2 * l.count (zpt k) := by
  have hterm : ∀ x ∈ l.toFinset ∪ {zpt (k - 1), zpt (k + 1)},
      (l.count x : ℤ) * ((zd 1).adj x (zpt k) : ℤ)
        = (if x = zpt (k - 1) then (l.count x : ℤ) else 0) + (if x = zpt (k + 1) then (l.count x : ℤ) else 0) := by
    intro x _
    obtain ⟨a, rfl⟩ : ∃ a, x = zpt a := ⟨_, zpt_surj x⟩
    rw [zadj_zpt]
    simp only [zpt_eq_iff]
    split_ifs <;> omega
  have hm1 : zpt (k - 1) ∈ l.toFinset ∪ {zpt (k - 1), zpt (k + 1)} := by simp
  have hm2 : zpt (k + 1) ∈ l.toFinset ∪ {zpt (k - 1), zpt (k + 1)} := by simp
  rw [toppleList_apply (zd 1) τ l (l.toFinset ∪ {zpt (k - 1), zpt (k + 1)})
      (fun x hx => Finset.mem_union_left _ (List.mem_toFinset.2 hx)) (zpt k),
    Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hm1,
    if_pos hm2, zdeg_eq]
  ring

/-- S 4223-4234: suppose that `σ(k) = 1` for every `k ≥ v`. Then `σ + δ_v` does not stabilize. Indeed, if a finite
sequence of topplings takes it to a stable sandpile, then `v` topples (it starts with two grains, and only its own
topplings can lower its height). If `w ≥ v` is the largest site that topples, then `w + 1` starts with one grain,
receives a grain when `w` topples, and never topples, so it ends with at least two grains, contradicting stability. -/
theorem not_isStable_of_ones_right (σ : (zd 1).Sandpile) (v : ℤ) (h1 : ∀ k, v ≤ k → σ (zpt k) = 1)
    (l : List (zd 1).NonSink) : ¬ (zd 1).IsStable ((zd 1).toppleList (σ + Pi.single (zpt v) 1) l) := by
  intro hst
  have hsingle : ∀ k, 0 ≤ (Pi.single (zpt v) 1 : (zd 1).Sandpile) (zpt k) := fun k => by
    rw [Pi.single_apply]
    split_ifs <;> omega
  -- `v` topples
  have hv : zpt v ∈ l := by
    by_contra hnot
    have h := toppleList_zpt (σ + Pi.single (zpt v) 1) l v
    have hs := hst (zpt v)
    rw [zdeg_eq, h, List.count_eq_zero.2 hnot, Pi.add_apply, Pi.single_eq_same, h1 v le_rfl] at hs
    push_cast at hs
    omega
  -- the largest site that topples
  have hne : (l.toFinset.image fun w : (zd 1).NonSink => w.1 0).Nonempty :=
    ⟨v, Finset.mem_image.2 ⟨zpt v, List.mem_toFinset.2 hv, rfl⟩⟩
  obtain ⟨w₀, hw₀, hwmax⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
  have hw₀l : zpt (w₀.1 0) ∈ l := by
    rw [← zpt_surj w₀]
    exact List.mem_toFinset.1 hw₀
  have hwmax' : w₀.1 0 = (l.toFinset.image fun w : (zd 1).NonSink => w.1 0).max' hne := hwmax
  have hvw : v ≤ w₀.1 0 := by
    rw [hwmax']
    exact Finset.le_max' (l.toFinset.image fun w : (zd 1).NonSink => w.1 0) v
      (Finset.mem_image.2 ⟨zpt v, List.mem_toFinset.2 hv, rfl⟩)
  have hnext : zpt (w₀.1 0 + 1) ∉ l := fun hin => by
    have : w₀.1 0 + 1 ≤ (l.toFinset.image fun w : (zd 1).NonSink => w.1 0).max' hne :=
      Finset.le_max' (l.toFinset.image fun w : (zd 1).NonSink => w.1 0) (w₀.1 0 + 1)
        (Finset.mem_image.2 ⟨zpt (w₀.1 0 + 1), List.mem_toFinset.2 hin, rfl⟩)
    rw [← hwmax'] at this
    have h' : w₀.1 0 + 1 ≤ w₀.1 0 := this
    omega
  have h := toppleList_zpt (σ + Pi.single (zpt v) 1) l (w₀.1 0 + 1)
  have hs := hst (zpt (w₀.1 0 + 1))
  have hc := List.count_pos_iff.2 hw₀l
  have hsv := hsingle (w₀.1 0 + 1)
  rw [zdeg_eq, h, List.count_eq_zero.2 hnext, Pi.add_apply, h1 _ (by omega), add_sub_cancel_right] at hs
  push_cast at hs
  omega

/-- S 4223-4234: if `σ(k) = 1` for every `k ≥ v`, then `σ + δ_v` does not stabilize (`not_isStable_of_ones_right`). -/
theorem not_stabilizes_of_ones_right (σ : (zd 1).Sandpile) (v : ℤ) (h1 : ∀ k, v ≤ k → σ (zpt k) = 1) :
    ¬ (zd 1).Stabilizes (σ + Pi.single (zpt v) 1) := by
  rintro ⟨l, -, hst⟩
  exact not_isStable_of_ones_right σ v h1 l hst

/-! ### The symmetry `x ↦ -x` -/

/-- S 4225-4226: the symmetry `x ↦ -x` of `ℤ`. -/
def zneg (w : (zd 1).NonSink) : (zd 1).NonSink := zpt (-(w.1 0))

theorem zneg_zpt (k : ℤ) : zneg (zpt k) = zpt (-k) := rfl

theorem zneg_injective : Function.Injective zneg := fun a b h => by
  have h' : -(a.1 0) = -(b.1 0) := zpt_inj h
  calc a = zpt (a.1 0) := zpt_surj a
    _ = zpt (b.1 0) := by rw [show a.1 0 = b.1 0 by omega]
    _ = b := (zpt_surj b).symm

theorem count_map_zneg (l : List (zd 1).NonSink) (k : ℤ) : (l.map zneg).count (zpt k) = l.count (zpt (-k)) := by
  have h := List.count_map_of_injective l zneg zneg_injective (zpt (-k))
  rw [zneg_zpt, neg_neg] at h
  exact h

/-- S 4225-4227 ("the symmetry `x ↦ -x` of `ℤ`, which preserves the toppling rule"): toppling the mirror image of a
sequence from the mirror image of a sandpile gives the mirror image. -/
theorem toppleList_zneg (τ : (zd 1).Sandpile) (l : List (zd 1).NonSink) (k : ℤ) :
    (zd 1).toppleList (fun w => τ (zneg w)) (l.map zneg) (zpt k) = (zd 1).toppleList τ l (zpt (-k)) := by
  rw [toppleList_zpt, toppleList_zpt, count_map_zneg, count_map_zneg, count_map_zneg]
  simp only [zneg_zpt]
  rw [show -(k - 1) = -k + 1 by ring, show -(k + 1) = -k - 1 by ring]
  ring

/-- S 4225-4227 ("say bounded above, by the symmetry `x ↦ -x` of `ℤ`, which preserves the toppling rule"): if
`σ(k) = 1` for every `k ≤ v`, then `σ + δ_v` does not stabilize, by `not_isStable_of_ones_right` for the mirror image
of `σ` and the site `-v`. -/
theorem not_stabilizes_of_ones_left (σ : (zd 1).Sandpile) (v : ℤ) (h1 : ∀ k, k ≤ v → σ (zpt k) = 1) :
    ¬ (zd 1).Stabilizes (σ + Pi.single (zpt v) 1) := by
  rintro ⟨l, -, hst⟩
  have e : ((fun w => σ (zneg w)) + Pi.single (zpt (-v)) 1 : (zd 1).Sandpile) = fun w => (σ + Pi.single (zpt v) 1 : (zd 1).Sandpile) (zneg w) := by
    funext w
    obtain ⟨a, rfl⟩ : ∃ a, w = zpt a := ⟨_, zpt_surj w⟩
    show σ (zpt (-a)) + (Pi.single (zpt (-v)) 1 : (zd 1).Sandpile) (zpt a)
      = σ (zpt (-a)) + (Pi.single (zpt v) 1 : (zd 1).Sandpile) (zpt (-a))
    rw [Pi.single_apply, Pi.single_apply]
    simp only [zpt_eq_iff]
    split_ifs <;> omega
  refine not_isStable_of_ones_right (fun w => σ (zneg w)) (-v) (fun k hk => h1 (-k) (by omega)) (l.map zneg)
    fun w => ?_
  obtain ⟨a, rfl⟩ : ∃ a, w = zpt a := ⟨_, zpt_surj w⟩
  have h := toppleList_zneg (σ + Pi.single (zpt v) 1) l a
  have hs := hst (zpt (-a))
  rw [zdeg_eq] at hs
  rw [e]
  show (zd 1).toppleList (fun w => (σ + Pi.single (zpt v) 1 : (zd 1).Sandpile) (zneg w)) (l.map zneg) (zpt a)
    < (((zd 1).deg (zpt a) : ℕ) : ℤ)
  rw [h, zdeg_eq]
  exact hs

/-- S 4223-4234: a robust zero-one sandpile on `ℤ` has zeros unbounded above and below; otherwise the zeros are bounded
above or bounded below, and one more grain at a suitable site does not stabilize. -/
theorem zgood_of_isRobust (σ : (zd 1).Sandpile) (h01 : ∀ w, σ w = 0 ∨ σ w = 1) (hr : (zd 1).IsRobust σ) :
    ZGood fun k => σ (zpt k) := by
  have hstab : ∀ v : ℤ, (zd 1).Stabilizes (σ + Pi.single (zpt v) 1) := fun v =>
    hr _ (fun w => by
      show (0 : ℤ) ≤ (Pi.single (zpt v) 1 : (zd 1).Sandpile) w
      rw [Pi.single_apply]
      split_ifs <;> omega) ((Set.finite_singleton _).subset Pi.support_single_subset)
  refine ⟨fun k => h01 _, fun N => ?_, fun N => ?_⟩
  · by_contra hcon
    exact not_stabilizes_of_ones_right σ N
      (fun k hk => (h01 (zpt k)).resolve_left fun h0 => hcon ⟨k, hk, h0⟩) (hstab N)
  · by_contra hcon
    exact not_stabilizes_of_ones_left σ N
      (fun k hk => (h01 (zpt k)).resolve_left fun h0 => hcon ⟨k, hk, h0⟩) (hstab N)

/-- `x.sandpile.robust` (b) (S 4220-4234): a sandpile `σ` on `ℤ` taking only the values zero and one is robust if and
only if `σ(p_i) = σ(m_i) = 0` for two sequences `p_i → +∞` and `m_i → -∞`. FILL: the solution speaks of zeros unbounded
above and below (`isRobust_of_zgood`, `zgood_of_isRobust`); the translation between zeros unbounded above and below and
two sequences of zeros tending to `+∞` and `-∞` is written here. -/
theorem isRobust_iff (σ : (zd 1).Sandpile) (h01 : ∀ w, σ w = 0 ∨ σ w = 1) :
    (zd 1).IsRobust σ ↔
      ∃ p m : ℕ → ℤ, Filter.Tendsto p Filter.atTop Filter.atTop ∧ Filter.Tendsto m Filter.atTop Filter.atBot ∧
        ∀ (i : ℕ) (w : (zd 1).NonSink), (w.1 0 = p i ∨ w.1 0 = m i) → σ w = 0 := by
  constructor
  · intro hr
    obtain ⟨-, hR, hL⟩ := zgood_of_isRobust σ h01 hr
    choose p hp hp0 using hR
    choose m hm hm0 using hL
    refine ⟨fun i => p i, fun i => m (-(i : ℤ)), ?_, ?_, fun i w hw => ?_⟩
    · exact Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨b.toNat, fun i hi => by
        have := hp (i : ℤ)
        omega⟩
    · exact Filter.tendsto_atBot.2 fun b => Filter.eventually_atTop.2 ⟨(-b).toNat, fun i hi => by
        have := hm (-(i : ℤ))
        omega⟩
    · rcases hw with hw | hw
      · rw [zpt_surj w, hw]
        exact hp0 i
      · rw [zpt_surj w, hw]
        exact hm0 (-(i : ℤ))
  · rintro ⟨p, m, hp, hm, h0⟩
    refine isRobust_of_zgood σ ⟨fun k => h01 _, fun N => ?_, fun N => ?_⟩
    · obtain ⟨i, hi⟩ := (Filter.tendsto_atTop.1 hp N).exists
      exact ⟨p i, hi, h0 i (zpt (p i)) (Or.inl rfl)⟩
    · obtain ⟨i, hi⟩ := (Filter.tendsto_atBot.1 hm N).exists
      exact ⟨m i, hi, h0 i (zpt (m i)) (Or.inr rfl)⟩

end LaplacianGrowth.ExercisesLine
