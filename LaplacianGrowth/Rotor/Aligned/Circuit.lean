/-
The bound for the error field along simple circuits and paths, and the energy inequality.
-/
import LaplacianGrowth.Rotor.Aligned.Turning
import LaplacianGrowth.Rotor.Aligned.Field

namespace AlignedRotor.Circuit

open AlignedRotor Complex

/-! ### The field on a step -/

/-- The constant of direction `d` in the departure counts. -/
def kap (d : Fin 4) : ℤ := (![3, 0, 1, 2] : Fin 4 → ℤ) d

/-- The centred prefix indicator of direction `d` at `x`. -/
noncomputable def pp (u : Z2 → ℤ) (d : Fin 4) (x : Z2) : ℝ := -(((u x + kap d) % 4 : ℤ) : ℝ) / 4

theorem dep_cast (d : Fin 4) (m : ℤ) : (dep d m : ℝ) = ((m : ℝ) + kap d - (((m + kap d) % 4 : ℤ) : ℝ)) / 4 := by
  have h : 4 * dep d m + (m + kap d) % 4 = m + kap d := by
    unfold dep kap
    omega
  have h' := congrArg (fun k : ℤ => (k : ℝ)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h'
  linarith

theorem along_eq (u : Z2 → ℤ) (d : Fin 4) (x : Z2) :
    along (errField u) d x = pp u d x - pp u (d + 2) (x + step d) := by
  fin_cases d
  · show errField u 0 x = pp u 0 x - pp u 2 (x + step 0)
    rw [step_zero]
    simp only [errField, cur, pp, Int.cast_sub, dep_cast, Matrix.cons_val_zero]
    simp [kap]
    ring
  · show errField u 1 x = pp u 1 x - pp u 3 (x + step 1)
    rw [step_one]
    simp only [errField, cur, pp, Int.cast_sub, dep_cast]
    simp [kap]
    ring
  · show -errField u 0 (x + step 2) = pp u 2 x - pp u 0 (x + step 2)
    rw [step_two]
    simp only [errField, cur, pp, Int.cast_sub, dep_cast, neg_add_cancel_right, Matrix.cons_val_zero]
    simp [kap]
    ring
  · show -errField u 1 (x + step 3) = pp u 3 x - pp u 1 (x + step 3)
    rw [step_three]
    simp only [errField, cur, pp, Int.cast_sub, dep_cast, neg_add_cancel_right]
    simp [kap]
    ring

theorem mod_kap (m : ℤ) (d : Fin 4) : (m + kap d) % 4 = ((d - topDir m : Fin 4).val : ℤ) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, m % 4 = r.val := ⟨⟨(m % 4).toNat, by omega⟩, by simp; omega⟩
  have e : topDir m = (![1, 0, 3, 2] : Fin 4 → Fin 4) r := by
    unfold topDir
    exact congrArg _ (Fin.ext (by simp [hr]))
  have key : ∀ r d : Fin 4, (((d - (![1, 0, 3, 2] : Fin 4 → Fin 4) r).val : ℕ) : ℤ) = ((r.val : ℤ) + kap d) % 4 := by
    decide
  rw [e, key, ← hr]
  omega

/-- The top arrow `t` is met going from the reverse incoming direction `rin` to the outgoing direction `out`. -/
def Wraps (t out rin : Fin 4) : Prop := 4 ≤ (out - t).val + (rin - out).val

instance (t out rin : Fin 4) : Decidable (Wraps t out rin) := inferInstanceAs (Decidable (_ ≤ _))

/-- The contribution of a vertex: a quarter of the angle, minus one if the top arrow lies in it. -/
theorem pp_sub (u : Z2 → ℤ) (x : Z2) (out rin : Fin 4) :
    pp u out x - pp u rin x = ((rin - out).val : ℝ) / 4 - if Wraps (topDir (u x)) out rin then 1 else 0 := by
  have key : ∀ t out rin : Fin 4, ((rin - t).val : ℤ) - ((out - t).val : ℤ)
      = ((rin - out).val : ℤ) - 4 * if Wraps t out rin then 1 else 0 := by decide
  have h := congrArg (fun k : ℤ => (k : ℝ)) (key (topDir (u x)) out rin)
  unfold pp
  rw [mod_kap, mod_kap]
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith

/-! ### Cycles of top arrows -/

/-- A nonempty finite set that the top arrows do not leave contains a cycle of them. -/
theorem not_acyclicOn_of_closed {u : Z2 → ℤ} {R : Set Z2} (V : Set Z2) (hfin : V.Finite) (hne : V.Nonempty)
    (hsub : V ⊆ R) (hcl : ∀ v ∈ V, topSite u v ∈ V) : ¬ AcyclicOn u R := by
  intro hac
  obtain ⟨x₀, hx₀⟩ := hne
  have hit : ∀ z ∈ V, ∀ n, (topSite u)^[n] z ∈ V := by
    intro z hz n
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hcl _ ih
  have hpath : ∀ z ∈ V, ∀ n, Relation.TransGen (fun a b => a ∈ R ∧ b ∈ R ∧ b = topSite u a) z
      ((topSite u)^[n + 1] z) := by
    intro z hz
    have hstep : ∀ n, (topSite u)^[n] z ∈ R ∧ (topSite u)^[n + 1] z ∈ R ∧
        (topSite u)^[n + 1] z = topSite u ((topSite u)^[n] z) := fun n =>
      ⟨hsub (hit z hz n), hsub (hit z hz (n + 1)), Function.iterate_succ_apply' _ _ _⟩
    intro n
    induction n with
    | zero => exact Relation.TransGen.single (hstep 0)
    | succ n ih => exact ih.tail (hstep (n + 1))
  have : Finite V := hfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ (topSite u)^[i] x₀ = (topSite u)^[j] x₀ := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨_, hit x₀ hx₀ n⟩ : V)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', congrArg Subtype.val h⟩
    · exact ⟨j, i, h', (congrArg Subtype.val h).symm⟩
  have h := hpath _ (hit x₀ hx₀ i) (j - i - 1)
  rw [← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega, ← heq] at h
  exact hac _ h

theorem val_turn : ∀ d e : Fin 4, e ≠ d + 2 → ((d + 2 - e).val : ℤ) = 2 - turn d e := by decide

/-! ### Circuits: the turning -/

theorem sum_zmod {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m] (f : ZMod m → M) :
    ∑ k, f k = ∑ i ∈ Finset.range m, f i := by
  refine Finset.sum_nbij' ZMod.val (fun i => (i : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.2 (ZMod.val_lt a)
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro a ha
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 ha)
  · intro a _
    rw [ZMod.natCast_zmod_val]

/-- A simple closed circuit of length at least 3, started at its leftmost lowest site going east. -/
structure Loop (m : ℕ) where
  three : 3 ≤ m
  /-- the sites -/
  x : ZMod m → Z2
  /-- the directions of the steps -/
  d : ZMod m → Fin 4
  inj : Function.Injective x
  next : ∀ k, x (k + 1) = x k + step (d k)
  low : ∀ k, x 0 1 ≤ x k 1
  left : ∀ k, x k 1 = x 0 1 → x 0 0 ≤ x k 0
  east : d 0 = 0

namespace Loop

variable {m : ℕ} (l : Loop m)

include l in
theorem two_ne_zero : (2 : ZMod m) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd two_pos this
  have := l.three
  omega

theorem prev (k : ZMod m) : l.x k = l.x (k - 1) + step (l.d (k - 1)) := by
  rw [← l.next, sub_add_cancel]

theorem no_reversal (k : ZMod m) : l.d k ≠ l.d (k - 1) + 2 := by
  intro h
  have h1 : l.x (k + 1) = l.x (k - 1) := by
    rw [l.next, l.prev k, h, step_add_two']
    abel
  have h2 := l.inj h1
  apply l.two_ne_zero
  linear_combination h2

theorem d_neg_one : l.d (-1) = 3 := by
  have h := l.prev 0
  rw [zero_sub] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hl := l.low (-1)
  have hlf := l.left (-1)
  have key : ∀ e : Fin 4, l.d (-1) = e → e = 3 := by
    intro e he
    rw [he] at h h0 h1
    fin_cases e
    · simp [step] at h0 h1
      have := hlf (by omega)
      omega
    · simp [step] at h0 h1
      omega
    · have h2 : l.x (-1) = l.x (0 + 1) := by
        rw [l.next, l.east]
        funext i
        fin_cases i
        · simp [step] at h0 ⊢
          omega
        · simp [step] at h1 ⊢
          omega
      have h3 := l.inj h2
      exact absurd (show (2 : ZMod m) = 0 by linear_combination (-1 : ZMod m) * h3) l.two_ne_zero
    · rfl
  exact key _ rfl

/-- The turns of a circuit that goes counterclockwise add up to four quarter turns. -/
theorem sum_turn [NeZero m] : ∑ k, turn (l.d (k - 1)) (l.d k) = 4 := by
  obtain ⟨p, hp⟩ : ∃ p, m = p + 3 := ⟨m - 3, by have := l.three; omega⟩
  set z : ℕ → Z2 := fun k => l.x ((k + 1 : ℕ) : ZMod m) with hz
  set e : ℕ → Fin 4 := fun k => l.d ((k + 1 : ℕ) : ZMod m) with he
  set n : ℕ := p + 2 with hn
  have hinj : Set.InjOn z (Set.Iic n) := by
    intro i hi j hj h
    rw [Set.mem_Iic] at hi hj
    have h1 := l.inj h
    have h2 : ((i : ℕ) : ZMod m) = (j : ZMod m) := by
      push_cast at h1
      exact add_right_cancel h1
    have h3 := congrArg ZMod.val h2
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h3
  have hstep : ∀ k < n, z (k + 1) = z k + step (e k) := by
    intro k _
    simp only [hz, he]
    rw [Nat.cast_add (k + 1) 1, Nat.cast_one]
    exact l.next _
  have hrev : ∀ k, k + 1 < n → e (k + 1) ≠ e k + 2 := by
    intro k _
    have h := l.no_reversal ((k + 2 : ℕ) : ZMod m)
    have h1 : ((k + 2 : ℕ) : ZMod m) - 1 = ((k + 1 : ℕ) : ZMod m) := by
      push_cast
      ring
    rwa [h1] at h
  have hzn : z n = l.x 0 := by
    simp only [hz]
    rw [show n + 1 = m by omega, ZMod.natCast_self]
  have hz0 : z 0 = l.x 0 + step 0 := by
    simp only [hz, Nat.zero_add, Nat.cast_one]
    rw [← l.east, ← l.next, zero_add]
  have hzp : z (n - 1) = l.x 0 + step 1 := by
    simp only [hz]
    have h1 : ((n - 1 + 1 : ℕ) : ZMod m) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      have : ((n - 1 + 1 + 1 : ℕ) : ZMod m) = 0 := by
        rw [show n - 1 + 1 + 1 = m by omega, ZMod.natCast_self]
      rwa [Nat.cast_add (n - 1 + 1) 1, Nat.cast_one] at this
    rw [h1]
    have h2 := l.prev 0
    rw [zero_sub, l.d_neg_one] at h2
    have h3 : step 1 = -step 3 := by decide
    rw [h2, h3]
    abel
  -- the secants
  have H := sum_turning (z := z) (n := n) (d := e) hinj hstep hrev n le_rfl
  have hrow : ∀ i, (l.x 0) 1 ≤ z i 1 := fun i => l.low _
  have S1 : ∑ j ∈ Finset.range (n - 1), ang (sec z 0 (j + 1)) (sec z 0 (j + 2))
      = arg (sec z 0 n) - arg (sec z 0 1) := by
    have := sum_ang_of_im_nonneg (fun j => sec z 0 (j + 1)) (n - 1)
      (fun i hi => sec_ne_zero hinj (Nat.succ_pos i) (by omega))
      (fun i _ => by
        have h0 : z 0 1 = l.x 0 1 := by
          rw [hz0]
          simp [step]
        show 0 ≤ (toC (z (i + 1)) - toC (z 0)).im
        simp only [toC, sub_im, sub_nonneg, Int.cast_le]
        rw [h0]
        exact hrow _)
      (fun i hi => abs_ang_sec_right hinj hstep (Nat.succ_pos i) (by omega))
    rwa [show n - 1 + 1 = n by omega] at this
  have S2 : ∑ i ∈ Finset.range (n - 1), ang (sec z i n) (sec z (i + 1) n)
      = arg (-sec z (n - 1) n) - arg (-sec z 0 n) := by
    rw [← sum_ang_of_im_nonneg (fun i => -sec z i n) (n - 1)]
    · exact Finset.sum_congr rfl fun i _ => (ang_neg _ _).symm
    · intro i hi
      exact neg_ne_zero.2 (sec_ne_zero hinj (by omega) le_rfl)
    · intro i _
      show 0 ≤ (-(toC (z n) - toC (z i))).im
      rw [neg_sub, hzn]
      simp only [toC, sub_im, sub_nonneg, Int.cast_le]
      exact hrow _
    · intro i hi
      rw [ang_neg]
      exact abs_ang_sec_left hinj hstep (by omega) le_rfl
  have v1 : sec z 0 n = -1 := by
    rw [sec, ← toC_sub, hzn, hz0]
    apply Complex.ext <;> simp [toC, step, Matrix.vecHead, Matrix.vecTail]
  have v2 : sec z (n - 1) n = -I := by
    rw [sec, ← toC_sub, hzn, hzp]
    apply Complex.ext <;> simp [toC, step, Matrix.vecHead, Matrix.vecTail]
  have v3 : arg (sec z 0 1) = turn 0 (e 0) * (Real.pi / 2) := by
    have h1 : sec z 0 1 = toC (step (e 0)) := by
      rw [sec, ← toC_sub, hstep 0 (by omega), add_sub_cancel_left]
    have h2 : toC (step 0) = 1 := by
      apply Complex.ext <;> simp [toC, step]
    have h3 : e 0 ≠ 0 + 2 := by
      intro h
      have h4 := l.no_reversal 1
      rw [sub_self, l.east] at h4
      exact h4 (by simpa [he] using h)
    have := ang_step h3
    rwa [h2, ang, div_one, ← h1] at this
  have D : ∑ k ∈ Finset.range (n - 1), ang (sec z k (k + 1)) (sec z (k + 1) (k + 2))
      = (∑ k ∈ Finset.range (n - 1), (turn (e k) (e (k + 1)) : ℝ)) * (Real.pi / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have es : ∀ k < n, sec z k (k + 1) = toC (step (e k)) := by
      intro k hk
      rw [sec, ← toC_sub, hstep k hk, add_sub_cancel_left]
    rw [es k (by omega), es (k + 1) (by omega), ang_step (hrev k (by omega))]
  rw [D, S1, S2, v1, v2, v3, neg_neg, neg_neg, arg_neg_one, arg_I, arg_one, sub_zero] at H
  have T : ∑ k ∈ Finset.range (n - 1), turn (e k) (e (k + 1)) = 3 - turn 0 (e 0) + 0 := by
    have hpi := Real.pi_pos
    have : (∑ k ∈ Finset.range (n - 1), (turn (e k) (e (k + 1)) : ℝ)) = 3 - (turn 0 (e 0) : ℝ) := by
      have h := H
      have h' : (∑ k ∈ Finset.range (n - 1), (turn (e k) (e (k + 1)) : ℝ)) * (Real.pi / 2)
          = (3 - (turn 0 (e 0) : ℝ)) * (Real.pi / 2) := by
        rw [h]
        ring
      exact mul_right_cancel₀ (by positivity) h'
    rw [add_zero]
    exact_mod_cast this
  -- the two turns not met by the secants
  rw [sum_zmod m]
  rw [show Finset.range m = Finset.range ((n - 1) + 1 + 1) by congr 1]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have t0 : turn (l.d (((0 : ℕ) : ZMod m) - 1)) (l.d ((0 : ℕ) : ZMod m)) = 1 := by
    rw [Nat.cast_zero, zero_sub, l.d_neg_one, l.east]
    decide
  have t1 : turn (l.d (((0 + 1 : ℕ) : ZMod m) - 1)) (l.d ((0 + 1 : ℕ) : ZMod m)) = turn 0 (e 0) := by
    simp only [he, Nat.zero_add, Nat.cast_one, sub_self, l.east]
  have t2 : ∀ k : ℕ, turn (l.d (((k + 1 + 1 : ℕ) : ZMod m) - 1)) (l.d ((k + 1 + 1 : ℕ) : ZMod m))
      = turn (e k) (e (k + 1)) := by
    intro k
    have h1 : ((k + 1 + 1 : ℕ) : ZMod m) - 1 = ((k + 1 : ℕ) : ZMod m) := by
      push_cast
      ring
    rw [h1]
  rw [t0, t1]
  simp only [t2]
  rw [T]
  ring

/-! ### Circuits: winding numbers of the faces -/

/-- The face with corner index `q` at the vertex `v`, named by its lower left corner. -/
def face (v : Z2) (q : Fin 4) : Z2 := v - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q

theorem face_step (v : Z2) (q : Fin 4) : face (v + step q) (q + 1) = face v q := by
  have h : ∀ q : Fin 4, step q - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (q + 1)
      = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q := by decide
  unfold face
  rw [add_sub_assoc, h, ← sub_eq_add_neg]

theorem face_zero (v : Z2) : face v 0 = v := by
  funext i
  fin_cases i <;> simp [face]

theorem face_one (v : Z2) : face v 1 = v - step 0 := by
  have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 1 = step 0 := by decide
  rw [face, h]

theorem face_two (v : Z2) : face v 2 = v - step 0 - step 1 := by
  have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 2 = step 0 + step 1 := by decide
  rw [face, h, sub_add_eq_sub_sub]

theorem face_three (v : Z2) : face v 3 = v - step 1 := by
  have h : (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) 3 = step 1 := by decide
  rw [face, h]

/-- The crossing of the ray to the right of the face `f` by the step from `y` in direction `e`. -/
def wt (f y : Z2) (e : Fin 4) : ℤ :=
  (if e = 1 ∧ y 1 = f 1 ∧ f 0 < y 0 then 1 else 0) - (if e = 3 ∧ y 1 = f 1 + 1 ∧ f 0 < y 0 then 1 else 0)

theorem wt_horizontal (f y : Z2) (e : Fin 4) : wt f y e - wt (f + step 0) y e
    = (if e = 1 ∧ y = f + step 0 then 1 else 0) - (if e = 3 ∧ y = f + step 0 + step 1 then 1 else 0) := by
  fin_cases e <;> simp [wt, step, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] <;> split_ifs <;> omega

theorem wt_vertical (f y : Z2) (e : Fin 4) : wt f y e - wt (f - step 1) y e
    = (if e = 0 ∧ y = f then 1 else 0) - (if e = 2 ∧ y = f + step 0 then 1 else 0)
      - ((if f 0 < (y + step e) 0 ∧ (y + step e) 1 = f 1 then 1 else 0) - (if f 0 < y 0 ∧ y 1 = f 1 then 1 else 0)) := by
  fin_cases e <;> simp [wt, step, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] <;> split_ifs <;> omega

theorem wt_height (f y : Z2) (e : Fin 4) (h : f 0 < y 0) :
    wt f y e = (if f 1 < (y + step e) 1 then 1 else 0) - (if f 1 < y 1 then 1 else 0) := by
  fin_cases e <;> simp [wt, step, h] <;> split_ifs <;> omega

/-- The winding number of the circuit about the face `f`. -/
def wind [NeZero m] (f : Z2) : ℤ := ∑ k, wt f (l.x k) (l.d k)

theorem sum_shift_sub [NeZero m] (g : Z2 → ℤ) : ∑ k, (g (l.x k + step (l.d k)) - g (l.x k)) = 0 := by
  simp only [← l.next, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun k => g (l.x k)

theorem wind_horizontal [NeZero m] (f : Z2) : l.wind f - l.wind (f + step 0)
    = ∑ k, ((if l.d k = 1 ∧ l.x k = f + step 0 then 1 else 0)
      - (if l.d k = 3 ∧ l.x k = f + step 0 + step 1 then (1 : ℤ) else 0)) := by
  rw [wind, wind, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => wt_horizontal _ _ _

theorem wind_vertical [NeZero m] (f : Z2) : l.wind f - l.wind (f - step 1)
    = ∑ k, ((if l.d k = 0 ∧ l.x k = f then 1 else 0) - (if l.d k = 2 ∧ l.x k = f + step 0 then (1 : ℤ) else 0)) := by
  rw [wind, wind, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => wt_vertical f (l.x k) (l.d k),
    Finset.sum_sub_distrib, l.sum_shift_sub fun y => if f 0 < y 0 ∧ y 1 = f 1 then 1 else 0, sub_zero]

/-- Between neighbouring faces round a vertex the winding number counts the steps along their common edge. -/
theorem wind_jump [NeZero m] (v : Z2) (q : Fin 4) : l.wind (face v q) - l.wind (face v (q - 1))
    = ∑ k, ((if l.d k = q ∧ l.x k = v then 1 else 0) - (if l.d k = q + 2 ∧ l.x k = v + step q then (1 : ℤ) else 0)) := by
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases q
  · show l.wind (face v 0) - l.wind (face v 3) = ∑ k, ((if l.d k = 0 ∧ l.x k = v then 1 else 0)
      - (if l.d k = 2 ∧ l.x k = v + step 0 then (1 : ℤ) else 0))
    rw [face_zero, face_three, l.wind_vertical]
  · show l.wind (face v 1) - l.wind (face v 0) = ∑ k, ((if l.d k = 1 ∧ l.x k = v then 1 else 0)
      - (if l.d k = 3 ∧ l.x k = v + step 1 then (1 : ℤ) else 0))
    rw [face_zero, face_one]
    have h := l.wind_horizontal (v - step 0)
    rwa [sub_add_cancel] at h
  · show l.wind (face v 2) - l.wind (face v 1) = ∑ k, ((if l.d k = 2 ∧ l.x k = v then 1 else 0)
      - (if l.d k = 0 ∧ l.x k = v + step 2 then (1 : ℤ) else 0))
    rw [face_two, face_one]
    have h := l.wind_vertical (v - step 0)
    rw [sub_add_cancel] at h
    rw [← neg_sub, h, ← Finset.sum_neg_distrib, s2, ← sub_eq_add_neg]
    exact Finset.sum_congr rfl fun k _ => neg_sub _ _
  · show l.wind (face v 3) - l.wind (face v 2) = ∑ k, ((if l.d k = 3 ∧ l.x k = v then 1 else 0)
      - (if l.d k = 1 ∧ l.x k = v + step 3 then (1 : ℤ) else 0))
    rw [face_three, face_two]
    have h := l.wind_horizontal (v - step 0 - step 1)
    rw [show v - step 0 - step 1 + step 0 = v - step 1 by abel, sub_add_cancel] at h
    rw [← neg_sub, h, ← Finset.sum_neg_distrib, s3, ← sub_eq_add_neg]
    exact Finset.sum_congr rfl fun k _ => neg_sub _ _

/-- Off the circuit the four faces round a vertex have the same winding number. -/
theorem wind_off [NeZero m] (v : Z2) (hv : ∀ k, l.x k ≠ v) (q : Fin 4) : l.wind (face v q) = l.wind v := by
  have h : ∀ q : Fin 4, l.wind (face v q) - l.wind (face v (q - 1)) = 0 := by
    intro q
    rw [l.wind_jump]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg fun h => hv k h.2, if_neg, sub_zero]
    intro h
    apply hv (k + 1)
    rw [l.next, h.1, h.2, step_add_two', add_neg_cancel_right]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [show (1 : Fin 4) - 1 = 0 by decide] at h1
  rw [show (2 : Fin 4) - 1 = 1 by decide] at h2
  rw [show (3 : Fin 4) - 1 = 2 by decide] at h3
  conv_rhs => rw [← face_zero v]
  fin_cases q <;> simp <;> omega

/-- The reverse of the incoming step at `x j`. -/
def rin (j : ZMod m) : Fin 4 := l.d (j - 1) + 2

theorem out_ne_rin (j : ZMod m) : l.d j ≠ l.rin j := l.no_reversal j

theorem wind_on [NeZero m] (j : ZMod m) (q : Fin 4) : l.wind (face (l.x j) q) - l.wind (face (l.x j) (q - 1))
    = (if q = l.d j then 1 else 0) - (if q = l.rin j then 1 else 0) := by
  rw [l.wind_jump, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · by_cases h : q = l.d j
      · rw [if_pos ⟨h.symm, rfl⟩, if_pos h]
      · rw [if_neg fun h' => h h'.1.symm, if_neg h]
    · intro k _ hk
      exact if_neg fun h => hk (l.inj h.2)
    · exact fun h => absurd (Finset.mem_univ _) h
  · have into : ∀ k, l.d k = q + 2 → l.x k = l.x j + step q → k = j - 1 := by
      intro k h1 h2
      have : l.x (k + 1) = l.x j := by rw [l.next, h1, h2, step_add_two', add_neg_cancel_right]
      exact eq_sub_of_add_eq (l.inj this)
    have hq : ∀ a b : Fin 4, a = b + 2 ↔ b = a + 2 := by decide
    have hpos : l.x (j - 1) = l.x j + step (l.rin j) := by
      rw [rin, step_add_two', l.prev j, add_neg_cancel_right]
    rw [Finset.sum_eq_single (j - 1)]
    · by_cases h : q = l.rin j
      · rw [if_pos ⟨(hq _ _).1 h, h ▸ hpos⟩, if_pos h]
      · rw [if_neg fun h' => h ((hq _ _).2 h'.1), if_neg h]
    · intro k _ hk
      exact if_neg fun h => hk (into k h.1 h.2)
    · exact fun h => absurd (Finset.mem_univ _) h

theorem round_vertex (f : Fin 4 → ℤ) (o r : Fin 4) (h : o ≠ r)
    (hf : ∀ q, f q - f (q - 1) = (if q = o then 1 else 0) - (if q = r then 1 else 0)) (q : Fin 4) :
    f q = f (o - 1) + if (q - o).val < (r - o).val then 1 else 0 := by
  have h0 := hf 0
  have h1 := hf 1
  have h2 := hf 2
  have h3 := hf 3
  rw [show (0 : Fin 4) - 1 = 3 by decide] at h0
  rw [show (1 : Fin 4) - 1 = 0 by decide] at h1
  rw [show (2 : Fin 4) - 1 = 1 by decide] at h2
  rw [show (3 : Fin 4) - 1 = 2 by decide] at h3
  have em : (-1 : Fin 4) = 3 ∧ (-2 : Fin 4) = 2 ∧ (-3 : Fin 4) = 1 := by decide
  fin_cases o <;> fin_cases r <;> fin_cases q <;> simp [em.1, em.2.1, em.2.2] at h h0 h1 h2 h3 ⊢ <;> omega

/-- The winding numbers round a vertex of the circuit: one more on the faces from the outgoing step to the incoming. -/
theorem wind_face [NeZero m] (j : ZMod m) (q : Fin 4) : l.wind (face (l.x j) q)
    = l.wind (face (l.x j) (l.d j - 1)) + if (q - l.d j).val < (l.rin j - l.d j).val then 1 else 0 :=
  round_vertex (fun q => l.wind (face (l.x j) q)) _ _ (l.out_ne_rin j) (l.wind_on j) q

theorem wind_left [NeZero m] (j : ZMod m) :
    l.wind (face (l.x j) (l.d j)) = l.wind (face (l.x j) (l.d j - 1)) + 1 := by
  have h : ∀ o r : Fin 4, o ≠ r → (o - o).val < (r - o).val := by decide
  rw [l.wind_face j (l.d j), if_pos (h _ _ (l.out_ne_rin j))]

/-- The face to the left of the circuit is the same winding number all along. -/
theorem wind_left_prev [NeZero m] (j : ZMod m) :
    l.wind (face (l.x (j - 1)) (l.d (j - 1))) = l.wind (face (l.x j) (l.d j)) := by
  have h : ∀ o r : Fin 4, o ≠ r → (r - 1 - o).val < (r - o).val := by decide
  have e : l.d (j - 1) + 1 = l.rin j - 1 := by
    have : ∀ a : Fin 4, a + 1 = a + 2 - 1 := by decide
    exact this _
  rw [← face_step, ← l.prev, e, l.wind_face j (l.rin j - 1), if_pos (h _ _ (l.out_ne_rin j)), l.wind_left]

/-- Outside the first row the winding number vanishes, so the faces to the right of the circuit have winding 0. -/
theorem wind_right [NeZero m] (j : ZMod m) : l.wind (face (l.x j) (l.d j - 1)) = 0 := by
  have base : l.wind (face (l.x 0) (l.d 0 - 1)) = 0 := by
    rw [l.east, show (0 : Fin 4) - 1 = 3 by decide, face_three]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := l.low k
    have h2 := l.low (k + 1)
    rw [l.next] at h2
    unfold wt
    rw [if_neg, if_neg, sub_zero]
    · rintro ⟨e, h, -⟩
      rw [e] at h2
      simp [step] at h h2
      omega
    · rintro ⟨-, h, -⟩
      simp [step] at h
      omega
  have const : ∀ n : ℕ, l.wind (face (l.x n) (l.d n)) = l.wind (face (l.x 0) (l.d 0)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      have h := l.wind_left_prev ((n + 1 : ℕ) : ZMod m)
      rw [show ((n + 1 : ℕ) : ZMod m) - 1 = (n : ZMod m) by push_cast; ring] at h
      rw [← h, ih]
  have h := const j.val
  rw [ZMod.natCast_zmod_val, l.wind_left, l.wind_left, base] at h
  omega

theorem wind_box [NeZero m] {p q : Z2} (hmem : ∀ k, l.x k ∈ Set.Icc p q) {f : Z2} (hf : l.wind f ≠ 0) :
    f ∈ Set.Icc p q := by
  have lo : ∀ k i, p i ≤ l.x k i := fun k i => (hmem k).1 i
  have hi : ∀ k i, l.x k i ≤ q i := fun k i => (hmem k).2 i
  have h0 : p 0 ≤ f 0 := by
    by_contra h
    apply hf
    have : ∀ k, wt f (l.x k) (l.d k) = (if f 1 < (l.x k + step (l.d k)) 1 then 1 else 0)
        - (if f 1 < l.x k 1 then 1 else 0) := fun k => wt_height _ _ _ (by have := lo k 0; omega)
    rw [wind, Finset.sum_congr rfl fun k _ => this k]
    exact l.sum_shift_sub fun y => if f 1 < y 1 then 1 else 0
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have a1 := lo k 1
  have a2 := hi k 1
  have a3 := hi k 0
  have a4 := lo (k + 1) 1
  have a5 := hi (k + 1) 1
  rw [l.next] at a4 a5
  have key : f 0 < q 0 ∧ p 1 ≤ f 1 ∧ f 1 < q 1 := by
    unfold wt at hk
    split_ifs at hk with c1 c2 c2
    · exact absurd (c1.1.symm.trans c2.1) (by decide)
    · obtain ⟨e, h1, h2⟩ := c1
      rw [e] at a4 a5
      simp [step] at a4 a5
      omega
    · obtain ⟨e, h1, h2⟩ := c2
      rw [e] at a4 a5
      simp [step] at a4 a5
      omega
    · exact absurd (sub_zero _) hk
  have all : ∀ i : Fin 2, p i ≤ f i ∧ f i ≤ q i := by
    rw [Fin.forall_fin_two]
    exact ⟨⟨h0, key.1.le⟩, key.2.1, key.2.2.le⟩
  exact ⟨fun i => (all i).1, fun i => (all i).2⟩

/-- Some vertex of the circuit has its top arrow outside the interior angle. -/
theorem exists_not_wraps [NeZero m] {p q : Z2} {u : Z2 → ℤ} (hac : AcyclicOn u (Set.Icc p q))
    (hmem : ∀ k, l.x k ∈ Set.Icc p q) : ∃ j, ¬ Wraps (topDir (u (l.x j))) (l.d j) (l.rin j) := by
  by_contra hw
  push Not at hw
  have spec : ∀ t o r : Fin 4, o ≠ r → Wraps t o r → t = r ∨ (t - o).val < (r - o).val := by decide
  refine not_acyclicOn_of_closed (u := u) (R := Set.Icc p q) {v | (∃ k, l.x k = v) ∨ l.wind v = 1} ?_ ?_ ?_ ?_ hac
  rotate_left
  · exact ⟨l.x 0, Or.inl ⟨0, rfl⟩⟩
  · rintro v (⟨k, rfl⟩ | hv)
    · exact hmem k
    · exact l.wind_box hmem (by omega)
  · intro v hv
    unfold topSite
    by_cases hc : ∃ k, l.x k = v
    · obtain ⟨j, rfl⟩ := hc
      rcases spec _ _ _ (l.out_ne_rin j) (hw j) with h | h
      · left
        refine ⟨j - 1, ?_⟩
        rw [h, rin, step_add_two', l.prev j, add_neg_cancel_right]
      · by_cases hy : ∃ k, l.x k = l.x j + step (topDir (u (l.x j)))
        · exact Or.inl hy
        · right
          rw [← l.wind_off _ (fun k hk => hy ⟨k, hk⟩) (topDir (u (l.x j)) + 1), face_step, l.wind_face, if_pos h,
            l.wind_right, zero_add]
    · have hv1 : l.wind v = 1 := hv.resolve_left hc
      by_cases hy : ∃ k, l.x k = v + step (topDir (u v))
      · exact Or.inl hy
      · right
        rw [← l.wind_off _ (fun k hk => hy ⟨k, hk⟩) (topDir (u v) + 1), face_step,
          l.wind_off _ (fun k hk => hc ⟨k, hk⟩), hv1]
  · refine (Set.finite_Icc p q).subset ?_
    rintro v (⟨k, rfl⟩ | hv)
    · exact hmem k
    · exact l.wind_box hmem (by omega)

theorem bound [NeZero m] {p q : Z2} {u : Z2 → ℤ} (hac : AcyclicOn u (Set.Icc p q))
    (hmem : ∀ k, l.x k ∈ Set.Icc p q) : |∑ k, along (errField u) (l.d k) (l.x k)| ≤ (m : ℝ) / 2 := by
  set W : ZMod m → ℝ := fun k => if Wraps (topDir (u (l.x k))) (l.d k) (l.rin k) then 1 else 0 with hW
  have hsum : ∑ k, along (errField u) (l.d k) (l.x k)
      = ∑ k, (pp u (l.d k) (l.x k) - pp u (l.rin k) (l.x k)) := by
    simp only [along_eq, ← l.next, Finset.sum_sub_distrib]
    congr 1
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun k => pp u (l.rin k) (l.x k)
    simp only [Equiv.coe_addRight, rin, add_sub_cancel_right] at h
    exact h
  have hterm : ∀ k, pp u (l.d k) (l.x k) - pp u (l.rin k) (l.x k)
      = (2 - (turn (l.d (k - 1)) (l.d k) : ℝ)) / 4 - W k := by
    intro k
    rw [pp_sub]
    have h := congrArg (fun j : ℤ => (j : ℝ)) (val_turn _ _ (l.no_reversal k))
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] at h
    simp only [hW, rin, h]
  have hturn : ∑ k, (turn (l.d (k - 1)) (l.d k) : ℝ) = 4 := by exact_mod_cast l.sum_turn
  have hW0 : 0 ≤ ∑ k, W k := Finset.sum_nonneg fun k _ => by
    simp only [hW]
    split_ifs <;> norm_num
  have hW1 : ∑ k, W k ≤ (m : ℝ) - 1 := by
    obtain ⟨j, hj⟩ := l.exists_not_wraps hac hmem
    have h : ∀ k, W k ≤ 1 - if k = j then 1 else 0 := by
      intro k
      by_cases hk : k = j
      · subst hk
        simp only [hW, if_neg hj]
        simp
      · simp only [hW, if_neg hk]
        split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun k _ => h k).trans_eq ?_
    simp [Finset.sum_sub_distrib]
  rw [hsum, Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, hturn]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [abs_le]
  constructor <;> linarith

end Loop

/-! ### Paths -/

theorem ang_mul {c : ℂ} (hc : c ≠ 0) (a b : ℂ) : ang (c * a) (c * b) = ang a b := by
  unfold ang
  rw [mul_div_mul_left _ _ hc]

theorem abs_arg_sub_arg {a b : ℂ} (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) : |arg a - arg b| ≤ Real.pi := by
  have h1 := arg_nonneg_iff.2 ha
  have h2 := arg_nonneg_iff.2 hb
  have h3 := arg_le_pi a
  have h4 := arg_le_pi b
  rw [abs_le]
  constructor <;> linarith

/-- A simple path that starts and ends on the boundary of half planes holding it turns at most
four quarter turns. -/
theorem abs_sum_turn_le {z : ℕ → Z2} {d : ℕ → Fin 4} {n : ℕ} (hn : 1 ≤ n) (hinj : Set.InjOn z (Set.Iic n))
    (hstep : ∀ k < n, z (k + 1) = z k + step (d k)) (hrev : ∀ k, k + 1 < n → d (k + 1) ≠ d k + 2)
    {ρ σ : ℂ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (h0 : ∀ i ≤ n, 0 ≤ (ρ * (toC (z i) - toC (z 0))).im)
    (h1 : ∀ i ≤ n, 0 ≤ (σ * (toC (z i) - toC (z n))).im) :
    |∑ k ∈ Finset.range (n - 1), turn (d k) (d (k + 1))| ≤ 4 := by
  have H := sum_turning (z := z) (n := n) (d := d) hinj hstep hrev n le_rfl
  have S1 : ∑ j ∈ Finset.range (n - 1), ang (sec z 0 (j + 1)) (sec z 0 (j + 2))
      = arg (ρ * sec z 0 n) - arg (ρ * sec z 0 1) := by
    have h := sum_ang_of_im_nonneg (fun j => ρ * sec z 0 (j + 1)) (n - 1)
      (fun i hi => mul_ne_zero hρ (sec_ne_zero hinj (Nat.succ_pos i) (by omega)))
      (fun i hi => h0 (i + 1) (by omega))
      (fun i hi => by
        rw [ang_mul hρ]
        exact abs_ang_sec_right hinj hstep (Nat.succ_pos i) (by omega))
    simp only [ang_mul hρ] at h
    rwa [show n - 1 + 1 = n by omega] at h
  have S2 : ∑ i ∈ Finset.range (n - 1), ang (sec z i n) (sec z (i + 1) n)
      = arg (-σ * sec z (n - 1) n) - arg (-σ * sec z 0 n) := by
    have hσ' : -σ ≠ 0 := neg_ne_zero.2 hσ
    have h := sum_ang_of_im_nonneg (fun i => -σ * sec z i n) (n - 1)
      (fun i hi => mul_ne_zero hσ' (sec_ne_zero hinj (by omega) le_rfl))
      (fun i hi => by
        have h := h1 i (by omega)
        rwa [show -σ * sec z i n = σ * (toC (z i) - toC (z n)) by unfold sec; ring])
      (fun i hi => by
        rw [ang_mul hσ']
        exact abs_ang_sec_left hinj hstep (by omega) le_rfl)
    simp only [ang_mul hσ'] at h
    exact h
  have D : ∑ k ∈ Finset.range (n - 1), ang (sec z k (k + 1)) (sec z (k + 1) (k + 2))
      = (∑ k ∈ Finset.range (n - 1), (turn (d k) (d (k + 1)) : ℝ)) * (Real.pi / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have es : ∀ k < n, sec z k (k + 1) = toC (step (d k)) := by
      intro k hk
      rw [sec, ← toC_sub, hstep k hk, add_sub_cancel_left]
    rw [es k (by omega), es (k + 1) (by omega), ang_step (hrev k (by omega))]
  have B1 : |arg (ρ * sec z 0 n) - arg (ρ * sec z 0 1)| ≤ Real.pi :=
    abs_arg_sub_arg (h0 n le_rfl) (h0 1 hn)
  have B2 : |arg (-σ * sec z (n - 1) n) - arg (-σ * sec z 0 n)| ≤ Real.pi := by
    have e : ∀ i, -σ * sec z i n = σ * (toC (z i) - toC (z n)) := by
      intro i
      unfold sec
      ring
    rw [e, e]
    exact abs_arg_sub_arg (h1 _ (by omega)) (h1 0 (by omega))
  rw [D, S1, S2] at H
  have hB : |(∑ k ∈ Finset.range (n - 1), (turn (d k) (d (k + 1)) : ℝ)) * (Real.pi / 2)| ≤ 4 * (Real.pi / 2) := by
    rw [H]
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at hB
  have := le_of_mul_le_mul_right hB (by positivity)
  exact_mod_cast this

/-- A site of the rim of a rectangle lies on the boundary of a half plane holding the rectangle. -/
theorem exists_halfplane {p q v : Z2} (hv : v ∈ Set.Icc p q \ inner p q) :
    ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ w ∈ Set.Icc p q, 0 ≤ (ρ * (toC w - toC v)).im := by
  obtain ⟨hv1, hv2⟩ := hv
  have : ∃ i, v i = p i ∨ v i = q i := by
    by_contra h
    push Not at h
    exact hv2 fun i => ⟨lt_of_le_of_ne (hv1.1 i) (h i).1.symm, lt_of_le_of_ne (hv1.2 i) (h i).2⟩
  obtain ⟨i, hi⟩ := this
  have key : ∀ (ρ : ℂ), ρ ≠ 0 → (∀ w ∈ Set.Icc p q, 0 ≤ (ρ * (toC w - toC v)).im) →
      ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ w ∈ Set.Icc p q, 0 ≤ (ρ * (toC w - toC v)).im := fun ρ h1 h2 => ⟨ρ, h1, h2⟩
  fin_cases i <;> rcases hi with h | h <;> simp only [Fin.zero_eta, Fin.mk_one] at h
  · refine key I I_ne_zero fun w hw => ?_
    have : p 0 ≤ w 0 := hw.1 0
    simp only [toC, mul_im, I_re, I_im, sub_re, sub_im, zero_mul, one_mul, zero_add]
    rw [sub_nonneg, Int.cast_le]
    omega
  · refine key (-I) (neg_ne_zero.2 I_ne_zero) fun w hw => ?_
    have : w 0 ≤ q 0 := hw.2 0
    simp only [toC, mul_im, neg_im, I_re, I_im, sub_re, sub_im, zero_mul, zero_add, neg_mul,
      one_mul, neg_sub]
    rw [sub_nonneg, Int.cast_le]
    omega
  · refine key 1 one_ne_zero fun w hw => ?_
    have : p 1 ≤ w 1 := hw.1 1
    simp only [toC, one_mul, sub_im]
    rw [sub_nonneg, Int.cast_le]
    omega
  · refine key (-1) (neg_ne_zero.2 one_ne_zero) fun w hw => ?_
    have : w 1 ≤ q 1 := hw.2 1
    simp only [toC, neg_mul, one_mul, sub_im, neg_sub]
    rw [sub_nonneg, Int.cast_le]
    omega

theorem abs_pp_le (u : Z2 → ℤ) (d : Fin 4) (x : Z2) : |pp u d x| ≤ 3 / 4 := by
  unfold pp
  have h1 : 0 ≤ (u x + kap d) % 4 := by omega
  have h2 : (u x + kap d) % 4 ≤ 3 := by omega
  have h1' : (0 : ℝ) ≤ (((u x + kap d) % 4 : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : (((u x + kap d) % 4 : ℤ) : ℝ) ≤ 3 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

end AlignedRotor.Circuit

namespace AlignedRotor

open AlignedRotor.Circuit

theorem PathBound_holds : PathBound := by
  refine ⟨2, two_pos, fun p q u _ m x d hm hinj hstp h0 hlast hint => ?_⟩
  have hmem : ∀ k ≤ m, x k ∈ Set.Icc p q := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact h0.1
    rcases hk.eq_or_lt with rfl | hkm
    · exact hlast.1
    · have h := hint k hk0 hkm
      exact ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩
  have hrev : ∀ k, k + 1 < m → d (k + 1) ≠ d k + 2 := by
    intro k hk h
    have h1 : x (k + 2) = x k := by
      rw [hstp (k + 1) hk, hstp k (by omega), h, step_add_two']
      abel
    have := hinj (Set.mem_Iic.2 (by omega : k + 2 ≤ m)) (Set.mem_Iic.2 (by omega : k ≤ m)) h1
    omega
  obtain ⟨ρ, hρ, h0'⟩ := exists_halfplane h0
  obtain ⟨σ, hσ, h1'⟩ := exists_halfplane hlast
  have hT := abs_sum_turn_le hm hinj hstp hrev hρ hσ (fun i hi => h0' _ (hmem i hi)) (fun i hi => h1' _ (hmem i hi))
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hT
  have hsum : ∑ k ∈ Finset.range (n + 1), along (errField u) (d k) (x k)
      = ∑ k ∈ Finset.range n, (pp u (d (k + 1)) (x (k + 1)) - pp u (d k + 2) (x (k + 1)))
        + (pp u (d 0) (x 0) - pp u (d n + 2) (x (n + 1))) := by
    have h1 : ∀ k ∈ Finset.range (n + 1), along (errField u) (d k) (x k)
        = pp u (d k) (x k) - pp u (d k + 2) (x (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [along_eq, hstp k hk]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_range_succ' (fun k => pp u (d k) (x k)),
      Finset.sum_range_succ (fun k => pp u (d k + 2) (x (k + 1)))]
    ring
  have hterm : ∀ k ∈ Finset.range n,
      |pp u (d (k + 1)) (x (k + 1)) - pp u (d k + 2) (x (k + 1)) + (turn (d k) (d (k + 1)) : ℝ) / 4| ≤ 1 / 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [pp_sub]
    have h := congrArg (fun j : ℤ => (j : ℝ)) (val_turn _ _ (hrev k (by omega)))
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_ofNat] at h
    rw [h, abs_le]
    split_ifs <;> constructor <;> linarith
  have hmid : |∑ k ∈ Finset.range n, (pp u (d (k + 1)) (x (k + 1)) - pp u (d k + 2) (x (k + 1))
      + (turn (d k) (d (k + 1)) : ℝ) / 4)| ≤ (n : ℝ) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hmid
  have hT' : |∑ k ∈ Finset.range n, (turn (d k) (d (k + 1)) : ℝ)| ≤ 4 := by exact_mod_cast hT
  rw [hsum]
  have e1 := abs_le.1 (abs_pp_le u (d 0) (x 0))
  have e2 := abs_le.1 (abs_pp_le u (d n + 2) (x (n + 1)))
  have e3 := abs_le.1 hmid
  have e4 := abs_le.1 hT'
  rw [abs_le]
  push_cast
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

theorem along_rev (u : Z2 → ℤ) (d : Fin 4) (x : Z2) :
    along (errField u) (d + 2) (x + step d) = -along (errField u) d x := by
  have h : ∀ d : Fin 4, d + 2 + 2 = d := by decide
  rw [along_eq, along_eq, h, step_add_two', add_neg_cancel_right, neg_sub]

theorem CircuitBound_holds : CircuitBound := by
  intro p q u hac m _ x d hinj hmem hnext
  have hm0 := NeZero.ne m
  by_cases hm : 3 ≤ m
  swap
  · rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exfalso
      have h := hnext 0
      rw [show (0 : ZMod 1) + 1 = 0 from Subsingleton.elim _ _] at h
      have hs : ∀ e : Fin 4, step e ≠ 0 := by decide
      exact hs (d 0) (by simpa using h)
    · have h0 := hnext 0
      have h1 := hnext 1
      rw [zero_add] at h0
      rw [show (1 : ZMod 2) + 1 = 0 by decide] at h1
      have hs : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
      have e : d 1 = d 0 + 2 := by
        refine hs _ _ ?_
        have h2 : x 0 = x 0 + (step (d 0) + step (d 1)) := by rw [← add_assoc, ← h0, ← h1]
        exact (left_eq_add.1 h2)
      have hsum : ∑ k : ZMod 2, along (errField u) (d k) (x k)
          = along (errField u) (d 0) (x 0) + along (errField u) (d 1) (x 1) := Fin.sum_univ_two _
      rw [hsum, e, h0, along_rev, add_neg_cancel, abs_zero]
      positivity
  -- start at the leftmost of the lowest sites
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k => toLex (x k 1, x k 0)) Finset.univ_nonempty
  set x₁ : ZMod m → Z2 := fun k => x (k + k₀) with hx₁
  set d₁ : ZMod m → Fin 4 := fun k => d (k + k₀) with hd₁
  have hsum₁ : ∑ k, along (errField u) (d k) (x k) = ∑ k, along (errField u) (d₁ k) (x₁ k) :=
    (Equiv.sum_comp (Equiv.addRight k₀) fun k => along (errField u) (d k) (x k)).symm
  have inj₁ : Function.Injective x₁ := fun a b h => add_right_cancel (hinj h)
  have next₁ : ∀ k, x₁ (k + 1) = x₁ k + step (d₁ k) := by
    intro k
    simp only [hx₁, hd₁]
    rw [add_right_comm]
    exact hnext _
  have low₁ : ∀ k, x₁ 0 1 ≤ x₁ k 1 := by
    intro k
    have h := Prod.Lex.le_iff.1 (hk₀ (k + k₀) (Finset.mem_univ _))
    simp only [ofLex_toLex] at h
    simp only [hx₁, zero_add]
    omega
  have left₁ : ∀ k, x₁ k 1 = x₁ 0 1 → x₁ 0 0 ≤ x₁ k 0 := by
    intro k hk
    have h := Prod.Lex.le_iff.1 (hk₀ (k + k₀) (Finset.mem_univ _))
    simp only [ofLex_toLex] at h
    simp only [hx₁, zero_add] at hk ⊢
    omega
  have mem₁ : ∀ k, x₁ k ∈ Set.Icc p q := fun k => hmem _
  rw [hsum₁]
  have four : ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
  -- the first step goes east or north
  rcases four (d₁ 0) with e | e | e | e
  · exact Loop.bound ⟨hm, x₁, d₁, inj₁, next₁, low₁, left₁, e⟩ hac mem₁
  swap
  · exfalso
    have h := next₁ 0
    rw [zero_add, e] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [step] at h0 h1
    have := left₁ 1 (by omega)
    omega
  swap
  · exfalso
    have h := next₁ 0
    rw [zero_add, e] at h
    have h1 := congrFun h 1
    simp [step] at h1
    have := low₁ 1
    omega
  -- north: go round the other way
  have prev₁ : x₁ 0 = x₁ (-1) + step (d₁ (-1)) := by
    rw [← next₁, neg_add_cancel]
  have two : (2 : ZMod m) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have back : d₁ (-1) = 2 := by
    have h0 := congrFun prev₁ 0
    have h1 := congrFun prev₁ 1
    rcases four (d₁ (-1)) with b | b | b | b
    · rw [b] at h0 h1
      simp [step] at h0 h1
      have := left₁ (-1) (by omega)
      omega
    · rw [b] at h1
      simp [step] at h1
      have := low₁ (-1)
      omega
    · exact b
    · have h2 : x₁ (-1) = x₁ (0 + 1) := by
        rw [next₁, e]
        rw [b] at h0 h1
        funext i
        fin_cases i
        · simp [step] at h0 ⊢
          omega
        · simp [step] at h1 ⊢
          omega
      have h3 := inj₁ h2
      exact absurd (show (2 : ZMod m) = 0 by linear_combination (-1 : ZMod m) * h3) two
  set x₂ : ZMod m → Z2 := fun k => x₁ (-k) with hx₂
  set d₂ : ZMod m → Fin 4 := fun k => d₁ (-1 - k) + 2 with hd₂
  have before : ∀ k : ZMod m, x₁ (-k) = x₁ (-1 - k) + step (d₁ (-1 - k)) := by
    intro k
    rw [← next₁]
    exact congrArg x₁ (by ring)
  have inj₂ : Function.Injective x₂ := fun a b h => neg_injective (inj₁ h)
  have next₂ : ∀ k, x₂ (k + 1) = x₂ k + step (d₂ k) := by
    intro k
    simp only [hx₂, hd₂]
    rw [before k, step_add_two', add_neg_cancel_right]
    exact congrArg x₁ (by ring)
  have z₂ : x₂ 0 = x₁ 0 := congrArg x₁ neg_zero
  have low₂ : ∀ k, x₂ 0 1 ≤ x₂ k 1 := fun k => z₂ ▸ low₁ _
  have left₂ : ∀ k, x₂ k 1 = x₂ 0 1 → x₂ 0 0 ≤ x₂ k 0 := fun k => z₂ ▸ left₁ _
  have east₂ : d₂ 0 = 0 := by
    simp only [hd₂, sub_zero, back]
    decide
  have hsum₂ : ∑ k, along (errField u) (d₂ k) (x₂ k) = -∑ k, along (errField u) (d₁ k) (x₁ k) := by
    have h : ∀ k, along (errField u) (d₂ k) (x₂ k) = -along (errField u) (d₁ (-1 - k)) (x₁ (-1 - k)) := by
      intro k
      simp only [hx₂, hd₂]
      rw [before k, along_rev]
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_neg_distrib]
    exact congrArg _ (Equiv.sum_comp (Equiv.subLeft (-1 : ZMod m)) fun k => along (errField u) (d₁ k) (x₁ k))
  have h := Loop.bound ⟨hm, x₂, d₂, inj₂, next₂, low₂, left₂, east₂⟩ hac (fun k => mem₁ _)
  change |∑ k, along (errField u) (d₂ k) (x₂ k)| ≤ (m : ℝ) / 2 at h
  rwa [hsum₂, abs_neg] at h

end AlignedRotor

/-! ### The energy inequality: removal of circuits and rim-to-rim paths along the flow -/

namespace AlignedRotor.Circuit

open AlignedRotor

/-- The edge used by the step from `v` in direction `d`. -/
def edgeOf (v : Z2) (d : Fin 4) : Fin 2 × Z2 := ((![0, 1, 0, 1] : Fin 4 → Fin 2) d, if d = 0 ∨ d = 1 then v else v + step d)

/-- The orientation of that step on its edge. -/
def sgn (d : Fin 4) : ℤ := (![1, 1, -1, -1] : Fin 4 → ℤ) d

/-- The incidence of an edge at a site: `1` at its tail, `-1` at its head. -/
def inc (e : Fin 2 × Z2) (w : Z2) : ℤ := (if e.2 = w then 1 else 0) - (if e.2 + unitStep e.1 = w then 1 else 0)

theorem along_edge (b : Fin 2 → Z2 → ℝ) (d : Fin 4) (v : Z2) :
    along b d v = (sgn d : ℝ) * b (edgeOf v d).1 (edgeOf v d).2 := by
  fin_cases d <;> simp [along, edgeOf, sgn]

theorem sgn_sq (d : Fin 4) : sgn d * sgn d = 1 := by revert d; decide

theorem edge_ends (v : Z2) (d : Fin 4) :
    ((edgeOf v d).2 = v ∧ (edgeOf v d).2 + unitStep (edgeOf v d).1 = v + step d ∧ sgn d = 1) ∨
    ((edgeOf v d).2 = v + step d ∧ (edgeOf v d).2 + unitStep (edgeOf v d).1 = v ∧ sgn d = -1) := by
  fin_cases d
  · refine Or.inl ⟨rfl, ?_, rfl⟩
    show v + unitStep 0 = v + step 0
    rw [step_zero]
  · refine Or.inl ⟨rfl, ?_, rfl⟩
    show v + unitStep 1 = v + step 1
    rw [step_one]
  · refine Or.inr ⟨rfl, ?_, rfl⟩
    show v + step 2 + unitStep 0 = v
    rw [step_two, neg_add_cancel_right]
  · refine Or.inr ⟨rfl, ?_, rfl⟩
    show v + step 3 + unitStep 1 = v
    rw [step_three, neg_add_cancel_right]

theorem sgn_inc (v w : Z2) (d : Fin 4) :
    sgn d * inc (edgeOf v d) w = (if v = w then 1 else 0) - (if v + step d = w then 1 else 0) := by
  rcases edge_ends v d with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [inc, h2, h1, h3, one_mul]
  · rw [inc, h2, h1, h3]
    ring

theorem mem_edges {p q : Z2} {e : Fin 2 × Z2} : e ∈ edges p q ↔ e.2 ∈ Set.Icc p q ∧ e.2 + unitStep e.1 ∈ Set.Icc p q := by
  simp [edges]

theorem edgeOf_mem {p q v : Z2} {d : Fin 4} : edgeOf v d ∈ edges p q ↔ v ∈ Set.Icc p q ∧ v + step d ∈ Set.Icc p q := by
  rw [mem_edges]
  rcases edge_ends v d with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h2, h1]
  · rw [h2, h1, and_comm]

theorem edge_eq {v v' : Z2} {d d' : Fin 4} (h : edgeOf v d = edgeOf v' d') :
    (v' = v ∧ d' = d) ∨ (v' = v + step d ∧ v = v' + step d') := by
  have hs : ∀ a b : Fin 4, step a = step b → a = b := by decide
  have h0 : ∀ a : Fin 4, step a ≠ 0 := by decide
  have ne : v + step d ≠ v := fun h => h0 d (add_eq_left.1 h)
  have key : ∀ w, sgn d' * ((if v = w then 1 else 0) - (if v + step d = w then (1 : ℤ) else 0))
      = sgn d * ((if v' = w then 1 else 0) - (if v' + step d' = w then 1 else 0)) := by
    intro w
    rw [← sgn_inc, ← sgn_inc, h]
    ring
  have nz : ∀ a : Fin 4, sgn a ≠ 0 := by decide
  by_cases h1 : v' = v
  · refine Or.inl ⟨h1, ?_⟩
    have k := key (v + step d)
    rw [if_neg ne.symm, if_pos rfl, h1, if_neg ne.symm] at k
    by_cases h2 : v + step d' = v + step d
    · exact hs _ _ (add_left_cancel h2)
    · rw [if_neg h2] at k
      simp [nz] at k
  · have h2 : v' + step d' = v := by
      by_contra h2
      have k := key v
      rw [if_pos rfl, if_neg ne, if_neg h1, if_neg h2] at k
      simp [nz] at k
    refine Or.inr ⟨?_, h2.symm⟩
    by_contra h3
    have k := key (v + step d)
    rw [if_neg ne.symm, if_pos rfl, if_neg h3, h2, if_neg ne.symm] at k
    simp [nz] at k

theorem edgeOf_rev (v : Z2) (d : Fin 4) : edgeOf (v + step d) (d + 2) = edgeOf v d ∧ sgn (d + 2) = -sgn d := by
  fin_cases d
  · refine ⟨?_, rfl⟩
    show (0, v + step 0 + step 2) = (0, v)
    rw [step_zero, step_two, add_neg_cancel_right]
  · refine ⟨?_, rfl⟩
    show (1, v + step 1 + step 3) = (1, v)
    rw [step_one, step_three, add_neg_cancel_right]
  · refine ⟨?_, rfl⟩
    show (0, v + step 2) = (0, v + step 2)
    rfl
  · refine ⟨?_, rfl⟩
    show (1, v + step 3) = (1, v + step 3)
    rfl

theorem inner_step {p q w : Z2} (hw : w ∈ inner p q) (d : Fin 4) : w + step d ∈ Set.Icc p q := by
  have h0 := hw 0
  have h1 := hw 1
  have key : ∀ i, p i ≤ (w + step d) i ∧ (w + step d) i ≤ q i := by
    rw [Fin.forall_fin_two]
    fin_cases d <;> simp [step] <;> omega
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

theorem inner_mem {p q w : Z2} (hw : w ∈ inner p q) : w ∈ Set.Icc p q :=
  ⟨fun i => (hw i).1.le, fun i => (hw i).2.le⟩

/-- The net flow out of a site. -/
noncomputable def out (p q : Z2) (F : Fin 2 → Z2 → ℤ) (w : Z2) : ℤ := ∑ e ∈ edges p q, F e.1 e.2 * inc e w

theorem out_inner {p q w : Z2} (F : Fin 2 → Z2 → ℤ) (hw : w ∈ inner p q) :
    (out p q F w : ℝ) = divg (fun i y => (F i y : ℝ)) w := by
  have hmem := inner_mem hw
  have h : out p q F w = ∑ i, (F i w - F i (w - unitStep i)) := by
    unfold out edges
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    have up : w + unitStep i ∈ Set.Icc p q ∧ w - unitStep i ∈ Set.Icc p q := by
      have : ∀ i : Fin 2, ∃ a b : Fin 4, unitStep i = step a ∧ -unitStep i = step b := by
        rw [Fin.forall_fin_two]
        exact ⟨⟨0, 2, step_zero.symm, step_two.symm⟩, ⟨1, 3, step_one.symm, step_three.symm⟩⟩
      obtain ⟨a, b, ha, hb⟩ := this i
      rw [sub_eq_add_neg, hb, ha]
      exact ⟨inner_step hw a, inner_step hw b⟩
    have term : ∀ y ∈ Finset.Icc p q, (if y + unitStep i ∈ Finset.Icc p q then F i y * inc (i, y) w else 0)
        = (if y = w then F i w else 0) - (if y = w - unitStep i then F i (w - unitStep i) else 0) := by
      intro y _
      have e : y + unitStep i = w ↔ y = w - unitStep i := eq_sub_iff_add_eq.symm
      by_cases h1 : y + unitStep i ∈ Finset.Icc p q
      · rw [if_pos h1]
        unfold inc
        simp only [e]
        rw [mul_sub]
        congr 1
        · split_ifs with h
          · rw [h, mul_one]
          · rw [mul_zero]
        · split_ifs with h
          · rw [h, mul_one]
          · rw [mul_zero]
      · rw [if_neg h1, if_neg, if_neg, sub_zero]
        · intro h
          rw [← e] at h
          rw [h] at h1
          exact h1 (Finset.mem_Icc.2 hmem)
        · intro h
          rw [h] at h1
          exact h1 (Finset.mem_Icc.2 up.1)
    rw [Finset.sum_congr rfl term, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_Icc.2 hmem), if_pos (Finset.mem_Icc.2 up.2)]
  rw [h]
  unfold divg
  push_cast
  rfl

theorem sum_out (p q : Z2) (F : Fin 2 → Z2 → ℤ) : ∑ w ∈ Finset.Icc p q, out p q F w = 0 := by
  unfold out
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [mem_edges] at he
  rw [← Finset.mul_sum]
  unfold inc
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_Icc.2 he.1),
    if_pos (Finset.mem_Icc.2 he.2), sub_self, mul_zero]

/-- The step from `v` in direction `d` stays in the rectangle and goes with the flow. -/
def Pos (p q : Z2) (F : Fin 2 → Z2 → ℤ) (v : Z2) (d : Fin 4) : Prop :=
  v ∈ Set.Icc p q ∧ v + step d ∈ Set.Icc p q ∧ 0 < sgn d * F (edgeOf v d).1 (edgeOf v d).2

section Flow

variable {p q : Z2} {F : Fin 2 → Z2 → ℤ}

theorem term_tail {v : Z2} {d : Fin 4} :
    F (edgeOf v d).1 (edgeOf v d).2 * inc (edgeOf v d) v = sgn d * F (edgeOf v d).1 (edgeOf v d).2 := by
  have h0 : ∀ a : Fin 4, step a ≠ 0 := by decide
  have h := sgn_inc v v d
  rw [if_pos rfl, if_neg fun h => h0 d (add_eq_left.1 h), sub_zero] at h
  linear_combination (F (edgeOf v d).1 (edgeOf v d).2 * sgn d) * h
    - (F (edgeOf v d).1 (edgeOf v d).2 * inc (edgeOf v d) v) * sgn_sq d

theorem term_head {v : Z2} {d : Fin 4} :
    F (edgeOf v d).1 (edgeOf v d).2 * inc (edgeOf v d) (v + step d)
      = -(sgn d * F (edgeOf v d).1 (edgeOf v d).2) := by
  have h0 : ∀ a : Fin 4, step a ≠ 0 := by decide
  have h := sgn_inc v (v + step d) d
  rw [if_neg fun h => h0 d (left_eq_add.1 h), if_pos rfl, zero_sub] at h
  linear_combination (F (edgeOf v d).1 (edgeOf v d).2 * sgn d) * h
    - (F (edgeOf v d).1 (edgeOf v d).2 * inc (edgeOf v d) (v + step d)) * sgn_sq d

theorem pos_of_term {e : Fin 2 × Z2} {w : Z2} (he : e ∈ edges p q) (h : 0 < F e.1 e.2 * inc e w) :
    ∃ d, Pos p q F w d := by
  have ends : ∀ i : Fin 2, ∀ v : Z2, edgeOf v ((![0, 1] : Fin 2 → Fin 4) i) = (i, v) ∧
      edgeOf (v + unitStep i) ((![2, 3] : Fin 2 → Fin 4) i) = (i, v) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun v => ⟨rfl, ?_⟩, fun v => ⟨rfl, ?_⟩⟩
    · show (0, v + unitStep 0 + step 2) = (0, v)
      rw [step_two, add_neg_cancel_right]
    · show (1, v + unitStep 1 + step 3) = (1, v)
      rw [step_three, add_neg_cancel_right]
  have s1 : ∀ i : Fin 2, sgn ((![0, 1] : Fin 2 → Fin 4) i) = 1 ∧ sgn ((![2, 3] : Fin 2 → Fin 4) i) = -1 := by decide
  unfold inc at h
  split_ifs at h with h1 h2 h2
  · simp at h
  · refine ⟨(![0, 1] : Fin 2 → Fin 4) e.1, ?_⟩
    have E : edgeOf w ((![0, 1] : Fin 2 → Fin 4) e.1) = e := by rw [(ends e.1 w).1, ← h1]
    have m := edgeOf_mem.1 (E ▸ he)
    refine ⟨m.1, m.2, ?_⟩
    rw [E, (s1 e.1).1, one_mul]
    simpa using h
  · refine ⟨(![2, 3] : Fin 2 → Fin 4) e.1, ?_⟩
    have E : edgeOf w ((![2, 3] : Fin 2 → Fin 4) e.1) = e := by rw [← h2, (ends e.1 e.2).2]
    have m := edgeOf_mem.1 (E ▸ he)
    refine ⟨m.1, m.2, ?_⟩
    rw [E, (s1 e.1).2]
    simpa using h
  · simp at h

/-- Where the net flow vanishes, a step with the flow can be continued. -/
theorem pos_next {v : Z2} {d : Fin 4} (h : Pos p q F v d) (h0 : out p q F (v + step d) = 0) :
    ∃ d', Pos p q F (v + step d) d' := by
  have he : edgeOf v d ∈ edges p q := edgeOf_mem.2 ⟨h.1, h.2.1⟩
  obtain ⟨e, he', hpos⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
    (fun e => F e.1 e.2 * inc e (v + step d)) h0 ⟨edgeOf v d, he, by
      rw [term_head]
      exact neg_ne_zero.2 h.2.2.ne'⟩
  exact pos_of_term he' hpos

/-- Following the flow gives a simple circuit, or a simple path from the rim to the rim. -/
theorem exists_walk (hdiv : ∀ w ∈ inner p q, out p q F w = 0) (hne : ∃ v d, Pos p q F v d) :
    ∃ (m : ℕ) (x : ℕ → Z2) (d : ℕ → Fin 4), 1 ≤ m ∧ (∀ k < m, Pos p q F (x k) (d k) ∧ x (k + 1) = x k + step (d k)) ∧
      ((x m = x 0 ∧ 3 ≤ m ∧ Set.InjOn x (Set.Iio m)) ∨
        (Set.InjOn x (Set.Iic m) ∧ x 0 ∈ Set.Icc p q \ inner p q ∧ x m ∈ Set.Icc p q \ inner p q ∧
          ∀ k, 0 < k → k < m → x k ∈ inner p q)) := by
  classical
  set s : Z2 := if h : ∃ v, v ∈ Set.Icc p q \ inner p q ∧ ∃ d, Pos p q F v d then h.choose else hne.choose with hs
  have hs0 : ∃ d, Pos p q F s d := by
    rw [hs]
    split_ifs with h
    · exact h.choose_spec.2
    · exact hne.choose_spec
  set δ : Z2 → Fin 4 := fun v => if h : ∃ d, Pos p q F v d then h.choose else 0 with hδ
  have δpos : ∀ v, (∃ d, Pos p q F v d) → Pos p q F v (δ v) := by
    intro v h
    simp only [hδ, dif_pos h]
    exact h.choose_spec
  set y : ℕ → Z2 := fun k => (fun v => v + step (δ v))^[k] s with hy
  have y0 : y 0 = s := rfl
  have ys : ∀ k, y (k + 1) = y k + step (δ (y k)) := fun k => Function.iterate_succ_apply' _ _ _
  let Stop : ℕ → Prop := fun k => 1 ≤ k ∧ (y k ∈ Set.Icc p q \ inner p q ∨ ∃ j < k, y j = y k)
  have good : ∀ k, (∀ n ≤ k, ¬ Stop n) → Pos p q F (y k) (δ (y k)) := by
    intro k
    induction k with
    | zero => exact fun _ => δpos _ hs0
    | succ k ih =>
      intro h
      have hk := ih fun n hn => h n (by omega)
      refine δpos _ ?_
      have hin : y (k + 1) ∈ inner p q := by
        by_contra hc
        refine h (k + 1) le_rfl ⟨by omega, Or.inl ⟨?_, hc⟩⟩
        rw [ys]
        exact hk.2.1
      rw [ys] at hin ⊢
      exact pos_next hk (hdiv _ hin)
  have hstop : ∃ k, Stop k := by
    by_contra h
    push Not at h
    have mem : ∀ k, y k ∈ Set.Icc p q := fun k => (good k fun n _ => h n).1
    have : Finite (Set.Icc p q) := (Set.finite_Icc p q).to_subtype
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (⟨y k, mem k⟩ : Set.Icc p q)
    have e' := congrArg Subtype.val e
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h j ⟨by omega, Or.inr ⟨i, hlt, e'⟩⟩
    · exact h i ⟨by omega, Or.inr ⟨j, hlt, e'.symm⟩⟩
  set K := Nat.find hstop with hK
  have hKs : Stop K := Nat.find_spec hstop
  have before : ∀ n < K, ¬ Stop n := fun n hn => Nat.find_min hstop hn
  have pos : ∀ k < K, Pos p q F (y k) (δ (y k)) := fun k hk => good k fun n hn => before n (by omega)
  have inj : Set.InjOn y (Set.Iio K) := by
    have : ∀ i j, i < j → j < K → y i ≠ y j := fun i j hij hj e => before j hj ⟨by omega, Or.inr ⟨i, hij, e⟩⟩
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (this i j h hj)
    · exact h
    · exact absurd e.symm (this j i h hi)
  have h1K : 1 ≤ K := hKs.1
  by_cases hrep : ∃ j < K, y j = y K
  · obtain ⟨j, hj, e⟩ := hrep
    refine ⟨K - j, fun k => y (j + k), fun k => δ (y (j + k)), by omega, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · intro k hk
      exact ⟨pos _ (by omega), ys _⟩
    · show y (j + (K - j)) = y (j + 0)
      rw [show j + (K - j) = K by omega, add_zero, e]
    · have h0 : ∀ a : Fin 4, step a ≠ 0 := by decide
      by_contra h3
      rcases (show K = j + 1 ∨ K = j + 2 by omega) with h | h
      · rw [h, ys] at e
        exact h0 _ (left_eq_add.1 e)
      · have a := pos j (by omega)
        have b := pos (j + 1) (by omega)
        rw [h, show j + 2 = j + 1 + 1 by omega, ys (j + 1), ys j] at e
        rw [ys j] at b
        have hs2 : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
        have hb : δ (y j + step (δ (y j))) = δ (y j) + 2 := by
          refine hs2 _ _ ?_
          rw [add_assoc] at e
          exact left_eq_add.1 e
        rw [hb] at b
        have r := edgeOf_rev (y j) (δ (y j))
        have b' := b.2.2
        rw [r.1, r.2, neg_mul] at b'
        have a' := a.2.2
        omega
    · intro a ha b hb h
      rw [Set.mem_Iio] at ha hb
      have := inj (show j + a ∈ Set.Iio K by rw [Set.mem_Iio]; omega) (show j + b ∈ Set.Iio K by rw [Set.mem_Iio]; omega) h
      omega
  · have hrim : y K ∈ Set.Icc p q \ inner p q := hKs.2.resolve_right hrep
    have start : y 0 ∈ Set.Icc p q \ inner p q := by
      by_cases h : ∃ v, v ∈ Set.Icc p q \ inner p q ∧ ∃ d, Pos p q F v d
      · rw [y0, hs, dif_pos h]
        exact h.choose_spec.1
      · exfalso
        have nonpos : ∀ w ∈ Finset.Icc p q, out p q F w ≤ 0 := by
          intro w hw
          by_cases hi : w ∈ inner p q
          · exact (hdiv w hi).le
          refine Finset.sum_nonpos fun e he => ?_
          by_contra hc
          exact h ⟨w, ⟨Finset.mem_Icc.1 hw, hi⟩, pos_of_term he (not_le.1 hc)⟩
        have zero := (Finset.sum_eq_zero_iff_of_nonpos nonpos).1 (sum_out p q F)
        have last := pos (K - 1) (by omega)
        have e : y K = y (K - 1) + step (δ (y (K - 1))) := by
          rw [← ys, show K - 1 + 1 = K by omega]
        have := pos_next last (by
          rw [← e]
          exact zero _ (Finset.mem_Icc.2 hrim.1))
        rw [← e] at this
        exact h ⟨_, hrim, this⟩
    refine ⟨K, y, fun k => δ (y k), h1K, fun k hk => ⟨pos k hk, ys k⟩, Or.inr ⟨?_, start, hrim, ?_⟩⟩
    · intro a ha b hb h
      rw [Set.mem_Iic] at ha hb
      rcases ha.lt_or_eq with ha' | ha' <;> rcases hb.lt_or_eq with hb' | hb'
      · exact inj ha' hb' h
      · rw [hb'] at h
        exact absurd ⟨a, ha', h⟩ hrep
      · rw [ha'] at h
        exact absurd ⟨b, hb', h.symm⟩ hrep
      · omega
    · intro k hk0 hk
      have h1 : y k ∈ Set.Icc p q := (pos k hk).1
      by_contra h2
      exact before k hk ⟨hk0, Or.inl ⟨h1, h2⟩⟩

end Flow

/-- If no arc carries a positive flux then the flux vanishes on every edge of the rectangle. -/
theorem flux_eq_zero {p q : Z2} {F : Fin 2 → Z2 → ℤ} (hne : ¬∃ v d, Pos p q F v d) :
    ∀ e ∈ edges p q, F e.1 e.2 = 0 := by
    intro e he
    have ne : e.2 + unitStep e.1 ≠ e.2 := by
      intro h
      have h' := congrFun (add_eq_left.1 h) e.1
      simp [unitStep] at h'
    by_contra hF
    rcases lt_or_gt_of_ne hF with h | h
    · have : 0 < F e.1 e.2 * inc e (e.2 + unitStep e.1) := by
        rw [inc, if_neg ne.symm, if_pos rfl]
        omega
      obtain ⟨d, hd⟩ := pos_of_term he this
      exact hne ⟨_, d, hd⟩
    · have : 0 < F e.1 e.2 * inc e e.2 := by
        rw [inc, if_pos rfl, if_neg ne]
        omega
      obtain ⟨d, hd⟩ := pos_of_term he this
      exact hne ⟨_, d, hd⟩

end AlignedRotor.Circuit

namespace AlignedRotor

open AlignedRotor.Circuit

open scoped Classical in
theorem EnergyInequality_holds : EnergyInequality := by
  obtain ⟨C, hC, hpath⟩ := PathBound_holds
  refine ⟨C, hC, fun p q u hac F hdiv => ?_⟩
  set rim : Finset (Fin 2 × Z2) :=
    (edges p q).filter (fun e : Fin 2 × Z2 => e.2 ∉ inner p q ∨ e.2 + unitStep e.1 ∉ inner p q) with hrimdef
  set t : (Fin 2 → Z2 → ℤ) → Fin 2 × Z2 → ℝ := fun F e =>
    errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2 with ht
  have main : ∀ N (F : Fin 2 → Z2 → ℤ), ∑ e ∈ edges p q, (F e.1 e.2).natAbs = N →
      (∀ w ∈ inner p q, out p q F w = 0) → -C * ∑ e ∈ rim, |(F e.1 e.2 : ℝ)| ≤ ∑ e ∈ edges p q, t F e := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N IH =>
    intro F hN h0
    by_cases hne : ∃ v d, Pos p q F v d
    swap
    · have zero : ∀ e ∈ edges p q, F e.1 e.2 = 0 := flux_eq_zero hne
      rw [Finset.sum_eq_zero fun e he => by rw [zero e (Finset.mem_of_mem_filter e he)]; simp,
        Finset.sum_eq_zero fun e he => by simp only [ht]; rw [zero e he]; simp]
      simp
    obtain ⟨m, x, d, hm, harc, hcase⟩ := exists_walk h0 hne
    set E : ℕ → Fin 2 × Z2 := fun k => edgeOf (x k) (d k) with hE
    have memE : ∀ k < m, E k ∈ edges p q := fun k hk => edgeOf_mem.2 ⟨(harc k hk).1.1, (harc k hk).1.2.1⟩
    have injE : Set.InjOn E (Finset.range m) := by
      intro k hk j hj h
      rw [Finset.coe_range, Set.mem_Iio] at hk hj
      rcases edge_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rcases hcase with ⟨-, -, inj⟩ | ⟨inj, -⟩
        · exact (inj hj hk h1).symm
        · exact (inj (show j ≤ m by omega) (show k ≤ m by omega) h1).symm
      · rw [← (harc k hk).2] at h1
        rw [← (harc j hj).2] at h2
        exfalso
        rcases hcase with ⟨e, h3, inj⟩ | ⟨inj, -⟩
        · have nxt : ∀ a b, a < m → b < m → x b = x (a + 1) → b = a + 1 ∨ (b = 0 ∧ a + 1 = m) := by
            intro a b ha hb hab
            rcases (show a + 1 < m ∨ a + 1 = m by omega) with h | h
            · exact Or.inl (inj hb h hab)
            · rw [h, e] at hab
              exact Or.inr ⟨inj hb (show 0 < m by omega) hab, h⟩
          have n1 := nxt k j hk hj h1
          have n2 := nxt j k hj hk h2
          omega
        · have a := inj (show j ≤ m by omega) (show k + 1 ≤ m by omega) h1
          have b := inj (show k ≤ m by omega) (show j + 1 ≤ m by omega) h2
          omega
    set G : Fin 2 × Z2 → ℤ := fun e => ∑ k ∈ Finset.range m, if E k = e then sgn (d k) else 0 with hG
    set F' : Fin 2 → Z2 → ℤ := fun i y => F i y - G (i, y) with hF'
    have GE : ∀ k < m, G (E k) = sgn (d k) := by
      intro k hk
      simp only [hG]
      rw [Finset.sum_eq_single k, if_pos rfl]
      · intro j hj hjk
        exact if_neg fun h => hjk (injE hj (Finset.mem_range.2 hk) h)
      · exact fun h => absurd (Finset.mem_range.2 hk) h
    have G0 : ∀ e, e ∉ (Finset.range m).image E → F' e.1 e.2 = F e.1 e.2 := by
      intro e he
      have : G e = 0 := Finset.sum_eq_zero fun k hk =>
        if_neg fun h => he (Finset.mem_image.2 ⟨k, hk, h⟩)
      show F e.1 e.2 - G e = F e.1 e.2
      rw [this, sub_zero]
    have along_pos : ∀ k < m, 1 ≤ sgn (d k) * F (E k).1 (E k).2 := fun k hk => (harc k hk).1.2.2
    have drop : ∀ k < m, |F' (E k).1 (E k).2| = |F (E k).1 (E k).2| - 1 := by
      intro k hk
      have h1 := along_pos k hk
      have e : F' (E k).1 (E k).2 = F (E k).1 (E k).2 - sgn (d k) := by
        rw [← GE k hk]
      have hs : ∀ a : Fin 4, sgn a = 1 ∨ sgn a = -1 := by decide
      rcases hs (d k) with s | s
      · rw [s] at h1 e
        rw [e, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      · rw [s] at h1 e
        rw [e, abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
        ring
    have le : ∀ e : Fin 2 × Z2, |F' e.1 e.2| ≤ |F e.1 e.2| := by
      intro e
      by_cases he : e ∈ (Finset.range m).image E
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
        rw [drop k (Finset.mem_range.1 hk)]
        omega
      · rw [G0 e he]
    have h0' : ∀ w ∈ inner p q, out p q F' w = 0 := by
      intro w hw
      have hGsum : ∑ e ∈ edges p q, G e * inc e w
          = ∑ k ∈ Finset.range m, ((if x k = w then (1 : ℤ) else 0) - (if x (k + 1) = w then 1 else 0)) := by
        simp only [hG, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        simp only [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (memE k hk), (harc k hk).2]
        exact sgn_inc _ _ _
      have hsplit : out p q F' w = out p q F w - ∑ e ∈ edges p q, G e * inc e w := by
        unfold out
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => sub_mul _ _ _
      rw [hsplit, h0 w hw, hGsum, Finset.sum_range_sub' fun k => if x k = w then (1 : ℤ) else 0, zero_sub,
        neg_eq_zero, sub_eq_zero]
      rcases hcase with ⟨e, -⟩ | ⟨-, a, b, -⟩
      · rw [e]
      · rw [if_neg fun h => a.2 (by rw [h]; exact hw), if_neg fun h => b.2 (by rw [h]; exact hw)]
    have smaller : ∑ e ∈ edges p q, (F' e.1 e.2).natAbs < N := by
      rw [← hN]
      have le' : ∀ e : Fin 2 × Z2, (F' e.1 e.2).natAbs ≤ (F e.1 e.2).natAbs := by
        intro e
        have := le e
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
        exact_mod_cast this
      refine Finset.sum_lt_sum (fun e _ => le' e) ⟨E 0, memE 0 hm, ?_⟩
      have := drop 0 hm
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
      omega
    have ih := IH _ smaller F' rfl h0'
    have gain : ∑ k ∈ Finset.range m, along (errField u) (d k) (x k) + (m : ℝ) / 2
        ≤ ∑ e ∈ edges p q, t F e - ∑ e ∈ edges p q, t F' e := by
      have sub : (Finset.range m).image E ⊆ edges p q := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
        exact memE k (Finset.mem_range.1 hk)
      have zero : ∀ e ∈ edges p q, e ∉ (Finset.range m).image E → t F e - t F' e = 0 := by
        intro e _ he
        simp only [ht, G0 e he, sub_self]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset sub zero, Finset.sum_image injE]
      have each : ∀ k ∈ Finset.range m, along (errField u) (d k) (x k) + 1 / 2 ≤ t F (E k) - t F' (E k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have h1 := along_pos k hk
        have e : F' (E k).1 (E k).2 = F (E k).1 (E k).2 - sgn (d k) := by
          rw [← GE k hk]
        have h1' : (1 : ℝ) ≤ (sgn (d k) : ℝ) * (F (E k).1 (E k).2 : ℝ) := by exact_mod_cast h1
        have s2 : (sgn (d k) : ℝ) * (sgn (d k) : ℝ) = 1 := by exact_mod_cast sgn_sq (d k)
        have key : t F (E k) - t F' (E k)
            = along (errField u) (d k) (x k) + (sgn (d k) : ℝ) * (F (E k).1 (E k).2 : ℝ) - 1 / 2 := by
          rw [along_edge]
          simp only [ht, e, Int.cast_sub]
          linear_combination (-1 / 2 : ℝ) * s2
        rw [key]
        linarith
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum each)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have rimle : ∑ e ∈ rim, |(F' e.1 e.2 : ℝ)| ≤ ∑ e ∈ rim, |(F e.1 e.2 : ℝ)| := by
      refine Finset.sum_le_sum fun e _ => ?_
      exact_mod_cast le e
    rcases hcase with ⟨e, h3, inj⟩ | ⟨inj, a, b, int⟩
    · have : NeZero m := ⟨by omega⟩
      have hval : ∀ i < m, ((i : ZMod m)).val = i := fun i hi => ZMod.val_cast_of_lt hi
      have hc := CircuitBound_holds p q u hac m (fun k => x k.val) (fun k => d k.val)
        (fun a b h => ZMod.val_injective m (inj (ZMod.val_lt a) (ZMod.val_lt b) h))
        (fun k => (harc _ (ZMod.val_lt k)).1.1) (by
          intro k
          have hk := ZMod.val_lt k
          have hk1 : (k + 1).val = (k.val + 1) % m := by
            rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          show x (k + 1).val = x k.val + step (d k.val)
          rw [← (harc _ hk).2, hk1]
          rcases (show k.val + 1 < m ∨ k.val + 1 = m by omega) with h | h
          · rw [Nat.mod_eq_of_lt h]
          · rw [h, Nat.mod_self, e])
      have hs : ∑ k : ZMod m, along (errField u) (d k.val) (x k.val)
          = ∑ i ∈ Finset.range m, along (errField u) (d i) (x i) := by
        rw [sum_zmod m]
        exact Finset.sum_congr rfl fun i hi => by rw [hval i (Finset.mem_range.1 hi)]
      rw [hs, abs_le] at hc
      have := mul_le_mul_of_nonneg_left rimle hC.le
      linarith [hc.1]
    · have hp := hpath p q u hac m x d hm inj (fun k hk => (harc k hk).2) a b int
      rw [abs_le] at hp
      have E0 : E 0 ∈ rim := by
        rw [hrimdef, Finset.mem_filter]
        refine ⟨memE 0 hm, ?_⟩
        rcases edge_ends (x 0) (d 0) with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
        · left
          simp only [hE]
          rw [h1]
          exact a.2
        · right
          simp only [hE]
          rw [h2]
          exact a.2
      have rimlt : ∑ e ∈ rim, |F' e.1 e.2| < ∑ e ∈ rim, |F e.1 e.2| :=
        Finset.sum_lt_sum (fun e _ => le e) ⟨E 0, E0, by rw [drop 0 hm]; omega⟩
      have rimlt' : ∑ e ∈ rim, |(F' e.1 e.2 : ℝ)| + 1 ≤ ∑ e ∈ rim, |(F e.1 e.2 : ℝ)| := by
        exact_mod_cast Int.add_one_le_of_lt rimlt
      have := mul_le_mul_of_nonneg_left rimlt' hC.le
      linarith [hp.1]
  refine main _ F rfl fun w hw => ?_
  have h := hdiv w hw
  rw [← out_inner F hw] at h
  exact_mod_cast h

end AlignedRotor

/-! ### The averaged energy inequality: translated squares against a smooth density -/

namespace AlignedRotor.Circuit

open AlignedRotor MeasureTheory Complex

/-- The centres whose closed square of half side `h` holds the site `x`. -/
def holding (h : ℝ) (x : Z2) : Set ℂ := {c | |(toC x - c).re| ≤ h ∧ |(toC x - c).im| ≤ h}

theorem holding_eq (h : ℝ) (x : Z2) : holding h x = Complex.measurableEquivRealProd ⁻¹'
    (Set.Icc ((x 0 : ℝ) - h) ((x 0 : ℝ) + h) ×ˢ Set.Icc ((x 1 : ℝ) - h) ((x 1 : ℝ) + h)) := by
  ext c
  simp only [holding, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, abs_le, toC, sub_re, sub_im,
    Complex.measurableEquivRealProd_apply]
  constructor <;> rintro ⟨⟨a, b⟩, d, e⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem measurableSet_holding (h : ℝ) (x : Z2) : MeasurableSet (holding h x) := by
  rw [holding_eq]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_holding {h : ℝ} (hh : 0 ≤ h) (x : Z2) : volume.real (holding h x) = (2 * h) ^ 2 := by
  have e : volume (holding h x) = ENNReal.ofReal (2 * h) * ENNReal.ofReal (2 * h) := by
    rw [holding_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    congr 2 <;> ring
  rw [measureReal_def, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The centres whose square holds `x` within distance one of a side. -/
def near (h : ℝ) (x : Z2) : Set ℂ := holding h x \ holding (h - 1) x

theorem measurableSet_near (h : ℝ) (x : Z2) : MeasurableSet (near h x) :=
  (measurableSet_holding _ _).diff (measurableSet_holding _ _)

theorem volume_near {h : ℝ} (hh : 1 ≤ h) (x : Z2) : volume.real (near h x) ≤ 8 * h := by
  have sub : holding (h - 1) x ⊆ holding h x := fun c hc => ⟨hc.1.trans (by linarith), hc.2.trans (by linarith)⟩
  have fin : volume (holding h x) ≠ ⊤ := by
    intro htop
    have := volume_holding (by linarith : (0 : ℝ) ≤ h) x
    rw [measureReal_def, htop, ENNReal.toReal_top] at this
    exact absurd this (by positivity)
  rw [near, measureReal_sdiff sub (measurableSet_holding _ _) fin, volume_holding (by linarith), volume_holding (by linarith)]
  nlinarith

theorem integral_holding {T : ℝ} (hT : 0 < T) (z : ℂ) (x : Z2) :
    ∫ c in holding (T / 3) x, bump ((c - z) / T) = 4 / 9 * T ^ 2 * psi ((toC x - z) / T) := by
  set S : Set ℂ := {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3} with hS
  have mS : MeasurableSet S :=
    (measurableSet_le (continuous_abs.comp continuous_re).measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp continuous_im).measurable measurable_const)
  set g : ℂ → ℝ := (holding (T / 3) x).indicator fun c => bump ((c - z) / T) with hg
  have key : ∀ y : ℂ, g (toC x - T • y) = S.indicator (fun y => bump ((toC x - z) / T - y)) y := by
    intro y
    have mem : toC x - T • y ∈ holding (T / 3) x ↔ y ∈ S := by
      have e : toC x - (toC x - T • y) = (T : ℂ) * y := by
        rw [Complex.real_smul]
        ring
      have h3 : ∀ a : ℝ, T * |a| ≤ T / 3 ↔ |a| ≤ 1 / 3 := by
        intro a
        rw [show T / 3 = T * (1 / 3) by ring]
        exact mul_le_mul_iff_right₀ hT
      simp only [holding, hS, Set.mem_setOf_eq, e, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hT, h3]
    have val : (toC x - T • y - z) / (T : ℂ) = (toC x - z) / T - y := by
      have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      rw [Complex.real_smul]
      field_simp
      ring
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h, hg, Set.indicator_of_mem (mem.2 h)]
      simp only [val]
    · rw [Set.indicator_of_notMem h, hg, Set.indicator_of_notMem fun h' => h (mem.1 h')]
  have h1 : ∫ y, g (toC x - T • y) = (T ^ 2)⁻¹ * ∫ c, g c := by
    rw [Measure.integral_comp_smul volume (fun w => g (toC x - w)) T, Complex.finrank_real_complex,
      abs_of_pos (by positivity), smul_eq_mul, integral_sub_left_eq_self g volume]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_indicator mS, hg,
    integral_indicator (measurableSet_holding _ _)] at h1
  unfold psi
  rw [← hS, h1]
  field_simp

open Classical in
/-- The energy inequality at one centre near `z`: the sum over the edges of the square about the centre, with the
terms for the edges near its boundary, is nonnegative. -/
theorem centre_nonneg {C₀ T : ℝ} (hC₀ : 0 < C₀)
    (hen : ∀ (p q : Z2) (u : Z2 → ℤ), AcyclicOn u (Set.Icc p q) → ∀ F : Fin 2 → Z2 → ℤ,
      (∀ x ∈ inner p q, divg (fun i y => (F i y : ℝ)) x = 0) →
        -C₀ * ∑ e ∈ (edges p q).filter (fun e => e.2 ∉ inner p q ∨ e.2 + unitStep e.1 ∉ inner p q), |(F e.1 e.2 : ℝ)| ≤
          ∑ e ∈ edges p q, (errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2))
    {z : ℂ} {u : Z2 → ℤ} {F : Fin 2 → Z2 → ℤ} (_T0 : 0 < T) (hT : 10 ≤ T)
    (hac : AcyclicOn u {x | ‖toC x - z‖ ≤ 2 * T}) (hdiv : ∀ x ∈ latBall z (2 * T), divg (fun i y => (F i y : ℝ)) x = 0)
    {c : ℂ} (hc : ‖c - z‖ < T / 4) :
    0 ≤ ∑ e ∈ (Finset.univ ×ˢ latBall z (2 * T) : Finset (Fin 2 × Z2)),
      ((errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2)
          * (holding (T / 3) e.2).indicator (fun _ => (1 : ℝ)) c
        + C₀ * |(F e.1 e.2 : ℝ)| * ((near (T / 3) e.2).indicator (fun _ => (1 : ℝ)) c
          + (near (T / 3) (e.2 + unitStep e.1)).indicator (fun _ => (1 : ℝ)) c)
        + |errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2|
          * (near (T / 3) e.2).indicator (fun _ => (1 : ℝ)) c) := by
  classical
  set B := latBall z (2 * T) with hB
  set S : Finset (Fin 2 × Z2) := Finset.univ ×ˢ B with hS
  set f : Fin 2 × Z2 → ℝ := fun e => errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2 with hf
  set a : Fin 2 × Z2 → ℝ := fun e => |(F e.1 e.2 : ℝ)| with ha
  set hd : Fin 2 × Z2 → Z2 := fun e => e.2 + unitStep e.1 with hhd
  set χ : Set ℂ → ℝ := fun A => A.indicator (fun _ => (1 : ℝ)) c with hχ
  show 0 ≤ ∑ e ∈ S, (f e * χ (holding (T / 3) e.2)
    + C₀ * a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) + |f e| * χ (near (T / 3) e.2))
  set p : Z2 := ![⌈c.re - T / 3⌉, ⌈c.im - T / 3⌉] with hp
  set q : Z2 := ![⌊c.re + T / 3⌋, ⌊c.im + T / 3⌋] with hq
  have box : ∀ x : Z2, x ∈ Set.Icc p q ↔ c ∈ holding (T / 3) x := by
    intro x
    simp only [holding, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, abs_le, toC, Complex.sub_re,
      Complex.sub_im, hp, hq, Matrix.cons_val_zero, Matrix.cons_val_one, Int.ceil_le, Int.le_floor]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have inn : ∀ x : Z2, x ∈ inner p q ↔ c ∈ holding (T / 3 - 1) x := by
    intro x
    have lo : ∀ (r : ℝ) (n : ℤ), ⌈r⌉ < n ↔ r ≤ (n : ℝ) - 1 := by
      intro r n
      rw [show (⌈r⌉ < n) ↔ ⌈r⌉ ≤ n - 1 by omega, Int.ceil_le]
      push_cast
      rfl
    have hi : ∀ (r : ℝ) (n : ℤ), n < ⌊r⌋ ↔ (n : ℝ) + 1 ≤ r := by
      intro r n
      rw [show (n < ⌊r⌋) ↔ n + 1 ≤ ⌊r⌋ by omega, Int.le_floor]
      push_cast
      rfl
    simp only [inner, holding, Set.mem_setOf_eq, Fin.forall_fin_two, abs_le, toC, Complex.sub_re, Complex.sub_im,
      hp, hq, Matrix.cons_val_zero, Matrix.cons_val_one, lo, hi]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have disk : ∀ x ∈ Set.Icc p q, ‖toC x - z‖ ≤ 2 * T := by
    intro x hx
    have h := (box x).1 hx
    have h1 : ‖toC x - c‖ ≤ T / 3 + T / 3 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)
    have h2 := norm_add_le (toC x - c) (c - z)
    rw [show toC x - c + (c - z) = toC x - z by ring] at h2
    linarith
  have inB : ∀ x ∈ Set.Icc p q, x ∈ B := by
    intro x hx
    have h := disk x hx
    have hr := abs_le.1 ((Complex.abs_re_le_norm (toC x - z)).trans h)
    have hi := abs_le.1 ((Complex.abs_im_le_norm (toC x - z)).trans h)
    simp only [toC, Complex.sub_re, Complex.sub_im] at hr hi
    simp only [hB, latBall, Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩
    · exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith [hr.1]))
    · exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith [hi.1]))
    · exact Int.cast_le.1 ((show (x 0 : ℝ) ≤ z.re + 2 * T by linarith [hr.2]).trans (Int.le_ceil _))
    · exact Int.cast_le.1 ((show (x 1 : ℝ) ≤ z.im + 2 * T by linarith [hi.2]).trans (Int.le_ceil _))
  have hac' : AcyclicOn u (Set.Icc p q) := by
    intro x hx
    exact hac x (Relation.TransGen.mono (fun a b h => ⟨disk a h.1, disk b h.2.1, h.2.2⟩) _ _ hx)
  have en := hen p q u hac' F fun x hx => hdiv x (inB x (inner_mem hx))
  have sub : edges p q ⊆ S := by
    intro e he
    rw [mem_edges] at he
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, inB _ he.1⟩
  have χ0 : ∀ A, 0 ≤ χ A := fun A => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have χ1 : ∀ A, c ∈ A → χ A = 1 := fun A h => Set.indicator_of_mem h _
  have χn : ∀ A, c ∉ A → χ A = 0 := fun A h => Set.indicator_of_notMem h _
  have part1 : ∑ e ∈ edges p q, f e
      ≤ ∑ e ∈ S, (f e * χ (holding (T / 3) e.2) + |f e| * χ (near (T / 3) e.2)) := by
    have zero : ∀ e ∈ edges p q, f e = f e * χ (holding (T / 3) e.2) := by
      intro e he
      rw [mem_edges] at he
      rw [χ1 _ ((box _).1 he.1), mul_one]
    have nn : ∀ e ∈ S, 0 ≤ |f e| * χ (near (T / 3) e.2) := fun e _ => mul_nonneg (abs_nonneg _) (χ0 _)
    rw [← Finset.sum_sdiff sub (f := fun e => f e * χ (holding (T / 3) e.2) + |f e| * χ (near (T / 3) e.2)),
      Finset.sum_congr rfl zero]
    have h1 : ∑ e ∈ edges p q, f e * χ (holding (T / 3) e.2)
        ≤ ∑ e ∈ edges p q, (f e * χ (holding (T / 3) e.2) + |f e| * χ (near (T / 3) e.2)) :=
      Finset.sum_le_sum fun e he => le_add_of_nonneg_right (nn e (sub he))
    have h2 : 0 ≤ ∑ e ∈ S \ edges p q, (f e * χ (holding (T / 3) e.2) + |f e| * χ (near (T / 3) e.2)) := by
      refine Finset.sum_nonneg fun e he => ?_
      rw [Finset.mem_sdiff] at he
      by_cases h : c ∈ holding (T / 3) e.2
      · have hn : c ∈ near (T / 3) e.2 := by
          refine ⟨h, fun h' => he.2 (mem_edges.2 ⟨(box _).2 h, ?_⟩)⟩
          have hin := (inn e.2).2 h'
          have : ∀ i : Fin 2, ∃ d : Fin 4, unitStep i = step d := by
            rw [Fin.forall_fin_two]
            exact ⟨⟨0, step_zero.symm⟩, 1, step_one.symm⟩
          obtain ⟨d, hd'⟩ := this e.1
          rw [hd']
          exact inner_step hin d
        rw [χ1 _ h, χ1 _ hn, mul_one, mul_one]
        linarith [neg_abs_le (f e)]
      · rw [χn _ h, mul_zero, zero_add]
        exact nn e he.1
    linarith
  have part2 : ∑ e ∈ (edges p q).filter (fun e => e.2 ∉ inner p q ∨ e.2 + unitStep e.1 ∉ inner p q), a e
      ≤ ∑ e ∈ S, a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) := by
    have nn : ∀ e, 0 ≤ a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) := fun e =>
      mul_nonneg (abs_nonneg _) (add_nonneg (χ0 _) (χ0 _))
    refine le_trans (Finset.sum_le_sum fun e he => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans sub) fun e _ _ => nn e)
    rw [Finset.mem_filter, mem_edges] at he
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rcases he.2 with h | h
    · have : c ∈ near (T / 3) e.2 := ⟨(box _).1 he.1.1, fun h' => h ((inn _).2 h')⟩
      rw [χ1 _ this]
      exact le_add_of_nonneg_right (χ0 _)
    · have : c ∈ near (T / 3) (hd e) := ⟨(box _).1 he.1.2, fun h' => h ((inn _).2 h')⟩
      rw [χ1 _ this]
      exact le_add_of_nonneg_left (χ0 _)
  have total : ∑ e ∈ S, (f e * χ (holding (T / 3) e.2)
        + C₀ * a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) + |f e| * χ (near (T / 3) e.2))
      = ∑ e ∈ S, (f e * χ (holding (T / 3) e.2) + |f e| * χ (near (T / 3) e.2))
        + C₀ * ∑ e ∈ S, a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [total]
  have h := mul_le_mul_of_nonneg_left part2 hC₀.le
  linarith

end AlignedRotor.Circuit

namespace AlignedRotor

open AlignedRotor.Circuit MeasureTheory

open scoped Classical in
theorem EnergyAverage_holds : EnergyAverage := by
  obtain ⟨C₀, hC₀, hen⟩ := EnergyInequality_holds
  set β : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ with hβ
  have bump_eq : ∀ w, bump w = β.normed volume w := fun _ => rfl
  have cont : Continuous bump := β.continuous_normed
  have comp : HasCompactSupport bump := β.hasCompactSupport_normed
  have nonneg : ∀ w, 0 ≤ bump w := fun w => β.nonneg_normed _
  have supp : ∀ w, bump w ≠ 0 → ‖w‖ < 1 / 4 := by
    intro w hw
    have : w ∈ Function.support (β.normed volume) := hw
    rw [β.support_normed_eq, mem_ball_zero_iff] at this
    exact this
  obtain ⟨M, hM⟩ := cont.bounded_above_of_compact_support comp
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨6 * (M + 1) * (2 * C₀ + 1), by positivity, fun T z u F hT hac hdiv => ?_⟩
  have T0 : 0 < T := by linarith
  set g : ℂ → ℝ := fun c => bump ((c - z) / T) with hg
  have gint : Integrable g := by
    have h1 : Integrable fun w : ℂ => bump (w / T) := by
      have h := (cont.integrable_of_hasCompactSupport comp (μ := volume)).comp_smul (R := T⁻¹) (inv_ne_zero T0.ne')
      refine h.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Complex.real_smul]
      rw [show ((T⁻¹ : ℝ) : ℂ) * w = w / T by push_cast; ring]
    exact h1.comp_sub_right z
  have g0 : ∀ c, 0 ≤ g c := fun c => nonneg _
  have gM : ∀ c, g c ≤ M := fun c => (le_abs_self _).trans (hM _)
  set B := latBall z (2 * T) with hB
  set S : Finset (Fin 2 × Z2) := Finset.univ ×ˢ B with hS
  set f : Fin 2 × Z2 → ℝ := fun e => errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2 with hf
  set a : Fin 2 × Z2 → ℝ := fun e => |(F e.1 e.2 : ℝ)| with ha
  set hd : Fin 2 × Z2 → Z2 := fun e => e.2 + unitStep e.1 with hhd
  set I : Set ℂ → Fin 2 × Z2 → ℂ → ℝ := fun A _ => A.indicator g with hI
  set Φ : ℂ → ℝ := fun c => ∑ e ∈ S, (f e * (holding (T / 3) e.2).indicator g c
    + C₀ * a e * ((near (T / 3) e.2).indicator g c + (near (T / 3) (hd e)).indicator g c)
    + |f e| * (near (T / 3) e.2).indicator g c) with hΦ
  -- the inequality at one centre
  have point : ∀ c, 0 ≤ Φ c := by
    intro c
    set χ : Set ℂ → ℝ := fun A => A.indicator (fun _ => (1 : ℝ)) c with hχ
    have ind : ∀ A : Set ℂ, A.indicator g c = g c * χ A := by
      intro A
      by_cases h : c ∈ A <;> simp [hχ, h]
    have e : Φ c = g c * ∑ e ∈ S, (f e * χ (holding (T / 3) e.2)
        + C₀ * a e * (χ (near (T / 3) e.2) + χ (near (T / 3) (hd e))) + |f e| * χ (near (T / 3) e.2)) := by
      simp only [hΦ, ind]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    rcases eq_or_ne (g c) 0 with h0 | h0
    · rw [h0, zero_mul]
    refine mul_nonneg (g0 c) ?_
    have hc : ‖c - z‖ < T / 4 := by
      have h := supp _ h0
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg T0.le, div_lt_iff₀ T0] at h
      linarith
    exact centre_nonneg hC₀ hen T0 hT hac hdiv hc
  -- integrate over the centres
  have Iint : ∀ A : Set ℂ, MeasurableSet A → Integrable (A.indicator g) := fun A hA => gint.indicator hA
  have nearle : ∀ x : Z2, ∫ c, (near (T / 3) x).indicator g c ≤ M * (8 * (T / 3)) := by
    intro x
    rw [integral_indicator (measurableSet_near _ _)]
    have fin : volume (near (T / 3) x) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono Set.sdiff_subset)
      intro htop
      have := volume_holding (by positivity : (0 : ℝ) ≤ T / 3) x
      rw [measureReal_def, htop, ENNReal.toReal_top] at this
      exact absurd this (by positivity)
    refine (setIntegral_mono_on gint.integrableOn (integrableOn_const fin) (measurableSet_near _ _)
      fun c _ => gM c).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (volume_near (by linarith) x) M0
  have sqeq : ∀ x : Z2, ∫ c, (holding (T / 3) x).indicator g c = 4 / 9 * T ^ 4 * psiT T (toC x - z) := by
    intro x
    rw [integral_indicator (measurableSet_holding _ _), integral_holding T0]
    unfold psiT
    field_simp
  have int : 0 ≤ ∫ c, Φ c := integral_nonneg fun c => point c
  have each : ∀ e ∈ S, Integrable fun c => f e * (holding (T / 3) e.2).indicator g c
      + C₀ * a e * ((near (T / 3) e.2).indicator g c + (near (T / 3) (hd e)).indicator g c)
      + |f e| * (near (T / 3) e.2).indicator g c := by
    intro e _
    exact (((Iint _ (measurableSet_holding _ _)).const_mul _).add
      (((Iint _ (measurableSet_near _ _)).add (Iint _ (measurableSet_near _ _))).const_mul _)).add
      ((Iint _ (measurableSet_near _ _)).const_mul _)
  rw [hΦ, integral_finsetSum _ each] at int
  have bound : ∀ e ∈ S, ∫ c, (f e * (holding (T / 3) e.2).indicator g c
      + C₀ * a e * ((near (T / 3) e.2).indicator g c + (near (T / 3) (hd e)).indicator g c)
      + |f e| * (near (T / 3) e.2).indicator g c)
      ≤ 4 / 9 * T ^ 4 * (psiT T (toC e.2 - z) * f e)
        + M * (8 * (T / 3)) * (2 * C₀ + 1) * (a e + (F e.1 e.2 : ℝ) ^ 2) := by
    intro e _
    have i1 : Integrable fun c => f e * (holding (T / 3) e.2).indicator g c := (Iint _ (measurableSet_holding _ _)).const_mul _
    have i2 : Integrable fun c => C₀ * a e
        * ((near (T / 3) e.2).indicator g c + (near (T / 3) (hd e)).indicator g c) :=
      ((Iint _ (measurableSet_near _ _)).add (Iint _ (measurableSet_near _ _))).const_mul _
    have i3 : Integrable fun c => |f e| * (near (T / 3) e.2).indicator g c :=
      (Iint _ (measurableSet_near _ _)).const_mul _
    rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add (Iint _ (measurableSet_near _ _)) (Iint _ (measurableSet_near _ _)), sqeq]
    have a0 : 0 ≤ a e := abs_nonneg _
    have fb : |f e| ≤ a e + (F e.1 e.2 : ℝ) ^ 2 := by
      have h1 : |errField u e.1 e.2| ≤ 1 := (abs_errField_le_three_quarters u e.1 e.2).trans (by norm_num)
      have h2 : |errField u e.1 e.2 * F e.1 e.2| ≤ a e := by
        rw [abs_mul]
        exact mul_le_of_le_one_left a0 h1
      have h3 := abs_add_le (errField u e.1 e.2 * F e.1 e.2) ((F e.1 e.2 : ℝ) ^ 2 / 2)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (F e.1 e.2 : ℝ) ^ 2 / 2)] at h3
      have := sq_nonneg (F e.1 e.2 : ℝ)
      simp only [hf]
      linarith
    set V := M * (8 * (T / 3)) with hV
    have V0 : 0 ≤ V := by positivity
    have n1 := nearle e.2
    have n2 := nearle (hd e)
    have t2 : C₀ * a e * ((∫ c, (near (T / 3) e.2).indicator g c) + ∫ c, (near (T / 3) (hd e)).indicator g c)
        ≤ C₀ * a e * (V + V) := mul_le_mul_of_nonneg_left (add_le_add n1 n2) (mul_nonneg hC₀.le a0)
    have t3 : |f e| * (∫ c, (near (T / 3) e.2).indicator g c) ≤ (a e + (F e.1 e.2 : ℝ) ^ 2) * V :=
      (mul_le_mul_of_nonneg_left n1 (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right fb V0)
    have t4 : 0 ≤ V * C₀ * (F e.1 e.2 : ℝ) ^ 2 := by positivity
    nlinarith
  have sum := int.trans (Finset.sum_le_sum bound)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  -- back to the two sums of the statement
  have e1 : ∑ x ∈ latBall z (2 * T), ∑ i, psiT T (toC x - z) * (errField u i x * F i x + (F i x : ℝ) ^ 2 / 2)
      = ∑ e ∈ S, psiT T (toC e.2 - z) * f e := by
    rw [hS, Finset.sum_product_right]
  have e2 : ∑ x ∈ latBall z (2 * T), ∑ i, (|(F i x : ℝ)| + (F i x : ℝ) ^ 2)
      = ∑ e ∈ S, (a e + (F e.1 e.2 : ℝ) ^ 2) := by
    rw [hS, Finset.sum_product_right]
  rw [e1, e2]
  set X := ∑ e ∈ S, psiT T (toC e.2 - z) * f e with hX
  set Y := ∑ e ∈ S, (a e + (F e.1 e.2 : ℝ) ^ 2) with hY
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun e _ => add_nonneg (abs_nonneg _) (sq_nonneg _)
  have T3 : 0 < T ^ 3 := by positivity
  rw [neg_div, neg_mul, neg_le, div_mul_eq_mul_div, le_div_iff₀ T3]
  have h1 : 0 ≤ T * (4 / 9 * (T ^ 3 * X) + M * (8 / 3) * (2 * C₀ + 1) * Y) := by
    refine sum.trans_eq ?_
    ring
  have h2 := nonneg_of_mul_nonneg_right h1 T0
  have h3 : 0 ≤ (2 * C₀ + 1) * Y := mul_nonneg (by positivity) Y0
  have h4 : 0 ≤ M * ((2 * C₀ + 1) * Y) := mul_nonneg M0 h3
  nlinarith

end AlignedRotor
