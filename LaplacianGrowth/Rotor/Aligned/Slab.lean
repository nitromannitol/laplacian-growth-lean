/-
The construction in the cylinder lemma: a periodic solution of `inflow v = 1` in a slab, with prescribed data outside and
no cycle of top arrows inside. It is the least periodic function above a lower solution whose image under the fixed point
map is below it.
-/
import LaplacianGrowth.Rotor.Aligned.LongDefs
import LaplacianGrowth.Rotor.Aligned.Comparison

namespace AlignedRotor

/-! ### One departure less -/

/-- Removing the last departure removes one step in the direction of the top arrow. -/
theorem dep_sub_one (d : Fin 4) (m : ℤ) : dep d (m - 1) = dep d m - if topDir m = d then 1 else 0 := by
  have key : ∀ (r : ℤ) (hr : m % 4 = r), topDir m = (![1, 0, 3, 2] : Fin 4 → Fin 4) ⟨r.toNat, by omega⟩ := by
    intro r hr; subst hr; rfl
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> rw [key _ h] <;> fin_cases d <;> simp [dep] <;> omega

/-! ### The least solution with data outside a region -/

section Slab

variable (I : Z2 → Prop) (g lo hi : Z2 → ℤ) (τ : Z2)

/-- Periodic functions above `lo` with the data `g` outside `I`, sent below themselves by the fixed point map. -/
structure IsSuper (w : Z2 → ℤ) : Prop where
  periodic : ∀ x, w (x + τ) = w x
  lo_le : ∀ x, lo x ≤ w x
  data : ∀ x, ¬ I x → w x = g x
  step_le : ∀ x, I x → inflow w x ≤ 1

theorem inflow_le_of_le {u w : Z2 → ℤ} (h : ∀ y, u y ≤ w y) {x : Z2} (hx : w x = u x) : inflow u x ≤ inflow w x := by
  unfold inflow
  rw [hx]
  exact sub_le_sub_right (Finset.sum_le_sum fun d _ => dep_mono d (h _)) _

variable {I g lo hi τ}

/-- There is a periodic solution with the data `g` outside `I` and no cycle of top arrows in `I`. -/
theorem exists_periodic_solution (hI : ∀ x, I (x + τ) ↔ I x) (hg : ∀ x, g (x + τ) = g x)
    (hlo_data : ∀ x, ¬ I x → lo x = g x) (hlo_step : ∀ x, I x → 1 < inflow lo x)
    (hhi : IsSuper I g lo τ hi) :
    ∃ v : Z2 → ℤ, (∀ x, v (x + τ) = v x) ∧ (∀ x, I x → inflow v x = 1) ∧ (∀ x, ¬ I x → v x = g x) ∧
      AcyclicOn v {x | I x} := by
  classical
  -- the pointwise least such function
  have hbdd : ∀ x, BddBelow {m : ℤ | ∃ w, IsSuper I g lo τ w ∧ w x = m} := fun x =>
    ⟨lo x, by rintro m ⟨w, hw, rfl⟩; exact hw.lo_le x⟩
  have hne : ∀ x, {m : ℤ | ∃ w, IsSuper I g lo τ w ∧ w x = m}.Nonempty := fun x => ⟨hi x, hi, hhi, rfl⟩
  set v : Z2 → ℤ := fun x => sInf {m : ℤ | ∃ w, IsSuper I g lo τ w ∧ w x = m} with hv
  have hatt : ∀ x, ∃ w, IsSuper I g lo τ w ∧ w x = v x := fun x => Int.csInf_mem (hne x) (hbdd x)
  have hmin : ∀ w, IsSuper I g lo τ w → ∀ x, v x ≤ w x := fun w hw x => csInf_le (hbdd x) ⟨w, hw, rfl⟩
  have hsup : IsSuper I g lo τ v := by
    refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine congrArg sInf (Set.ext fun m => ?_)
      exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, by rw [← h, hw.periodic]⟩,
        fun ⟨w, hw, h⟩ => ⟨w, hw, by rw [← h, hw.periodic]⟩⟩
    · obtain ⟨w, hw, h⟩ := hatt x
      exact h ▸ hw.lo_le x
    · obtain ⟨w, hw, h⟩ := hatt x
      rw [← h, hw.data x hx]
    · obtain ⟨w, hw, h⟩ := hatt x
      exact (inflow_le_of_le (hmin w hw) h).trans (hw.step_le x hx)
  -- it solves the equation
  have heq : ∀ x, I x → inflow v x = 1 ∧ lo x < v x := by
    set v' : Z2 → ℤ := fun x => if I x then v x + (inflow v x - 1) else g x with hv'
    have hle : ∀ x, v' x ≤ v x := fun x => by
      by_cases hx : I x
      · have := hsup.step_le x hx
        simp only [hv', if_pos hx]; omega
      · simp only [hv', if_neg hx, hsup.data x hx, le_refl]
    -- the image of `v` under the map is above `lo`
    have himage : ∀ x, I x → lo x < v x + (inflow v x - 1) := fun x hx => by
      have h1 := hlo_step x hx
      have h2 : inflow lo x + lo x ≤ inflow v x + v x := by
        have := Finset.sum_le_sum (s := Finset.univ) fun d (_ : d ∈ Finset.univ) =>
          dep_mono d (hsup.lo_le (x - step d))
        unfold inflow; omega
      omega
    have hsup' : IsSuper I g lo τ v' := by
      refine ⟨fun x => ?_, fun x => ?_, fun x hx => by simp only [hv', if_neg hx], fun x hx => ?_⟩
      · have hin : inflow v (x + τ) = inflow v x := by
          unfold inflow
          simp only [add_sub_right_comm x τ, hsup.periodic]
        simp only [hv', hI, hsup.periodic, hg, hin]
      · by_cases hx : I x
        · simp only [hv', if_pos hx]
          exact (himage x hx).le
        · simp only [hv', if_neg hx, hlo_data x hx, le_refl]
      · have h2 : ∑ d : Fin 4, dep d (v' (x - step d)) ≤ ∑ d : Fin 4, dep d (v (x - step d)) :=
          Finset.sum_le_sum fun d _ => dep_mono d (hle _)
        have h3 : v' x = v x + (inflow v x - 1) := by simp only [hv', if_pos hx]
        unfold inflow at h3 ⊢
        omega
    intro x hx
    have h1 := hmin v' hsup' x
    have h2 := hle x
    have h3 : v' x = v x + (inflow v x - 1) := by simp only [hv', if_pos hx]
    have h4 := himage x hx
    constructor <;> omega
  refine ⟨v, hsup.periodic, fun x hx => (heq x hx).1, hsup.data, ?_⟩
  -- a cycle of top arrows could be removed
  intro x hcyc
  set T : Z2 → Z2 := topSite v with hT
  have hchain : ∀ a b, Relation.TransGen (fun a b => a ∈ {x | I x} ∧ b ∈ {x | I x} ∧ b = T a) a b →
      ∃ n, 0 < n ∧ T^[n] a = b ∧ ∀ i < n, I (T^[i] a) := by
    intro a b h
    induction h with
    | single h =>
        refine ⟨1, one_pos, h.2.2.symm, fun i hi => ?_⟩
        obtain rfl : i = 0 := by omega
        exact h.1
    | tail _ h ih =>
        obtain ⟨n, hn, hab, hall⟩ := ih
        refine ⟨n + 1, by omega, by rw [Function.iterate_succ_apply', hab]; exact h.2.2.symm, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hall i hi
        · rw [hab]; exact h.1
  obtain ⟨n, hn, hxn, hall⟩ := hchain x x hcyc
  -- the points of period `n` whose orbit stays in the region
  set S : Set Z2 := {y | T^[n] y = y ∧ ∀ i, I (T^[i] y)} with hS
  have hxS : x ∈ S := by
    refine ⟨hxn, fun i => ?_⟩
    rw [← Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt T n x from hxn)]
    exact hall _ (Nat.mod_lt _ hn)
  have hTS : ∀ y ∈ S, T y ∈ S := fun y hy =>
    ⟨by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hy.1],
      fun i => by rw [← Function.iterate_succ_apply]; exact hy.2 _⟩
  have hinj : ∀ y ∈ S, ∀ y' ∈ S, T y = T y' → y = y' := fun y hy y' hy' h => by
    have h' := congrArg (T^[n - 1]) h
    rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn, hy.1, hy'.1] at h'
  have hsurj : ∀ z ∈ S, ∃ y ∈ S, T y = z := fun z hz => by
    have hmem : ∀ k, T^[k] z ∈ S := fun k => by
      induction k with
      | zero => exact hz
      | succ k ih => rw [Function.iterate_succ_apply']; exact hTS _ ih
    refine ⟨T^[n - 1] z, hmem _, ?_⟩
    rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hz.1]
  have hTτ : ∀ y, T (y + τ) = T y + τ := fun y => by
    simp only [hT, topSite, hsup.periodic, add_right_comm]
  have hTτ' : ∀ i y, T^[i] (y + τ) = T^[i] y + τ := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro y; rw [Function.iterate_succ_apply, hTτ, ih, ← Function.iterate_succ_apply]
  have hSτ : ∀ y, y + τ ∈ S ↔ y ∈ S := fun y => by
    simp only [hS, Set.mem_setOf_eq, hTτ', add_left_inj, hI]
  set v' : Z2 → ℤ := fun y => if y ∈ S then v y - 1 else v y with hv'
  -- one departure less on `S` keeps the incoming counts minus the count
  have hin : ∀ z, inflow v' z = inflow v z := fun z => by
    have hterm : ∀ d, dep d (v' (z - step d)) =
        dep d (v (z - step d)) - if z - step d ∈ S ∧ topDir (v (z - step d)) = d then 1 else 0 := fun d => by
      by_cases h : z - step d ∈ S
      · simp only [hv', if_pos h, dep_sub_one, h, true_and]
      · simp only [hv', if_neg h, h, false_and, if_false, sub_zero]
    have hTz : ∀ d, topDir (v (z - step d)) = d → T (z - step d) = z := fun d h => by
      simp only [hT, topSite, h, sub_add_cancel]
    have hcount : (∑ d : Fin 4, if z - step d ∈ S ∧ topDir (v (z - step d)) = d then (1 : ℤ) else 0) =
        if z ∈ S then 1 else 0 := by
      by_cases hz : z ∈ S
      · obtain ⟨y, hy, hyz⟩ := hsurj z hz
        have hy' : z - step (topDir (v y)) = y := by
          rw [sub_eq_iff_eq_add]; exact hyz.symm
        have hiff : ∀ d, (z - step d ∈ S ∧ topDir (v (z - step d)) = d) ↔ topDir (v y) = d := fun d => by
          constructor
          · rintro ⟨h1, h2⟩
            have : z - step d = y := hinj _ h1 _ hy (by rw [hTz d h2, hyz])
            rwa [this] at h2
          · rintro rfl
            rw [hy']
            exact ⟨hy, rfl⟩
        simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_pos hz]
      · rw [if_neg hz]
        refine Finset.sum_eq_zero fun d _ => if_neg fun h => hz ?_
        rw [← hTz d h.2]
        exact hTS _ h.1
    have hz' : v' z = v z - if z ∈ S then 1 else 0 := by
      by_cases hz : z ∈ S <;> simp [hv', hz]
    unfold inflow
    simp only [hterm, Finset.sum_sub_distrib, hcount, hz']
    ring
  have hsup' : IsSuper I g lo τ v' := by
    refine ⟨fun y => ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · simp only [hv', hSτ, hsup.periodic]
    · by_cases h : y ∈ S
      · have h1 : lo y < v y := (heq y (h.2 0)).2
        simp only [hv', if_pos h]; omega
      · simp only [hv', if_neg h]; exact hsup.lo_le y
    · have h : y ∉ S := fun h => hy (h.2 0)
      simp only [hv', if_neg h]; exact hsup.data y hy
    · rw [hin]; exact hsup.step_le y hy
  have h1 := hmin v' hsup' x
  simp only [hv', if_pos hxS] at h1
  omega

end Slab

/-! ### The slab between two lines -/

/-- A function `4 f - 4 k` has the Laplacian of `f` as incoming counts minus itself. -/
theorem inflow_four_mul (f : Z2 → ℤ) (k : ℤ) (x : Z2) :
    inflow (fun y => 4 * (f y - k)) x = (∑ d : Fin 4, f (x - step d)) - 4 * f x := by
  have h : ∀ (d : Fin 4) (m : ℤ), dep d (4 * m) = m := fun d m => by
    have h0 : dep d 0 = 0 := by fin_cases d <;> rfl
    simpa [h0] using dep_add_four d 0 m
  simp only [inflow, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem SlabSolutionExists_holds : SlabSolutionExists := by
  intro τ hτ x₀ σ H hH
  have hτ0 : toC τ ≠ 0 := by
    intro h
    have h0 : τ 0 = 0 := by simpa [toC] using congrArg Complex.re h
    have h1 : τ 1 = 0 := by simpa [toC] using congrArg Complex.im h
    simp [h0, h1] at hτ
  have hn : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ0
  have hn2 : ‖toC τ‖ ^ 2 = (τ 0 : ℝ) ^ 2 + (τ 1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
  set h : Z2 → ℝ := fun x => height (normal τ) x₀ (toC x) with hhdef
  set a : ℝ := -(τ 1 : ℝ) / ‖toC τ‖ with ha
  set b : ℝ := (τ 0 : ℝ) / ‖toC τ‖ with hb
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb, div_pow, div_pow, ← add_div, neg_sq, add_comm, ← hn2, div_self (pow_ne_zero 2 hn.ne')]
  have hlin : ∀ x, h x = a * ((x 0 : ℝ) - x₀.re) + b * ((x 1 : ℝ) - x₀.im) := fun x => by
    simp only [hhdef, height, normal, toC, ha, hb, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.mul_im]
    ring
  have hper : ∀ x, h (x + τ) = h x := fun x => by
    have h0 : a * (τ 0 : ℝ) + b * (τ 1 : ℝ) = 0 := by rw [ha, hb]; ring
    rw [hlin, hlin]
    simp only [Pi.add_apply, Int.cast_add]
    linear_combination h0
  -- the heights of the four neighbors
  have hnb : ∀ x, h (x - step 0) = h x - a ∧ h (x - step 1) = h x - b ∧ h (x - step 2) = h x + a ∧
      h (x - step 3) = h x + b := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hlin, hlin] <;> simp [step] <;> ring
  have ha1 : |a| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg b]
  have hb1 : |b| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg a]
  have hclose : ∀ x d, |h x| < H → |h (x - step d)| ≤ H + 1 := fun x d hx => by
    have ha' := abs_le.1 ha1
    have hb' := abs_le.1 hb1
    have hx' := abs_lt.1 hx
    obtain ⟨h0, h1, h2, h3⟩ := hnb x
    rw [abs_le]
    fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3] <;> constructor <;> linarith
  -- the comparison functions
  set f : Z2 → ℤ := fun x => ⌊4 * h x ^ 2⌋ with hf
  have hlap : ∀ x, 5 ≤ (∑ d : Fin 4, f (x - step d)) - 4 * f x := fun x => by
    obtain ⟨h0, h1, h2, h3⟩ := hnb x
    have hfl : ∀ d, 4 * h (x - step d) ^ 2 - 1 < (f (x - step d) : ℝ) := fun d => Int.sub_one_lt_floor _
    have hfx : (f x : ℝ) ≤ 4 * h x ^ 2 := Int.floor_le _
    have e0 := hfl 0
    have e1 := hfl 1
    have e2 := hfl 2
    have e3 := hfl 3
    rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
    have : (4 : ℝ) < ((∑ d : Fin 4, f (x - step d)) - 4 * f x : ℤ) := by
      push_cast [Fin.sum_univ_four]
      nlinarith [e0, e1, e2, e3, hfx, hab]
    have : (4 : ℤ) < (∑ d : Fin 4, f (x - step d)) - 4 * f x := by exact_mod_cast this
    omega
  set K : ℤ := ⌈4 * (H + 1) ^ 2⌉ + ⌈(H + 1) ^ 2 / 2 + |σ| * (H + 1)⌉ + 1 with hK
  set g : Z2 → ℤ := fun x => 4 * ⌊quad σ (h x)⌋ with hg
  have hbound : ∀ y, |h y| ≤ H + 1 → 4 * (f y - K) ≤ g y ∧ g y ≤ -(4 * (f y - K)) := fun y hy => by
    have hsq : h y ^ 2 ≤ (H + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hfK : f y ≤ ⌈4 * (H + 1) ^ 2⌉ :=
      (Int.floor_le_floor (by linarith : 4 * h y ^ 2 ≤ 4 * (H + 1) ^ 2)).trans (Int.floor_le_ceil _)
    have hq : |quad σ (h y)| ≤ (H + 1) ^ 2 / 2 + |σ| * (H + 1) := by
      unfold quad
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (by positivity)]; linarith
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have hQ := abs_le.1 hq
    have hqu : ⌊quad σ (h y)⌋ ≤ ⌈(H + 1) ^ 2 / 2 + |σ| * (H + 1)⌉ :=
      (Int.floor_le_floor hQ.2).trans (Int.floor_le_ceil _)
    have hql : -⌈(H + 1) ^ 2 / 2 + |σ| * (H + 1)⌉ ≤ ⌊quad σ (h y)⌋ := by
      refine Int.le_floor.2 (le_trans ?_ hQ.1)
      push_cast
      exact neg_le_neg (Int.le_ceil _)
    simp only [hg]
    omega
  set lo : Z2 → ℤ := fun x => if |h x| < H then 4 * (f x - K) else g x with hlo
  set hi : Z2 → ℤ := fun x => if |h x| < H then 4 * ((K - f x) - 0) else g x with hhi
  have hfper : ∀ x, f (x + τ) = f x := fun x => by simp only [hf, hper]
  have hgper : ∀ x, g (x + τ) = g x := fun x => by simp only [hg, hper]
  have hinterior : ∀ x, |h x| < H → |h x| ≤ H + 1 := fun x hx => by linarith
  -- at the neighbors of the slab `lo` is above the lower function and `hi` is below the upper one
  have hlo_ge : ∀ y, |h y| ≤ H + 1 → 4 * (f y - K) ≤ lo y := fun y hy => by
    simp only [hlo]
    split_ifs
    exacts [le_rfl, (hbound y hy).1]
  have hhi_le : ∀ y, |h y| ≤ H + 1 → hi y ≤ 4 * ((K - f y) - 0) := fun y hy => by
    simp only [hhi]
    split_ifs
    exacts [le_rfl, (hbound y hy).2.trans (by omega)]
  have hlo_hi : ∀ x, lo x ≤ hi x := fun x => by
    by_cases hx : |h x| < H
    · have h1 := hbound x (hinterior x hx)
      simp only [hlo, hhi, if_pos hx]; omega
    · simp only [hlo, hhi, if_neg hx, le_refl]
  have key := exists_periodic_solution (I := fun x => |h x| < H) (g := g) (lo := lo) (hi := hi) (τ := τ)
    (fun x => by simp only [hper]) hgper
    (fun x hx => by simp only [hlo, if_neg hx])
    (fun x hx => by
      have h1 : inflow (fun y => 4 * (f y - K)) x ≤ inflow lo x := by
        unfold inflow
        refine sub_le_sub (Finset.sum_le_sum fun d _ => dep_mono d (hlo_ge _ (hclose x d hx))) ?_
        simp only [hlo, if_pos hx, le_refl]
      rw [inflow_four_mul] at h1
      have h2 := hlap x
      omega)
    ⟨fun x => by simp only [hhi, hper, hfper, hgper], hlo_hi, fun x hx => by simp only [hhi, if_neg hx],
      fun x hx => by
        have h1 : inflow hi x ≤ inflow (fun y => 4 * ((K - f y) - 0)) x := by
          unfold inflow
          refine sub_le_sub (Finset.sum_le_sum fun d _ => dep_mono d (hhi_le _ (hclose x d hx))) ?_
          simp only [hhi, if_pos hx, le_refl]
        rw [inflow_four_mul (fun y => K - f y) 0] at h1
        have h2 := hlap x
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at h1
        omega⟩
  obtain ⟨v, h1, h2, h3, h4⟩ := key
  exact ⟨v, h1, h2, fun x hx => h3 x (not_lt.2 hx), h4⟩

end AlignedRotor
