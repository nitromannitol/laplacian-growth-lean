import LaplacianGrowth.Potential.ExercisesPeriodicFiniteGraph
import LaplacianGrowth.Lattice.Properties
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# `x.periodic`: a periodic function with average zero is the discrete Laplacian of a periodic function

`chapter-discrete-potential-theory.tex` (65beea4), line 3199; solution `chapter-solutions.tex`, lines 2557-2564: replacing the period `m` by `3m`, we may
assume `m ≥ 3`; the periodic function `f` defines a mean-zero function `f̄` on the discrete torus `T = (ℤ/mℤ)^d`; by `x.laplacian.finitegraph`, `f̄` is the
graph Laplacian of some `F̄`, which defines a periodic function `F` on `ℤ^d` with `Δ^∙ F = f`.
-/

namespace LaplacianGrowth.ExercisesPeriodic

open LaplacianGrowth Digraph

variable {d : ℕ}

/-- The discrete torus `T = (ℤ/mℤ)^d` (solution line 2560) as a graph: the `2d` out-edges at `v` go to `v + 𝐞_i` (index `i`) and `v - 𝐞_i` (index `d + i`),
as for `zd`. For `m ≥ 3` it is a simple graph. -/
def torus (d m : ℕ) : Digraph (Fin d → ZMod m) where
  deg _ := 2 * d
  head v k := if h : k.val < d then v + Pi.single ⟨k.val, h⟩ 1 else v - Pi.single ⟨k.val - d, by omega⟩ 1

/-- The reduction `ℤ^d → (ℤ/mℤ)^d` modulo `m`. -/
def zdProj (m : ℕ) (x : Fin d → ℤ) : Fin d → ZMod m := fun i => (x i : ZMod m)

/-- The representative in `{0, …, m - 1}^d` of a point of the torus. -/
def zdLift {m : ℕ} (v : Fin d → ZMod m) : Fin d → ℤ := fun i => ((v i).val : ℤ)

/-- The function `f̄` on the torus defined by a function `f` on `ℤ^d` (solution lines 2559-2560), through the representatives in `{0, …, m - 1}^d`. -/
def torusFun (m : ℕ) (f : (Fin d → ℤ) → ℝ) (v : Fin d → ZMod m) : ℝ := f (zdLift v)

theorem zdProj_add (m : ℕ) (x y : Fin d → ℤ) : zdProj m (x + y) = zdProj m x + zdProj m y := by
  funext i; simp [zdProj]

theorem zdProj_sub (m : ℕ) (x y : Fin d → ℤ) : zdProj m (x - y) = zdProj m x - zdProj m y := by
  funext i; simp [zdProj]

theorem zdProj_single (m : ℕ) (a : Fin d) : zdProj m (Pi.single a 1) = Pi.single a 1 := by
  funext j
  by_cases hj : j = a
  · subst hj; simp [zdProj]
  · simp [zdProj, Pi.single_eq_of_ne hj]

theorem zdProj_add_smul (m : ℕ) (x y : Fin d → ℤ) : zdProj m (x + (m : ℤ) • y) = zdProj m x := by
  funext i; simp [zdProj]

theorem zdProj_lift (m : ℕ) [NeZero m] (v : Fin d → ZMod m) : zdProj m (zdLift v) = v := by
  funext i
  show (((v i).val : ℤ) : ZMod m) = v i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem zdProj_surjective (m : ℕ) [NeZero m] : Function.Surjective (zdProj (d := d) m) :=
  fun v => ⟨zdLift v, zdProj_lift m v⟩

/-- The reduction modulo `m` maps the edges of `ℤ^d` to the edges of the torus. -/
theorem zdProj_head (m : ℕ) (x : Fin d → ℤ) (k : Fin (2 * d)) :
    zdProj m ((zd d).head x k) = (torus d m).head (zdProj m x) k := by
  by_cases h : k.val < d
  · have e1 : (zd d).head x k = x + Pi.single ⟨k.val, h⟩ 1 := dif_pos h
    have e2 : (torus d m).head (zdProj m x) k = zdProj m x + Pi.single ⟨k.val, h⟩ 1 := dif_pos h
    rw [e1, e2, zdProj_add, zdProj_single]
  · have e1 : (zd d).head x k = x - Pi.single ⟨k.val - d, by omega⟩ 1 := dif_neg h
    have e2 : (torus d m).head (zdProj m x) k = zdProj m x - Pi.single ⟨k.val - d, by omega⟩ 1 := dif_neg h
    rw [e1, e2, zdProj_sub, zdProj_single]

/-- A periodic function is the function on the torus composed with the reduction (solution lines 2559-2560: "the periodic function `f` defines a function
`f̄` on the discrete torus"). -/
theorem torusFun_zdProj (m : ℕ) [NeZero m] (f : (Fin d → ℤ) → ℝ) (hf : ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x)
    (x : Fin d → ℤ) : torusFun m f (zdProj m x) = f x := by
  have h : zdLift (zdProj m x) = x + (m : ℤ) • (fun i => -(x i / (m : ℤ))) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zdLift, zdProj]
    rw [ZMod.val_intCast, Int.emod_def]
    ring
  show f (zdLift (zdProj m x)) = f x
  rw [h, hf]

/-! ### The torus is a finite connected simple graph for `m ≥ 3` -/

theorem torus_head_cases (m : ℕ) (k : Fin (2 * d)) :
    (∃ a : Fin d, k.val = a.val ∧ ∀ v : Fin d → ZMod m, (torus d m).head v k = v + Pi.single a 1) ∨
      (∃ a : Fin d, k.val = d + a.val ∧ ∀ v : Fin d → ZMod m, (torus d m).head v k = v - Pi.single a 1) := by
  by_cases h : k.val < d
  · exact Or.inl ⟨⟨k.val, h⟩, rfl, fun v => dif_pos h⟩
  · refine Or.inr ⟨⟨k.val - d, by have := k.isLt; omega⟩, ?_, fun v => dif_neg h⟩
    show k.val = d + (k.val - d)
    omega

theorem single_one_injective (m : ℕ) (hm : 3 ≤ m) {a b : Fin d} (h : (Pi.single a 1 : Fin d → ZMod m) = Pi.single b 1) :
    a = b := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  by_contra hab
  have h1 := congrFun h a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hab] at h1
  exact one_ne_zero h1

theorem single_one_ne_neg (m : ℕ) (hm : 3 ≤ m) (a b : Fin d) : (Pi.single a 1 : Fin d → ZMod m) ≠ -Pi.single b 1 := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  intro h
  have h1 := congrFun h a
  rw [Pi.neg_apply, Pi.single_eq_same] at h1
  by_cases hab : a = b
  · subst hab
    rw [Pi.single_eq_same] at h1
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact eq_neg_iff_add_eq_zero.1 h1
    have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 m).1 h2)
    omega
  · rw [Pi.single_eq_of_ne hab, neg_zero] at h1
    exact one_ne_zero h1

/-- For `m ≥ 3` the torus has no loops and no multiple edges (solution line 2558: "replacing the period `m` by `3m`, we may assume that `m ≥ 3`"). -/
theorem torus_isSimple (m : ℕ) (hm : 3 ≤ m) : (torus d m).IsSimple := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  refine ⟨fun v k hk => ?_, fun v k l hkl => ?_⟩
  · rcases torus_head_cases m k with ⟨a, -, ha⟩ | ⟨a, -, ha⟩
    · rw [ha v] at hk
      have h1 := congrFun hk a
      rw [Pi.add_apply, Pi.single_eq_same] at h1
      exact one_ne_zero (add_left_cancel (a := v a) (by rw [h1, add_zero]))
    · rw [ha v] at hk
      have h1 := congrFun hk a
      rw [Pi.sub_apply, Pi.single_eq_same] at h1
      exact one_ne_zero (sub_eq_self.1 h1)
  · rcases torus_head_cases m k with ⟨a, hka, ha⟩ | ⟨a, hka, ha⟩ <;>
      rcases torus_head_cases m l with ⟨b, hlb, hb⟩ | ⟨b, hlb, hb⟩
    · rw [ha v, hb v] at hkl
      have hab := single_one_injective m hm (add_left_cancel hkl)
      exact Fin.ext (by rw [hka, hlb, hab])
    · rw [ha v, hb v, sub_eq_add_neg] at hkl
      exact absurd (add_left_cancel hkl) (single_one_ne_neg m hm a b)
    · rw [ha v, hb v, sub_eq_add_neg] at hkl
      exact absurd (add_left_cancel hkl).symm (single_one_ne_neg m hm b a)
    · rw [ha v, hb v, sub_eq_add_neg, sub_eq_add_neg] at hkl
      have hab := single_one_injective m hm (neg_injective (add_left_cancel hkl))
      exact Fin.ext (by rw [hka, hlb, hab])

theorem torus_adj_of_adj (m : ℕ) {x y : Fin d → ℤ} (h : (zd d).Adj x y) : (torus d m).Adj (zdProj m x) (zdProj m y) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk ▸ (zdProj_head m x k).symm⟩

theorem torus_isSymmetric (m : ℕ) [NeZero m] : (torus d m).IsSymmetric := by
  have key : ∀ v w, (torus d m).Adj v w → (torus d m).Adj w v := by
    intro v w hvw
    obtain ⟨x, rfl⟩ := zdProj_surjective m v
    obtain ⟨k, rfl⟩ := hvw
    have h : (zd d).Adj x ((zd d).head x k) := ⟨k, rfl⟩
    have h' := torus_adj_of_adj m ((zd_isSymmetric d x _).1 h)
    rwa [zdProj_head] at h'
  exact fun v w => ⟨key v w, key w v⟩

/-- The torus is connected, as the image of the connected graph `ℤ^d`. -/
theorem torus_isStronglyConnected (m : ℕ) [NeZero m] : (torus d m).IsStronglyConnected := by
  intro v w
  obtain ⟨x, rfl⟩ := zdProj_surjective m v
  obtain ⟨y, rfl⟩ := zdProj_surjective m w
  exact Relation.ReflTransGen.lift (zdProj m) (fun a b h => torus_adj_of_adj m h) x y (zd_isStronglyConnected d x y)

/-- The function `F(x) = F̄(x mod m)` defined by a function `F̄` on the torus has `Δ^∙ F(x) = Δ F̄(x mod m)` (solution lines 2562-2563: "`F̄` defines a
periodic function `F` on `ℤ^d` with `Δ^∙ F = f`"). -/
theorem zd_laplacian_comp_zdProj (m : ℕ) (Fb : (Fin d → ZMod m) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun y => Fb (zdProj m y)) x = (torus d m).laplacian Fb (zdProj m x) := by
  show ∑ k : Fin (2 * d), (Fb (zdProj m ((zd d).head x k)) - Fb (zdProj m x)) =
    ∑ k : Fin (2 * d), (Fb ((torus d m).head (zdProj m x) k) - Fb (zdProj m x))
  exact Finset.sum_congr rfl fun k _ => by rw [zdProj_head]

/-! ### The average over the torus (solution lines 2558-2560) -/

/-- The sum of a periodic function `f` over the box `{1, …, m}^d` is the sum of `f̄` over the torus `(ℤ/mℤ)^d` (solution line 2559: "a mean-zero function
`f̄` on the discrete torus"; the box is a set of representatives). -/
theorem sum_box_eq_sum_torus (m : ℕ) [NeZero m] (f : (Fin d → ℤ) → ℝ) (hf : ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (m : ℤ)), f x = ∑ v : Fin d → ZMod m, torusFun m f v := by
  refine Finset.sum_nbij' (zdProj m) (fun v i => if (v i).val = 0 then (m : ℤ) else ((v i).val : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_univ _
  · intro v _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hlt := ZMod.val_lt (v i)
    have hpos := Nat.pos_of_ne_zero (NeZero.ne m)
    split_ifs with h
    · exact ⟨by omega, le_rfl⟩
    · exact ⟨by omega, by omega⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    funext i
    have hi := Finset.mem_Icc.1 (hx i)
    have hv : (((zdProj m x i).val : ℕ) : ℤ) = x i % (m : ℤ) := ZMod.val_intCast (x i)
    show (if (zdProj m x i).val = 0 then (m : ℤ) else ((zdProj m x i).val : ℤ)) = x i
    rcases eq_or_lt_of_le hi.2 with h | h
    · have h0 : x i % (m : ℤ) = 0 := by rw [h]; exact Int.emod_self
      rw [h0] at hv
      rw [if_pos (by omega), h]
    · have h0 : x i % (m : ℤ) = x i := Int.emod_eq_of_lt (by omega) h
      rw [h0] at hv
      rw [if_neg (by omega), hv]
  · intro v _
    funext i
    show (((if (v i).val = 0 then (m : ℤ) else ((v i).val : ℤ)) : ℤ) : ZMod m) = v i
    split_ifs with h
    · rw [Int.cast_natCast, ZMod.natCast_self]
      exact ((ZMod.val_eq_zero (v i)).1 h).symm
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro x _; exact (torusFun_zdProj m f hf x).symm

/-- "Replacing the period `m` by `3m`" (solution line 2558) keeps the average zero: for `m ∣ M`, the sum of `f̄` over the torus `(ℤ/Mℤ)^d` is a multiple of
its sum over `(ℤ/mℤ)^d` (FILL: the fibres of the reduction `(ℤ/Mℤ)^d → (ℤ/mℤ)^d`, a surjective homomorphism of groups, all have the same number of
elements). -/
theorem sum_torusFun_of_dvd (M m : ℕ) [NeZero M] [NeZero m] (hdvd : m ∣ M) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x) :
    ∃ c : ℕ, ∑ v : Fin d → ZMod M, torusFun M f v = c • ∑ u : Fin d → ZMod m, torusFun m f u := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin d → ZMod M) →+ (Fin d → ZMod m), ∀ v i, φ v i = ZMod.castHom hdvd (ZMod m) (v i) :=
    ⟨(ZMod.castHom hdvd (ZMod m)).toAddMonoidHom.compLeft (Fin d), fun v i => rfl⟩
  have hφp : ∀ x : Fin d → ℤ, φ (zdProj M x) = zdProj m x := by
    intro x
    funext i
    rw [hφ]
    exact map_intCast (ZMod.castHom hdvd (ZMod m)) (x i)
  have hcomp : ∀ v, torusFun M f v = torusFun m f (φ v) := by
    intro v
    calc torusFun M f v = f (zdLift v) := rfl
      _ = torusFun m f (zdProj m (zdLift v)) := (torusFun_zdProj m f hf _).symm
      _ = torusFun m f (φ (zdProj M (zdLift v))) := by rw [hφp]
      _ = torusFun m f (φ v) := by rw [zdProj_lift]
  have hsurj : Function.Surjective φ := fun u => ⟨zdProj M (zdLift u), by rw [hφp, zdProj_lift]⟩
  refine ⟨(Finset.univ.filter fun a => φ a = 0).card, ?_⟩
  calc ∑ v, torusFun M f v = ∑ v, torusFun m f (φ v) := Finset.sum_congr rfl fun v _ => hcomp v
    _ = ∑ b ∈ Finset.univ.image φ, (Finset.univ.filter fun a => φ a = b).card • torusFun m f b := Finset.sum_comp _ _
    _ = ∑ b : Fin d → ZMod m, (Finset.univ.filter fun a => φ a = 0).card • torusFun m f b := by
        rw [Finset.image_univ_of_surjective hsurj]
        exact Finset.sum_congr rfl fun b _ => by rw [AddMonoidHom.card_fiber_eq_of_mem_range φ (hsurj b) (hsurj 0)]
    _ = (Finset.univ.filter fun a => φ a = 0).card • ∑ u : Fin d → ZMod m, torusFun m f u := Finset.smul_sum.symm

/-! ### `x.periodic` -/

/-- `x.periodic` (solution lines 2557-2564): replacing the period `m` by `3m` (`sum_torusFun_of_dvd`, `torus_isSimple`), the periodic function `f` defines a
mean-zero function `f̄` on the discrete torus `T` (`torusFun`, `sum_box_eq_sum_torus`); by `x.laplacian.finitegraph` (`exists_laplacian_eq_of_sum_eq_zero`),
`f̄` is the graph Laplacian of some `F̄`, which defines a periodic function `F` on `ℤ^d` with `Δ^∙ F = f` (`zd_laplacian_comp_zdProj`). -/
theorem exists_periodic_laplacian_eq (f : (Fin d → ℤ) → ℝ) (m : ℕ) (hm : 0 < m) (hf : ∀ x y : Fin d → ℤ, f (x + (m : ℤ) • y) = f x)
    (hsum : ∑ x ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) (m : ℤ)), f x = 0) :
    ∃ F : (Fin d → ℤ) → ℝ, (∃ M : ℕ, 0 < M ∧ ∀ x y : Fin d → ℤ, F (x + (M : ℤ) • y) = F x) ∧
      ∀ x : Fin d → ℤ, f x = (zd d).laplacian F x := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero (3 * m) := ⟨by omega⟩
  have hf3 : ∀ x y : Fin d → ℤ, f (x + ((3 * m : ℕ) : ℤ) • y) = f x := by
    intro x y
    have h : ((3 * m : ℕ) : ℤ) • y = (m : ℤ) • ((3 : ℤ) • y) := by
      rw [smul_smul]; congr 1; push_cast; ring
    rw [h, hf]
  have hsumT : ∑ v : Fin d → ZMod (3 * m), torusFun (3 * m) f v = 0 := by
    obtain ⟨c, hc⟩ := sum_torusFun_of_dvd (3 * m) m (Dvd.intro_left 3 rfl) f hf
    rw [hc, ← sum_box_eq_sum_torus m f hf, hsum, smul_zero]
  obtain ⟨Fb, hFb⟩ := exists_laplacian_eq_of_sum_eq_zero (torus d (3 * m)) (torus_isSimple (3 * m) (by omega))
    (torus_isSymmetric (3 * m)) (torus_isStronglyConnected (3 * m)) (torusFun (3 * m) f) hsumT
  refine ⟨fun x => Fb (zdProj (3 * m) x), ⟨3 * m, by omega, fun x y => congrArg Fb (zdProj_add_smul (3 * m) x y)⟩, fun x => ?_⟩
  rw [zd_laplacian_comp_zdProj, hFb, torusFun_zdProj (3 * m) f hf3]

end LaplacianGrowth.ExercisesPeriodic
