import LaplacianGrowth.Sandpile.Nonsingular

/-!
# The reduced Laplacian has positive determinant

`chapter-sandpile.tex`, lines 719-739 (text after `l.size`): deform `L_t = diag(deg) - t A₀`, `0 ≤ t ≤ 1`; every `L_t` is
nonsingular, so `det L_t` keeps the sign of `det L₀ = ∏ deg v > 0`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The deformed reduced Laplacian `L_t = diag(deg) - t A₀` over `ℝ`, indexed by the non-sink vertices. -/
noncomputable def deformLap (t : ℝ) : Matrix G.NonSink G.NonSink ℝ :=
  Matrix.of fun v w => (if v = w then (G.deg v.1 : ℝ) else 0) - t * (G.adj v.1 w.1 : ℝ)

theorem deformLap_mulVec_apply (t : ℝ) (u : G.NonSink → ℝ) (v : G.NonSink) :
    ((G.deformLap t).mulVec u) v = (G.deg v.1 : ℝ) * u v - t * ∑ w : G.NonSink, (G.adj v.1 w.1 : ℝ) * u w := by
  simp only [Matrix.mulVec, dotProduct, deformLap, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- For `0 ≤ t < 1`, `L_t` is nonsingular (maximum principle at a vertex where `|u|` is largest). -/
theorem deformLap_det_ne_zero_of_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (G.deformLap t).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu0, hu⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := G.deformLap t)).2 hdet
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 :=
    by_contra fun h => hu0 (funext fun v => not_not.1 fun hv => h ⟨v, hv⟩)
  obtain ⟨v₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun v : G.NonSink => |u v|) ⟨a, Finset.mem_univ _⟩
  have hpos : 0 < |u v₀| := lt_of_lt_of_le (abs_pos.2 ha) (hmax a (Finset.mem_univ _))
  have hdpos : (0 : ℝ) < G.deg v₀.1 := by exact_mod_cast Nat.pos_of_ne_zero v₀.2
  have hsumle : ∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ) ≤ (G.deg v₀.1 : ℝ) := by
    have key := G.sum_adj_le (Subtype.val : G.NonSink → V) Subtype.val_injective v₀.1
      (Finset.univ : Finset G.NonSink) (fun _ => True)
    simp only [↓reduceIte] at key
    exact_mod_cast key
  have hbal : (G.deg v₀.1 : ℝ) * u v₀ = t * ∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ) * u w := by
    have h0 := congrFun hu v₀
    rw [G.deformLap_mulVec_apply, Pi.zero_apply] at h0
    linarith
  have habs : (G.deg v₀.1 : ℝ) * |u v₀| = t * |∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ) * u w| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (G.deg v₀.1) : (0 : ℝ) ≤ G.deg v₀.1), ← abs_mul, hbal, abs_mul,
      abs_of_nonneg ht0]
  have hS : |∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ) * u w| ≤ (∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ)) * |u v₀| := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (G.adj v₀.1 w.1) : (0 : ℝ) ≤ G.adj v₀.1 w.1)]
    exact mul_le_mul_of_nonneg_left (hmax w (Finset.mem_univ _)) (Nat.cast_nonneg _)
  have hchain : t * |∑ w : G.NonSink, (G.adj v₀.1 w.1 : ℝ) * u w| ≤ t * ((G.deg v₀.1 : ℝ) * |u v₀|) :=
    mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_right hsumle hpos.le)) ht0
  have hM : 0 < (G.deg v₀.1 : ℝ) * |u v₀| := mul_pos hdpos hpos
  have := mul_lt_mul_of_pos_right ht1 hM
  linarith

/-- At `t = 1`, `L_1` is the reduced Laplacian cast to `ℝ`. -/
theorem deformLap_one_eq : G.deformLap 1 = (Int.castRingHom ℝ).mapMatrix G.rLap := by
  ext v w
  by_cases h : v = w
  · subst h
    simp [deformLap, rLap, lap, RingHom.mapMatrix_apply, Matrix.map_apply]
  · have h' : v.1 ≠ w.1 := fun e => h (Subtype.ext e)
    simp [deformLap, rLap, lap, RingHom.mapMatrix_apply, Matrix.map_apply, h, h']

theorem deformLap_one_det_eq : (G.deformLap 1).det = (G.rLap.det : ℝ) := by
  rw [G.deformLap_one_eq]
  exact (RingHom.map_det (Int.castRingHom ℝ) G.rLap).symm

theorem deformLap_det_continuous : Continuous fun t : ℝ => (G.deformLap t).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro v w
  simp only [deformLap, Matrix.of_apply]
  fun_prop

theorem deformLap_zero_det_pos : 0 < (G.deformLap 0).det := by
  have hdiag : G.deformLap 0 = Matrix.diagonal (fun v : G.NonSink => (G.deg v.1 : ℝ)) := by
    ext v w
    simp [deformLap, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_pos fun v _ => by exact_mod_cast Nat.pos_of_ne_zero v.2

theorem rLap_det_pos {s : V} (hs : G.IsGlobalSink s) : 0 < G.rLap.det := by
  have hdet1 : (G.deformLap 1).det ≠ 0 := by
    rw [G.deformLap_one_det_eq]
    exact_mod_cast G.rLap_det_ne_zero hs
  have hf1 : 0 < (G.deformLap 1).det := by
    by_contra hneg
    have hmem : (0 : ℝ) ∈ Set.Icc (G.deformLap 1).det (G.deformLap 0).det :=
      ⟨not_lt.1 hneg, G.deformLap_zero_det_pos.le⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ :=
      intermediate_value_Icc' zero_le_one G.deformLap_det_continuous.continuousOn hmem
    rcases lt_or_eq_of_le ht1 with hlt | heq
    · exact G.deformLap_det_ne_zero_of_lt ht0 hlt hft
    · subst heq
      exact hdet1 hft
  have hpos : (0 : ℝ) < (G.rLap.det : ℝ) := by
    rw [← G.deformLap_one_det_eq]
    exact hf1
  exact_mod_cast hpos

end LaplacianGrowth.Digraph
