import LaplacianGrowth.Sandpile.Accessible
import LaplacianGrowth.Sandpile.ToppleBy
import LaplacianGrowth.Sandpile.RecurrentNonneg
import LaplacianGrowth.Sandpile.RecurrentExists

/-!
# Every class contains at most one recurrent sandpile (`l.rec1`); the corollary `c.sand`
-/

universe u

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Helper: toppling by `g` is `σ + gL' = σ - g·rLap` (the library's `rLap` is `-L'`; the reduced-Laplacian form of `toppleBy`). -/
theorem toppleBy_apply_eq_sub_vecMul [Fintype G.NonSink] (σ : G.Sandpile) (g : G.NonSink → ℕ) :
    G.toppleBy σ g = σ - Matrix.vecMul (fun v => (g v : ℤ)) G.rLap := by
  funext w
  simp [toppleBy, Matrix.vecMul, dotProduct, rLap, lap, finsum_eq_sum_of_fintype, mul_sub, Finset.sum_sub_distrib,
    Subtype.coe_inj]
  ring

theorem toppleList_eq_sub_vecMul [Fintype G.NonSink] (σ : G.Sandpile) (l : List G.NonSink) :
    G.toppleList σ l = σ - Matrix.vecMul (fun v => (l.count v : ℤ)) G.rLap := by
  rw [← G.toppleBy_count σ l]
  exact G.toppleBy_apply_eq_sub_vecMul σ (fun v => l.count v)

/-- If `σ` is stable and accessible, `ξ` is stable, and `σ - ξ = z · rLap`, then `z ≥ 0`. Proof of `l.rec1`
(`chapter-sandpile.tex` lines 870-899 at 65beea4): `b = |z| deg` (871-874); `σ` is reached from some `α ≥ b`, all
additions first (874-880); `deg(v) > σ(v) ≥ (|z(v)| - u(v)) deg(v)`, so `u ≥ |z|` (882-891); toppling `u + z ≥ 0` times
takes `α` to the stable sandpile `ξ`, so `u ≤ u + z` by `l.lemma:lap` (891-899, `odometer_le_of_isStable_toppleBy`). The
library `rLap` is `-L'`, so the book's `ξ - σ = zL'` reads `σ - ξ = z · rLap`. -/
theorem nonneg_of_sub_eq_vecMul [Fintype G.NonSink] {σ ξ : G.Sandpile} (hσs : G.IsStable σ) (hσ : G.Accessible σ)
    (hξ : G.IsStable ξ)
    (z : G.NonSink → ℤ) (h : σ - ξ = Matrix.vecMul z G.rLap) : 0 ≤ z := by
  -- `b v = |z v| * deg v ≥ 0` is reached from `σ` by adding grains and toppling: `σ = (b + β) - uΔ'`.
  obtain ⟨β, hβ, l, hl, heq⟩ := exists_of_reflTransGen G (hσ (fun v => |z v| * (G.deg v : ℤ)))
  have hσeq := heq
  rw [toppleList_eq_sub_vecMul] at hσeq
  have hab : ∀ v : G.NonSink, |z v| * (G.deg v : ℤ) ≤ ((fun v => |z v| * (G.deg v : ℤ)) + β) v := fun v => by
    have hβv := Pi.le_def.1 hβ v
    simp only [Pi.zero_apply] at hβv
    simp only [Pi.add_apply]
    linarith
  -- Each `u v = l.count v` is at least `|z v|`: otherwise `σ v ≥ (|z v| - u v) deg v ≥ deg v`.
  have hup : ∀ v : G.NonSink, |z v| ≤ (l.count v : ℤ) := by
    intro v
    have hT := G.toppleList_apply ((fun v => |z v| * (G.deg v : ℤ)) + β) l Finset.univ
      (fun x _ => Finset.mem_univ x) v
    rw [heq] at hT
    have hsum : 0 ≤ ∑ x ∈ Finset.univ, (l.count x : ℤ) * (G.adj x v : ℤ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hσv : σ v < (G.deg v : ℤ) := hσs v
    have hdeg : (1 : ℤ) ≤ (G.deg v : ℤ) := by
      have hv : G.deg v ≠ 0 := v.2
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hv
    have hlow := hab v
    by_contra hc
    have hc' : (l.count v : ℤ) < |z v| := not_le.1 hc
    have h1 : (l.count v : ℤ) + 1 ≤ |z v| := hc'
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (G.deg v) : (0 : ℤ) ≤ G.deg v)
    nlinarith
  -- `u + z ≥ 0`, so `g := (u + z)⁺` is a finitely supported odometer with `σ - ... = ξ` stable.
  have hnn : ∀ v : G.NonSink, 0 ≤ (l.count v : ℤ) + z v := fun v => by
    linarith [hup v, neg_abs_le (z v)]
  obtain ⟨g, hg⟩ : ∃ g : G.NonSink → ℕ, ∀ v, (g v : ℤ) = (l.count v : ℤ) + z v :=
    ⟨fun v => ((l.count v : ℤ) + z v).toNat, fun v => Int.toNat_of_nonneg (hnn v)⟩
  have hgfun : (fun v => (g v : ℤ)) = (fun v => (l.count v : ℤ)) + z := funext hg
  have hξ' : ξ = σ - Matrix.vecMul z G.rLap := by
    rw [← h, sub_sub_cancel]
  have hξeq : ξ = ((fun v => |z v| * (G.deg v : ℤ)) + β) - Matrix.vecMul (fun v => (g v : ℤ)) G.rLap := by
    rw [hgfun, hξ', ← hσeq, Matrix.add_vecMul, sub_sub]
  have hst : G.IsStable (G.toppleBy ((fun v => |z v| * (G.deg v : ℤ)) + β) g) := by
    rw [toppleBy_apply_eq_sub_vecMul, ← hξeq]
    exact hξ
  have hfin : (Function.support g).Finite := Set.toFinite _
  refine Pi.le_def.2 fun v => ?_
  have hle : l.count v ≤ g v := G.odometer_le_of_isStable_toppleBy _ g hfin hst l hl v
  have h3 : (l.count v : ℤ) ≤ (g v : ℤ) := by exact_mod_cast hle
  have h4 := hg v
  show (0 : ℤ) ≤ z v
  linarith

/-- `l.rec1` (`chapter-sandpile.tex` lines 863-902): on a finite digraph, two recurrent sandpiles in the same class of
`ℤ^{n-1}/ℤ^{n-1}L'` are equal: `z ≥ 0` (`nonneg_of_sub_eq_vecMul`), and exchanging the roles of `σ` and `ξ` gives
`-z ≥ 0` (900-901). -/
theorem eq_of_isRecurrent_of_mk_eq [Fintype G.NonSink] {σ ξ : G.Sandpile} (hσ : G.IsRecurrent σ)
    (hξ : G.IsRecurrent ξ) (h : (QuotientAddGroup.mk σ : G.SandpileGroup) = QuotientAddGroup.mk ξ) : σ = ξ := by
  have hmem := QuotientAddGroup.eq.1 h
  unfold rowLattice at hmem
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [Matrix.vecMulLinear_apply] at hy
  have hy' : Matrix.vecMul y G.rLap = ξ - σ := by
    rw [hy, neg_add_eq_sub]
  have h1 : 0 ≤ -y := G.nonneg_of_sub_eq_vecMul hσ.1 hσ.2 hξ.1 (-y) (by
    rw [Matrix.neg_vecMul, hy', neg_sub])
  have h2 : 0 ≤ y := G.nonneg_of_sub_eq_vecMul hξ.1 hξ.2 hσ.1 y hy'.symm
  have hy0 : y = 0 := le_antisymm (neg_nonneg.1 h1) h2
  have hzero : ξ - σ = 0 := by
    rw [← hy', hy0, Matrix.zero_vecMul]
  exact (sub_eq_zero.1 hzero).symm

/-- `c.sand`. The proof of `chapter-sandpile.tex` (pin `65beea4`) lines 911-918, step by step:
(1) lines 912-914, every recurrent sandpile is nonnegative, since it is accessible from `0` and grain additions and legal
topplings preserve nonnegativity: `nonneg_of_isRecurrent` (an induction along the chain from `0`);
(2) lines 914-915, so by `l.lemma:basic-rec-sandpile-equivalence` the set is closed under the operation:
`isRecurrent_of_stabilizesTo_add`; FILL: the stabilization `(σ + ξ)°` exists (presupposed at lines 906-907),
`exists_stabilizesTo_of_finite`;
(3) lines 915-917, by `l.rec0` and `l.rec1` each class contains exactly one recurrent sandpile, so the class map is a
bijection: `exists_isRecurrent_mk_eq`, `eq_of_isRecurrent_of_mk_eq`;
(4) line 917, it preserves addition: FILL (no argument printed; toppling changes a sandpile by a row of the reduced
Laplacian, lines 603-607), `mk_eq_of_stabilizesTo`. -/
theorem c_sand :
    ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : Digraph V) (s : V), G.IsGlobalSink s →
      Function.Bijective (fun σ : {σ : G.Sandpile // G.IsRecurrent σ} => (QuotientAddGroup.mk σ.1 : G.SandpileGroup)) ∧
      ∀ σ ξ : G.Sandpile, G.IsRecurrent σ → G.IsRecurrent ξ →
        (∃ τ, G.StabilizesTo (σ + ξ) τ) ∧
        ∀ τ, G.StabilizesTo (σ + ξ) τ → G.IsRecurrent τ ∧
          (QuotientAddGroup.mk τ : G.SandpileGroup) = QuotientAddGroup.mk σ + QuotientAddGroup.mk ξ := by
  intro V _ _ G s hs
  refine ⟨⟨fun a b hab => Subtype.ext (G.eq_of_isRecurrent_of_mk_eq a.2 b.2 hab), fun x => ?_⟩,
    fun σ ξ hσ hξ => ⟨G.exists_stabilizesTo_of_finite hs (σ + ξ), fun τ hτ => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨σ, hσ, h⟩ := G.exists_isRecurrent_mk_eq hs α
    exact ⟨⟨σ, hσ⟩, h.symm⟩
  · exact G.isRecurrent_of_stabilizesTo_add hσ (G.nonneg_of_isRecurrent hξ) hτ
  · rw [G.mk_eq_of_stabilizesTo hτ, QuotientAddGroup.mk_add]

end LaplacianGrowth.Digraph
