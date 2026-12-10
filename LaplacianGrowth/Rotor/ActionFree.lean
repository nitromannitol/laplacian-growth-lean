import LaplacianGrowth.Rotor.RowIdentity
import LaplacianGrowth.Rotor.Routing
import LaplacianGrowth.Sandpile.RecurrentUnique

/-!
# The action on acyclic configurations is free on recurrent sandpiles (`l.rotor-action-free`)

`chapter-rotor-basic.tex`, lines 570-590.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

open Fin.NatCast

omit [Fintype V] in
/-- Departures after `k + m` actuations: the first `k`, then `m` departures from the rotor advanced `k` times. -/
theorem nu_add_rot {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (k m : ℕ) (x : V) :
    G.nu v r (k + m) x = G.nu v r k x + G.nu v ((finRotate _)^[k] r) m x := by
  induction m with
  | zero => simp [nu_zero]
  | succ m ih =>
    rw [← add_assoc, nu_succ, ih, nu_succ, ← Function.iterate_add_apply,
      show m + 1 + k = k + m + 1 by omega]
    ring

omit [Fintype V] in
/-- A full extra turn adds one departure along each out-edge. -/
theorem nu_add_deg {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (k : ℕ) (x : V) :
    G.nu v r (k + G.deg v.1) x = G.nu v r k x + G.adj v.1 x := by
  rw [nu_add_rot, nu_deg]

omit [Fintype V] in
/-- `q` full turns of `v`, then `m` departures. -/
theorem nu_deg_mul_add {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (q m : ℕ) (x : V) :
    G.nu v r (G.deg v.1 * q + m) x = G.nu v r m x + q * G.adj v.1 x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show G.deg v.1 * (q + 1) + m = (G.deg v.1 * q + m) + G.deg v.1 by ring, nu_add_deg, ih]
    ring

omit [Fintype V] in
/-- Balance at `x` after a legal sequence ending stable: the particles at `x` leave, and the departures arrive. -/
theorem balance_of_stable {Z : Set V} (s : G.PRState Z) (l : List {v : V // v ∉ Z}) (hl : G.IsLegalAct s l)
    (hst : (G.actuateList s l).IsStable) (S : Finset {v : V // v ∉ Z}) (hS : ∀ v, v ∈ S)
    (x : {v : V // v ∉ Z}) :
    ((s.σ x.1 : ℕ) : ℤ) - (l.count x : ℤ) + ∑ v ∈ S, (G.nu v (s.ρ v) (l.count v) x.1 : ℤ) = 0 := by
  have h := G.actuateList_σ_aux s x.1 l hl S (fun u _ => hS u)
  rw [dif_pos x.2] at h
  have h0 : ((G.actuateList s l).σ x.1 : ℤ) = 0 := by exact_mod_cast hst x.1 x.2
  linarith

/-- Two advances of a rotor that give the same rotor differ by a multiple of the degree. -/
theorem count_mod_of_iterate_eq {d : ℕ} [NeZero d] (r : Fin d) (n m : ℕ)
    (h : (finRotate d)^[n] r = (finRotate d)^[m] r) : n % d = m % d := by
  rw [finRotate_iterate_eq, finRotate_iterate_eq] at h
  simpa using congrArg Fin.val (add_left_cancel h)

omit [DecidableEq V] [Fintype V] in
/-- FILL (setup of the proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` lines 571-572, "$n_i(v)$ be the number
of departures from $v$"): with a global sink `s`, the routing vertices `v ∉ {s}` are exactly the vertices of positive
out-degree, the non-sink vertices. -/
theorem notMem_singleton_iff_deg_ne_zero {s : V} (hs : G.IsGlobalSink s) (v : V) :
    v ∉ ({s} : Set V) ↔ G.deg v ≠ 0 := by
  have hz : ∀ v : V, G.deg v = 0 → v = s := by
    intro v hv
    rcases Relation.ReflTransGen.cases_head (hs.2 v) with h | ⟨c, ⟨i, _⟩, _⟩
    · exact h
    · exact absurd i.isLt (by omega)
  constructor
  · intro h hd
    exact h (Set.mem_singleton_iff.2 (hz v hd))
  · intro hd h
    exact hd (by rw [Set.mem_singleton_iff.1 h]; exact hs.1)

omit [Fintype V] in
/-- Proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` lines 572-574 ("Both routings start and end with the same
rotors, so the rotor at $v$ makes a whole number of extra turns in one routing compared with the other"): the two
departure counts `n_1(v)`, `n_2(v)` agree modulo `deg(v)`. -/
theorem count_mod_eq_of_routesTo {s : V} (hs : G.IsGlobalSink s) {σ₁ σ₂ : V → ℕ} {ρ ρ' : G.RotorConfig {s}}
    {l₁ l₂ : List {v : V // v ∉ ({s} : Set V)}}
    (hr₁ : (G.actuateList (⟨σ₁, ρ⟩ : G.PRState {s}) l₁).ρ = ρ')
    (hr₂ : (G.actuateList (⟨σ₂, ρ⟩ : G.PRState {s}) l₂).ρ = ρ') (v : {v : V // v ∉ ({s} : Set V)}) :
    l₂.count v % G.deg v.1 = l₁.count v % G.deg v.1 := by
  have e1 : (finRotate _)^[l₁.count v] (ρ v) = ρ' v := by
    rw [← hr₁]; exact (G.actuateList_ρ (⟨σ₁, ρ⟩ : G.PRState {s}) l₁ v).symm
  have e2 : (finRotate _)^[l₂.count v] (ρ v) = ρ' v := by
    rw [← hr₂]; exact (G.actuateList_ρ (⟨σ₂, ρ⟩ : G.PRState {s}) l₂ v).symm
  haveI : NeZero (G.deg v.1) := ⟨(G.notMem_singleton_iff_deg_ne_zero hs v.1).1 v.2⟩
  exact count_mod_of_iterate_eq (ρ v) _ _ (e2.trans e1.symm)

omit [Fintype V] in
/-- Proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` lines 574-577 ("Every full rotation results in $\deg(v)$
particles leaving $v$, one along each outgoing edge"): if `n(v) = deg(v) q(v) + r(v)`, the departures to `y` are those
of `r(v)` actuations plus `q(v)` along each edge `(v, y)`. -/
theorem sum_nu_count_eq_rot {Z : Set V} [Fintype {v : V // v ∉ Z}] (ρ : G.RotorConfig Z)
    (c q r : {v : V // v ∉ Z} → ℕ) (hq : ∀ v, c v = G.deg v.1 * q v + r v) (y : V) :
    ∑ v : {v : V // v ∉ Z}, (G.nu v (ρ v) (c v) y : ℤ) =
      ∑ v : {v : V // v ∉ Z}, (G.nu v (ρ v) (r v) y : ℤ) +
        ∑ v : {v : V // v ∉ Z}, (q v : ℤ) * (G.adj v.1 y : ℤ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hq v, G.nu_deg_mul_add, Nat.cast_add, Nat.cast_mul]

omit [Fintype V] in
/-- FILL (proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` line 587, "$\rLap_v$ is the row of $\rLap$ indexed
by $v$"): the `x`-entry of `∑_v k_v Δ'_v` is `k_x deg(x) - ∑_v k_v a(v, x)`, with `k = q₁ - q₂`. -/
theorem sum_sub_mul_lap_eq {Z : Set V} [Fintype {v : V // v ∉ Z}] (q₁ q₂ : {v : V // v ∉ Z} → ℕ)
    (x : {v : V // v ∉ Z}) :
    ∑ v : {v : V // v ∉ Z}, ((q₁ v : ℤ) - q₂ v) * G.lap v.1 x.1 =
      ((q₁ x : ℤ) - q₂ x) * (G.deg x.1 : ℤ) -
        ∑ v : {v : V // v ∉ Z}, ((q₁ v : ℤ) - q₂ v) * (G.adj v.1 x.1 : ℤ) := by
  have h1 : ∀ v : {v : V // v ∉ Z}, ((q₁ v : ℤ) - q₂ v) * G.lap v.1 x.1 =
      ((q₁ v : ℤ) - q₂ v) * (if v = x then (G.deg x.1 : ℤ) else 0) -
        ((q₁ v : ℤ) - q₂ v) * (G.adj v.1 x.1 : ℤ) := by
    intro v
    have hl : G.lap v.1 x.1 = (if v.1 = x.1 then (G.deg v.1 : ℤ) else 0) - G.adj v.1 x.1 := rfl
    by_cases hv : v = x
    · subst hv
      simp only [hl, if_true]
      ring
    · have hvx : v.1 ≠ x.1 := fun h => hv (Subtype.ext h)
      rw [hl, if_neg hvx, if_neg hv]
      ring
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib]
  congr 1
  simp [mul_ite, Finset.sum_ite_eq']

omit [Fintype V] in
/-- Proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` lines 577-585 ("At each $x\neq s$, the particles present
at the start plus those received equal those sent, because no particle remains at $x$. Subtracting these balance
equations for the two routings gives $\sigma_2-\sigma_1=\sum_{v\neq s}k_v\rLap_v$"): with
`n_i(v) = deg(v) q_i(v) + r(v)`, the balance equations at `x` subtract to `∑_v (q₁ - q₂)(v) Δ'_v(x) = σ₁(x) - σ₂(x)`
(the book's `k_v` is `q₁(v) - q₂(v)`; the library's `lap` is `-\rLap`, so both sides change sign). -/
theorem balance_sub_eq_sum_lap {Z : Set V} [Fintype {v : V // v ∉ Z}] (σ₁ σ₂ : V → ℕ) (ρ : G.RotorConfig Z)
    (l₁ l₂ : List {v : V // v ∉ Z}) (hl₁ : G.IsLegalAct ⟨σ₁, ρ⟩ l₁) (hst₁ : (G.actuateList ⟨σ₁, ρ⟩ l₁).IsStable)
    (hl₂ : G.IsLegalAct ⟨σ₂, ρ⟩ l₂) (hst₂ : (G.actuateList ⟨σ₂, ρ⟩ l₂).IsStable) (q₁ q₂ r : {v : V // v ∉ Z} → ℕ)
    (hq₁ : ∀ v, l₁.count v = G.deg v.1 * q₁ v + r v) (hq₂ : ∀ v, l₂.count v = G.deg v.1 * q₂ v + r v)
    (x : {v : V // v ∉ Z}) :
    ∑ v : {v : V // v ∉ Z}, ((q₁ v : ℤ) - q₂ v) * G.lap v.1 x.1 = σ₁ x.1 - σ₂ x.1 := by
  have hb₁ := G.balance_of_stable (⟨σ₁, ρ⟩ : G.PRState Z) l₁ hl₁ hst₁ Finset.univ
    (fun v => Finset.mem_univ v) x
  have hb₂ := G.balance_of_stable (⟨σ₂, ρ⟩ : G.PRState Z) l₂ hl₂ hst₂ Finset.univ
    (fun v => Finset.mem_univ v) x
  dsimp only at hb₁ hb₂
  have hS₁ := G.sum_nu_count_eq_rot ρ (fun v => l₁.count v) q₁ r hq₁ x.1
  have hS₂ := G.sum_nu_count_eq_rot ρ (fun v => l₂.count v) q₂ r hq₂ x.1
  have hc₁ : (l₁.count x : ℤ) = (G.deg x.1 : ℤ) * (q₁ x : ℤ) + (r x : ℤ) := by exact_mod_cast hq₁ x
  have hc₂ : (l₂.count x : ℤ) = (G.deg x.1 : ℤ) * (q₂ x : ℤ) + (r x : ℤ) := by exact_mod_cast hq₂ x
  have hB : ∑ v : {v : V // v ∉ Z}, ((q₁ v : ℤ) - q₂ v) * (G.adj v.1 x.1 : ℤ) =
      ∑ v : {v : V // v ∉ Z}, (q₁ v : ℤ) * (G.adj v.1 x.1 : ℤ) -
        ∑ v : {v : V // v ∉ Z}, (q₂ v : ℤ) * (G.adj v.1 x.1 : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [G.sum_sub_mul_lap_eq q₁ q₂ x]
  linear_combination -hb₁ + hb₂ + hS₁ - hS₂ - hc₁ + hc₂ - hB

/-- If two particle configurations route `ρ` to the same configuration, they are equivalent modulo `Δ'` (on the non-sink
vertices): the proof of `l.rotor-action-free`, `chapter-rotor-basic.tex` lines 571-587, up to "Thus $\sigma_1$ and
$\sigma_2$ are equivalent modulo $\rLap$", assembled in the printed order. -/
theorem sub_mem_rowLattice_of_routesTo {s : V} (hs : G.IsGlobalSink s) (σ₁ σ₂ : V → ℕ) (ρ ρ' : G.RotorConfig {s})
    (h₁ : G.RoutesTo σ₁ ρ ρ') (h₂ : G.RoutesTo σ₂ ρ ρ') :
    (fun u : G.NonSink => (σ₁ u.1 : ℤ) - σ₂ u.1) ∈ G.rowLattice := by
  classical
  obtain ⟨l₁, hl₁, hst₁, hr₁⟩ := h₁
  obtain ⟨l₂, hl₂, hst₂, hr₂⟩ := h₂
  -- the only sink is `s`, so the routing vertices `V ∖ {s}` are the non-sinks
  let e : {v : V // v ∉ ({s} : Set V)} ≃ G.NonSink :=
    Equiv.subtypeEquivRight (G.notMem_singleton_iff_deg_ne_zero hs)
  -- both routings end with the same rotors, so the counts agree modulo the degree
  have hmod := G.count_mod_eq_of_routesTo hs hr₁ hr₂
  -- write each count as `deg * q + r` with the same `r`
  obtain ⟨q₁, q₂, r, hq₁, hq₂⟩ : ∃ q₁ q₂ r : {v : V // v ∉ ({s} : Set V)} → ℕ,
      (∀ v, l₁.count v = G.deg v.1 * q₁ v + r v) ∧ (∀ v, l₂.count v = G.deg v.1 * q₂ v + r v) :=
    ⟨fun v => l₁.count v / G.deg v.1, fun v => l₂.count v / G.deg v.1, fun v => l₁.count v % G.deg v.1,
      fun v => (Nat.div_add_mod _ _).symm, fun v => by dsimp only; rw [← hmod v]; exact (Nat.div_add_mod _ _).symm⟩
  -- the balance equations at each vertex `x`, subtracted
  have hW := G.balance_sub_eq_sum_lap σ₁ σ₂ ρ l₁ l₂ hl₁ hst₁ hl₂ hst₂ q₁ q₂ r hq₁ hq₂
  -- the integer vector `k` with `k Δ' = σ₁ - σ₂`
  unfold rowLattice
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  refine ⟨fun w : G.NonSink => (q₁ (e.symm w) : ℤ) - (q₂ (e.symm w) : ℤ), ?_⟩
  rw [Matrix.vecMulLinear_apply]
  funext u
  have hsum : ∑ w : G.NonSink, ((q₁ (e.symm w) : ℤ) - (q₂ (e.symm w) : ℤ)) * G.lap w.1 u.1 =
      ∑ v : {v : V // v ∉ ({s} : Set V)}, ((q₁ v : ℤ) - (q₂ v : ℤ)) * G.lap v.1 u.1 :=
    Fintype.sum_equiv e.symm _ _ (fun w => rfl)
  show ∑ w : G.NonSink, ((q₁ (e.symm w) : ℤ) - (q₂ (e.symm w) : ℤ)) * G.lap w.1 u.1 =
    (σ₁ u.1 : ℤ) - σ₂ u.1
  rw [hsum]
  exact hW (e.symm u)

/-- `l.rotor-action-free`, library form. -/
theorem eq_of_isRecurrent_of_routesTo {s : V} (hs : G.IsGlobalSink s) {σ₁ σ₂ : G.Sandpile} (h₁ : G.IsRecurrent σ₁)
    (h₂ : G.IsRecurrent σ₂) (ρ ρ' : G.RotorConfig {s}) (hr₁ : G.RoutesTo (Sandpile.toParticles G σ₁) ρ ρ')
    (hr₂ : G.RoutesTo (Sandpile.toParticles G σ₂) ρ ρ') : σ₁ = σ₂ := by
  -- recurrent sandpiles are nonnegative, so their particle configurations are their heights
  have hpart : ∀ (σ : G.Sandpile), 0 ≤ σ → ∀ u : G.NonSink,
      ((Sandpile.toParticles G σ u.1 : ℕ) : ℤ) = σ u := by
    intro σ hσ u
    have hu : G.deg u.1 ≠ 0 := u.2
    show ((if h : G.deg u.1 ≠ 0 then (σ ⟨u.1, h⟩).toNat else 0 : ℕ) : ℤ) = σ u
    rw [dif_pos hu]
    exact Int.toNat_of_nonneg (hσ u)
  have hmem := G.sub_mem_rowLattice_of_routesTo hs _ _ ρ ρ' hr₁ hr₂
  have hfun : (fun u : G.NonSink => σ₁ u - σ₂ u) =
      (fun u : G.NonSink => ((Sandpile.toParticles G σ₁ u.1 : ℕ) : ℤ) - ((Sandpile.toParticles G σ₂ u.1 : ℕ) : ℤ)) := by
    funext u
    rw [hpart σ₁ (G.nonneg_of_accessible h₁.2) u, hpart σ₂ (G.nonneg_of_accessible h₂.2) u]
  have hmem' : (fun u : G.NonSink => σ₁ u - σ₂ u) ∈ G.rowLattice := by
    rw [hfun]
    exact hmem
  have hmk : (QuotientAddGroup.mk σ₁ : G.SandpileGroup) = QuotientAddGroup.mk σ₂ := by
    rw [QuotientAddGroup.eq]
    have hneg := neg_mem hmem'
    convert hneg using 1
    funext u
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  exact G.eq_of_isRecurrent_of_mk_eq h₁ h₂ hmk

end LaplacianGrowth.Digraph
