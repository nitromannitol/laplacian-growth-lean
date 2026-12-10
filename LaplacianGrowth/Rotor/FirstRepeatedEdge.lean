import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.HitsAbsorbing

/-!
# The first repeated edge leaves the start (`l.first-repeated-edge`)

`chapter-rotor-basic.tex`, lines 241-256. Let `v ≠ x` be the tail of the first repeated edge `e_n = e_m`. Between the visits
to `v` at times `m` and `n` the rotor at `v` returned to the same out-edge, so it turned a multiple of `deg v` steps: the
walk left `v` at least `deg v` times before `n`, hence arrived at `v` at least `deg v + 1` times, along pairwise distinct
in-edges (all of them earlier edges than `e_n`). But `v` has exactly `deg v` in-edges. Contradiction.
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The walk arrives along the edge traversed at step `k`: its head is the position at time `k + 1`. -/
theorem head_rotorEdge (ρ : G.RotorConfig (∅ : Set V)) (x : V) (k : ℕ) :
    G.head (G.rotorEdge ρ x k).1 (G.rotorEdge ρ x k).2 = G.rotorWalk ρ x (k + 1) := by
  unfold rotorEdge rotorWalk
  rw [Function.iterate_succ_apply']
  exact (G.walkStep_head _ _).symm

/-- The rotor at `u` after `k` steps has been advanced once per visit to `u` before time `k`. -/
theorem rotor_formula (ρ : G.RotorConfig (∅ : Set V)) (x : V) (k : ℕ) (u : V) (hu : u ∉ (∅ : Set V)) :
    (G.walkStep^[k] (ρ, x)).1 ⟨u, hu⟩ =
      (finRotate (G.deg u))^[Nat.count (fun j => G.rotorWalk ρ x j = u) k] (ρ ⟨u, hu⟩) := by
  have hRv : ∀ (n : ℕ) (w : V) (hw : w ∉ (∅ : Set V)), G.rotorWalk ρ x n = w →
      (G.walkStep^[n + 1] (ρ, x)).1 ⟨w, hw⟩ = finRotate (G.deg w) ((G.walkStep^[n] (ρ, x)).1 ⟨w, hw⟩) := by
    intro n w hw h
    rw [Function.iterate_succ_apply']
    exact G.walkStep_rotor_visit _ (by simp) w hw h
  have hRo : ∀ (n : ℕ) (w : V) (hw : w ∉ (∅ : Set V)), G.rotorWalk ρ x n ≠ w →
      (G.walkStep^[n + 1] (ρ, x)).1 ⟨w, hw⟩ = (G.walkStep^[n] (ρ, x)).1 ⟨w, hw⟩ := by
    intro n w hw h
    rw [Function.iterate_succ_apply']
    exact G.walkStep_rotor_other _ (by simp) w hw h
  exact G.rotor_eq_iterate (fun n => (G.walkStep^[n] (ρ, x)).1) (fun n => G.rotorWalk ρ x n) hRv hRo u hu k

/-- The out-edge index taken at step `k`, when the walk is at `v`: the rotor at `v` after `count + 1` advances. -/
theorem rotorEdge_snd_val (ρ : G.RotorConfig (∅ : Set V)) (x : V) (k : ℕ) (v : V) (hv : G.rotorWalk ρ x k = v)
    (hv' : v ∉ (∅ : Set V)) :
    ((G.rotorEdge ρ x k).2 : ℕ) =
      ((finRotate (G.deg v))^[Nat.count (fun j => G.rotorWalk ρ x j = v) k + 1] (ρ ⟨v, hv'⟩)).val := by
  have h2 : (⟨G.rotorWalk ρ x k, by simp⟩ : {u : V // u ∉ (∅ : Set V)}) = ⟨v, hv'⟩ := Subtype.ext hv
  have hc : Nat.count (fun j => G.rotorWalk ρ x j = v) (k + 1) =
      Nat.count (fun j => G.rotorWalk ρ x j = v) k + 1 := by
    rw [Nat.count_succ]
    simp [hv]
  have h3 : ((G.walkStep^[k + 1] (ρ, x)).1 ⟨G.rotorWalk ρ x k, by simp⟩).val =
      ((G.walkStep^[k + 1] (ρ, x)).1 ⟨v, hv'⟩).val :=
    congrArg (fun w : {u : V // u ∉ (∅ : Set V)} => ((G.walkStep^[k + 1] (ρ, x)).1 w).val) h2
  rw [rotor_formula G ρ x (k + 1) v hv', hc] at h3
  exact h3

/-- The first repeated edge leaves the start (`l.first-repeated-edge`). -/
theorem rotorEdge_fst_eq_of_first_repeat (hE : G.IsEulerianLF) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (m n : ℕ)
    (hmn : m < n) (h : G.rotorEdge ρ x m = G.rotorEdge ρ x n)
    (hfirst : ∀ n' < n, ∀ m' < n', G.rotorEdge ρ x m' ≠ G.rotorEdge ρ x n') : (G.rotorEdge ρ x n).1 = x := by
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, G.rotorWalk ρ x n = v := ⟨_, rfl⟩
  have hvx : v ≠ x := by
    intro hxv
    apply hne
    show G.rotorWalk ρ x n = x
    rw [hv, hxv]
  have hv' : v ∉ (∅ : Set V) := by simp
  haveI : NeZero (G.deg v) := ⟨(Fin.pos (ρ ⟨v, hv'⟩)).ne'⟩
  have hW0 : G.rotorWalk ρ x 0 = x := rfl
  have hW0v : ¬ G.rotorWalk ρ x 0 = v := fun h0 => hvx (h0.symm.trans hW0)
  -- (1) the rotor at `v` turned a multiple of `deg v` steps between the visits at `m` and `n`,
  -- so the walk visited `v` at least `deg v` times before `n`
  have hWm : G.rotorWalk ρ x m = v := (congrArg Sigma.fst h).trans hv
  have hidx : ((G.rotorEdge ρ x m).2 : ℕ) = ((G.rotorEdge ρ x n).2 : ℕ) :=
    congrArg (fun p : (u : V) × Fin (G.deg u) => (p.2 : ℕ)) h
  rw [rotorEdge_snd_val G ρ x m v hWm hv', rotorEdge_snd_val G ρ x n v hv hv', finRotate_iterate_eq,
    finRotate_iterate_eq] at hidx
  have h2 : ((Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1 : ℕ) : Fin (G.deg v)) =
      ((Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1 : ℕ) : Fin (G.deg v)) :=
    add_left_cancel (Fin.ext hidx)
  have h3 : (Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1) % G.deg v =
      (Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1) % G.deg v := by
    have := congrArg Fin.val h2
    rwa [Fin.val_natCast, Fin.val_natCast] at this
  have hmod : Nat.ModEq (G.deg v) (Nat.count (fun j => G.rotorWalk ρ x j = v) m)
      (Nat.count (fun j => G.rotorWalk ρ x j = v) n) :=
    Nat.ModEq.add_right_cancel' 1 h3
  have hcm : Nat.count (fun j => G.rotorWalk ρ x j = v) (m + 1) =
      Nat.count (fun j => G.rotorWalk ρ x j = v) m + 1 := by
    rw [Nat.count_succ]
    simp [hWm]
  have hle : Nat.count (fun j => G.rotorWalk ρ x j = v) (m + 1) ≤
      Nat.count (fun j => G.rotorWalk ρ x j = v) n :=
    Nat.count_monotone (p := fun j => G.rotorWalk ρ x j = v) (by omega : m + 1 ≤ n)
  have hdvd : G.deg v ∣ Nat.count (fun j => G.rotorWalk ρ x j = v) n -
      Nat.count (fun j => G.rotorWalk ρ x j = v) m :=
    (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have hd_le : G.deg v ≤ Nat.count (fun j => G.rotorWalk ρ x j = v) n -
      Nat.count (fun j => G.rotorWalk ρ x j = v) m :=
    Nat.le_of_dvd (by omega) hdvd
  have hA : G.deg v ≤ Nat.count (fun j => G.rotorWalk ρ x j = v) n := by omega
  -- (2) the arrivals at `v` at times `k + 1` with `k < n` are along pairwise distinct in-edges of `v`
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range n).filter (fun k => G.rotorWalk ρ x (k + 1) = v) :=
    ⟨_, rfl⟩
  have hS_card : S.card = Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1 := by
    have e1 : Nat.count (fun j => G.rotorWalk ρ x j = v) (n + 1) =
        Nat.count (fun k => G.rotorWalk ρ x (k + 1) = v) n := by
      rw [Nat.count_succ']
      simp [hW0v]
    have e2 : Nat.count (fun j => G.rotorWalk ρ x j = v) (n + 1) =
        Nat.count (fun j => G.rotorWalk ρ x j = v) n + 1 := by
      rw [Nat.count_succ]
      simp [hv]
    have e3 : Nat.count (fun k => G.rotorWalk ρ x (k + 1) = v) n = S.card := by
      rw [hS, Nat.count_eq_card_filter_range]
    omega
  have hSlt : ∀ k ∈ S, k < n := by
    intro k hk
    rw [hS, Finset.mem_filter, Finset.mem_range] at hk
    exact hk.1
  have hmem : ∀ k ∈ S, G.head (G.rotorEdge ρ x k).1 (G.rotorEdge ρ x k).2 = v := by
    intro k hk
    rw [hS, Finset.mem_filter] at hk
    rw [head_rotorEdge]
    exact hk.2
  haveI : Finite {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} :=
    Nat.finite_of_card_ne_zero (by rw [hE.2 v]; exact NeZero.ne _)
  let f : S → {p : (u : V) × Fin (G.deg u) // G.head p.1 p.2 = v} :=
    fun k => ⟨G.rotorEdge ρ x k.1, hmem k.1 k.2⟩
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.rotorEdge ρ x a = G.rotorEdge ρ x b := congrArg Subtype.val hab
    have hab'' : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact absurd hab' (hfirst b (hSlt b hb) a hlt)
      · exact heq
      · exact absurd hab'.symm (hfirst a (hSlt a ha) b hgt)
    subst hab''
    rfl
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard, hE.2 v] at hcard
  omega

end LaplacianGrowth.Digraph
