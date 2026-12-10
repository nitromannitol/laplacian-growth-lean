import LaplacianGrowth.Divisible.FiniteVolume

/-!
# The odometer as a supremum over finite connected sets (`t.nestedvol`)

`chapter-divisible-sandpile.tex`, lines 904-930 (pin `65beea4`). The balls `K_m` around `o` exhaust `V`; from `o` the walk stays in `K_m` for
`m` steps, so every bounded stopping time agrees, on the walk from `o`, with an admissible one for some `K_m`; by `eq:wK-bounded` and
`c.rwrep-infinite`, `u_∞(o) = sup_m w_{K_m}(o)`, and `p.finvol` evaluates each `w_{K_m}(o)`.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth
namespace NestedVolume

open Digraph FiniteVolume

variable {V : Type u} (G : Digraph V)

/-- The minimum of two path stopping times is a path stopping time. -/
theorem isPathStoppingTime_min₂ {T₁ T₂ : (ℕ → V) → ℕ} (h₁ : IsPathStoppingTime T₁) (h₂ : IsPathStoppingTime T₂) :
    IsPathStoppingTime fun p => min (T₁ p) (T₂ p) := by
  have key : ∀ {S : (ℕ → V) → ℕ}, IsPathStoppingTime S → ∀ (p p' : ℕ → V) (k : ℕ), (∀ j ≤ k, p j = p' j) → k ≤ S p →
      (S p = k → S p' = k) ∧ (k < S p → k < S p') := by
    intro S hS p p' k hpp hk
    refine ⟨fun h => hS p p' k h hpp, fun h => ?_⟩
    by_contra h'
    push Not at h'
    have := hS p' p (S p') rfl (fun j hj => (hpp j (hj.trans h')).symm)
    omega
  intro p p' k hk hpp
  have hk1 : k ≤ T₁ p := by have := min_le_left (T₁ p) (T₂ p); simp only at hk; omega
  have hk2 : k ≤ T₂ p := by have := min_le_right (T₁ p) (T₂ p); simp only at hk; omega
  obtain ⟨a1, a2⟩ := key h₁ p p' k hpp hk1
  obtain ⟨b1, b2⟩ := key h₂ p p' k hpp hk2
  show min (T₁ p') (T₂ p') = k
  simp only at hk
  rcases lt_or_eq_of_le hk1 with h1 | h1
  · rcases lt_or_eq_of_le hk2 with h2 | h2
    · omega
    · have := b1 h2.symm; have := a2 h1; omega
  · have := a1 h1.symm
    rcases lt_or_eq_of_le hk2 with h2 | h2
    · have := b2 h2; omega
    · have := b1 h2.symm; omega

/-- `K_m`: the vertices within `m` steps of `o` (the book's `K_{m+1}`, `m ≥ 0`). -/
def ball (o : V) (m : ℕ) : Set V := G.ballOut o m

theorem exists_bound [Nontrivial V] (σ : V → ℝ) {K : Set V} (hK : K.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ K, |(σ v - 1) / G.deg v| ≤ C :=
  ⟨∑ v ∈ hK.toFinset, |(σ v - 1) / G.deg v|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ hv =>
    Finset.single_le_sum (f := fun v => |(σ v - 1) / G.deg v|) (fun _ _ => abs_nonneg _) (hK.mem_toFinset.2 hv)⟩

/-- Every finite set lies in some ball around `o` (strong connectivity). -/
theorem exists_ball_supset (hc : G.IsStronglyConnected) (o : V) {A : Set V} (hA : A.Finite) : ∃ m, A ⊆ ball G o m := by
  have h : ∀ v, ∃ n, G.ReachesIn n o v := fun v => (G.reaches_iff_exists_reachesIn).1 (hc o v)
  choose f hf using h
  refine ⟨hA.toFinset.sup f, fun v hv => ⟨f v, ?_, hf v⟩⟩
  exact Finset.le_sup (f := f) (hA.mem_toFinset.2 hv)

/-- `t.nestedvol` (65beea4 lines 904-930). -/
theorem nestedvol [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (o : V) :
    ((G.divOdometerInf σ o : ℝ≥0∞) : EReal) =
      max 0 (⨆ (A : Set V) (_ : A.Finite ∧ o ∈ A ∧ G.IsConnectedSet A),
        ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal)) := by
  haveI : Nontrivial V := inferInstance
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hdeg : ∀ v, 1 ≤ G.deg v := one_le_deg_of_isStronglyConnected G hc
  set ζ : V → ℝ := fun v => (σ v - 1) / G.deg v with hζ
  set R : EReal := max 0 (⨆ (A : Set V) (_ : A.Finite ∧ o ∈ A ∧ G.IsConnectedSet A),
        ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal)) with hR
  have hR0 : (0 : EReal) ≤ R := le_max_left _ _
  have hU := G.divOdometerInf_eq_iSup_walkExp hs hsym hc σ o
  -- the balls `K_m` and `w_{K_m}`
  have hKfin : ∀ m, (ball G o m).Finite := fun m => G.rwRep_ball_finite o m
  have hKu : ∀ m, ball G o m ≠ Set.univ := fun m h => by
    have := hKfin m
    rw [h] at this
    exact Set.infinite_univ this
  have hKo : ∀ m, o ∈ ball G o m := fun m => G.rwRep_mem_ball_self o m
  set w : ℕ → V → EReal := fun m x => ⨆ (T : (ℕ → V) → ℕ) (_ : IsPathStoppingTime T)
    (_ : ∀ p, (T p : ℕ∞) ≤ hitTime (ball G o m)ᶜ p), ((G.walkExp x (G.payoff σ T) : ℝ) : EReal) with hw
  have hfv : ∀ m, w m o = max 0 (⨆ (A : Set V) (_ : A ⊆ ball G o m ∧ o ∈ A ∧ G.IsConnectedSet A),
      ((∑ᶠ v ∈ A, (G.killedGreen A o v).toReal * (σ v - 1) : ℝ) : EReal)) := fun m =>
    (finvol G hs hsym hc σ o (ball G o m) (hKfin m) (hKu m) (hKo m) (w m) (fun x => rfl)).2
  -- `w_{K_m}(o) ≤ R`
  have hwR : ∀ m, w m o ≤ R := by
    intro m
    rw [hfv m]
    refine max_le_max le_rfl (iSup₂_le fun A hA => ?_)
    exact le_iSup₂_of_le A ⟨(hKfin m).subset hA.1, hA.2.1, hA.2.2⟩ le_rfl
  -- `w_{K_m}(o) ≤ u_∞(o)`
  have hwU : ∀ m, w m o ≤ ((G.divOdometerInf σ o : ℝ≥0∞) : EReal) := by
    intro m
    refine iSup_le fun T => iSup_le fun hT => iSup_le fun hTK => ?_
    by_cases htop : G.divOdometerInf σ o = ⊤
    · rw [htop]; exact le_top
    obtain ⟨C, hC0, hC⟩ := exists_bound G σ (hKfin m)
    have hadm : Admissible (ball G o m) T := ⟨hT, hTK⟩
    have hbd : ∀ n : ℕ, G.walkExp o (rwRepPayoff ζ fun p => min (T p) n) ≤ (G.divOdometerInf σ o).toReal := by
      intro n
      have h : ENNReal.ofReal (G.walkExp o (rwRepPayoff ζ fun p => min (T p) n)) ≤ G.divOdometerInf σ o := by
        rw [hU]
        exact le_iSup_of_le (fun p => min (T p) n) (le_iSup_of_le (isPathStoppingTime_min hT n)
          (le_iSup_of_le ⟨n, fun p => min_le_right _ _⟩ le_rfl))
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 h
    have hlim := tendsto_walkExp_trunc G hc ζ (hKfin m) (hKu m) hC0 hC hadm o
    have hle : G.walkExp o (rwRepPayoff ζ T) ≤ (G.divOdometerInf σ o).toReal := le_of_tendsto' hlim hbd
    rw [← EReal.coe_ennreal_toReal htop]
    exact EReal.coe_le_coe_iff.2 hle
  refine le_antisymm ?_ ?_
  · -- `u_∞(o) ≤ R`
    have h1 : G.divOdometerInf σ o ≤ R.toENNReal := by
      rw [hU]
      refine iSup_le fun T => iSup_le fun hT => iSup_le fun hb => ?_
      obtain ⟨N, hN⟩ := hb
      set T' : (ℕ → V) → ℕ := fun p => min (T p) (exitTrunc (ball G o N)ᶜ N p) with hT'
      have hT'adm : Admissible (ball G o N) T' :=
        ⟨isPathStoppingTime_min₂ hT (isPathStoppingTime_exitTrunc _ N),
          fun p => (Nat.cast_le.2 (min_le_right _ _)).trans ((admissible_exitTrunc (subset_refl _) N).2 p)⟩
      have hpath : ∀ ω, G.payoff σ T' (G.walkPath o ω) = rwRepPayoff ζ T (G.walkPath o ω) := by
        intro ω
        have hex : exitTrunc (ball G o N)ᶜ N (G.walkPath o ω) = N := by
          have hge : (N : ℕ∞) ≤ hitTime (ball G o N)ᶜ (G.walkPath o ω) :=
            hitT_ge_of_forall _ _ N fun j hj => by
              by_contra hjN
              exact hj (G.rwRep_walkPath_mem_ball hdeg o ω (by omega))
          unfold exitTrunc
          rw [min_eq_right hge]
          simp
        have : T' (G.walkPath o ω) = T (G.walkPath o ω) := by
          simp only [hT', hex]
          exact min_eq_left (hN _)
        unfold Digraph.payoff rwRepPayoff
        rw [this]
      have hexp : G.walkExp o (rwRepPayoff ζ T) = G.walkExp o (G.payoff σ T') := by
        unfold Digraph.walkExp
        exact integral_congr_ae (ae_of_all _ fun ω => (hpath ω).symm)
      have hle : ((G.walkExp o (rwRepPayoff ζ T) : ℝ) : EReal) ≤ R := by
        rw [hexp]
        refine le_trans ?_ (hwR N)
        exact le_iSup_of_le T' (le_iSup_of_le hT'adm.1 (le_iSup_of_le hT'adm.2 le_rfl))
      have := EReal.toENNReal_le_toENNReal hle
      rw [EReal.real_coe_toENNReal] at this
      exact this
    calc ((G.divOdometerInf σ o : ℝ≥0∞) : EReal) ≤ ((R.toENNReal : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
      _ = R := EReal.coe_toENNReal hR0
  · -- `R ≤ u_∞(o)`
    refine max_le (by exact_mod_cast zero_le) (iSup₂_le fun A hA => ?_)
    obtain ⟨m, hm⟩ := exists_ball_supset G hc o hA.1
    refine le_trans ?_ (hwU m)
    rw [hfv m]
    refine le_trans ?_ (le_max_right _ _)
    exact le_iSup₂_of_le A ⟨hm, hA.2.1, hA.2.2⟩ le_rfl

end NestedVolume
end LaplacianGrowth
