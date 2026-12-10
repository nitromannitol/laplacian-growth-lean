import LaplacianGrowth.Rotor.ExercisesRangeSharp

/-!
# Counting vertices and edges of the diamond `B(0, r)` in `ℤ^2`

The second paragraph of the solution of `x.rotor-range-sharp` (`chapter-solutions.tex` at `65beea4`, lines 5183-5187):
`B(0, r)` has `2r^2 + 2r + 1` vertices, `4r^2` internal undirected edges and `8r + 4` edges to its outer boundary, so the
number of directed edges with an endpoint in `B(0, r)` is `2 (4r^2 + 8r + 4)`. The solution states these counts; their
proofs here are FILL. Edges are counted by their direction `k` (north, east, south, west): for each `k`, the vertices `u`
of `B(0, r)` with `u + e_k ∉ B(0, r)` and the vertices `u ∉ B(0, r)` with `u + e_k ∈ B(0, r)` are `2r + 1` each.
-/

namespace LaplacianGrowth.ExercisesRangeSharp

open Digraph Finset

/-- The point `(a, b)` of `ℤ^2`. -/
def pt (a b : ℤ) : Fin 2 → ℤ := ![a, b]

theorem pt_eta (x : Fin 2 → ℤ) : pt (x 0) (x 1) = x := by
  funext i
  fin_cases i <;> rfl

/-- The diamond `B(0, r)` as a finite set: the points `(a, b)` with `|a| ≤ r` and `|b| ≤ r - |a|`. -/
noncomputable def dfin (r : ℤ) : Finset (Fin 2 → ℤ) :=
  (Icc (-r) r).biUnion fun a => (Icc (|a| - r) (r - |a|)).image (pt a)

theorem mem_dfin (r : ℤ) (x : Fin 2 → ℤ) : x ∈ dfin r ↔ nrm x ≤ r := by
  simp only [dfin, mem_biUnion, mem_Icc, mem_image, nrm]
  constructor
  · rintro ⟨a, -, b, hb, rfl⟩
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_eq_max_neg, abs_eq_max_neg] at *
    omega
  · intro h
    refine ⟨x 0, ?_, x 1, ?_, pt_eta x⟩ <;> rw [abs_eq_max_neg, abs_eq_max_neg] at * <;> omega

theorem diamond_eq (r : ℤ) : diamond r = ↑(dfin r) := by
  ext x
  simp [diamond, mem_dfin]

/-- `∑_{|a| ≤ r} (2 (r - |a|) + 1) = 2r^2 + 2r + 1`. -/
theorem sum_slices (r : ℕ) : ∑ a ∈ Icc (-(r : ℤ)) r, (2 * ((r : ℤ) - |a|) + 1) = 2 * (r : ℤ) ^ 2 + 2 * r + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert (-((r : ℤ) + 1)) (insert ((r : ℤ) + 1) (Icc (-(r : ℤ)) r)) := by
      ext a
      simp only [mem_Icc, mem_insert]
      push_cast
      omega
    rw [hIcc, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
    have h2 : ∑ a ∈ Icc (-(r : ℤ)) r, (2 * (((r + 1 : ℕ) : ℤ) - |a|) + 1) =
        ∑ a ∈ Icc (-(r : ℤ)) r, (2 * ((r : ℤ) - |a|) + 1) + ∑ _a ∈ Icc (-(r : ℤ)) r, (2 : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [h2, ih, sum_const, Int.card_Icc, nsmul_eq_mul]
    have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [this, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) + 1)]
    push_cast
    ring

/-- `chapter-solutions.tex` line 5183: `B(0, r)` has `2r^2 + 2r + 1` vertices (FILL: the solution states the count). -/
theorem card_dfin (r : ℕ) : ((dfin r).card : ℤ) = 2 * (r : ℤ) ^ 2 + 2 * r + 1 := by
  rw [dfin, card_biUnion]
  · rw [Nat.cast_sum, ← sum_slices r]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    rw [card_image_of_injective _ fun b c h => by simpa [pt] using congrFun h 1, Int.card_Icc]
    rw [abs_eq_max_neg] at *
    omega
  · intro a _ a' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, h⟩ := hx'
    exact hne (by simpa [pt] using (congrFun h 0).symm)

/-- The exits of `B(0, r)` in direction `k` (north, east, south, west), parametrized by the other coordinate `a`,
`|a| ≤ r`: the points of the side of the diamond facing `k`. -/
def outPt (k : Fin 4) (r a : ℤ) : Fin 2 → ℤ :=
  ![pt a (r - |a|), pt (r - |a|) a, pt a (|a| - r), pt (|a| - r) a] k

/-- The entries into `B(0, r)` in direction `k`: the points `u` of the sphere `‖u‖₁ = r + 1` on the side opposite to
`k`, parametrized by the other coordinate `a`, `|a| ≤ r`. -/
def inPt (k : Fin 4) (r a : ℤ) : Fin 2 → ℤ :=
  ![pt a (|a| - r - 1), pt (|a| - r - 1) a, pt a (r + 1 - |a|), pt (r + 1 - |a|) a] k

theorem outPt_inj (k : Fin 4) (r : ℤ) : Function.Injective (outPt k r) := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases k <;> simp [outPt, pt, abs_eq_max_neg] at h0 h1 <;> omega

theorem inPt_inj (k : Fin 4) (r : ℤ) : Function.Injective (inPt k r) := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases k <;> simp [inPt, pt, abs_eq_max_neg] at h0 h1 <;> omega

/-- The vertices `u ∈ B(0, r)` with `u + e_k ∉ B(0, r)`. -/
theorem out_eq (k : Fin 4) (r : ℤ) :
    (dfin r).filter (fun u => ¬ nrm (squareClockwise.head u k) ≤ r) = (Icc (-r) r).image (outPt k r) := by
  ext u
  simp only [mem_filter, mem_dfin, mem_image, mem_Icc]
  rw [nrm_eq, nrm_eq, head_zero, head_one]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨if k = 0 ∨ k = 2 then u 0 else u 1, ?_, ?_⟩
    · fin_cases k <;> simp at h2 ⊢ <;> omega
    · funext i
      fin_cases k <;> fin_cases i <;> simp [outPt, pt, abs_eq_max_neg] at h2 ⊢ <;> omega
  · rintro ⟨a, ha, rfl⟩
    fin_cases k <;> simp [outPt, pt, abs_eq_max_neg] <;> omega

/-- The vertices `u ∉ B(0, r)` with `u + e_k ∈ B(0, r)`; they lie in `B(0, r + 1)`. -/
theorem in_eq (k : Fin 4) (r : ℤ) :
    (dfin (r + 1)).filter (fun u => ¬ nrm u ≤ r ∧ nrm (squareClockwise.head u k) ≤ r) =
      (Icc (-r) r).image (inPt k r) := by
  ext u
  simp only [mem_filter, mem_dfin, mem_image, mem_Icc]
  rw [nrm_eq, nrm_eq, head_zero, head_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨if k = 0 ∨ k = 2 then u 0 else u 1, ?_, ?_⟩
    · fin_cases k <;> simp at h3 ⊢ <;> omega
    · funext i
      fin_cases k <;> fin_cases i <;> simp [inPt, pt, abs_eq_max_neg] at h3 ⊢ <;> omega
  · rintro ⟨a, ha, rfl⟩
    fin_cases k <;> simp [inPt, pt, abs_eq_max_neg] <;> omega

/-- `2r + 1` edges in direction `k` leave `B(0, r)` (part of the `8r + 4` boundary edges of line 5184; FILL). -/
theorem card_out (k : Fin 4) (r : ℕ) :
    ((dfin r).filter (fun u => ¬ nrm (squareClockwise.head u k) ≤ r)).card = 2 * r + 1 := by
  rw [out_eq, card_image_of_injective _ (outPt_inj k r), Int.card_Icc]
  omega

/-- `2r + 1` edges in direction `k` enter `B(0, r)` (FILL, as `card_out`). -/
theorem card_in (k : Fin 4) (r : ℕ) :
    ((dfin ((r : ℤ) + 1)).filter (fun u => ¬ nrm u ≤ r ∧ nrm (squareClockwise.head u k) ≤ r)).card = 2 * r + 1 := by
  rw [in_eq, card_image_of_injective _ (inPt_inj k r), Int.card_Icc]
  omega

/-- `2r^2` edges in direction `k` have both endpoints in `B(0, r)`: `|B(0, r)| - (2r + 1)`. Summed over the four
directions, `8r^2` directed internal edges, that is `4r^2` internal undirected edges (line 5183; FILL). -/
theorem card_both (k : Fin 4) (r : ℕ) :
    ((dfin r).filter (fun u => nrm (squareClockwise.head u k) ≤ r)).card = 2 * r ^ 2 := by
  have h := card_filter_add_card_filter_not (s := dfin r) (fun u => nrm (squareClockwise.head u k) ≤ r)
  rw [card_out] at h
  have h2 := card_dfin r
  zify at h ⊢
  linarith

end LaplacianGrowth.ExercisesRangeSharp
