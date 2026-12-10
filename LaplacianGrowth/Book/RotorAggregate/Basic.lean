import LaplacianGrowth.Stack.SummationByParts
import LaplacianGrowth.Growth.RotorAggregate.GreenGradient
import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound
import LaplacianGrowth.Growth.RotorAggregate.StackOdometer
import LaplacianGrowth.Growth.RotorAggregate.InnerBound
import LaplacianGrowth.Growth.RotorAggregate.RotorShape
import LaplacianGrowth.Growth.IDLA.FnQuadratic
import LaplacianGrowth.Book.Statements.RotorAggregate

/-!
# `chapter-rotor-router-single-source.tex`: the first rotor aggregate statements

Book statements `p.HPgeneral`, `l.greengradient-local` and `l.greengradbound`, proved from the library
(`LaplacianGrowth.Stack.SummationByParts`, `LaplacianGrowth.Growth.RotorAggregate.*`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Stack

/-- `p.HPgeneral` (RR 124, statement 125-138, proof 141-154): the library `Stack.summationByParts_zd_finsum_pos`
(the identity `summationByParts_zd_finsum`, whose sums over all sites are the book's sums over `{x : v(x) > 0}`). -/
theorem p_HPgeneral : Statement.p_HPgeneral :=
  summationByParts_zd_finsum_pos

/-- `l.greengradient-local` (RR 199, statement 200-209, proof 213-284): the library `RotorAggregate.greengradient_local`
(`C = 6d`). -/
theorem l_greengradient_local : Statement.l_greengradient_local :=
  fun _ hd => RotorAggregate.greengradient_local hd

/-- `l.greengradbound` (RR 292, statement 293-301, proof 317-360): the library `RotorAggregate.greengradbound`
(`C = 4d(2d + 3)`). -/
theorem l_greengradbound : Statement.l_greengradbound :=
  fun _ hd => RotorAggregate.greengradbound hd

/-- `l.stackodometer` (book lines 368-390, proof 392-449): for stacks with discrepancy at most `b_ρ` and any finite list
of stack moves from `n δ₀` leaving at most one particle at each site of `𝔹^∙(0, r - 2)`, the odometer is bounded below
on that ball as printed. The proof applies `l.idla-fn-quadratic` (line 425). Library: `RotorAggregate.stackodometer` with `IDLA.idla_fn_quadratic`. -/
theorem l_stackodometer : Statement.l_stackodometer :=
  fun _d hd => RotorAggregate.stackodometer hd (fun _η hη => IDLA.idla_fn_quadratic hd hη)

/-- `t.boundeddiscrepancyinner` (book lines 466-482, proof 484-491): for stacks with discrepancy at most `b_ρ`, a
complete legal sequence from `n δ₀` exists, and every one occupies `𝔹^∙(0, r - C b_ρ log n)`. Library:
`RotorAggregate.boundeddiscrepancyinner` with `IDLA.idla_fn_quadratic`. -/
theorem t_boundeddiscrepancyinner : Statement.t_boundeddiscrepancyinner :=
  fun _d hd => RotorAggregate.boundeddiscrepancyinner hd (fun _η hη => IDLA.idla_fn_quadratic hd hη)

/-- `t.rotor-shape` (book lines 510-526, proof 528-652): for every rotor stack and `r ≥ r₀`, the rotor aggregate from
`n δ₀` exists and every one satisfies `𝔹^∙(0, r - C log r) ⊆ A ⊆ 𝔹^∙(0, r + C (log r)²)`. The inner
inclusion is `t.boundeddiscrepancyinner`. Library: `RotorAggregate.rotor_shape`. -/
theorem t_rotor_shape : Statement.t_rotor_shape :=
  fun _ hd => RotorAggregate.rotor_shape hd (t_boundeddiscrepancyinner _ hd)

end LaplacianGrowth.Book
