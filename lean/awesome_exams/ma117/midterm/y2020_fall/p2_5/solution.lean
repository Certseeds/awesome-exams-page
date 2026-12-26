module

public import awesome_exams.ma117.midterm.y2020_fall.p2_5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_5

open Filter Topology

public section

theorem p2_5 : p2_5_stmt := by
  intro a
  have hpos : (0 : ℝ) < a ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * a) a := by
    have h := (hasDerivAt_pow 2 a).add_const (1 : ℝ)
    convert h using 1
    ring
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + 1))
      (a / Real.sqrt (a ^ 2 + 1)) a := by
    have hne : a ^ 2 + 1 ≠ 0 := ne_of_gt hpos
    have h := (Real.hasDerivAt_sqrt hne).comp a hsq
    convert h using 1
    · ext s
      rfl
    · have hsqrtne : Real.sqrt (a ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hpos)
      field_simp [hsqrtne]
  have hslope := hsqrt.tendsto_slope
  exact Filter.Tendsto.congr (fun s : ℝ => by rw [slope_def_field]) hslope

end

end awesome_exams.ma117.midterm.y2020_fall.p2_5
