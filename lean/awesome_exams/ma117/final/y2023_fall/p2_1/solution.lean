module

public import awesome_exams.ma117.final.y2023_fall.p2_1.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2023_fall.p2_1

open MeasureTheory
open scoped Interval

public section

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt curve2_1
  have h : (fun x : ℝ => Real.pi * (x ^ 2) ^ 2) = fun x : ℝ => Real.pi * x ^ 4 := by
    funext x
    ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

end

end awesome_exams.ma117.final.y2023_fall.p2_1
