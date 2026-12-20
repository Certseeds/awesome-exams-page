module

public import awesome_exams.ma117.final.y2015_fall.p2_5.statement

import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p2_5

public section

theorem p2_5 : p2_5_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_le_two : x ≤ 2 := hx.2
    have hx_ge_neg_two : -(2 : ℝ) ≤ x := by linarith [hx.1]
    have hx2 : x ^ 2 ≤ 4 := by
      have hprod : 0 ≤ (2 - x) * (2 + x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hle : 1 + x ^ 2 ≤ 5 := by linarith
    simpa [fun25] using Real.log_le_log hpos hle
  · intro x _
    have hge : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    simpa [fun25] using Real.log_nonneg hge
  · norm_num [fun25]
  · simp [fun25]

end

end awesome_exams.ma117.final.y2015_fall.p2_5
