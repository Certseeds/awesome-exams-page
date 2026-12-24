module

public import awesome_exams.ma212.final.y2019_spring.p3_6.statement
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2019_spring.p3_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

public section

theorem p3_6 : p3_6_stmt := by
  intro c hc hcapprox
  have ht : tStat36 (133 / 2) 15 36 70 = -(7 / 5) := by
    unfold tStat36
    norm_num
  have hcgt : (7 / 5 : ℝ) < c := by
    rw [abs_lt] at hcapprox
    linarith
  have htabs : |tStat36 (133 / 2) 15 36 70| < c := by
    rw [ht, abs_neg]
    norm_num
    exact hcgt
  have hc' : IsTwoSidedCriticalT ((36 : ℝ) - 1) (1 / 20) c := by
    norm_num
    exact hc
  exact ⟨ht, htabs, c, hc', htabs⟩

end

end awesome_exams.ma212.final.y2019_spring.p3_6
