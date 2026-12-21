module

public import awesome_exams.ma127.final.y2020_spring_2.p3_3.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_3

public section

theorem p3_3 : p3_3_stmt := by
  unfold p3_3_stmt
  constructor
  · rintro q ⟨s, t, hq1, hq2, hq3⟩
    have hsub : q = (2 * s + 2 * t, -t, s) := by
      rcases q with ⟨qx, qy, qz⟩
      simp only at hq1 hq2 hq3
      rw [hq1, hq2, hq3]
    rw [hsub]
    unfold euclidDist3_3 pointP3_3
    simp only
    have hD : 0 ≤
        ((1 - (2 * s + 2 * t)) ^ 2 + (4 - -(t)) ^ 2 + (0 - s) ^ 2) - 9 := by
      have hsq1 : 0 ≤ (5 * (s - 2) + 4 * (t + 2)) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (t + 2) ^ 2 := sq_nonneg _
      nlinarith [hsq1, hsq2]
    have h9 : (9 : ℝ) ≤ (1 - (2 * s + 2 * t)) ^ 2 + (4 - -(t)) ^ 2 + (0 - s) ^ 2 := by
      linarith
    calc
      (3 : ℝ) = Real.sqrt 9 := by norm_num
      _ ≤ Real.sqrt ((1 - (2 * s + 2 * t)) ^ 2 + (4 - -(t)) ^ 2 + (0 - s) ^ 2) :=
        Real.sqrt_le_sqrt h9
  · refine ⟨(0, 2, 2), ?_, ?_⟩
    · unfold planeThrough3_3
      refine ⟨2, -2, ?_⟩
      norm_num
    · unfold euclidDist3_3 pointP3_3
      norm_num

end

end awesome_exams.ma127.final.y2020_spring_2.p3_3
