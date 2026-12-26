module

public import awesome_exams.ma127.midterm.y2023_spring.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  rw [Real.cos_pi_div_six]
  norm_num
  have hsq : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    have h : Real.sqrt 6 * Real.sqrt 2 = Real.sqrt ((6 : ℝ) * 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    rw [h, show (6 : ℝ) * 2 = 12 by norm_num,
      show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end

end awesome_exams.ma127.midterm.y2023_spring.p1_1
