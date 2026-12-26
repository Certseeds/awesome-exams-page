module

public import awesome_exams.ma127.midterm.y2023_spring.p1_2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  have hfun : (fun t : ℝ => speed12 t) = fun _ : ℝ => Real.sqrt 3 := by
    funext t
    unfold speed12
    rw [show t + (2 - t) + 1 = (3 : ℝ) by ring]
  rw [hfun, intervalIntegral.integral_const]
  norm_num
  ring

end

end awesome_exams.ma127.midterm.y2023_spring.p1_2
