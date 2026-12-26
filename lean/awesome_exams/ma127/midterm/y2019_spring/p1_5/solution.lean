module

public import awesome_exams.ma127.midterm.y2019_spring.p1_5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_5

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt curvCircle5 curvParab5 curvature2 det2 circleVel5 circleAcc5
    parabVel5 parabAcc5
  norm_num [Real.sin_zero, Real.cos_zero]

end

end awesome_exams.ma127.midterm.y2019_spring.p1_5
