module

public import awesome_exams.ma212.final.y2020_spring.p1_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2020_spring.p1_3

public section

open MeasureTheory ProbabilityTheory

theorem p1_3 : p1_3_stmt := by
  intro Ω _ μ _ X Y hX hY
  unfold Uncorrelated
  rw [covariance_eq_sub hX hY]
  exact sub_eq_zero

end

end awesome_exams.ma212.final.y2020_spring.p1_3
