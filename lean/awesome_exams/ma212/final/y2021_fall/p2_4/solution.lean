module

public import awesome_exams.ma212.final.y2021_fall.p2_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2021_fall.p2_4

open MeasureTheory ProbabilityTheory

public section

theorem p2_4 : p2_4_stmt := by
  intro Ω _ μ hμ X Y hX hY hcorr
  unfold corrCoeff at hcorr ⊢
  have hXint : Integrable X μ := hX.integrable one_le_two
  have hcov : cov[Y, fun ω => X ω - (2 : ℝ) / 5; μ] = cov[X, Y; μ] := by
    rw [covariance_sub_const_right (X := Y) (Y := X) hXint]
    exact covariance_comm Y X
  have hvar : variance (fun ω => X ω - (2 : ℝ) / 5) μ = variance X μ :=
    variance_sub_const hX.aestronglyMeasurable (2 / 5)
  rw [hcov, hvar]
  rw [mul_comm (variance Y μ) (variance X μ)]
  exact hcorr

end

end awesome_exams.ma212.final.y2021_fall.p2_4
