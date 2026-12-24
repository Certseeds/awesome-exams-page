module

public import awesome_exams.ma212.final.y2022_spring.p1_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_spring.p1_3

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public section

theorem p1_3 : p1_3_stmt := by
  intro Ω _ P _ X Y hX hY hvar hv
  unfold corrCoeff
  have hvne : variance X P ≠ 0 := ne_of_gt hv
  have hsqrt : Real.sqrt (variance X P * variance Y P) = variance X P := by
    rw [← hvar, ← sq, Real.sqrt_sq (le_of_lt hv)]
  rw [hsqrt]
  have hcorr : covariance X Y P / variance X P = 1 ↔ covariance X Y P = variance X P := by
    constructor
    · intro h
      field_simp [hvne] at h
      linarith
    · intro h
      rw [h, div_self hvne]
  rw [hcorr]
  have hcov : cov[fun ω => X ω - Y ω, X; P] = variance X P - covariance X Y P := by
    rw [covariance_fun_sub_left hX hY hX, covariance_self hX.aemeasurable]
    simp [covariance_comm]
  rw [hcov]
  constructor <;> intro h <;> linarith

end

end awesome_exams.ma212.final.y2022_spring.p1_3
