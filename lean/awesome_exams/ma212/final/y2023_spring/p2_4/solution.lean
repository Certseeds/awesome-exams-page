module

public import awesome_exams.ma212.final.y2023_spring.p2_4.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2023_spring.p2_4

open MeasureTheory ProbabilityTheory

public section

theorem p2_4 : p2_4_stmt := by
  intro Ω _ P _ X Y hX hY hXYvar hsumvar hvne
  have hvpos : 0 < variance X P := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hvne)
  have hsum := variance_fun_add (μ := P) hX hY
  rw [hsumvar.symm, hXYvar.symm] at hsum
  have hcov : cov[X, Y; P] = -(variance X P) / 2 := by linarith
  unfold corr24
  rw [hcov, ← hXYvar]
  have hsq : Real.sqrt (variance X P) * Real.sqrt (variance X P) = variance X P := by
    rw [← Real.sqrt_mul (le_of_lt hvpos)]
    rw [Real.sqrt_mul_self (le_of_lt hvpos)]
  rw [hsq]
  field_simp [hvne]

end

end awesome_exams.ma212.final.y2023_spring.p2_4
