module

public import awesome_exams.ma117.final.y2018_fall.p1_1.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2018_fall.p1_1

public section

/-- 反例：除 $x=4$ 取 $-1$ 外恒取 $1$。 -/
private noncomputable def counterexample1 (x : ℝ) : ℝ :=
  if x = 4 then -1 else 1

theorem p1_1 : p1_1_stmt := by
  intro h
  have h1 : counterexample1 2 > 0 := by norm_num [counterexample1]
  have h2 : counterexample1 4 < 0 := by norm_num [counterexample1]
  obtain ⟨c, hc1, hc2, hfc⟩ := h counterexample1 h1 h2
  have hcne : c ≠ 4 := by linarith
  simp [counterexample1, hcne] at hfc

end

end awesome_exams.ma117.final.y2018_fall.p1_1
