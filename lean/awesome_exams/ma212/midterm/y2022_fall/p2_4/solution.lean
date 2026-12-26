module

public import awesome_exams.ma212.midterm.y2022_fall.p2_4.statement

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_4

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  intro lam hpos hEq
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton] at hEq
  norm_num [Nat.factorial] at hEq
  have hexppos : 0 < Real.exp (-(lam : ℝ)) := Real.exp_pos _
  have hlam3pos : 0 < (lam : ℝ) ^ 3 := pow_pos hpos 3
  have hprod : Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos hexppos hlam3pos)
  have hfac : Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ 3 * ((lam : ℝ) - 4) = 0 := by
    nlinarith [hEq]
  have hzero : (lam : ℝ) - 4 = 0 := (mul_eq_zero.mp hfac).resolve_left hprod
  linarith

end

end awesome_exams.ma212.midterm.y2022_fall.p2_4
