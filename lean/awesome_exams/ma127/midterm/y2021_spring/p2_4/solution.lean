module

public import awesome_exams.ma127.midterm.y2021_spring.p2_4.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_4

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  constructor
  · intro x
    unfold curv24
    have hden_pos : 0 < (1 + (Real.cos x) ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by nlinarith [sq_nonneg (Real.cos x)]) _
    rw [div_le_one hden_pos]
    calc |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
      _ ≤ (1 + (Real.cos x) ^ 2) ^ ((3 : ℝ) / 2) := by
        apply Real.one_le_rpow
        · nlinarith [sq_nonneg (Real.cos x)]
        · norm_num
  · unfold curv24
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

end

end awesome_exams.ma127.midterm.y2021_spring.p2_4
