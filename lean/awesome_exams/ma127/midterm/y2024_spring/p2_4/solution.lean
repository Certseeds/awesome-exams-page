module

public import awesome_exams.ma127.midterm.y2024_spring.p2_4.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_4

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  have hlog : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
    have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.log_inv]
    ring
  rw [hlog] at h
  have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1)) =
      fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1)) := by
    funext n
    push_cast
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp [hpow]
  rw [hfun] at h
  exact h

end

end awesome_exams.ma127.midterm.y2024_spring.p2_4
