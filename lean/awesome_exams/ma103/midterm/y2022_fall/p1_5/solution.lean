module

public import awesome_exams.ma103.midterm.y2022_fall.p1_5.statement
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_5

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  intro u v hu hv horth
  rw [inner_add_left, inner_sub_right, inner_sub_right] at horth
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at horth
  rw [hu, hv] at horth
  have huv : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  rw [huv] at horth
  have hc : inner ℝ u v = 1 / 2 := by linarith
  rw [hu, hv, hc]
  norm_num
  rw [← Real.cos_pi_div_three]
  apply Real.arccos_cos
  · positivity
  · linarith [Real.pi_pos]

end

end awesome_exams.ma103.midterm.y2022_fall.p1_5
