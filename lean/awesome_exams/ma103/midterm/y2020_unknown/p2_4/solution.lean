module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_4.statement

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_4

open scoped Matrix RealInnerProductSpace

public section

set_option linter.dupNamespace false in
theorem p2_4 : p2_4_stmt := by
  intro n u v hu hv huv
  have huu : inner ℝ u u = 9 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : inner ℝ v v = 16 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : inner ℝ v u = -3 := by rw [real_inner_comm, huv]
  have hnorm : ‖(2 : ℝ) • u + (3 : ℝ) • v‖ ^ 2 = 144 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, huu, hvv, huv, hvu]
    norm_num
  nlinarith [norm_nonneg ((2 : ℝ) • u + (3 : ℝ) • v)]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_4
