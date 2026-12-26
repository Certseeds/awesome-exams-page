module

public import awesome_exams.ma117.midterm.y2024_fall.p1_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_1

open MeasureTheory

public section

theorem p1_1 : p1_1_stmt := by
  intro f g hf15 hf56 hg16 h15 h56 hg16val
  have hf16 : IntervalIntegrable f volume (1 : ℝ) 6 := hf15.trans hf56
  have hsplit : (∫ x in (1 : ℝ)..5, f x) + (∫ x in (5 : ℝ)..6, f x)
      = ∫ x in (1 : ℝ)..6, f x :=
    intervalIntegral.integral_add_adjacent_intervals hf15 hf56
  have hfbig : (∫ x in (1 : ℝ)..6, f x) = 5 := by
    rw [h15, h56] at hsplit
    linarith
  have h2g : IntervalIntegrable (fun x : ℝ => 2 * g x) volume (1 : ℝ) 6 :=
    hg16.const_mul 2
  rw [intervalIntegral.integral_sub hf16 h2g,
    intervalIntegral.integral_const_mul, hfbig, hg16val]
  norm_num

end

end awesome_exams.ma117.midterm.y2024_fall.p1_1
