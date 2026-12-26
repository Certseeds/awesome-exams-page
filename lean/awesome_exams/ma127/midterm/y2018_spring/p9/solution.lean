module

public import awesome_exams.ma127.midterm.y2018_spring.p9.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p9

@[expose] public section

theorem p9 : p9_stmt := by
  intro x y z hz
  have hS : x ^ 2 + y ^ 2 + z ^ 2 = (x ^ 2 + x * y + y ^ 2) + 4 := by
    linarith [hz]
  have hid : x ^ 2 + x * y + y ^ 2 = (x + y / 2) ^ 2 + (3 / 4 : ℝ) * y ^ 2 := by
    ring
  constructor
  · rw [hS, hid]
    have h1 : 0 ≤ (x + y / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (3 / 4 : ℝ) * y ^ 2 := by positivity
    linarith
  · constructor
    · intro h4
      have hzero : (x + y / 2) ^ 2 + (3 / 4 : ℝ) * y ^ 2 = 0 := by
        rw [hS, hid] at h4
        linarith
      have hsq1 : 0 ≤ (x + y / 2) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (3 / 4 : ℝ) * y ^ 2 := by positivity
      have hy2 : y ^ 2 = 0 := by nlinarith
      have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
      have hx2 : x ^ 2 = 0 := by
        simpa [hy0] using hzero
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
      have hz2 : z ^ 2 = 4 := by
        rw [hz, hx0, hy0]
        norm_num
      have hzpm : z = 2 ∨ z = -2 := by
        have h : z ^ 2 = (2 : ℝ) ^ 2 := by
          rw [hz2]
          norm_num
        simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp h)
      exact ⟨hx0, hy0, hzpm⟩
    · rintro ⟨rfl, rfl, hzpm⟩
      rcases hzpm with rfl | rfl <;> norm_num

end

end awesome_exams.ma127.midterm.y2018_spring.p9
