module

public import awesome_exams.ma117.midterm.y2021_fall.p3.statement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2021_fall.p3

public section

private lemma area_bound (a b : ℝ) (h : a ^ 2 + b ^ 2 = 20 ^ 2) :
    (1 / 2) * |a * b| ≤ 100 := by
  have hsq : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    have h1 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have h3 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith [abs_nonneg a, abs_nonneg b]
  nlinarith

theorem p3 : p3_stmt := by
  refine ⟨fun a b h => area_bound a b h, ?_⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨10 * Real.sqrt 2, 10 * Real.sqrt 2, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · have hab : (10 * Real.sqrt 2) * (10 * Real.sqrt 2) = 200 := by nlinarith
    rw [hab]
    norm_num
  · nlinarith
  · nlinarith

end

end awesome_exams.ma117.midterm.y2021_fall.p3
