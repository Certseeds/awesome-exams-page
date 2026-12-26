module

public import awesome_exams.ma127.midterm.y2018_spring.p1_3.statement
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_3

@[expose] public section

private lemma f12_slice_x_zero : (fun t : ℝ => f12 (t, 0)) = fun _ => (0 : ℝ) := by
  funext t
  simp [f12]

private lemma f12_slice_y_zero : (fun s : ℝ => f12 (0, s)) = fun _ => (0 : ℝ) := by
  funext s
  simp [f12]

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt
  constructor
  · rw [f12_slice_x_zero]
    exact differentiableAt_const (c := (0 : ℝ))
  · rw [f12_slice_y_zero]
    exact differentiableAt_const (c := (0 : ℝ))

end

end awesome_exams.ma127.midterm.y2018_spring.p1_3
