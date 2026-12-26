module

public import awesome_exams.ma127.midterm.y2024_spring.p1_3.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_3

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro a b c d hnot h1 h2 h3 x y z
  have ha : a ≠ 0 := by
    intro ha0
    apply hnot
    refine ⟨ha0, ?_, ?_⟩
    · linarith [h2, ha0]
    · linarith [h1, h2, ha0]
  have hb : b = a := by linarith
  have hc : c = -3 * a := by linarith
  have hd : d = 4 * a := by linarith
  rw [hb, hc, hd]
  constructor
  · intro h
    have h' : a * (x + y - 3 * z) = 4 * a := by
      rw [← h]
      ring
    exact mul_left_cancel₀ ha (by simpa [mul_comm] using h')
  · intro h
    calc
      a * x + a * y + (-3 * a) * z = a * (x + y - 3 * z) := by ring
      _ = a * 4 := by rw [h]
      _ = 4 * a := by ring

end

end awesome_exams.ma127.midterm.y2024_spring.p1_3
