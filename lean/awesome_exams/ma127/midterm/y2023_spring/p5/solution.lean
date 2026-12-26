module

public import awesome_exams.ma127.midterm.y2023_spring.p5.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p5

@[expose] public section

theorem p5 : p5_stmt := by
  unfold p5_stmt
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp [L1]
    ring
  · intro s
    simp [L2]
  · intro a b c d hnot ht hs
    have ht0 : b + c + d = 0 := by simpa using ht 0
    have ht1 : a + b + c * (1 + 1) + d = 0 := by simpa using ht 1
    have hs0 : a + d = 0 := by simpa using hs 0
    have ht1' : a + b + 2 * c + d = 0 := by linarith
    have hac : a + c = 0 := by linarith
    have hneq : a ≠ 0 := by
      intro ha0
      have hc : c = 0 := by linarith
      have hd : d = 0 := by linarith
      have hb : b = 0 := by linarith
      exact hnot ⟨ha0, hb, hc⟩
    refine ⟨a, hneq, rfl, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith

end

end awesome_exams.ma127.midterm.y2023_spring.p5
