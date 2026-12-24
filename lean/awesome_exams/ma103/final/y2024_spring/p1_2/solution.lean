module

public import awesome_exams.ma103.final.y2024_spring.p1_2.statement

import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_2

open scoped Matrix

public section

theorem p1_2 : p1_2_stmt := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, A, 0, ?_, ?_⟩
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · ext i
      simp [A]
  · norm_num

end

end awesome_exams.ma103.final.y2024_spring.p1_2
