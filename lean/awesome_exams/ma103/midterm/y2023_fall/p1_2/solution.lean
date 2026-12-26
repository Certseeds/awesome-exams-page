module

public import awesome_exams.ma103.midterm.y2023_fall.p1_2.statement
import Mathlib.LinearAlgebra.Dimension.Finite

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  intro A h
  have hle := h.fintype_card_le_finrank
  rw [Module.finrank_pi] at hle
  simp at hle

end

end awesome_exams.ma103.midterm.y2023_fall.p1_2
