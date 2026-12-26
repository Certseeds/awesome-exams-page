module

public import awesome_exams.ma127.midterm.y2023_spring.p2_1.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2023_spring.p2_1

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro r θ x y hx hy hsin
  subst x
  subst y
  constructor
  · intro h
    calc r * Real.sin θ
        = (1 / Real.sin θ * Real.exp (r * Real.cos θ)) * Real.sin θ := by
          conv_lhs => rw [h]
      _ = Real.exp (r * Real.cos θ) := by field_simp
  · intro h
    calc r = (r * Real.sin θ) / Real.sin θ := by field_simp
      _ = Real.exp (r * Real.cos θ) / Real.sin θ := by rw [h]
      _ = 1 / Real.sin θ * Real.exp (r * Real.cos θ) := by ring

end

end awesome_exams.ma127.midterm.y2023_spring.p2_1
