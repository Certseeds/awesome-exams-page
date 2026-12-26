module

public import awesome_exams.ma127.midterm.y2018_spring.p2.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p2

@[expose] public section

theorem p2 : p2_stmt := by
  unfold p2_stmt
  intro f _ hf0 hx hy x y
  rw [hf0]
  have hvec : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul]
  rw [hx, hy]
  simp [smul_eq_mul]
  ring

end

end awesome_exams.ma127.midterm.y2018_spring.p2
