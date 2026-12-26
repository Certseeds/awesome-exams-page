module

public import awesome_exams.ma127.midterm.y2019_spring.p2_2.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_2

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [dir1, dir2] at h0 h1
    linarith
  constructor
  · rintro ⟨t, s, hts⟩
    have h0 := congrFun hts 0
    have h1 := congrFun hts 1
    have h2 := congrFun hts 2
    simp [l1, l2] at h0 h1 h2
    linarith
  · norm_num [det3, dir1, dir2, l1, l2]

end

end awesome_exams.ma127.midterm.y2019_spring.p2_2
