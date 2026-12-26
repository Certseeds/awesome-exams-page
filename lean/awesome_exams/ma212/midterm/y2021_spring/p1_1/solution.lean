module

public import awesome_exams.ma212.midterm.y2021_spring.p1_1.statement
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro Ω A B C
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
  tauto

end

end awesome_exams.ma212.midterm.y2021_spring.p1_1
