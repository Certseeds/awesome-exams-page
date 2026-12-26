module

public import awesome_exams.ma117.midterm.y2019_fall.p1_5.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_5

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  refine ⟨fun _ => 1, 1, continuous_const, by norm_num, fun x => rfl, ?_⟩
  intro h
  have h0 := h 0
  norm_num at h0

end

end awesome_exams.ma117.midterm.y2019_fall.p1_5
