module

public import awesome_exams.ma103.final.y2021_fall.p1_d.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_d

public section

theorem p1_d : p1_d_stmt := by
  refine ⟨!₂[1, 0], !₂[0, 1], !₂[0, 0], ?_, ?_⟩
  · simp [PiLp.inner_apply]
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h1

end

end awesome_exams.ma103.final.y2021_fall.p1_d
