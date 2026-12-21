module

public import awesome_exams.ma127.final.y2020_spring_2.p1_1.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p1_1

public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Real.pi / 2 - t, ?_⟩
    ext
    · simp [curve1, curve2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    · simp [curve1, curve2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  · rintro ⟨t, rfl⟩
    refine ⟨Real.pi / 2 - t, ?_⟩
    ext
    · simp [curve1, curve2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    · simp [curve1, curve2, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

end

end awesome_exams.ma127.final.y2020_spring_2.p1_1
