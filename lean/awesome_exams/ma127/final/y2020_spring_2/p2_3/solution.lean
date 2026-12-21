module

public import awesome_exams.ma127.final.y2020_spring_2.p2_3.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p2_3

public section

theorem p2_3 : p2_3_stmt := by
  intro f hf
  have hf' : ∀ u v : ℝ, f u v = u * v := by
    intro u v
    have h := hf ((u + v) / 2) ((u - v) / 2)
    have h1 : (u + v) / 2 + (u - v) / 2 = u := by ring
    have h2 : (u + v) / 2 - (u - v) / 2 = v := by ring
    have h3 : ((u + v) / 2) ^ 2 - ((u - v) / 2) ^ 2 = u * v := by ring
    rw [h1, h2, h3] at h
    exact h
  intro x y
  unfold partialX partialY
  simp [hf']
  ring

end

end awesome_exams.ma127.final.y2020_spring_2.p2_3
