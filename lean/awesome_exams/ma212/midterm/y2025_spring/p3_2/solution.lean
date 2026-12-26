module

public import awesome_exams.ma212.midterm.y2025_spring.p3_2.statement
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p3_2

@[expose] public section

theorem p3_2 : p3_2_stmt := by
  intro P1 P2 h1 h2 hle
  have h0 : 0 ≤ 1 - P1 - P2 := by linarith
  have hlt : 1 - P1 - P2 < 1 := by linarith
  have hsum := hasSum_geometric_of_lt_one h0 hlt
  have hmul := hsum.mul_left P1
  convert hmul using 1
  · funext k
    unfold geomProb32
    ring
  · rw [show 1 - (1 - P1 - P2) = P1 + P2 by ring, div_eq_mul_inv]

end

end awesome_exams.ma212.midterm.y2025_spring.p3_2
