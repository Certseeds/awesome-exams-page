module

public import awesome_exams.ma103.final.y2024_spring.p1_3.statement

import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_3

open scoped Matrix

public section

theorem p1_3 : p1_3_stmt := by
  intro n A h
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hii : A i i = 0 := by
    have h0 := h ei
    simpa [ei, Matrix.mulVec_single_one, Matrix.col_apply] using h0
  have hjj : A j j = 0 := by
    have h0 := h ej
    simpa [ej, Matrix.mulVec_single_one, Matrix.col_apply] using h0
  have hsum : (ei + ej) ⬝ᵥ (A *ᵥ (ei + ej)) =
      A i i + A i j + A j i + A j j := by
    simp [ei, ej, Matrix.mulVec_add, Matrix.col_apply]
    ring
  have hq := h (ei + ej)
  rw [hsum] at hq
  linarith

end

end awesome_exams.ma103.final.y2024_spring.p1_3
