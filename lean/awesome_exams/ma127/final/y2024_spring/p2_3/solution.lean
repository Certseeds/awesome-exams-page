module

public import awesome_exams.ma127.final.y2024_spring.p2_3.statement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p2_3

public section

private lemma partial0 : partial23 0 point23 = 1 := by
  unfold partial23 point23 F23
  simp [Function.update]

private lemma partial1 : partial23 1 point23 = -1 := by
  unfold partial23 point23 F23
  simp [Function.update]

private lemma partial2 : partial23 2 point23 = -1 := by
  unfold partial23 point23 F23
  simp [Function.update]

private lemma grad_eq : gradF23 point23 = ![1, -1, -1] := by
  funext i
  fin_cases i
  · simpa [gradF23] using partial0
  · simpa [gradF23] using partial1
  · simpa [gradF23] using partial2

theorem p2_3 : p2_3_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · unfold F23 point23
    norm_num
  · exact grad_eq
  · intro q
    simp only [tangentPlane23, Set.mem_ofPred_eq]
    rw [grad_eq]
    simp only [point23, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro h <;> linarith

end

end awesome_exams.ma127.final.y2024_spring.p2_3
