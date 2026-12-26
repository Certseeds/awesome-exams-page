module

public import awesome_exams.ma103.midterm.y2022_fall.p2_2.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_2

open scoped Matrix

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [matJ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    refine ⟨X 0 0, X 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matJ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end

end awesome_exams.ma103.midterm.y2022_fall.p2_2
