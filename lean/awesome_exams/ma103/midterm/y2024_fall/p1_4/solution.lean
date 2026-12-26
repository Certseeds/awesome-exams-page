module

public import awesome_exams.ma103.midterm.y2024_fall.p1_4.statement
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_4

open scoped Matrix

@[expose] public section

theorem p1_4 : p1_4_stmt := by
  intro n A B C h
  have h' : A * (B * C) = 1 := by simpa [Matrix.mul_assoc] using h
  have h'' := (mul_eq_one_comm (a := A) (b := B * C)).mp h'
  simpa [Matrix.mul_assoc] using h''

end

end awesome_exams.ma103.midterm.y2024_fall.p1_4
