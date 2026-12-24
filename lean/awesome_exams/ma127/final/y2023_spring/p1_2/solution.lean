module

public import awesome_exams.ma127.final.y2023_spring.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p1_2

public section

private lemma norm3_vec12 : norm3 vec12 = 3 := by
  unfold norm3 vec12
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (1 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma unitDir12_eq : unitDir12 = ![1 / 3, 2 / 3, 2 / 3] := by
  funext i
  unfold unitDir12
  rw [norm3_vec12]
  fin_cases i <;> simp [vec12]

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt
  rw [unitDir12_eq]
  unfold dirDeriv12 f12 point12
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [deriv_fun_pow (by fun_prop)]
  norm_num [deriv_fun_add, deriv_fun_mul, deriv_fun_pow]

end

end awesome_exams.ma127.final.y2023_spring.p1_2
