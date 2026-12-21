module

public import awesome_exams.ma127.final.y2023_spring.p1_1.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p1_1

public section

private lemma tangent11_eq : tangent11 = ![-2, 3, 2] := by
  funext i
  fin_cases i
  · simp only [tangent11, curve11]
    norm_num [deriv_const, deriv_inv, deriv_pow]
  · simp only [tangent11, curve11]
    norm_num [deriv_const, deriv_inv, deriv_pow]
  · simp only [tangent11, curve11]
    norm_num [deriv_const, deriv_inv, deriv_pow]

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt
  rw [tangent11_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [curve11, point11] <;> norm_num
  · intro t ht
    have h1 : curve11 t 1 = point11 1 := congrFun ht 1
    simp only [curve11, point11, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      norm_num at h1
    have hdiv : 3 / t = 3 := by linarith
    have hmul : 3 = 3 * t := (div_eq_iff ht0).mp hdiv
    linarith
  · norm_num [dot3, Fin.sum_univ_three, optionA11]
  · norm_num [dot3, Fin.sum_univ_three, optionB11]
  · norm_num [dot3, Fin.sum_univ_three, optionC11]
  · norm_num [dot3, Fin.sum_univ_three, optionD11]

end

end awesome_exams.ma127.final.y2023_spring.p1_1
