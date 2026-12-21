module

public import awesome_exams.ma127.final.y2023_spring.p2_1.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p2_1

public section

private lemma partial21_zero : partial21 0 point21 = 0 := by
  unfold partial21
  have h : (fun t : ℝ => F21 (Function.update point21 0 (point21 0 + t))) =
      fun t : ℝ => -t + -1 + Real.exp t := by
    funext t
    simp [F21, point21, Function.update]
  rw [h]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp [deriv_const, deriv_neg'', Real.deriv_exp]

private lemma partial21_one : partial21 1 point21 = -1 := by
  unfold partial21
  have h : (fun t : ℝ => F21 (Function.update point21 1 (point21 1 + t))) =
      fun t : ℝ => -t := by
    funext t
    simp [F21, point21, Function.update]
  rw [h]
  simp [deriv_neg'']

private lemma partial21_two : partial21 2 point21 = 2 := by
  unfold partial21
  have h : (fun t : ℝ => F21 (Function.update point21 2 (point21 2 + t))) =
      fun t : ℝ => -1 + t + Real.exp t := by
    funext t
    simp [F21, point21, Function.update]
  rw [h]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp [deriv_const, Real.deriv_exp]
  norm_num

private lemma grad_eq : gradF21 point21 = ![0, -1, 2] := by
  funext i
  fin_cases i
  · simp [gradF21, partial21_zero]
  · simp [gradF21, partial21_one]
  · simp [gradF21, partial21_two]

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  refine ⟨?_, ?_, ?_⟩
  · unfold F21 point21
    simp
  · exact grad_eq
  · intro q
    unfold tangentPlane21
    rw [grad_eq]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, point21]
    constructor <;> intro h <;> linarith

end

end awesome_exams.ma127.final.y2023_spring.p2_1
