module

public import awesome_exams.ma127.midterm.y2018_spring_2.p7.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p7

@[expose] public section

private lemma iteratedDeriv_f7_zero (k : ℕ) :
    iteratedDeriv k f7 0 = (descPochhammer ℝ k).eval (1 / 2 : ℝ) := by
  have hfun : f7 = fun x : ℝ => (fun y : ℝ => y ^ (1 / 2 : ℝ)) (x + 1) := by
    funext x
    unfold f7
    rw [Real.sqrt_eq_rpow, add_comm]
  have hcomp := congrFun
    (iteratedDeriv_comp_add_const (n := k) (f := fun y : ℝ => y ^ (1 / 2 : ℝ)) (s := 1)) 0
  rw [hfun, hcomp, zero_add, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  norm_num

theorem p7 : p7_stmt := by
  unfold p7_stmt
  intro x
  have h0 : iteratedDeriv 0 f7 0 = 1 := by
    rw [iteratedDeriv_f7_zero]
    norm_num [descPochhammer_eval_eq_prod_range]
  have h1 : iteratedDeriv 1 f7 0 = 1 / 2 := by
    rw [iteratedDeriv_f7_zero]
    norm_num [descPochhammer_eval_eq_prod_range]
  have h2 : iteratedDeriv 2 f7 0 = -1 / 4 := by
    rw [iteratedDeriv_f7_zero]
    norm_num [descPochhammer_eval_eq_prod_range]
  have h3 : iteratedDeriv 3 f7 0 = 3 / 8 := by
    rw [iteratedDeriv_f7_zero]
    norm_num [descPochhammer_eval_eq_prod_range]
  unfold maclaurin7
  simp only [Finset.sum_range_succ, h0, h1, h2, h3]
  norm_num
  ring

end

end awesome_exams.ma127.midterm.y2018_spring_2.p7
