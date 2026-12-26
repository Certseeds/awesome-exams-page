module

public import awesome_exams.ma127.midterm.y2024_spring.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_1

@[expose] public section

private lemma deriv_r1_21_zero : deriv r1_21 0 = ![0, 1, 1] := by
  have hdiff : ∀ j : Fin 3, DifferentiableAt ℝ (fun s : ℝ => r1_21 s j) 0 := by
    intro j
    fin_cases j <;> simp [r1_21]
  funext i
  rw [deriv_pi hdiff]
  fin_cases i <;> simp [r1_21, Real.deriv_sin, Real.deriv_cos]

set_option linter.flexible false in
private lemma deriv_r2_21_zero : deriv r2_21 0 = ![1, 0, 0] := by
  have hdiff : ∀ j : Fin 3, DifferentiableAt ℝ (fun s : ℝ => r2_21 s j) 0 := by
    intro j
    fin_cases j
    · simp [r2_21]
      fun_prop
    · simp [r2_21]
    · simp [r2_21]
  funext i
  rw [deriv_pi hdiff]
  fin_cases i <;> simp [r2_21]

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [r1_21]
  · funext i
    fin_cases i <;> simp [r2_21]
  · rw [deriv_r1_21_zero, deriv_r2_21_zero]
    simp [Fin.sum_univ_three, euclidNorm21, Real.cos_pi_div_two]

end

end awesome_exams.ma127.midterm.y2024_spring.p2_1
