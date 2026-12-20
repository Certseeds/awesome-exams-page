module

public import awesome_exams.ma103.final.y2023_fall.p4.statement
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2023_fall.p4

open scoped Matrix

public section

private lemma sq_sqrt_two : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sq_sqrt_three : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sq_sqrt_six : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private lemma sqrt_ne_zero_two : Real.sqrt 2 ≠ 0 := by positivity

private lemma sqrt_ne_zero_three : Real.sqrt 3 ≠ 0 := by positivity

private lemma sqrt_ne_zero_six : Real.sqrt 6 ≠ 0 := by positivity

private lemma matQ_transpose_mul_self : matQᵀ * matQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [sqrt_ne_zero_two, sqrt_ne_zero_three, sqrt_ne_zero_six] <;>
    norm_num [sq_sqrt_two, sq_sqrt_three, sq_sqrt_six]

theorem p4 : p4_stmt := by
  unfold p4_stmt
  have hQ : matQᵀ * matQ = 1 := matQ_transpose_mul_self
  have hQQ : matQ * matQᵀ = 1 := mul_eq_one_comm.mp hQ
  refine ⟨hQ, matQᵀ * matA, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp at hij
    all_goals
      simp [matQ, matA, Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp [sqrt_ne_zero_two, sqrt_ne_zero_three, sqrt_ne_zero_six]
      norm_num [sq_sqrt_two, sq_sqrt_three, sq_sqrt_six]
    · field_simp [sqrt_ne_zero_two, sqrt_ne_zero_three, sqrt_ne_zero_six]
      norm_num [sq_sqrt_two, sq_sqrt_three, sq_sqrt_six]
    · field_simp [sqrt_ne_zero_two, sqrt_ne_zero_three, sqrt_ne_zero_six]
      norm_num [sq_sqrt_two, sq_sqrt_three, sq_sqrt_six]
  · intro i
    fin_cases i
    · have h0 : (matQᵀ * matA) 0 0 = 2 * (Real.sqrt 2)⁻¹ := by
        simp [matQ, matA, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      change 0 < (matQᵀ * matA) 0 0
      rw [h0]
      positivity
    · have h1 : (matQᵀ * matA) 1 1 = 3 * (Real.sqrt 6)⁻¹ := by
        simp [matQ, matA, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      change 0 < (matQᵀ * matA) 1 1
      rw [h1]
      positivity
    · have h2 : (matQᵀ * matA) 2 2 = 2 * (Real.sqrt 3)⁻¹ := by
        simp [matQ, matA, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      change 0 < (matQᵀ * matA) 2 2
      rw [h2]
      positivity
  · rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]

end

end awesome_exams.ma103.final.y2023_fall.p4
