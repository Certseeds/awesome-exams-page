module

public import awesome_exams.ma103.final.y2022_fall.p5.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2022_fall.p5

open scoped Matrix

public section

private lemma sqrt5_ne_zero : Real.sqrt 5 ≠ 0 :=
  ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))

private lemma p5_a_proof : p5_a_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matA, Matrix.transpose_apply]
  · intro x
    simp [quadForm, matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change Q0ᵀ * Q0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q0, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [sqrt5_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q0, matA, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [sqrt5_ne_zero] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma p5_b_proof : p5_b_stmt := by
  let a : ℝ := Real.sqrt (2023 / 2)
  let b : ℝ := Real.sqrt (2023 / 2)
  let d : ℝ := Real.sqrt (2023 / 3)
  have hapos : 0 < a := Real.sqrt_pos_of_pos (by norm_num)
  have hbpos : 0 < b := Real.sqrt_pos_of_pos (by norm_num)
  have hdpos : 0 < d := Real.sqrt_pos_of_pos (by norm_num)
  have ha2 : a ^ 2 = 2023 / 2 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = 2023 / 2 := Real.sq_sqrt (by norm_num)
  have hd2 : d ^ 2 = 2023 / 3 := Real.sq_sqrt (by norm_num)
  have hQ := p5_a_proof
  obtain ⟨_, _, hQorth, hQdiag⟩ := hQ
  refine ⟨Q0, a, b, d, hQorth, by norm_num, hapos, hbpos, hdpos, ?_⟩
  rw [hQdiag]
  congr 1
  funext i
  fin_cases i
  · change 2 = 2023 / a ^ 2
    rw [ha2]; norm_num
  · change 2 = 2023 / b ^ 2
    rw [hb2]; norm_num
  · change -3 = -(2023 / d ^ 2)
    rw [hd2]; norm_num

theorem p5_a : p5_a_stmt := p5_a_proof
theorem p5_b : p5_b_stmt := p5_b_proof
theorem p5 : p5_stmt := ⟨p5_a, p5_b⟩

end

end awesome_exams.ma103.final.y2022_fall.p5
