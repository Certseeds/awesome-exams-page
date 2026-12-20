module

public import awesome_exams.ma103.final.y2024_spring.p2_1.statement

import Mathlib.Analysis.Normed.Field.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p2_1

open scoped Matrix

public section

theorem p2_1 : p2_1_stmt := by
  intro a b c d e h
  have h00 : a * a + (3 / 7 : ℝ) * (3 / 7) + (2 / 7) * (2 / 7) = 1 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 0
  have h22 : (3 / 7 : ℝ) * (3 / 7) + (2 / 7) * (2 / 7) + e * e = 1 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 2) 2
  have h02 : -(a * (3 / 7 : ℝ)) + -((3 / 7 : ℝ) * (2 / 7)) + (2 / 7) * e = 0 := by
    simpa [matA, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 2
  have ha2 : a ^ 2 = (6 / 7 : ℝ) ^ 2 := by nlinarith [h00]
  have he2 : e ^ 2 = (6 / 7 : ℝ) ^ 2 := by nlinarith [h22]
  have hlin : (14 : ℝ) * e - 21 * a = 6 := by nlinarith [h02]
  have ha_or : a = 6 / 7 ∨ a = -(6 / 7) := by
    have hfac : (a - 6 / 7) * (a + 6 / 7) = 0 := by nlinarith [ha2]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have he_or : e = 6 / 7 ∨ e = -(6 / 7) := by
    have hfac : (e - 6 / 7) * (e + 6 / 7) = 0 := by nlinarith [he2]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases ha_or with ha | ha <;> rcases he_or with he | he
  · exfalso; nlinarith [hlin, ha, he]
  · exfalso; nlinarith [hlin, ha, he]
  · exfalso; nlinarith [hlin, ha, he]
  · exact ⟨ha, he⟩

end

end awesome_exams.ma103.final.y2024_spring.p2_1
