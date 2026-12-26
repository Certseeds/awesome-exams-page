module

public import awesome_exams.ma103.midterm.y2023_fall.p2_5.statement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_5

open scoped Matrix

@[expose] public section

theorem p2_5 : p2_5_stmt := by
  intro u
  have hsq : (Real.sqrt 6)⁻¹ ^ 2 = (1 / 6 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rintro ⟨hunit, horth⟩
    have h1 : u 0 * 2 + u 1 * (-1) + u 2 * 0 = 0 := by
      have h := horth ![2, -1, 0] (by norm_num)
      simpa [Fin.sum_univ_three] using h
    have h2 : u 0 * 1 + u 1 * 0 + u 2 * (-1) = 0 := by
      have h := horth ![1, 0, -1] (by norm_num)
      simpa [Fin.sum_univ_three] using h
    have hu1 : u 1 = 2 * u 0 := by linarith
    have hu2 : u 2 = u 0 := by linarith
    have hnorm : (u 0) ^ 2 = (1 / 6 : ℝ) := by
      rw [Fin.sum_univ_three] at hunit
      rw [hu1, hu2] at hunit
      nlinarith
    have hu0 : u 0 = (Real.sqrt 6)⁻¹ ∨ u 0 = -(Real.sqrt 6)⁻¹ := by
      have hdiff : (u 0 - (Real.sqrt 6)⁻¹) * (u 0 + (Real.sqrt 6)⁻¹) = 0 := by
        nlinarith [hsq]
      rcases mul_eq_zero.mp hdiff with h | h
      · left; linarith
      · right; linarith
    rcases hu0 with hu0 | hu0
    · left
      ext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hu1, hu2, hu0, mul_comm]
    · right
      ext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hu1, hu2, hu0, mul_comm]
  · rintro (hu | hu) <;> subst hu
    · constructor
      · rw [Fin.sum_univ_three]
        simp [Pi.smul_apply, smul_eq_mul]
        nlinarith [hsq]
      · intro v hv
        rw [Fin.sum_univ_three]
        simp [Pi.smul_apply, smul_eq_mul]
        linear_combination (Real.sqrt 6)⁻¹ * hv
    · constructor
      · rw [Fin.sum_univ_three]
        simp [Pi.smul_apply, smul_eq_mul]
        nlinarith [hsq]
      · intro v hv
        rw [Fin.sum_univ_three]
        simp [Pi.smul_apply, smul_eq_mul]
        linear_combination (-(Real.sqrt 6)⁻¹) * hv

end

end awesome_exams.ma103.midterm.y2023_fall.p2_5
