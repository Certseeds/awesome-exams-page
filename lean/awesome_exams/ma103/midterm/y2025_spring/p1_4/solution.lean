module

public import awesome_exams.ma103.midterm.y2025_spring.p1_4.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_4

open scoped Matrix

public section

theorem p1_4 : p1_4_stmt := by
  unfold p1_4_stmt
  have hE1 : ∀ n : ℕ, matE1 ^ n = !![1, 0, 0; 0, 1, 0; (n : ℝ), 0, 1] := by
    intro n
    induction n with
    | zero =>
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [matE1, Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ, ih]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [matE1, Matrix.mul_apply, Fin.sum_univ_three]
  have hE2 : matE2 ^ 2 = 1 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matE2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hE2odd : matE2 ^ (2025 : ℕ) = matE2 := by
    have h2025 : (2025 : ℕ) = 2 * 1012 + 1 := by norm_num
    rw [h2025, pow_add, pow_mul, hE2]
    simp
  rw [hE1 2024, hE2odd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matE2, matM0, Matrix.mul_apply, Fin.sum_univ_three]

end

end awesome_exams.ma103.midterm.y2025_spring.p1_4
