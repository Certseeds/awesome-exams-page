module

public import awesome_exams.ma103.midterm.y2024_spring.p2_3.statement
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_3

open scoped Matrix

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  have hA2 : matA ^ 2 = (4 : ℝ) • matA := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matA, Matrix.mul_apply, Fin.sum_univ_three]
  have hpow : ∀ n : ℕ, matA ^ (n + 1) = (4 : ℝ) ^ n • matA := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ (a := matA), ih, Matrix.smul_mul, ← sq, hA2, smul_smul, pow_succ]
  exact hpow 2023

end

end awesome_exams.ma103.midterm.y2024_spring.p2_3
