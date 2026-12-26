module

public import awesome_exams.ma103.midterm.y2024_spring.p6.statement
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-- 第六大题：若 `A, B, A + B` 均为幂等实方阵，则 `A * B = 0`。 -/
theorem p6 : p6_stmt := by
  intro n A B hA hB hAB
  have hexp : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by noncomm_ring
  rw [hexp, hA, hB] at hAB
  have hS : A * B + B * A = 0 := by
    have h' := congrArg (fun X => X - A - B) hAB
    convert h' using 1 <;> abel
  have hL := congrArg (fun X => B * X) hS
  have hR := congrArg (fun X => X * B) hS
  simp only [mul_add, add_mul, mul_zero, zero_mul] at hL hR
  have hBB : B * B = B := by simpa [pow_two] using hB
  rw [← mul_assoc B A B, ← mul_assoc B B A, hBB] at hL
  rw [mul_assoc A B B, hBB] at hR
  have hBA_neg : B * A = -(B * A * B) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hL)
  have hAB_neg : A * B = -(B * A * B) := eq_neg_iff_add_eq_zero.mpr hR
  have hcomm : B * A = A * B := hBA_neg.trans hAB_neg.symm
  have h2 : A * B + A * B = 0 := by simpa only [hcomm] using hS
  have hsmul : (2 : ℝ) • (A * B) = 0 := by simpa [two_smul] using h2
  exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)

end

end awesome_exams.ma103.midterm.y2024_spring.p6
