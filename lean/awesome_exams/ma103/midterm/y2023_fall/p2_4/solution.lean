module

public import awesome_exams.ma103.midterm.y2023_fall.p2_4.statement

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_4

open scoped Matrix

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  intro x₀
  have hS : ∀ x : Fin 2 → ℝ,
      (∑ i : Fin 3, (Matrix.mulVec matA x i - vecB i) ^ 2) =
        (x 0 + 2 * x 1 - 1) ^ 2 + (x 0 - x 1 - 2) ^ 2 + (x 1 + 1) ^ 2 := by
    intro x
    rw [Fin.sum_univ_three]
    simp [matA, vecB, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [hS x₀]
  have e0 : (![19 / 11, -5 / 11] : Fin 2 → ℝ) 0 = 19 / 11 := rfl
  have e1 : (![19 / 11, -5 / 11] : Fin 2 → ℝ) 1 = -5 / 11 := rfl
  have hval : ((19 / 11 : ℝ) + 2 * (-5 / 11) - 1) ^ 2 +
      ((19 / 11 : ℝ) - (-5 / 11) - 2) ^ 2 + ((-5 / 11 : ℝ) + 1) ^ 2 = 4 / 11 := by
    norm_num
  constructor
  · intro hmin
    have h := hmin ![19 / 11, -5 / 11]
    rw [hS] at h
    simp only [e0, e1] at h
    rw [hval] at h
    have h0 : x₀ 0 = 19 / 11 ∧ x₀ 1 = -5 / 11 := by
      constructor <;> nlinarith [sq_nonneg (x₀ 0 + 2 * x₀ 1 - 9 / 11),
        sq_nonneg (x₀ 0 - x₀ 1 - 24 / 11), sq_nonneg (x₀ 1 + 5 / 11)]
    ext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · rintro rfl x
    rw [hS]
    simp only [e0, e1]
    rw [hval]
    nlinarith [sq_nonneg (x 0 + 2 * x 1 - 9 / 11),
      sq_nonneg (x 0 - x 1 - 24 / 11), sq_nonneg (x 1 + 5 / 11)]

end

end awesome_exams.ma103.midterm.y2023_fall.p2_4
