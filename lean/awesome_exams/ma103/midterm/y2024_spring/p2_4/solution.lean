module

public import awesome_exams.ma103.midterm.y2024_spring.p2_4.statement
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_4

open scoped Matrix

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  intro x₀
  have hS : ∀ x : Fin 2 → ℝ,
      (∑ i : Fin 3, (Matrix.mulVec matA x i - vecB i) ^ 2) =
        (x 0 - 7 / 3) ^ 2 + (x 1 - 10 / 3) ^ 2 + (x 0 + x 1 - 17 / 3) ^ 2 + 1 / 3 := by
    intro x
    rw [Fin.sum_univ_three]
    simp [matA, vecB, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    ring
  constructor
  · intro hmin
    have h := hmin ![7 / 3, 10 / 3]
    rw [hS x₀, hS ![7 / 3, 10 / 3]] at h
    have e0 : (![7 / 3, 10 / 3] : Fin 2 → ℝ) 0 = 7 / 3 := rfl
    have e1 : (![7 / 3, 10 / 3] : Fin 2 → ℝ) 1 = 10 / 3 := rfl
    rw [e0, e1] at h
    norm_num at h
    have h0 : x₀ 0 = 7 / 3 ∧ x₀ 1 = 10 / 3 := by
      constructor <;> nlinarith [sq_nonneg (x₀ 0 - 7 / 3),
        sq_nonneg (x₀ 1 - 10 / 3), sq_nonneg (x₀ 0 + x₀ 1 - 17 / 3)]
    ext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · rintro rfl x
    rw [hS, hS x]
    have e0 : (![7 / 3, 10 / 3] : Fin 2 → ℝ) 0 = 7 / 3 := rfl
    have e1 : (![7 / 3, 10 / 3] : Fin 2 → ℝ) 1 = 10 / 3 := rfl
    rw [e0, e1]
    nlinarith [sq_nonneg (x 0 - 7 / 3), sq_nonneg (x 1 - 10 / 3),
      sq_nonneg (x 0 + x 1 - 17 / 3)]

end

end awesome_exams.ma103.midterm.y2024_spring.p2_4
