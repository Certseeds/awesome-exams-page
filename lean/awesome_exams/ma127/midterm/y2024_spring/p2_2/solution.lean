module

public import awesome_exams.ma127.midterm.y2024_spring.p2_2.statement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.RealSqrt

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_2

@[expose] public section

private lemma dist22_sq (t : ℝ) :
    (dist22 t) ^ 2 = (t - 2) ^ 2 + (2 * t) ^ 2 + (2 - 2 * t) ^ 2 := by
  unfold dist22
  rw [Real.sq_sqrt]
  positivity

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt
  constructor
  · refine ⟨2 / 3, ?_⟩
    unfold dist22
    norm_num [Real.sqrt_eq_iff_eq_sq]
  · rintro y ⟨t, rfl⟩
    have hsq : (2 : ℝ) ^ 2 ≤ (t - 2) ^ 2 + (2 * t) ^ 2 + (2 - 2 * t) ^ 2 := by
      nlinarith [sq_nonneg (t - 2), sq_nonneg (2 * t), sq_nonneg (2 - 2 * t),
        sq_nonneg (3 * t - 2)]
    have h2 : (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h2, dist22]
    exact Real.sqrt_le_sqrt hsq

end

end awesome_exams.ma127.midterm.y2024_spring.p2_2
