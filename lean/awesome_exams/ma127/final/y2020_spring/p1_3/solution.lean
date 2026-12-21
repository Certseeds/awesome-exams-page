module

public import awesome_exams.ma127.final.y2020_spring.p1_3.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Field.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p1_3

public section

theorem p1_3 : p1_3_stmt := by
  intro u v w hu hcross hdot
  set z : Vec3 := fun i => v i - w i
  have hc0 : u 1 * z 2 - u 2 * z 1 = 0 := by
    have h := congrFun hcross 0
    simp [cross3] at h
    dsimp only [z]
    linarith
  have hc1 : u 2 * z 0 - u 0 * z 2 = 0 := by
    have h := congrFun hcross 1
    simp [cross3] at h
    dsimp only [z]
    linarith
  have hc2 : u 0 * z 1 - u 1 * z 0 = 0 := by
    have h := congrFun hcross 2
    simp [cross3] at h
    dsimp only [z]
    linarith
  have hd : u 0 * z 0 + u 1 * z 1 + u 2 * z 2 = 0 := by
    unfold dot3 at hdot
    dsimp only [z]
    linarith
  have hsum_pos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    have hnn : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by positivity
    refine lt_of_le_of_ne hnn ?_
    intro h0
    apply hu
    funext i
    have hsq0 : u 0 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u 1), sq_nonneg (u 2)]) (sq_nonneg _)
    have hsq1 : u 1 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u 0), sq_nonneg (u 2)]) (sq_nonneg _)
    have hsq2 : u 2 ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (u 0), sq_nonneg (u 1)]) (sq_nonneg _)
    fin_cases i
    · exact sq_eq_zero_iff.mp hsq0
    · exact sq_eq_zero_iff.mp hsq1
    · exact sq_eq_zero_iff.mp hsq2
  have hlag :
      (u 1 * z 2 - u 2 * z 1) ^ 2 + (u 2 * z 0 - u 0 * z 2) ^ 2 +
          (u 0 * z 1 - u 1 * z 0) ^ 2 + (u 0 * z 0 + u 1 * z 1 + u 2 * z 2) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
    ring
  have hzsum : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
    have hprod : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 0 := by
      have h := hlag.symm
      rw [hc0, hc1, hc2, hd] at h
      simpa using h
    exact (mul_eq_zero.mp hprod).resolve_left hsum_pos.ne'
  have hz0sq : z 0 ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (z 1), sq_nonneg (z 2)]) (sq_nonneg _)
  have hz1sq : z 1 ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (z 0), sq_nonneg (z 2)]) (sq_nonneg _)
  have hz2sq : z 2 ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (z 0), sq_nonneg (z 1)]) (sq_nonneg _)
  have hz0 : z 0 = 0 := sq_eq_zero_iff.mp hz0sq
  have hz1 : z 1 = 0 := sq_eq_zero_iff.mp hz1sq
  have hz2 : z 2 = 0 := sq_eq_zero_iff.mp hz2sq
  funext i
  fin_cases i
  · exact sub_eq_zero.mp hz0
  · exact sub_eq_zero.mp hz1
  · exact sub_eq_zero.mp hz2

end

end awesome_exams.ma127.final.y2020_spring.p1_3
