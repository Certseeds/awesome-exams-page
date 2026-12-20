module

public import awesome_exams.ma103.final.y2024_spring.p2_2.statement

import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p2_2

open scoped Matrix

public section

theorem p2_2 : p2_2_stmt := by
  intro n A B hA hB hAB
  have huA : IsUnit A.det := by
    rw [hA]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have huB : IsUnit B.det := by
    rw [hB]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A huA
  have hBmul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B huB
  have hAinv_det : A⁻¹.det = 1 / 4 := by
    have h := Matrix.det_nonsing_inv_mul_det A huA
    rw [hA] at h
    nlinarith
  have hBinv_det : B⁻¹.det = 1 / 3 := by
    have h := Matrix.det_nonsing_inv_mul_det B huB
    rw [hB] at h
    nlinarith
  have hleft : A⁻¹ + B = A⁻¹ * (1 + A * B) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hAinv_mul, Matrix.one_mul]
  have hright : A + B⁻¹ = (1 + A * B) * B⁻¹ := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hBmul_inv, Matrix.mul_one, add_comm]
  have hdetAB : (1 + A * B).det = 8 := by
    have h := hAB
    rw [hleft, Matrix.det_mul, hAinv_det] at h
    nlinarith
  rw [hright, Matrix.det_mul, hdetAB, hBinv_det]
  norm_num

end

end awesome_exams.ma103.final.y2024_spring.p2_2
