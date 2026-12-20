module

public import awesome_exams.ma103.final.y2024_spring.p2_4.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p2_4

open scoped Matrix

public section

theorem p2_4 : p2_4_stmt := by
  intro a b h
  rcases h with ⟨P, hP, hconj⟩
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hB2 : matB b * matB b = P⁻¹ * (matA a b * matA a b) * P := by
    conv_lhs => rw [← hconj]
    calc
      (P⁻¹ * matA a b * P) * (P⁻¹ * matA a b * P)
          = P⁻¹ * matA a b * (P * P⁻¹) * matA a b * P := by
              simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (matA a b * matA a b) * P := by
              rw [hPPinv, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
  have htr : (matA a b * matA a b).trace = (matB b * matB b).trace := by
    rw [hB2, Matrix.trace_conj' hP (matA a b * matA a b)]
  have htrA : (matA a b * matA a b).trace = b ^ 2 + 4 * a ^ 2 + 4 := by
    have h0 : (matA a b * matA a b) 0 0 = 1 + a * a + 1 := by
      simp [matA, Matrix.mul_apply, Fin.sum_univ_three]
    have h1 : (matA a b * matA a b) 1 1 = a * a + b * b + a * a := by
      simp [matA, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : (matA a b * matA a b) 2 2 = 1 + a * a + 1 := by
      simp [matA, Matrix.mul_apply, Fin.sum_univ_three]
    rw [Matrix.trace_fin_three, h0, h1, h2]
    ring
  have htrB : (matB b * matB b).trace = b ^ 2 + 4 := by
    have h0 : (matB b * matB b) 0 0 = 4 := by
      simp [matB, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    have h1 : (matB b * matB b) 1 1 = b * b := by
      simp [matB, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : (matB b * matB b) 2 2 = 0 := by
      simp [matB, Matrix.mul_apply, Fin.sum_univ_three]
    rw [Matrix.trace_fin_three, h0, h1, h2]
    ring
  have ha2 : a ^ 2 = 0 := by nlinarith [htr, htrA, htrB]
  exact sq_eq_zero_iff.mp ha2

end

end awesome_exams.ma103.final.y2024_spring.p2_4
