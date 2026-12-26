module

public import awesome_exams.ma127.midterm.y2025_spring.p2_3.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_3

@[expose] public section

open scoped Matrix

theorem p2_3 : p2_3_stmt := by
  intro a b t ha _hb hne
  unfold curv23 vel23 acc23 eNorm23
  rw [cross_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hD : (-a * Real.sin t) ^ 2 + (a * Real.cos t) ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 := by
    have h : (-a * Real.sin t) ^ 2 + (a * Real.cos t) ^ 2 + b ^ 2 =
        a ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + b ^ 2 := by ring
    rw [h, Real.sin_sq_add_cos_sq]
    ring
  have hc0 : (a * Real.cos t * 0 - b * (-a * Real.sin t)) = a * b * Real.sin t := by ring
  have hc1 : (b * (-a * Real.cos t) - -a * Real.sin t * 0) = -(a * b * Real.cos t) := by ring
  have hc2 :
      (-a * Real.sin t * (-a * Real.sin t) - a * Real.cos t * (-a * Real.cos t)) = a ^ 2 := by
    have h : (-a * Real.sin t * (-a * Real.sin t) - a * Real.cos t * (-a * Real.cos t)) =
        a ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h, Real.sin_sq_add_cos_sq]
    ring
  have hN : (a * Real.cos t * 0 - b * (-a * Real.sin t)) ^ 2 +
      (b * (-a * Real.cos t) - -a * Real.sin t * 0) ^ 2 +
      (-a * Real.sin t * (-a * Real.sin t) - a * Real.cos t * (-a * Real.cos t)) ^ 2 =
      a ^ 2 * (a ^ 2 + b ^ 2) := by
    rw [hc0, hc1, hc2]
    have h : (a * b * Real.sin t) ^ 2 + (-(a * b * Real.cos t)) ^ 2 + (a ^ 2) ^ 2 =
        a ^ 2 * b ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + a ^ 4 := by ring
    rw [h, Real.sin_sq_add_cos_sq]
    ring
  rw [hD, hN]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_nonneg ha]
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have hs : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have h3 : Real.sqrt (a ^ 2 + b ^ 2) ^ 3 = Real.sqrt (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) := by
    rw [show Real.sqrt (a ^ 2 + b ^ 2) ^ 3 =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) ^ 2 by ring, hsq]
  rw [h3]
  field_simp [hs.ne']

end

end awesome_exams.ma127.midterm.y2025_spring.p2_3
