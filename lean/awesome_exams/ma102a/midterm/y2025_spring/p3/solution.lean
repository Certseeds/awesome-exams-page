module

public import awesome_exams.ma102a.midterm.y2025_spring.p3.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2025_spring.p3

@[expose] public section

private lemma curve3_hasDerivAt (a t : ℝ) :
    HasDerivAt (curve3 a) (tangent3 a t) t := by
  have hx : HasDerivAt (fun s : ℝ => a * Real.cos s) (-(a * Real.sin t)) t := by
    convert (Real.hasDerivAt_cos t).const_mul a using 1
    ring
  have hy : HasDerivAt (fun s : ℝ => a * Real.sin s) (a * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul a
  have hz : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num
  exact hx.prodMk (hy.prodMk hz)

private lemma tangent3_hasDerivAt (a t : ℝ) :
    HasDerivAt (tangent3 a) (secondTangent3 a t) t := by
  have hx : HasDerivAt (fun s : ℝ => -(a * Real.sin s)) (-(a * Real.cos t)) t :=
    ((Real.hasDerivAt_sin t).const_mul a).neg
  have hy : HasDerivAt (fun s : ℝ => a * Real.cos s) (-(a * Real.sin t)) t := by
    convert (Real.hasDerivAt_cos t).const_mul a using 1
    ring
  have hz : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id (x := t)).const_mul 2
  exact hx.prodMk (hy.prodMk hz)

theorem p3_deriv : p3_deriv_stmt := by
  intro a t
  exact ⟨(curve3_hasDerivAt a t).deriv, (tangent3_hasDerivAt a t).deriv⟩

private lemma norm3_tangent3_eq (a t : ℝ) :
    norm3 (tangent3 a t) = Real.sqrt (a ^ 2 + 4 * t ^ 2) := by
  rw [norm3]
  congr 1
  simp only [tangent3]
  have hcs := Real.sin_sq_add_cos_sq t
  linear_combination a ^ 2 * hcs

private lemma cross3_tangent3_eq (a t : ℝ) :
    cross3 (tangent3 a t) (secondTangent3 a t) =
      (2 * a * (Real.cos t + t * Real.sin t),
        2 * a * (Real.sin t - t * Real.cos t), a ^ 2) := by
  have hcs := Real.sin_sq_add_cos_sq t
  apply Prod.ext
  · simp only [cross3, tangent3, secondTangent3]
    ring
  · apply Prod.ext
    · simp only [cross3, tangent3, secondTangent3]
      ring
    · simp only [cross3, tangent3, secondTangent3]
      linear_combination a ^ 2 * hcs

private lemma norm3_cross3_tangent3_eq (a t : ℝ) :
    norm3 (cross3 (tangent3 a t) (secondTangent3 a t)) =
      |a| * Real.sqrt (a ^ 2 + 4 + 4 * t ^ 2) := by
  rw [norm3, cross3_tangent3_eq]
  have hsq :
      (2 * a * (Real.cos t + t * Real.sin t)) ^ 2 +
          (2 * a * (Real.sin t - t * Real.cos t)) ^ 2 + (a ^ 2) ^ 2 =
        a ^ 2 * (a ^ 2 + 4 + 4 * t ^ 2) := by
    have hcs := Real.sin_sq_add_cos_sq t
    linear_combination (4 * a ^ 2 * (1 + t ^ 2)) * hcs
  simp only []
  rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem p3_curvature : p3_curvature_stmt := by
  intro a t _ha
  rw [curvature3, norm3_cross3_tangent3_eq, norm3_tangent3_eq]

set_option linter.dupNamespace false in
theorem p3 : p3_stmt := ⟨p3_deriv, p3_curvature⟩

end

end awesome_exams.ma102a.midterm.y2025_spring.p3
