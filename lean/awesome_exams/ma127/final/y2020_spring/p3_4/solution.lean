module

public import awesome_exams.ma127.final.y2020_spring.p3_4.statement

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring.p3_4

open MeasureTheory

public section

private lemma curve3_4_zero (t : ℝ) : curve3_4 t 2 = 0 := by
  simp [curve3_4]

private lemma field3_4_curve_0 (t : ℝ) : field3_4 (curve3_4 t) 0 = 0 := by
  unfold field3_4 grad3_4 partialCoord3_4 phi3_4
  have hp2 : curve3_4 t 2 = 0 := curve3_4_zero t
  have hfun : (fun s : ℝ => (Function.update (curve3_4 t) 0 s) 0 *
        ((Function.update (curve3_4 t) 0 s) 1) ^ 2 *
        ((Function.update (curve3_4 t) 0 s) 2) ^ 3) = fun _ => (0 : ℝ) := by
    funext s
    simp [Function.update, hp2]
  change deriv (fun s : ℝ => (Function.update (curve3_4 t) 0 s) 0 *
      ((Function.update (curve3_4 t) 0 s) 1) ^ 2 *
      ((Function.update (curve3_4 t) 0 s) 2) ^ 3) (curve3_4 t 0) = 0
  rw [hfun]
  simp

private lemma field3_4_curve_1 (t : ℝ) : field3_4 (curve3_4 t) 1 = 0 := by
  unfold field3_4 grad3_4 partialCoord3_4 phi3_4
  have hp2 : curve3_4 t 2 = 0 := curve3_4_zero t
  have hfun : (fun s : ℝ => (Function.update (curve3_4 t) 1 s) 0 *
        ((Function.update (curve3_4 t) 1 s) 1) ^ 2 *
        ((Function.update (curve3_4 t) 1 s) 2) ^ 3) = fun _ => (0 : ℝ) := by
    funext s
    simp [Function.update, hp2]
  change deriv (fun s : ℝ => (Function.update (curve3_4 t) 1 s) 0 *
      ((Function.update (curve3_4 t) 1 s) 1) ^ 2 *
      ((Function.update (curve3_4 t) 1 s) 2) ^ 3) (curve3_4 t 1) = 0
  rw [hfun]
  simp

private lemma field3_4_curve_2 (t : ℝ) : field3_4 (curve3_4 t) 2 = 0 := by
  unfold field3_4 grad3_4 partialCoord3_4 phi3_4
  have hp2 : curve3_4 t 2 = 0 := curve3_4_zero t
  have hfun : (fun s : ℝ => (Function.update (curve3_4 t) 2 s) 0 *
        ((Function.update (curve3_4 t) 2 s) 1) ^ 2 *
        ((Function.update (curve3_4 t) 2 s) 2) ^ 3) =
        fun s : ℝ => (curve3_4 t 0) * ((curve3_4 t 1) ^ 2) * s ^ 3 := by
    funext s
    simp [Function.update]
  change deriv (fun s : ℝ => (Function.update (curve3_4 t) 2 s) 0 *
      ((Function.update (curve3_4 t) 2 s) 1) ^ 2 *
      ((Function.update (curve3_4 t) 2 s) 2) ^ 3) (curve3_4 t 2) = 0
  rw [hfun]
  have hder := ((hasDerivAt_pow 3 (curve3_4 t 2)).const_mul
        ((curve3_4 t 0) * ((curve3_4 t 1) ^ 2)))
  have hder0 : HasDerivAt (fun y : ℝ => (curve3_4 t 0) * ((curve3_4 t 1) ^ 2) * y ^ 3)
      0 (curve3_4 t 2) := hder.congr_deriv (by rw [hp2]; norm_num)
  rw [hder0.deriv]

private lemma field3_4_curve_zero (t : ℝ) :
    field3_4 (curve3_4 t) = fun _ => (0 : ℝ) := by
  funext i
  fin_cases i
  · simpa using field3_4_curve_0 t
  · simpa using field3_4_curve_1 t
  · simpa using field3_4_curve_2 t

theorem p3_4 : p3_4_stmt := by
  unfold p3_4_stmt circulation3_4
  have hzero : ∀ t : ℝ,
      dot3 (field3_4 (curve3_4 t)) (curveVel3_4 t) = 0 := by
    intro t
    rw [field3_4_curve_zero t]
    simp [dot3]
  simp_rw [hzero]
  simp

end

end awesome_exams.ma127.final.y2020_spring.p3_4
