module

public import awesome_exams.ma127.final.y2020_spring_2.p3_4.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_4

open MeasureTheory
open scoped Interval

public section

private lemma derivVec3_4_curve1 (t : ℝ) :
    derivVec3_4 curve1_4 t = (-Real.sin t, Real.cos t, 1) := by
  unfold derivVec3_4
  simp [curve1_4]

private lemma derivVec3_4_curve2 (t : ℝ) :
    derivVec3_4 curve2_4 t = (0, 0, -Real.pi / 2) := by
  unfold derivVec3_4
  simp [curve2_4]
  ring

private lemma derivVec3_4_curve3 (t : ℝ) :
    derivVec3_4 curve3_4 t = (1, -1, 0) := by
  unfold derivVec3_4
  simp [curve3_4]

private lemma integrand_curve1 (t : ℝ) :
    dot3_4 (vecField3_4 (curve1_4 t)) (derivVec3_4 curve1_4 t) =
      -2 * Real.sin t * Real.cos t + 2 * t * Real.cos t + 2 * Real.sin t := by
  rw [derivVec3_4_curve1]
  simp [curve1_4, vecField3_4, dot3_4]
  ring

private lemma integrand_curve2 (t : ℝ) :
    dot3_4 (vecField3_4 (curve2_4 t)) (derivVec3_4 curve2_4 t) = -Real.pi := by
  rw [derivVec3_4_curve2]
  simp [curve2_4, vecField3_4, dot3_4]
  ring

private lemma integrand_curve3 (t : ℝ) :
    dot3_4 (vecField3_4 (curve3_4 t)) (derivVec3_4 curve3_4 t) = 2 * t := by
  rw [derivVec3_4_curve3]
  simp [curve3_4, vecField3_4, dot3_4]

private lemma deriv_cos_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos s) ^ 2) (-2 * Real.sin t * Real.cos t) t := by
  have hcomp := HasDerivAt.comp t (hasDerivAt_pow 2 (Real.cos t)) (Real.hasDerivAt_cos t)
  have h' : HasDerivAt (fun s : ℝ => (Real.cos s) ^ 2)
      (2 * Real.cos t * (-Real.sin t)) t := by
    simpa [Function.comp_def] using hcomp
  convert h' using 1
  ring

private lemma hasDeriv_curve1_antideriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.cos s) ^ 2 + 2 * s * Real.sin s)
      (-2 * Real.sin t * Real.cos t + 2 * t * Real.cos t + 2 * Real.sin t) t := by
  have h1 := deriv_cos_sq t
  have h2a : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h2 := h2a.mul (Real.hasDerivAt_sin t)
  have hsum := h1.add h2
  convert hsum using 1
  ring

private lemma hasDeriv_curve2_antideriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.pi * s) (-Real.pi) t := by
  simpa using (hasDerivAt_id t).const_mul (-Real.pi)

private lemma hasDeriv_curve3_antideriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

private lemma integral_curve1 :
    lineIntegral3_4 curve1_4 0 (Real.pi / 2) = Real.pi - 1 := by
  unfold lineIntegral3_4
  have hcongr : ∫ t in (0 : ℝ)..(Real.pi / 2),
        dot3_4 (vecField3_4 (curve1_4 t)) (derivVec3_4 curve1_4 t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2),
        (-2 * Real.sin t * Real.cos t + 2 * t * Real.cos t + 2 * Real.sin t) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact integrand_curve1 t
  rw [hcongr]
  calc
    ∫ t in (0 : ℝ)..(Real.pi / 2),
        (-2 * Real.sin t * Real.cos t + 2 * t * Real.cos t + 2 * Real.sin t)
        = ((Real.cos (Real.pi / 2)) ^ 2 + 2 * (Real.pi / 2) * Real.sin (Real.pi / 2)) -
            ((Real.cos 0) ^ 2 + 2 * 0 * Real.sin 0) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => (Real.cos s) ^ 2 + 2 * s * Real.sin s) ?_ ?_
          · intro t _
            exact hasDeriv_curve1_antideriv t
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = Real.pi - 1 := by
          simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
          ring

private lemma integral_curve2 :
    lineIntegral3_4 curve2_4 0 1 = -Real.pi := by
  unfold lineIntegral3_4
  have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ),
        dot3_4 (vecField3_4 (curve2_4 t)) (derivVec3_4 curve2_4 t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (-Real.pi) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact integrand_curve2 t
  rw [hcongr]
  calc
    ∫ t in (0 : ℝ)..(1 : ℝ), (-Real.pi)
        = (-Real.pi * 1) - (-Real.pi * 0) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => -Real.pi * s) ?_ ?_
          · intro t _
            exact hasDeriv_curve2_antideriv t
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = -Real.pi := by ring

private lemma integral_curve3 :
    lineIntegral3_4 curve3_4 0 1 = 1 := by
  unfold lineIntegral3_4
  have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ),
        dot3_4 (vecField3_4 (curve3_4 t)) (derivVec3_4 curve3_4 t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), 2 * t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact integrand_curve3 t
  rw [hcongr]
  calc
    ∫ t in (0 : ℝ)..(1 : ℝ), 2 * t = (1 : ℝ) ^ 2 - (0 : ℝ) ^ 2 := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => s ^ 2) ?_ ?_
          · intro t _
            exact hasDeriv_curve3_antideriv t
          · apply Continuous.intervalIntegrable
            fun_prop
    _ = 1 := by norm_num

theorem p3_4 : p3_4_stmt := by
  unfold p3_4_stmt
  rw [integral_curve1, integral_curve2, integral_curve3]
  ring

end

end awesome_exams.ma127.final.y2020_spring_2.p3_4
