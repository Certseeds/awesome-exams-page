module

public import awesome_exams.ma127.final.y2020_spring_2.p4.statement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p4

public section

private lemma hasDerivAt_polarCurve4 (θ : ℝ) :
    HasDerivAt polarCurve4 ((Real.sin (θ / 3)) ^ 2 * Real.cos (θ / 3)) θ := by
  unfold polarCurve4
  have hdiv : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) θ := by
    simpa using (hasDerivAt_id' θ).div_const 3
  have hcomp := HasDerivAt.comp θ (Real.hasDerivAt_sin (θ / 3)) hdiv
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s / 3)) (Real.cos (θ / 3) * (1 / 3)) θ := by
    simpa only [Function.comp_def] using hcomp
  have hcomp2 := HasDerivAt.comp θ (hasDerivAt_pow 3 (Real.sin (θ / 3))) hsin
  convert hcomp2 using 1
  · funext s
    simp
  · norm_num
    ring

private lemma arcLengthIntegrand4_eq (θ : ℝ) :
    arcLengthIntegrand4 θ = (Real.sin (θ / 3)) ^ 2 := by
  unfold arcLengthIntegrand4
  rw [show deriv polarCurve4 θ =
      (Real.sin (θ / 3)) ^ 2 * Real.cos (θ / 3) from (hasDerivAt_polarCurve4 θ).deriv]
  unfold polarCurve4
  have hsc := Real.sin_sq_add_cos_sq (θ / 3)
  have hrad : ((Real.sin (θ / 3)) ^ 3) ^ 2 +
      ((Real.sin (θ / 3)) ^ 2 * Real.cos (θ / 3)) ^ 2 =
      ((Real.sin (θ / 3)) ^ 2) ^ 2 := by
    calc
      ((Real.sin (θ / 3)) ^ 3) ^ 2 +
          ((Real.sin (θ / 3)) ^ 2 * Real.cos (θ / 3)) ^ 2
          = ((Real.sin (θ / 3)) ^ 2) ^ 2 *
              (Real.sin (θ / 3) ^ 2 + Real.cos (θ / 3) ^ 2) := by ring
      _ = ((Real.sin (θ / 3)) ^ 2) ^ 2 := by rw [hsc, mul_one]
  rw [hrad, Real.sqrt_sq (sq_nonneg _)]

theorem p4 : p4_stmt := by
  unfold p4_stmt
  unfold polarArcLength4
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 4), arcLengthIntegrand4 θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 4), (Real.sin (θ / 3)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact arcLengthIntegrand4_eq x
  rw [hcongr]
  have hscale : (1 / 3 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 4), (Real.sin (θ / 3)) ^ 2 =
      ∫ u in (0 : ℝ) / 3..(Real.pi / 4) / 3, (Real.sin u) ^ 2 := by
    simpa only [one_div] using
      (intervalIntegral.inv_mul_integral_comp_div (a := (0 : ℝ)) (b := Real.pi / 4)
        (f := fun u : ℝ => Real.sin u ^ 2) 3)
  have hscale' : (1 / 3 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 4), (Real.sin (θ / 3)) ^ 2 =
      ∫ u in (0 : ℝ)..(Real.pi / 12), (Real.sin u) ^ 2 := by
    have hzero : (0 : ℝ) / 3 = 0 := by norm_num
    have hpi : (Real.pi / 4) / 3 = Real.pi / 12 := by ring
    rw [hzero, hpi] at hscale
    exact hscale
  have hsin_int : ∫ u in (0 : ℝ)..(Real.pi / 12), (Real.sin u) ^ 2 = Real.pi / 24 - 1 / 8 := by
    rw [integral_sin_sq]
    have hprod : Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 4 := by
      have h := Real.sin_two_mul (Real.pi / 12)
      have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
      rw [h2, Real.sin_pi_div_six] at h
      linarith
    rw [Real.sin_zero, Real.cos_zero, hprod]
    ring
  have hI : ∫ θ in (0 : ℝ)..(Real.pi / 4), (Real.sin (θ / 3)) ^ 2 =
      (Real.pi - 3) / 8 := by
    have h := hscale'
    rw [hsin_int] at h
    linarith
  exact hI

end

end awesome_exams.ma127.final.y2020_spring_2.p4
