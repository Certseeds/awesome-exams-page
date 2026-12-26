module

public import awesome_exams.ma127.midterm.y2018_spring_2.p6.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p6

open MeasureTheory
open scoped Interval

@[expose] public section

private lemma integrand6_eq (θ : ℝ) :
    (1 / 2 : ℝ) * (2 * Real.sin θ) ^ 2 = 1 - Real.cos (2 * θ) := by
  rw [Real.cos_two_mul_eq_one_sub θ]
  ring

private lemma hasDerivAt_antideriv6 (θ : ℝ) :
    HasDerivAt (fun s : ℝ => s - (1 / 2 : ℝ) * Real.sin (2 * s))
      (1 - Real.cos (2 * θ)) θ := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) (2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * θ) * 2) θ :=
    (Real.hasDerivAt_sin (2 * θ)).comp θ h1
  have h3 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.sin (2 * s))
      ((1 / 2 : ℝ) * (Real.cos (2 * θ) * 2)) θ := h2.const_mul (1 / 2 : ℝ)
  have h4 : HasDerivAt (fun s : ℝ => s - (1 / 2 : ℝ) * Real.sin (2 * s))
      (1 - (1 / 2 : ℝ) * (Real.cos (2 * θ) * 2)) θ :=
    (hasDerivAt_id θ).sub h3
  convert h4 using 1
  ring

theorem p6 : p6_stmt := by
  unfold p6_stmt
  rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ) (fun θ : ℝ => (2 * Real.sin θ) ^ 2)]
  have hfun : (fun θ : ℝ => (1 / 2 : ℝ) * (2 * Real.sin θ) ^ 2) =
      fun θ : ℝ => 1 - Real.cos (2 * θ) := by
    funext θ
    exact integrand6_eq θ
  rw [hfun]
  have hcont : Continuous (fun θ : ℝ => 1 - Real.cos (2 * θ)) := by fun_prop
  have hint : IntervalIntegrable (fun θ : ℝ => 1 - Real.cos (2 * θ)) volume
      (Real.pi / 4) (Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => s - (1 / 2 : ℝ) * Real.sin (2 * s))
    (f' := fun θ : ℝ => 1 - Real.cos (2 * θ))
    (fun θ _ => hasDerivAt_antideriv6 θ) hint]
  have hpi2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hpi4 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hpi2, hpi4]
  ring

end

end awesome_exams.ma127.midterm.y2018_spring_2.p6
