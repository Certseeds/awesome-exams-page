module

public import awesome_exams.ma117.final.y2021_fall.p2_2.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p2_2

open MeasureTheory

public section

private lemma cos_pow_four (x : ℝ) :
    Real.cos x ^ 4 = (3 + 4 * Real.cos (2 * x) + Real.cos (4 * x)) / 8 := by
  have hc2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have harg : (4 : ℝ) * x = 2 * (2 * x) := by ring
  have hc4 : Real.cos (4 * x) = 2 * (2 * Real.cos x ^ 2 - 1) ^ 2 - 1 := by
    rw [harg, Real.cos_two_mul, Real.cos_two_mul]
  rw [hc2, hc4]
  ring

private lemma integral_cos_two :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (2 * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
    (b := Real.pi) (by norm_num : (2 : ℝ) ≠ 0)]
  simp

private lemma integral_cos_four :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (4 * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
    (b := Real.pi) (by norm_num : (4 : ℝ) ≠ 0)]
  have h : Real.sin (4 * Real.pi) = (0 : ℝ) := by simpa using Real.sin_nat_mul_pi 4
  simp [h]

private lemma integral_cos_pow_four :
    (∫ x in (0 : ℝ)..Real.pi,
      ((3 : ℝ) + 4 * Real.cos (2 * x) + Real.cos (4 * x)) / 8) =
      3 * Real.pi / 8 := by
  have hc2c : Continuous (fun x : ℝ => Real.cos (2 * x)) := by fun_prop
  have hc4c : Continuous (fun x : ℝ => Real.cos (4 * x)) := by fun_prop
  have hc2i : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x)) volume 0 Real.pi :=
    hc2c.intervalIntegrable _ _
  have hc4i : IntervalIntegrable (fun x : ℝ => Real.cos (4 * x)) volume 0 Real.pi :=
    hc4c.intervalIntegrable _ _
  have hc0 : IntervalIntegrable (fun _ : ℝ => (3 : ℝ)) volume 0 Real.pi :=
    continuous_const.intervalIntegrable _ _
  have h1 : (∫ x in (0 : ℝ)..Real.pi,
      ((3 : ℝ) + 4 * Real.cos (2 * x) + Real.cos (4 * x))) =
      3 * Real.pi + 4 * 0 + 0 := by
    rw [intervalIntegral.integral_add (hc0.add (hc2i.const_mul 4)) hc4i,
      intervalIntegral.integral_add hc0 (hc2i.const_mul 4)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_two, integral_cos_four]
    ring
  rw [intervalIntegral.integral_div, h1]
  norm_num

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt f2_2
  rw [intervalIntegral.integral_congr (f := fun x : ℝ => Real.cos x ^ 4)
    (g := fun x : ℝ => ((3 : ℝ) + 4 * Real.cos (2 * x) + Real.cos (4 * x)) / 8)
    (by intro x _; exact cos_pow_four x)]
  rw [integral_cos_pow_four]
  field_simp [Real.pi_ne_zero]

end

end awesome_exams.ma117.final.y2021_fall.p2_2
