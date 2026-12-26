module

public import awesome_exams.ma127.midterm.y2021_spring.p3.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Lemma

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p3

@[expose] public section

open MeasureTheory
open scoped Interval

private lemma p3_1_integrand (a θ : ℝ) :
    ((1 : ℝ) / 2) * (a ^ 2 * (1 + Real.cos θ) ^ 2 - a ^ 2) =
      a ^ 2 * Real.cos θ + (a ^ 2 / 2) * (Real.cos θ) ^ 2 := by
  ring

private lemma cos_three_pi_div_two' : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

private lemma sin_three_pi_div_two' : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- 第 3-1 题。 -/
theorem p3_1 : p3_1_stmt := by
  intro a ha
  rw [intervalIntegral.integral_congr (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun θ _ => p3_1_integrand a θ)]
  have hc : IntervalIntegrable (fun θ : ℝ => a ^ 2 * Real.cos θ) volume
      (-(Real.pi / 2)) (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hc2 : IntervalIntegrable (fun θ : ℝ => (a ^ 2 / 2) * (Real.cos θ) ^ 2) volume
      (-(Real.pi / 2)) (Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hc hc2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_cos, integral_cos_sq]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- 第 3-2 题。 -/
theorem p3_2 : p3_2_stmt := by
  intro a ha
  rw [intervalIntegral.integral_const]
  rw [intervalIntegral.integral_congr (a := Real.pi / 2) (b := 3 * Real.pi / 2)
    (g := fun θ : ℝ => a ^ 2 * (1 + 2 * Real.cos θ + (Real.cos θ) ^ 2))
    (fun θ _ => by ring)]
  rw [intervalIntegral.integral_const_mul]
  have h1 : IntervalIntegrable (fun θ : ℝ => (1 : ℝ) + 2 * Real.cos θ) volume
      (Real.pi / 2) (3 * Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : IntervalIntegrable (fun θ : ℝ => (Real.cos θ) ^ 2) volume
      (Real.pi / 2) (3 * Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add h1 h2]
  have h1a : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume
      (Real.pi / 2) (3 * Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1b : IntervalIntegrable (fun θ : ℝ => 2 * Real.cos θ) volume
      (Real.pi / 2) (3 * Real.pi / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add h1a h1b]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  rw [integral_cos, integral_cos_sq]
  rw [cos_three_pi_div_two', sin_three_pi_div_two']
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

end

end awesome_exams.ma127.midterm.y2021_spring.p3
