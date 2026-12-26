module

public import awesome_exams.ma127.midterm.y2025_spring.p5.statement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p5

@[expose] public section

open MeasureTheory
open scoped Interval

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 6), (2 * Real.sin θ) ^ 2) =
      2 * (Real.sin 0 * Real.cos 0 - Real.sin (Real.pi / 6) * Real.cos (Real.pi / 6)
        + Real.pi / 6 - 0) := by
    have h : (fun θ : ℝ => (2 * Real.sin θ) ^ 2) = fun θ => 4 * Real.sin θ ^ 2 := by
      funext θ
      ring
    rw [h, intervalIntegral.integral_const_mul, integral_sin_sq]
    ring
  have h2 : (∫ _θ in (Real.pi / 6)..(5 * Real.pi / 6), (1 : ℝ) ^ 2) =
      5 * Real.pi / 6 - Real.pi / 6 := by
    simp [intervalIntegral.integral_const]
  have h3 : (∫ θ in (5 * Real.pi / 6)..Real.pi, (2 * Real.sin θ) ^ 2) =
      2 * (Real.sin (5 * Real.pi / 6) * Real.cos (5 * Real.pi / 6)
        - Real.sin Real.pi * Real.cos Real.pi + Real.pi - 5 * Real.pi / 6) := by
    have h : (fun θ : ℝ => (2 * Real.sin θ) ^ 2) = fun θ => 4 * Real.sin θ ^ 2 := by
      funext θ
      ring
    rw [h, intervalIntegral.integral_const_mul, integral_sin_sq]
    ring
  have hsin5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring]
    rw [Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos5 : Real.cos (5 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring]
    rw [Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  rw [h1, h2, h3]
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
  rw [Real.sin_pi_div_six, Real.cos_pi_div_six, hsin5, hcos5]
  ring_nf

end

end awesome_exams.ma127.midterm.y2025_spring.p5
