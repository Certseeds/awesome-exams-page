module

public import awesome_exams.ma127.final.y2024_spring.p2_5.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p2_5

open MeasureTheory

public section

private noncomputable def g25 (θ : ℝ) : ℝ :=
  Real.exp (Real.cos (Real.cos θ)) * Real.cos θ

private lemma g25_add_pi (θ : ℝ) : g25 (θ + Real.pi) = -g25 θ := by
  unfold g25
  rw [Real.cos_add_pi]
  simp only [Real.cos_neg, mul_neg]

private lemma integral_g25_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g25 θ = 0 := by
  have hcont : Continuous g25 := by unfold g25; fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, g25 θ) +
      (∫ θ in Real.pi..(2 * Real.pi), g25 θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g25 θ :=
    intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))
  have hsecond : (∫ θ in Real.pi..(2 * Real.pi), g25 θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, g25 θ) := by
    have h := intervalIntegral.integral_comp_add_right (f := g25) (a := (0 : ℝ))
      (b := Real.pi) (d := Real.pi)
    have h' : ∫ x in (0 : ℝ)..Real.pi, g25 (x + Real.pi) =
        ∫ x in Real.pi..(2 * Real.pi), g25 x := by
      have h2 : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [zero_add, h2] at h
      exact h
    have hneg : ∫ x in (0 : ℝ)..Real.pi, g25 (x + Real.pi) =
        ∫ x in (0 : ℝ)..Real.pi, (-g25 x) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact g25_add_pi x
    rw [← h', hneg, intervalIntegral.integral_neg]
  linarith

theorem p2_5 : p2_5_stmt := by
  unfold p2_5_stmt lineIntegral25 curve25
  simp only [Real.deriv_cos, Real.deriv_sin]
  have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
    rw [integral_sin_sq]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  have hcongr : (fun θ : ℝ => Real.sin θ * -Real.sin θ +
      Real.exp (Real.cos (Real.cos θ)) * Real.cos θ) =
      fun θ => -(Real.sin θ) ^ 2 + g25 θ := by
    funext θ
    unfold g25
    ring
  rw [hcongr]
  have hcontneg : Continuous (fun θ : ℝ => -(Real.sin θ) ^ 2) := by fun_prop
  have hcontg : Continuous g25 := by unfold g25; fun_prop
  rw [intervalIntegral.integral_add
    (hcontneg.intervalIntegrable 0 (2 * Real.pi))
    (hcontg.intervalIntegrable 0 (2 * Real.pi))]
  have hnegint : ∫ θ in (0 : ℝ)..(2 * Real.pi), -(Real.sin θ) ^ 2 = -Real.pi := by
    rw [intervalIntegral.integral_neg, hsin]
  rw [hnegint, integral_g25_zero]
  ring

end

end awesome_exams.ma127.final.y2024_spring.p2_5
