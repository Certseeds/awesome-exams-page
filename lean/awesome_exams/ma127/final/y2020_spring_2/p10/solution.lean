module

public import awesome_exams.ma127.final.y2020_spring_2.p10.statement

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2020_spring_2.p10

open MeasureTheory
open scoped Interval

public section

private lemma curl10_eq (p : P3) : curl10 p = ![p 0 - p 1, p 0 - p 1, 0] := by
  funext i
  fin_cases i <;> simp [curl10, partial10, vecField10]

private lemma partialR10_eq (r θ : ℝ) (hr : 0 < 4 - r ^ 2) :
    partialR10 r θ = ![Real.cos θ, Real.sin θ, -r / Real.sqrt (4 - r ^ 2)] := by
  have hS : Real.sqrt (4 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hderiv_sqrt : deriv (fun s : ℝ => Real.sqrt (4 - s ^ 2)) r =
      -r / Real.sqrt (4 - r ^ 2) := by
    have hsq : HasDerivAt (fun s : ℝ => 4 - s ^ 2) (-2 * r) r := by
      have h0 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have h1 := (hasDerivAt_const (x := r) (4 : ℝ)).sub h0
      convert h1 using 1
      ring
    have hcomp := HasDerivAt.comp r (Real.hasDerivAt_sqrt (ne_of_gt hr)) hsq
    have hfinal : HasDerivAt (fun s : ℝ => Real.sqrt (4 - s ^ 2))
        (-r / Real.sqrt (4 - r ^ 2)) r := by
      convert hcomp using 1
      · funext s
        simp
      · field_simp [hS]
    exact hfinal.deriv
  funext i
  fin_cases i <;> simp [partialR10, cap10, hderiv_sqrt]

private lemma partialTheta10_eq (r θ : ℝ) :
    partialTheta10 r θ = ![-r * Real.sin θ, r * Real.cos θ, 0] := by
  funext i
  fin_cases i <;> simp [partialTheta10, cap10]

private lemma areaVec10_eq (r θ : ℝ) (hr : 0 < 4 - r ^ 2) :
    areaVec10 r θ = ![r ^ 2 * Real.cos θ / Real.sqrt (4 - r ^ 2),
      r ^ 2 * Real.sin θ / Real.sqrt (4 - r ^ 2), r] := by
  have hS : Real.sqrt (4 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  unfold areaVec10
  rw [partialR10_eq r θ hr, partialTheta10_eq r θ]
  funext i
  fin_cases i
  · simp [cross10]
    field_simp [hS]
  · simp [cross10]
    field_simp [hS]
  · simp [cross10]
    ring_nf
    have hsc := Real.sin_sq_add_cos_sq θ
    calc
      Real.cos θ ^ 2 * r + r * Real.sin θ ^ 2
          = r * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r := by
        rw [add_comm (Real.cos θ ^ 2), hsc, mul_one]

private lemma integrand10_eq (r θ : ℝ) (hr : 0 < 4 - r ^ 2) :
    dot10 (curl10 (cap10 r θ)) (areaVec10 r θ) =
      (r ^ 3 / Real.sqrt (4 - r ^ 2)) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  have hS : Real.sqrt (4 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  rw [curl10_eq (cap10 r θ), areaVec10_eq r θ hr]
  simp [cap10, dot10]
  ring

private lemma inner_theta_zero (r : ℝ) (hr : 0 < 4 - r ^ 2) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        dot10 (curl10 (cap10 r θ)) (areaVec10 r θ)) = 0 := by
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        dot10 (curl10 (cap10 r θ)) (areaVec10 r θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r ^ 3 / Real.sqrt (4 - r ^ 2)) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact integrand10_eq r θ hr
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_sq_sub_sin_sq]
  simp [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]

theorem p10 : p10_stmt := by
  unfold p10_stmt surfaceIntegral10
  have hcongr : (∫ r in (0 : ℝ)..1,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          dot10 (curl10 (cap10 r θ)) (areaVec10 r θ)) =
      ∫ r in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro r hr_mem
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
        dot10 (curl10 (cap10 r θ)) (areaVec10 r θ)) = 0
    apply inner_theta_zero
    have hb : r ∈ Set.Icc (0 : ℝ) 1 := by
      simpa using hr_mem
    have h0 : 0 ≤ r := hb.1
    have h1 : r ≤ 1 := hb.2
    have hmul : 0 ≤ r * (1 - r) := mul_nonneg h0 (sub_nonneg.mpr h1)
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [hcongr]
  simp

end

end awesome_exams.ma127.final.y2020_spring_2.p10
