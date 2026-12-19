module

public import awesome_exams.ma101a.final.y2020_fall.p4.statement
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.final.y2020_fall.p4

open Real
open MeasureTheory Set Filter
open scoped Topology

public section

/-- 4-1：$y=(\sin x)^{\tan x}$ 的导数。 -/
theorem p4_1 : p4_1_stmt := by
  intro x hx0 hxpi2
  have hxpi : x < Real.pi := by linarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hcospos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxpi2⟩
  have hcosne : Real.cos x ≠ 0 := hcospos.ne'
  have hsin : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos x) x :=
    Real.hasDerivAt_sin x
  have htan : HasDerivAt (fun t : ℝ => Real.tan t) (1 / Real.cos x ^ 2) x :=
    Real.hasDerivAt_tan hcosne
  have hr := hsin.rpow htan hsinpos
  have hcos_tan : Real.cos x * Real.tan x = Real.sin x := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcosne]
  have hsin_rpow :
      Real.sin x * (Real.sin x) ^ (Real.tan x - 1)
        = (Real.sin x) ^ (Real.tan x) := by
    calc
      Real.sin x * (Real.sin x) ^ (Real.tan x - 1)
          = (Real.sin x) ^ (1 : ℝ) * (Real.sin x) ^ (Real.tan x - 1) := by
            rw [Real.rpow_one]
      _ = (Real.sin x) ^ (1 + (Real.tan x - 1)) := by
            rw [← Real.rpow_add hsinpos]
      _ = (Real.sin x) ^ (Real.tan x) := by
            congr 1
            ring
  have hcos2 : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcosne
  unfold y4_1
  refine hr.congr_deriv ?_
  rw [hcos_tan, hsin_rpow]
  field_simp [hcos2]
  ring

/-- 4-2：$y=x\int_0^x\sin(t^2)\,dt$ 的二阶导数。 -/
theorem p4_2 : p4_2_stmt := by
  intro x
  let F : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, Real.sin (t ^ 2)
  have hcont : Continuous fun t : ℝ => Real.sin (t ^ 2) := by fun_prop
  have hF (u : ℝ) : HasDerivAt F (Real.sin (u ^ 2)) u := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := u)
      (f := fun t : ℝ => Real.sin (t ^ 2))
      (hcont.intervalIntegrable 0 u)
      (hcont.aestronglyMeasurable.stronglyMeasurableAtFilter)
      hcont.continuousAt
    simpa [F] using h
  have hy (u : ℝ) : HasDerivAt y4_2 (F u + u * Real.sin (u ^ 2)) u := by
    have h : HasDerivAt (fun v : ℝ => v * F v)
        (1 * F u + u * Real.sin (u ^ 2)) u :=
      (hasDerivAt_id u).mul (hF u)
    have h' : HasDerivAt (fun v : ℝ => v * F v)
        (F u + u * Real.sin (u ^ 2)) u := by
      convert h using 1
      ring
    change HasDerivAt (fun v : ℝ => v * ∫ t in (0 : ℝ)..v, Real.sin (t ^ 2))
      (F u + u * Real.sin (u ^ 2)) u
    simpa [F] using h'
  have hderiv_eq : deriv y4_2 = fun u : ℝ => F u + u * Real.sin (u ^ 2) := by
    funext u
    exact (hy u).deriv
  rw [hderiv_eq]
  have hsin2 : HasDerivAt (fun u : ℝ => Real.sin (u ^ 2))
      (Real.cos (x ^ 2) * (2 * x)) x := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    simpa [Function.comp_def, mul_comm, mul_assoc] using
      (Real.hasDerivAt_sin (x ^ 2)).comp x hsq
  have hmul : HasDerivAt (fun u : ℝ => u * Real.sin (u ^ 2))
      (1 * Real.sin (x ^ 2) + x * (Real.cos (x ^ 2) * (2 * x))) x :=
    (hasDerivAt_id x).mul hsin2
  have hsum := (hF x).add hmul
  convert hsum using 1
  ring

/-- 第 4 题：两小问结论同时成立。 -/
theorem p4 : p4_stmt := ⟨p4_1, p4_2⟩

end

end awesome_exams.ma101a.final.y2020_fall.p4
