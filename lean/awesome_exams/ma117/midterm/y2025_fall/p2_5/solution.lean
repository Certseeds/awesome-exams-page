module

public import awesome_exams.ma117.midterm.y2025_fall.p2_5.statement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_5

open MeasureTheory Set

public section

theorem p2_5 : p2_5_stmt := by
  intro f hcont hint
  have h1 : (∫ t in (0 : ℝ)..(2 : ℝ), f t) = 1 := by
    have h := hint 1 one_pos
    norm_num at h
    exact h
  have hint02 : IntervalIntegrable f volume 0 2 := by
    by_contra h
    have hzero : (∫ t in (0 : ℝ)..(2 : ℝ), f t) = 0 := intervalIntegral.integral_undef h
    linarith
  have hc2 : ContinuousAt f 2 := by
    exact hcont.continuousAt (isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) ∈ Set.Ioi (0 : ℝ)))
  have hsm2 : StronglyMeasurableAtFilter f (nhds (2 : ℝ)) volume := by
    exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => hcont.continuousAt (isOpen_Ioi.mem_nhds hx)) 2
      (by norm_num : (2 : ℝ) ∈ Set.Ioi (0 : ℝ))
  have hderiv2 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) (f 2) 2 :=
    intervalIntegral.integral_hasDerivAt_right hint02 hsm2 hc2
  have hu : HasDerivAt (fun x : ℝ => x ^ 2 * (1 + x)) 5 1 := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 : ℝ) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) (1 : ℝ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_add (1 : ℝ)
    convert hpow.mul hlin using 1
    norm_num
  have hderiv2' : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, f t) (f 2)
      ((fun x : ℝ => x ^ 2 * (1 + x)) 1) := by
    have hu1 : (fun x : ℝ => x ^ 2 * (1 + x)) 1 = 2 := by norm_num
    rwa [hu1]
  have hcomp : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..(x ^ 2 * (1 + x)), f t)
      ((f 2) * 5) 1 := by
    exact hderiv2'.comp 1 hu
  have heq : (fun x : ℝ => ∫ t in (0 : ℝ)..(x ^ 2 * (1 + x)), f t) =ᶠ[nhds (1 : ℝ)]
      (fun x : ℝ => x) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))] with x hx
    exact hint x hx
  have hcomp' : HasDerivAt (fun x : ℝ => x) ((f 2) * 5) 1 :=
    hcomp.congr_of_eventuallyEq heq.symm
  have hsid : HasDerivAt (fun x : ℝ => x) (1 : ℝ) 1 := hasDerivAt_id' 1
  have hval : (f 2) * 5 = 1 := hcomp'.unique hsid
  linarith

end

end awesome_exams.ma117.midterm.y2025_fall.p2_5
