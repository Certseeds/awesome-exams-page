module

public import awesome_exams.ma117.final.y2015_fall.p1_3.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p1_3

open MeasureTheory

public section

theorem p1_3 : p1_3_stmt := by
  intro f hf
  let g : ℝ → ℝ := fun x => f (Real.cos x) * Real.sin x
  let h : ℝ → ℝ := fun x =>
    f (Real.cos x) * Real.cos x - deriv f (Real.cos x) * Real.sin x ^ 2
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_f : Continuous f := hf.continuous
  have hcont_f' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt g (h x) x := by
    intro x _
    have hfc : HasDerivAt f (deriv f (Real.cos x)) (Real.cos x) :=
      (hfd (Real.cos x)).hasDerivAt
    have hcomp : HasDerivAt (f ∘ Real.cos) (deriv f (Real.cos x) * (-Real.sin x)) x :=
      hfc.comp x (Real.hasDerivAt_cos x)
    have hprod : HasDerivAt (fun y => (f ∘ Real.cos) y * Real.sin y)
        ((deriv f (Real.cos x) * (-Real.sin x)) * Real.sin x +
          (f ∘ Real.cos) x * Real.cos x) x :=
      hcomp.mul (Real.hasDerivAt_sin x)
    have hderiv_eq :
        (deriv f (Real.cos x) * (-Real.sin x)) * Real.sin x +
            (f ∘ Real.cos) x * Real.cos x = h x := by
      simp only [h, Function.comp_apply]
      ring
    rw [← hderiv_eq]
    exact hprod
  have hcont1 : Continuous (fun x : ℝ => f (Real.cos x) * Real.cos x) :=
    (hcont_f.comp Real.continuous_cos).mul Real.continuous_cos
  have hcont2 : Continuous (fun x : ℝ => deriv f (Real.cos x) * Real.sin x ^ 2) :=
    (hcont_f'.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)
  have hint_h : IntervalIntegrable h volume (0 : ℝ) Real.pi :=
    (hcont1.sub hcont2).intervalIntegrable 0 Real.pi
  have hfund : ∫ x in (0 : ℝ)..Real.pi, h x = g Real.pi - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_h
  have hzero : ∫ x in (0 : ℝ)..Real.pi, h x = 0 := by
    rw [hfund]
    simp [g, Real.sin_pi, Real.sin_zero]
  have hA : IntervalIntegrable (fun x : ℝ => f (Real.cos x) * Real.cos x)
      volume (0 : ℝ) Real.pi :=
    hcont1.intervalIntegrable 0 Real.pi
  have hB : IntervalIntegrable (fun x : ℝ => deriv f (Real.cos x) * Real.sin x ^ 2)
      volume (0 : ℝ) Real.pi :=
    hcont2.intervalIntegrable 0 Real.pi
  rw [← intervalIntegral.integral_sub hA hB]
  exact hzero

end

end awesome_exams.ma117.final.y2015_fall.p1_3
