module

public import awesome_exams.ma117.midterm.y2024_fall.p4.statement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p4

public section

theorem p4 : p4_stmt := by
  intro f hf hEq hne
  have hf0 : HasDerivAt f (deriv f 0) (Real.sin 0) := by
    simpa only [Real.sin_zero] using hf.hasDerivAt
  have hsin : HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos 0) 0 :=
    Real.hasDerivAt_sin 0
  have hcomp : HasDerivAt (fun x : ℝ => f (Real.sin x)) (deriv f 0 * Real.cos 0) 0 := by
    have h := hf0.comp 0 hsin
    simpa [Function.comp_def] using h
  have hsq : HasDerivAt (fun x : ℝ => (f (Real.sin x)) ^ 2)
      (2 * (f (Real.sin 0)) ^ (2 - 1) * (deriv f 0 * Real.cos 0)) 0 := by
    have h := hcomp.pow 2
    convert h using 1
  rw [hcomp.deriv, hsq.deriv] at hEq
  have hval : deriv f 0 = 2 * f 0 * deriv f 0 := by
    simpa [Real.cos_zero, Real.sin_zero] using hEq
  have hcancel : (1 : ℝ) = 2 * f 0 := by
    apply mul_right_cancel₀ hne
    linarith [hval]
  linarith

end

end awesome_exams.ma117.midterm.y2024_fall.p4
