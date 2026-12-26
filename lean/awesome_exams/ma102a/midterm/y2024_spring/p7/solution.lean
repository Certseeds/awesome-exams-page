module

public import awesome_exams.ma102a.midterm.y2024_spring.p7.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p7

public section

theorem p7 : p7_stmt := by
  intro a u v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Jf, Jg, jacobiH, g0] <;> ring
  · have H :=
      ((((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.cos v)).add
        (((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.sin v))).add
        ((Real.hasDerivAt_cos u).const_mul a)
    convert H using 1
    · rfl
    · simp [jacobiH]
      ring
  · have H :=
      (((Real.hasDerivAt_cos v).const_mul (a * Real.sin u)).add
        ((Real.hasDerivAt_sin v).const_mul (a * Real.sin u))).add_const (a * Real.cos u)
    convert H using 1
    · rfl
    · simp [jacobiH]
      ring
  · have hA := ((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.cos v)
    have hB := ((Real.hasDerivAt_sin u).const_mul a).mul_const (Real.sin v)
    have hC := (Real.hasDerivAt_cos u).const_mul a
    have H := (hA.mul hB).mul hC
    convert H using 1
    · rfl
    · simp [jacobiH]
      ring
  · have hA := (Real.hasDerivAt_cos v).const_mul (a * Real.sin u)
    have hB := (Real.hasDerivAt_sin v).const_mul (a * Real.sin u)
    have H := (hA.mul hB).mul_const (a * Real.cos u)
    convert H using 1
    · rfl
    · simp [jacobiH]
      ring

end

end awesome_exams.ma102a.midterm.y2024_spring.p7
