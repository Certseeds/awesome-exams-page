module

public import awesome_exams.ma117.final.y2015_fall.p2_4.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p2_4

public section

theorem p2_4 : p2_4_stmt := by
  intro x hx
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hnum : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hcos2 : HasDerivAt (fun y : ℝ => Real.cos y ^ 2)
      (2 * Real.cos x ^ (2 - 1) * (-Real.sin x)) x := hcos.pow 2
  have hden : HasDerivAt (fun y : ℝ => 2 * Real.cos y ^ 2)
      (-4 * Real.cos x * Real.sin x) x := by
    have h := hcos2.const_mul (2 : ℝ)
    convert h using 1
    ring
  have hden_ne : (2 * Real.cos x ^ 2 : ℝ) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)
  have hdiv := hnum.div hden hden_ne
  change HasDerivAt antideriv24 _ x at hdiv
  convert hdiv using 1
  unfold integrand24
  field_simp [hx]
  ring

end

end awesome_exams.ma117.final.y2015_fall.p2_4
