module

public import awesome_exams.ma117.final.y2015_fall.p6.statement

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p6

public section

theorem p6 : p6_stmt := by
  intro x
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hp : HasDerivAt (fun y : ℝ => (y ^ 2 + 1) / 2) x x := by
    have h := (hsq.const_add (1 : ℝ)).div_const (2 : ℝ)
    convert h using 1
    · ring_nf
    · ring_nf
  have harctan : HasDerivAt (fun y : ℝ => Real.arctan ((y ^ 2 + 1) / 2))
      (1 / (1 + ((x ^ 2 + 1) / 2) ^ 2) * x) x := by
    have h := (Real.hasDerivAt_arctan ((x ^ 2 + 1) / 2)).comp x hp
    convert h using 1
    funext y; rfl
  have h := harctan.const_mul (1 / 4 : ℝ)
  change HasDerivAt antideriv6 _ x at h
  convert h using 1
  unfold integrand6
  have hden : (1 + ((x ^ 2 + 1) / 2) ^ 2) ≠ 0 := by positivity
  have hden2 : (x ^ 4 + 2 * x ^ 2 + 5 : ℝ) ≠ 0 := by positivity
  field_simp [hden, hden2]
  ring_nf

end

end awesome_exams.ma117.final.y2015_fall.p6
