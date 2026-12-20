module

public import awesome_exams.ma117.final.y2015_fall.p8.statement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2015_fall.p8

public section

private lemma hasDerivAt_exp2 (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (2 * y)) (2 * Real.exp (2 * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hcomp := (Real.hasDerivAt_exp (2 * x)).comp x hlin
  convert hcomp using 1
  · funext y; simp
  · ring

theorem p8 : p8_stmt := by
  intro x
  have hexp2 : HasDerivAt (fun y : ℝ => (Real.exp (2 * y) + 1) / 2)
      (Real.exp (2 * x)) x := by
    have h := (hasDerivAt_exp2 x).const_add (1 : ℝ)
    have h2 := h.div_const (2 : ℝ)
    convert h2 using 1
    · funext y; ring_nf
    · ring_nf
  have harctan : HasDerivAt (fun y : ℝ => Real.arctan (Real.exp y))
      (1 / (1 + Real.exp x ^ 2) * Real.exp x) x :=
    (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have hprod := hexp2.mul harctan
  have hexp : HasDerivAt (fun y : ℝ => Real.exp y / 2) (Real.exp x / 2) x := by
    have h := (Real.hasDerivAt_exp x).div_const (2 : ℝ)
    convert h using 1
  have hsub := hprod.sub hexp
  change HasDerivAt antideriv8 _ x at hsub
  convert hsub using 1
  unfold integrand8
  have h1 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    simpa using Real.exp_nat_mul x 2
  have h2 : (1 : ℝ) + Real.exp x ^ 2 ≠ 0 := by positivity
  rw [h1]
  field_simp [h2]
  ring_nf

end

end awesome_exams.ma117.final.y2015_fall.p8
