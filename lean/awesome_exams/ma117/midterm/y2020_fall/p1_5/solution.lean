module

public import awesome_exams.ma117.midterm.y2020_fall.p1_5.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_5

open Filter Topology

public section

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hnum : HasDerivAt (fun x : ℝ => 1 - Real.sin x) (-Real.cos (Real.pi / 6)) (Real.pi / 6) := by
    have h := (hasDerivAt_const (x := (Real.pi / 6)) (c := (1 : ℝ))).sub
      (Real.hasDerivAt_sin (Real.pi / 6))
    convert h using 1
    ring
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.sin x) (Real.cos (Real.pi / 6)) (Real.pi / 6) := by
    have h := (hasDerivAt_const (x := (Real.pi / 6)) (c := (1 : ℝ))).add
      (Real.hasDerivAt_sin (Real.pi / 6))
    convert h using 1
    ring
  have hden_ne : (1 + Real.sin (Real.pi / 6)) ≠ 0 := by
    rw [hsin]; norm_num
  have hq : HasDerivAt (fun x : ℝ => (1 - Real.sin x) / (1 + Real.sin x))
      (((-Real.cos (Real.pi / 6)) * (1 + Real.sin (Real.pi / 6)) -
        (1 - Real.sin (Real.pi / 6)) * Real.cos (Real.pi / 6)) /
          (1 + Real.sin (Real.pi / 6)) ^ 2) (Real.pi / 6) :=
    hnum.div hden hden_ne
  rw [hq.deriv]
  rw [hsin, hcos]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end

end awesome_exams.ma117.midterm.y2020_fall.p1_5
