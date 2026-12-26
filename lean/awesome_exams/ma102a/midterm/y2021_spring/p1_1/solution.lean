module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_1.statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_1

open Filter
open scoped Topology

public section

theorem p1_1 : p1_1_stmt := by
  have hnum : ContinuousAt (fun p : ℝ × ℝ => Real.exp p.1 + Real.exp p.2) (0, 0) :=
    (Real.continuous_exp.continuousAt.comp continuousAt_fst).add
      (Real.continuous_exp.continuousAt.comp continuousAt_snd)
  have hden : ContinuousAt (fun p : ℝ × ℝ => Real.cos p.1 - Real.sin p.2) (0, 0) :=
    (Real.continuous_cos.continuousAt.comp continuousAt_fst).sub
      (Real.continuous_sin.continuousAt.comp continuousAt_snd)
  have hden_ne : Real.cos (0 : ℝ) - Real.sin (0 : ℝ) ≠ 0 := by
    norm_num
  have h := hnum.tendsto.div hden.tendsto hden_ne
  norm_num [Pi.div_def] at h
  exact h

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_1
