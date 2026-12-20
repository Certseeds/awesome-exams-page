module

public import awesome_exams.ma117.final.y2022_fall.p2_4.statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p2_4

public section

theorem p2_4 : p2_4_stmt := by
  unfold p2_4_stmt
  have h1 : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) 2 0 := by
    have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have h2 : HasDerivAt Real.arctan (1 / (1 + ((1 + (0 : ℝ)) / (1 - 0)) ^ 2))
      ((1 + (0 : ℝ)) / (1 - 0)) := Real.hasDerivAt_arctan _
  have hcomp := h2.comp 0 h1
  have hf : f2_4 = Real.arctan ∘ (fun x : ℝ => (1 + x) / (1 - x)) := rfl
  rw [hf, hcomp.deriv]
  norm_num

end

end awesome_exams.ma117.final.y2022_fall.p2_4
