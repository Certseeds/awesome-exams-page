module

public import awesome_exams.ma117.final.y2019_fall.p2_1.statement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p2_1

public section

theorem p2_1 : p2_1_stmt := by
  intro g h hg hg1 hg3 hd1 hd3 hl hdiff
  have hh : HasDerivAt h (deriv h 3) 3 := hdiff.hasDerivAt
  have hcomp : HasDerivAt (h ∘ g) (deriv h 3 * 4) 1 := by
    have hh' : HasDerivAt h (deriv h 3) (g 1) := by
      simpa [hg1] using hh
    exact hh'.comp 1 hd1
  have hid : HasDerivAt (fun x : ℝ => x) (deriv h 3 * 4) 1 := by
    convert hcomp using 1
    funext x
    exact (hl x).symm
  have heq : deriv h 3 * 4 = 1 := hid.unique (hasDerivAt_id 1)
  linarith

end

end awesome_exams.ma117.final.y2019_fall.p2_1
