module

public import awesome_exams.ma127.midterm.y2018_spring.p7.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p7

@[expose] public section

private lemma poly7_hasDerivAt :
    HasDerivAt (fun v : ℝ => (v ^ 2 / (-1 : ℝ)) * ((-1 : ℝ) + v)) (-8) 2 := by
  have hfun : (fun v : ℝ => (v ^ 2 / (-1 : ℝ)) * ((-1 : ℝ) + v)) =
      fun v : ℝ => (-1) * v ^ 3 + v ^ 2 := by
    funext v
    ring
  rw [hfun]
  have h3 : HasDerivAt (fun v : ℝ => v ^ 3) (3 * (2 : ℝ) ^ (3 - 1)) 2 :=
    hasDerivAt_pow 3 (2 : ℝ)
  have h2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * (2 : ℝ) ^ (2 - 1)) 2 :=
    hasDerivAt_pow 2 (2 : ℝ)
  have hsum := (h3.const_mul (-1)).fun_add h2
  convert hsum using 1
  norm_num

theorem p7 : p7_stmt := by
  unfold p7_stmt
  have htot : HasDerivAt (w7 (-1)) (-8) 2 := by
    have hw : w7 (-1) = fun v : ℝ =>
        (v ^ 2 / (-1 : ℝ)) * ((-1 : ℝ) + v) + Real.log (Real.cos (-1)) := by
      funext v
      rfl
    rw [hw]
    have hconst : HasDerivAt (fun _ : ℝ => Real.log (Real.cos (-1))) 0 2 :=
      hasDerivAt_const 2 _
    have hsum := poly7_hasDerivAt.fun_add hconst
    convert hsum using 1
    ring
  exact htot.deriv

end

end awesome_exams.ma127.midterm.y2018_spring.p7
