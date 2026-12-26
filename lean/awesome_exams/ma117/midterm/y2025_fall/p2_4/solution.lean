module

public import awesome_exams.ma117.midterm.y2025_fall.p2_4.statement
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_4

public section

theorem p2_4 : p2_4_stmt := by
  intro f h hp hf1 hf3 hh1 hhp heq
  have hleft : HasDerivAt (fun x : ℝ => (h x) ^ 3) (3 * (h 1) ^ 2 * hp) 1 := by
    have h' := hhp.pow 3
    convert h' using 1
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 : ℝ) 1 := by
    simpa using hasDerivAt_pow 2 (1 : ℝ)
  have hcomp : HasDerivAt (fun x : ℝ => f (x ^ 2)) (3 * 2) 1 := by
    have h := hf3.comp_of_eq 1 hsq (by norm_num : (1 : ℝ) = (fun x : ℝ => x ^ 2) 1)
    simpa [Function.comp_def] using h
  have hright : HasDerivAt (fun x : ℝ => x * f (x ^ 2)) (f 1 + 3 * 2) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).mul hcomp
    have hfun : (id * fun x : ℝ => f (x ^ 2)) = fun x : ℝ => x * f (x ^ 2) := by
      funext x
      simp [Pi.mul_apply]
    rw [hfun] at h
    simpa using h
  have hright' : HasDerivAt (fun x : ℝ => (h x) ^ 3) (f 1 + 3 * 2) 1 :=
    hright.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hval : f 1 + 3 * 2 = 3 * (h 1) ^ 2 * hp := hright'.unique hleft
  rw [hf1, hh1] at hval
  norm_num at hval
  linarith

end

end awesome_exams.ma117.midterm.y2025_fall.p2_4
