module

public import awesome_exams.ma127.midterm.y2024_spring.p2_3.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_3

@[expose] public section

private lemma deriv_x23 (t : ℝ) : deriv x23 t = 3 * t ^ 2 + 4 := by
  unfold x23
  have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have h2 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa using (hasDerivAt_id t).const_mul 4
  have h := h1.add h2
  convert h.deriv using 1

private lemma deriv_y23 (t : ℝ) : deriv y23 t = 2 * t - 3 := by
  unfold y23
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul 3
  have h := h1.sub h2
  convert h.deriv using 1

private lemma deriv_dydx23_zero : deriv dydx23 0 = 1 / 2 := by
  unfold dydx23
  have hfun : (fun t : ℝ => deriv y23 t / deriv x23 t) =
      fun t : ℝ => (2 * t - 3) / (3 * t ^ 2 + 4) := by
    funext t
    rw [deriv_y23, deriv_x23]
  rw [hfun]
  have hnum : HasDerivAt (fun s : ℝ => 2 * s - 3) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).sub_const 3
  have hden : HasDerivAt (fun s : ℝ => 3 * s ^ 2 + 4) 0 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
    simpa using h.add_const 4
  have hquot := hnum.div hden (by norm_num : (3 * (0 : ℝ) ^ 2 + 4) ≠ 0)
  convert hquot.deriv using 1
  norm_num

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt d2y23
  rw [deriv_dydx23_zero, deriv_x23]
  norm_num

end

end awesome_exams.ma127.midterm.y2024_spring.p2_3
