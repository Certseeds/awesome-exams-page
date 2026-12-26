module

public import awesome_exams.ma117.midterm.y2022_fall.p5.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p5

open Filter Topology MeasureTheory

public section

private lemma deriv_f5_zero : HasDerivAt f5 (5 / 2) 0 := by
  have hnum : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 0 := hasDerivAt_const 0 2
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have hquot : HasDerivAt (fun x : ℝ => 2 / (1 - x)) 2 0 := by
    have h := hnum.div hden (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    have hfun : ((fun _ : ℝ => (2 : ℝ)) / (fun x : ℝ => 1 - x)) =
        fun x : ℝ => 2 / (1 - x) := by
      funext x
      simp
    rw [hfun] at h
    simpa using h
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hsqrt0 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x))
      (1 / (2 * Real.sqrt (1 + 0))) 0 :=
    hlin.sqrt (by norm_num)
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x)) (1 / 2) 0 := by
    convert hsqrt0 using 1
    rw [add_zero, Real.sqrt_one]
    norm_num
  have hsum : HasDerivAt (fun x : ℝ => 2 / (1 - x) + Real.sqrt (1 + x)) (5 / 2) 0 := by
    have h := hquot.add hsqrt
    convert h using 1
    norm_num
  unfold f5
  exact hsum

theorem p5 : p5_stmt := by
  unfold p5_stmt
  have hval : f5 0 = 3 := by
    norm_num [f5, Real.sqrt_one]
  have hderiv : HasDerivAt f5 (5 / 2) 0 := deriv_f5_zero
  refine ⟨hval, hderiv, ?_⟩
  intro x
  have hd0 : deriv f5 0 = 5 / 2 := hderiv.deriv
  rw [hval, hd0]
  ring

end

end awesome_exams.ma117.midterm.y2022_fall.p5
