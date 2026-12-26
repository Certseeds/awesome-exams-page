module

public import awesome_exams.ma117.midterm.y2025_fall.p2_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_2

public section

theorem p2_2 : p2_2_stmt := by
  have h0 : f22 0 = 1 := by
    unfold f22
    norm_num
  have hbase : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ 5) (-5) 0 := by
    have h := hbase.pow 5
    convert h using 1
    norm_num
  have hinv : HasDerivAt (fun x : ℝ => 1 / (1 - x) ^ 5) 5 0 := by
    have h := hpow.inv (by norm_num : (1 - (0 : ℝ)) ^ 5 ≠ 0)
    have h' : HasDerivAt (fun x : ℝ => ((1 - x) ^ 5)⁻¹) 5 0 := by
      convert h using 1
      norm_num
    simpa [one_div] using h'
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x + 1)) (1 / 2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
    have h := (Real.hasDerivAt_sqrt (x := (0 : ℝ) + 1) (by norm_num)).comp (0 : ℝ) h1
    simpa [Function.comp_def, Real.sqrt_one] using h
  have hprod : HasDerivAt (fun x : ℝ => (1 / (1 - x) ^ 5) * Real.sqrt (x + 1))
      (11 / 2) 0 := by
    have h := hinv.mul hsqrt
    convert h using 1
    norm_num [Real.sqrt_one]
  have hderiv : HasDerivAt f22 (11 / 2) 0 := by
    unfold f22
    simpa [one_div] using hprod
  refine ⟨h0, hderiv, ?_⟩
  intro x
  rw [h0, hderiv.deriv]

end

end awesome_exams.ma117.midterm.y2025_fall.p2_2
