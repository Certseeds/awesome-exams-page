module

public import awesome_exams.ma117.midterm.y2022_fall.p2_3.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2022_fall.p2_3

open Filter Topology MeasureTheory

public section

theorem p2_3 : p2_3_stmt := by
  change deriv (fun x : ℝ => Real.sqrt (x * Real.sqrt (x + Real.sqrt x))) 1 =
    11 * Real.sqrt (Real.sqrt 2) / 16
  have hinner : HasDerivAt (fun x : ℝ => x + Real.sqrt x) (3 / 2) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).add (Real.hasDerivAt_sqrt (x := (1 : ℝ)) (by norm_num))
    convert h using 1
    · funext x; simp
    · rw [Real.sqrt_one]; norm_num
  have hne2 : 1 + Real.sqrt 1 ≠ 0 := by rw [Real.sqrt_one]; norm_num
  have houter : HasDerivAt (fun x : ℝ => Real.sqrt (x + Real.sqrt x))
      ((3 / 2) / (2 * Real.sqrt (1 + Real.sqrt 1))) 1 := hinner.sqrt hne2
  have hprod : HasDerivAt (fun x : ℝ => x * Real.sqrt (x + Real.sqrt x))
      (1 * Real.sqrt (1 + Real.sqrt 1) +
        1 * ((3 / 2) / (2 * Real.sqrt (1 + Real.sqrt 1)))) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).mul houter
    convert h using 1
    · funext x; simp
    · simp
  have hne3 : 1 * Real.sqrt (1 + Real.sqrt 1) ≠ 0 := by rw [Real.sqrt_one]; norm_num
  have hfinal : HasDerivAt (fun x : ℝ => Real.sqrt (x * Real.sqrt (x + Real.sqrt x)))
      ((1 * Real.sqrt (1 + Real.sqrt 1) +
        1 * ((3 / 2) / (2 * Real.sqrt (1 + Real.sqrt 1)))) /
        (2 * Real.sqrt (1 * Real.sqrt (1 + Real.sqrt 1)))) 1 := hprod.sqrt hne3
  rw [hfinal.deriv]
  norm_num [Real.sqrt_one]
  have hs : Real.sqrt 2 ^ 2 = 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have htpos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr hspos
  have htsq : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (le_of_lt hspos)
  field_simp
  nlinarith [hs, htsq, hspos, htpos]


end

end awesome_exams.ma117.midterm.y2022_fall.p2_3
