module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_2.statement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt


set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_2

public section

theorem p1_2 : p1_2_stmt := by
  have hs34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    have h : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [← h, Real.sqrt_sq (by positivity)]
  have hs54 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
    have h : (Real.sqrt 5 / 2) ^ 2 = (5 / 4 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    rw [← h, Real.sqrt_sq (by positivity)]
  have hX : HasDerivAt (fun t : ℝ => 1 / 2 + t * (Real.sqrt 3 / 2)) (Real.sqrt 3 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sqrt 3 / 2)).const_add (1 / 2)
  have hu := (hX.pow 2).const_sub 1
  have hu0 : (1 : ℝ) - (1 / 2 + (0 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 ≠ 0 := by
    norm_num
  have hsqrt1 := hu.sqrt hu0
  have hd1 : HasDerivAt
      (fun t : ℝ => Real.sqrt (1 - (1 / 2 + t * (Real.sqrt 3 / 2)) ^ 2))
      ((-Real.sqrt 3 / 2) / (2 * Real.sqrt (3 / 4 : ℝ))) 0 := by
    convert hsqrt1 using 1
    norm_num
    ring
  have hY : HasDerivAt (fun t : ℝ => -3 / 2 + t * (1 / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (1 / 2 : ℝ)).const_add (-3 / 2)
  have hv := (hY.pow 2).sub_const 1
  have hv0 : (-3 / 2 + (0 : ℝ) * (1 / 2)) ^ 2 - 1 ≠ 0 := by
    norm_num
  have hsqrt2 := hv.sqrt hv0
  have hd2 : HasDerivAt
      (fun t : ℝ => Real.sqrt ((-3 / 2 + t * (1 / 2)) ^ 2 - 1))
      ((-3 / 2) / (2 * Real.sqrt (5 / 4 : ℝ))) 0 := by
    convert hsqrt2 using 1
    norm_num
  rw [hs34] at hd1
  rw [hs54] at hd2
  have hsum := hd1.add hd2
  change HasDerivAt
    (fun t : ℝ => Real.sqrt (1 - (1 / 2 + t * (Real.sqrt 3 / 2)) ^ 2) +
      Real.sqrt ((-3 / 2 + t * (1 / 2)) ^ 2 - 1)) _ 0
  convert hsum using 1
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h5 : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h5sq]

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_2
