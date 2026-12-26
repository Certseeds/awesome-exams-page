module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_1.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_1

public section

theorem p1_1 : p1_1_stmt := by
  intro x y hy hpos
  have hxy : x + 4 * y ≠ 0 := ne_of_gt hpos
  constructor
  · have h1 : HasDerivAt (fun u : ℝ => u / y) (1 / y) x := by
      simpa using (hasDerivAt_id' x).div_const y
    have h2 := h1.exp
    have h3 : HasDerivAt (fun u : ℝ => u + 4 * y) 1 x := by
      simpa using (hasDerivAt_id' x).add_const (4 * y)
    have h4 := h3.log hxy
    have h5 := h2.mul h4
    change HasDerivAt (fun u : ℝ => Real.exp (u / y) * Real.log (u + 4 * y)) _ x
    convert h5 using 1
    field_simp
  · have h1 : HasDerivAt (fun v : ℝ => x / v) (-(x / y ^ 2)) y := by
      convert (hasDerivAt_const y x).div (hasDerivAt_id' y) hy using 1
      ring
    have h2 := h1.exp
    have h3 : HasDerivAt (fun v : ℝ => x + 4 * v) 4 y := by
      convert (hasDerivAt_const y x).add ((hasDerivAt_id' y).const_mul 4) using 1
      ring
    have h4 := h3.log hxy
    have h5 := h2.mul h4
    change HasDerivAt (fun v : ℝ => Real.exp (x / v) * Real.log (x + 4 * v)) _ y
    convert h5 using 1
    ring

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_1
