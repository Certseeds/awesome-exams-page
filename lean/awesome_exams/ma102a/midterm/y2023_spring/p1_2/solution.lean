module

public import awesome_exams.ma102a.midterm.y2023_spring.p1_2.statement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_2

public section

/-- 第 1-2 题：$f$ 在 $(1,1,1)$ 处沿 `dirVec` 的方向导数为 $\frac{13+\sqrt3}{12}$。 -/
theorem p1_2 : p1_2_stmt := by
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' 0
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * (Real.sqrt 3 / 4)) (Real.sqrt 3 / 4) 0 := by
    simpa using (hid.mul_const (Real.sqrt 3 / 4)).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 1 + t * (1 / 2 : ℝ)) (1 / 2) 0 := by
    simpa using (hid.mul_const (1 / 2 : ℝ)).const_add 1
  have h3 : HasDerivAt (fun t : ℝ => 1 + t * (3 / 4 : ℝ)) (3 / 4) 0 := by
    simpa using (hid.mul_const (3 / 4 : ℝ)).const_add 1
  have hinner := ((h1.add (h2.pow 2)).add (h3.pow 3)).log (by norm_num)
  convert hinner using 1
  · rfl
  · norm_num [dirVec, f] at hinner ⊢
    ring

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_2
