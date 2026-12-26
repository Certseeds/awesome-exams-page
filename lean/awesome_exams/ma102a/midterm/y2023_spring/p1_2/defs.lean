module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_2

@[expose] public section

/-- 函数 $f(x,y,z)=\ln(x+y^2+z^3)$，坐标 $(x,y,z)$ 对应 $(p.1, p.2.1, p.2.2)$。 -/
noncomputable def f (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.log (p.1 + p.2.1 ^ 2 + p.2.2 ^ 3)

/-- 方向向量 $\mathbf{u}=(\frac{\sqrt3}{4},\frac12,\frac34)$，满足 $|\mathbf{u}|=1$。 -/
noncomputable def dirVec : ℝ × ℝ × ℝ :=
  (Real.sqrt 3 / 4, 1 / 2, 3 / 4)

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_2
