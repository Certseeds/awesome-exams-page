module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p6

@[expose] public section

/-- 第六题考察的二元函数：$f(x,y)=\frac{x^3}{x^2+y^2}$（$x^2+y^2>0$），$f(0,0)=0$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma102a.midterm.y2021_spring.p6
