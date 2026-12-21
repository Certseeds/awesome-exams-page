module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p3_1

@[expose] public section

/-!
# MA127 2019 春 期末 填空题 3-1 的给定对象

题面的极限表达式为
$$\frac{\sqrt{x^2+y^2+1}-1}{x^2+y^2}.$$
-/

/-- 第 3-1 题的表达式 $\dfrac{\sqrt{x^2+y^2+1}-1}{x^2+y^2}$。 -/
noncomputable def f3_1 (x y : ℝ) : ℝ :=
  (Real.sqrt (x ^ 2 + y ^ 2 + 1) - 1) / (x ^ 2 + y ^ 2)

end

end awesome_exams.ma127.final.y2019_spring.p3_1
