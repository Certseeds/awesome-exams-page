module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_3

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-3 的给定对象

题面函数
$$f(x,y)=\begin{cases}
\dfrac{2xy}{\sqrt{x^2+y^2}},&(x,y)\ne(0,0),\\
0,&(x,y)=(0,0).
\end{cases}$$
-/

/-- 第 2-3 题的函数 $f(x,y)$（分原点与非原点两段定义）。 -/
noncomputable def f2_3 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else 2 * x * y / Real.sqrt (x ^ 2 + y ^ 2)

end

end awesome_exams.ma127.final.y2019_spring.p2_3
