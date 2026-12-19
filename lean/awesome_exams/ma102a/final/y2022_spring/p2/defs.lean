module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2022_spring.p2

@[expose] public section

/-!
# MA102a 2022 春 期末 第 2 题的给定函数

题面定义
$$f(x,y)=\begin{cases}
\dfrac{xy}{3x^2+2y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
-/

/-- 第 2 题的函数 $f(x,y)=xy/(3x^2+2y^2)$，并约定 $f(0,0)=0$。 -/
noncomputable def f2 (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else x * y / (3 * x ^ 2 + 2 * y ^ 2)

end

end awesome_exams.ma102a.final.y2022_spring.p2
