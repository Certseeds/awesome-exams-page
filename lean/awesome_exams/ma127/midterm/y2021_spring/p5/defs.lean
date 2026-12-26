module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p5

@[expose] public section

/-!
# MA127 2021 春 期中 第五题（分片函数的连续性与偏导数）的给定对象

题面函数
$$f(x,y)=\begin{cases}
y\sin\dfrac{1}{x^2+y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
这里用乘积类型 `ℝ × ℝ` 表示二元点，原点单独取值 $0$。
-/

/-- 第 5 题给定的分片函数 $f$。 -/
noncomputable def f5 (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.2 * Real.sin (1 / (p.1 ^ 2 + p.2 ^ 2))

end

end awesome_exams.ma127.midterm.y2021_spring.p5
