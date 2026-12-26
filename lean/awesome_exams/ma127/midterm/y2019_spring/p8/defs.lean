module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p8

@[expose] public section

/-!
# MA127 2019 春 期中 第八题（二元函数连续性）的给定对象

题面函数
$$f(x,y)=\begin{cases}
  \dfrac{\sin(x^3+y^2)}{x^2+y^2}, & (x,y)\ne(0,0),\\
  0, & (x,y)=(0,0).
\end{cases}$$
将 $\mathbb R^2$ 写成乘积类型 $\mathbb R\times\mathbb R$，
在原点单独取零。
-/

/-- 第 8 题给定函数 $f(x,y)=\frac{\sin(x^3+y^2)}{x^2+y^2}$
（$(x,y)\ne(0,0)$），$f(0,0)=0$。 -/
noncomputable def f8 (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then
    0
  else
    Real.sin (p.1 ^ 3 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma127.midterm.y2019_spring.p8
