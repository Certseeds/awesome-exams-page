module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_2

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-2 的给定对象

题面给定二元函数
$$f(x,y)=\begin{cases}\dfrac{xy}{x^2+y^2},&(x,y)\ne(0,0),\\ 0,&(x,y)=(0,0).\end{cases}$$
将 $\mathbb R^2$ 写成乘积类型 $\mathbb R\times\mathbb R$，在原点单独取零。
-/

/-- 第 1-2 题给定的函数 $f(x,y)=\frac{xy}{x^2+y^2}$（$(x,y)\ne(0,0)$），
$f(0,0)=0$。 -/
noncomputable def f12 (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma127.midterm.y2018_spring.p1_2
