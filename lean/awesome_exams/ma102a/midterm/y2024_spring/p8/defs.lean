module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p8

@[expose] public section

/-!
# MA102a 2024 春 期中 第八题的给定对象

$$
f(x,y)=\begin{cases}
\dfrac{x^{2}y}{x^{2}+y^{2}}, & x^{2}+y^{2}\neq 0\\
0, & x^{2}+y^{2}=0
\end{cases}
$$
注意 $x^{2}+y^{2}=0\iff(x,y)=(0,0)$。
-/

/-- 二元函数 $f(x,y)=\frac{x^{2}y}{x^{2}+y^{2}}$（$(x,y)\neq(0,0)$），$f(0,0)=0$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 ^ 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma102a.midterm.y2024_spring.p8
