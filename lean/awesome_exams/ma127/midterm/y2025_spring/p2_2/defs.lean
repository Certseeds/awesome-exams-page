module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p2_2

@[expose] public section

/-!
# MA127 2025 春 期中 填空题 2-2 的给定对象

题面：设 $a>0$ 为常数，
$$f(x,y)=\begin{cases}
\dfrac{\sqrt{a+2x^2y^2}-1}{x^2+y^2}, & (x,y)\ne(0,0),\\
0, & (x,y)=(0,0).
\end{cases}$$
若函数在 $(0,0)$ 处连续，求 $a$。

本题无答案文件，结论为主代理演算核定：$a=1$。
当 $a=1$ 时，
$$\frac{\sqrt{1+2x^2y^2}-1}{x^2+y^2}
 =\frac{2x^2y^2}{(x^2+y^2)(\sqrt{1+2x^2y^2}+1)}\to0;$$
当 $a\ne1$ 时，沿 $y=0$ 有
$f(x,0)=\frac{\sqrt a-1}{x^2}\to\pm\infty$，故不连续。

形式化约定：`f22 a p` 表示上述分片函数，用乘积类型 `ℝ × ℝ` 表示二元点。
-/

/-- 第 2-2 题给定的分片函数 $f_a(x,y)$。 -/
noncomputable def f22 (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0
  else (Real.sqrt (a + 2 * p.1 ^ 2 * p.2 ^ 2) - 1) / (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma127.midterm.y2025_spring.p2_2
