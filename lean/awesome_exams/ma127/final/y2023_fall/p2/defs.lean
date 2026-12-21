module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p2

@[expose] public section

/-!
# MA127 2023 秋 期末 第二题的给定对象

题面给出分片函数
$$f(x,y)=\begin{cases}
  \dfrac{2x+1}{x^2+y^2}\sin(x^2+y^2), & (x,y)\ne(0,0),\\
  1, & (x,y)=(0,0),
\end{cases}$$
要求判断 $f$ 在原点是否连续。
-/

/-- 第二题的分片函数 $f(x,y)$。 -/
noncomputable def f2 (p : ℝ × ℝ) : ℝ :=
  if p = ((0 : ℝ), (0 : ℝ)) then 1
  else (2 * p.1 + 1) / (p.1 ^ 2 + p.2 ^ 2) * Real.sin (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma127.final.y2023_fall.p2
