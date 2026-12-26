module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p8

@[expose] public section

/-!
# MA127 2023 春 期中 第八题（Taylor 展开）的给定对象

题面函数
$$f(x)=\frac{4}{x^2-2x+5}+\ln x
     =\frac{4}{(x-1)^2+4}+\ln(1+(x-1)).$$
在 $x=1$ 处的 Taylor 展开为
$$f(x)=\sum_{n=0}^{\infty}\frac{(-1)^n}{4^n}(x-1)^{2n}
       +\sum_{n=1}^{\infty}\frac{(-1)^{n-1}}{n}(x-1)^n,
  \qquad 0<x<2.$$
-/

/-- 第 8 题函数 $f(x)=\dfrac{4}{x^2-2x+5}+\ln x$。 -/
noncomputable def f8 (x : ℝ) : ℝ :=
  4 / (x ^ 2 - 2 * x + 5) + Real.log x

end

end awesome_exams.ma127.midterm.y2023_spring.p8
