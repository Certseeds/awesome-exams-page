module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p1_2

@[expose] public section

/-!
# MA117 2021 秋 期末 第 1-2 题（选择题）的给定对象

原题面：
$$f(x)=\begin{cases}
\dfrac{2+e^{1/x}}{1+e^{1/x}}, & x\ne 0,\\
0, & x=0,
\end{cases}$$
则 $x=0$ 是
(A) 跳跃间断点；(B) 可去间断点；(C) 无穷间断点；(D) 连续点。

答案：(A) 跳跃间断点。

推理：当 $x\to0^+$ 时 $1/x\to+\infty$，从而 $e^{1/x}\to+\infty$，
$$\lim_{x\to0^+}f(x)=\lim_{t\to+\infty}\frac{2+e^t}{1+e^t}=1.$$
当 $x\to0^-$ 时 $1/x\to-\infty$，从而 $e^{1/x}\to0$，
$$\lim_{x\to0^-}f(x)=\frac{2+0}{1+0}=2.$$
左右极限均存在、有限但不相等（$1\ne2$），故为跳跃间断点；
$f(0)=0$ 的取值不影响间断点类型。
-/

/-- 第 1-2 题的分段函数 $f(x)$（$x=0$ 处取 $0$）。 -/
noncomputable def f1_2 (x : ℝ) : ℝ :=
  if x = 0 then 0 else (2 + Real.exp (1 / x)) / (1 + Real.exp (1 / x))

end

end awesome_exams.ma117.final.y2021_fall.p1_2
