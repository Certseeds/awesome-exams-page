module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_3

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-3 题（选择题）的给定对象

原题面：设
$$f(x)=\begin{cases}x^4\sin\frac1x,&x\ne0,\\0,&x=0.\end{cases}$$
则使 $f^{(n)}(0)$ 存在的最大正整数 $n$ 是（ ）。
选项：(A) 1，(B) 2，(C) 3，(D) 4。

答案：(B) 2。

推理：对 $x\ne0$，
$$f'(x)=4x^3\sin\frac1x-x^2\cos\frac1x,$$
且 $f'(0)=\lim_{x\to0}x^3\sin\frac1x=0$，故 $f'(0)$ 存在。
进而
$$f''(0)=\lim_{h\to0}\frac{f'(h)-f'(0)}h
=\lim_{h\to0}\left(4h^2\sin\frac1h-h\cos\frac1h\right)=0,$$
故 $f''(0)$ 存在。而对 $x\ne0$，
$$f''(x)=(12x^2-1)\sin\frac1x-6x\cos\frac1x,$$
于是
$$\frac{f''(h)-f''(0)}h
=\left(12h-\frac1h\right)\sin\frac1h-6\cos\frac1h$$
在 $h\to0$ 时无有限极限（振荡且含 $-(\sin(1/h))/h$ 项），故 $f'''(0)$ 不存在。
因此最大的正整数 $n$ 为 $2$。
-/

/-- 第 1-3 题给定函数：$f(x)=x^4\sin(1/x)$（$x\ne0$），$f(0)=0$。 -/
noncomputable def f1_3 (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 4 * Real.sin (1 / x)

end

end awesome_exams.ma117.final.y2020_fall.p1_3
