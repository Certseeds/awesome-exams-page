module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-4 题（选择题）的给定对象

原题面：设 $f(x)$ 在 $(-\infty,+\infty)$ 上二阶可导，$g(x)=(1-x)f(0)+xf(1)$，
则在 $(0,1)$ 上下列哪个命题正确？
(A) 若 $f'(x)>0$ 则 $f(x)>g(x)$
(B) 若 $f'(x)<0$ 则 $f(x)>g(x)$
(C) 若 $f''(x)>0$ 则 $f(x)>g(x)$
(D) 若 $f''(x)<0$ 则 $f(x)>g(x)$

答案：(D)。

推理：$g$ 是连接 $(0,f(0))$ 与 $(1,f(1))$ 的割线。若 $f''<0$ 于 $(0,1)$，
则 $f$ 在 $(0,1)$ 上严格凹，曲线位于弦 $g$ 的上方，即 $f(x)>g(x)$，故 (D) 正确。
(C) 相反：$f''>0$ 时曲线严格凸，位于弦下方（反例 $f(x)=x^2$ 在 $(0,1)$ 上
$f''=2>0$ 但 $x^2<x=g(x)$）。
(A)(B) 中一阶导数符号与弦的位置无必然联系（反例 $f(x)=x$ 使 $f=g$，虽 $f'=1>0$；
取 $f(x)=1-x$ 使 $f'=-1<0$ 但 $f=g$）。
-/

/-- 第 1-4 题的割线函数 $g(x)=(1-x)f(0)+xf(1)$。 -/
def g1_4 (f : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x) * f 0 + x * f 1

end

end awesome_exams.ma117.final.y2020_fall.p1_4
