module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p1_1

@[expose] public section

/-!
# MA117 2020 秋 期末 第 1-1 题（选择题）的给定对象

原题面：方程 $x^3-3x+3=0$ 的实根个数是（ ）。
选项：(A) 0，(B) 1，(C) 2，(D) 3。

答案：(B) 1。

推理：令 $p(x)=x^3-3x+3$。$p'(x)=3x^2-3=3(x-1)(x+1)$，故 $p$ 在
$x=-1$ 处取极大值 $p(-1)=-1+3+3=5>0$，在 $x=1$ 处取极小值
$p(1)=1-3+3=1>0$。又 $\lim_{x\to-\infty}p(x)=-\infty$，故在
$(-\infty,-1)$ 上恰有一个零点；而在 $[-1,\infty)$ 上 $p(x)\ge\min\{p(-1),p(1)\}=1>0$，
无零点。因此方程恰有一个实根。
-/

/-- 第 1-1 题的三次多项式 $p(x)=x^3-3x+3$。 -/
def poly1_1 (x : ℝ) : ℝ := x ^ 3 - 3 * x + 3

end

end awesome_exams.ma117.final.y2020_fall.p1_1
