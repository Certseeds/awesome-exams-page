module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_1

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-1 题（填空题）的给定对象

原题面：方程 $x^3-4x^2+x+1=0$ 的实根个数为 $\underline{\quad\quad\quad}$。

独立求解：令 $p(x)=x^3-4x^2+x+1$，则
$$p'(x)=3x^2-8x+1,$$
其两根为 $r_\pm=\dfrac{4\pm\sqrt{13}}3$，其中
$r_-\approx0.1315$ 为极大值点，$r_+\approx2.5352$ 为极小值点。
计算得 $p(r_-)>0$、$p(r_+)<0$；又 $\lim_{x\to-\infty}p(x)=-\infty$，
$\lim_{x\to+\infty}p(x)=+\infty$。于是 $p$ 在
$(-\infty,r_-)$、$(r_-,r_+)$、$(r_+,\infty)$ 上各恰有一个零点
（分别由 $p(-1)=-5$、$p(0)=1$、$p(1)=-1$、$p(3)=-5$、$p(4)=5$
及严格单调性可见），共 3 个不同实根。

答案：3。
-/

/-- 第 2-1 题的三次多项式 $p(x)=x^3-4x^2+x+1$。 -/
noncomputable def poly2_1 (x : ℝ) : ℝ := x ^ 3 - 4 * x ^ 2 + x + 1

end

end awesome_exams.ma117.final.y2022_fall.p2_1
