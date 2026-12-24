module

public import awesome_exams.ma212.final.y2022_spring.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p3_3

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 春 期末 第 3-3 题

题面：假设连续型随机变量 $X$ 和 $Y$ 的联合概率密度函数为
$$
f(x,y)=\begin{cases}be^{-3x-2y},&x>0,\ y>0,\\0,&\text{otherwise}.\end{cases}
$$
(1) 确定常数 $b$；
(2) 求 $X$ 和 $Y$ 的边缘概率密度函数 $f_X(x)$ 和 $f_Y(y)$，
并确定（给出原因）它们是否独立。

独立核算：
(1) 归一化条件：
$$
1=\int_0^\infty\int_0^\infty b e^{-3x-2y}\,dy\,dx
=b\left(\int_0^\infty e^{-3x}dx\right)\left(\int_0^\infty e^{-2y}dy\right)
=b\cdot\frac13\cdot\frac12=\frac b6,
$$
故 $b=6$。
(2) 当 $x>0$ 时
$$
f_X(x)=\int_0^\infty 6e^{-3x-2y}\,dy
=6e^{-3x}\cdot\frac12=3e^{-3x},
$$
当 $x\le0$ 时 $f_X(x)=0$；同理当 $y>0$ 时
$$
f_Y(y)=\int_0^\infty 6e^{-3x-2y}\,dx
=6e^{-2y}\cdot\frac13=2e^{-2y},
$$
当 $y\le0$ 时 $f_Y(y)=0$。
在 $x>0,y>0$ 上
$f_X(x)f_Y(y)=3e^{-3x}\cdot2e^{-2y}=6e^{-3x-2y}=f(x,y)$，
其它区域两边均为 $0$，故联合密度等于边缘密度之积，$X$ 与 $Y$ 相互独立
（等价地，联合分布测度等于两个边缘分布测度的乘积）。

答案：(1) $b=6$；$f_X(x)=3e^{-3x}\ (x>0)$（否则 $0$），
$f_Y(y)=2e^{-2y}\ (y>0)$（否则 $0$）；$X$ 与 $Y$ 相互独立。
-/

/-- 3-3(1)：由联合密度归一化条件得 $b=6$。 -/
abbrev p3_3_1_stmt : Prop :=
  ∀ b : ℝ, IsJointDensity33 b → b = 6

/-- 3-3(2)：$b=6$ 时边缘密度分别为 $3e^{-3x}\mathbf 1_{x>0}$、
$2e^{-2y}\mathbf 1_{y>0}$，且联合分布等于边缘分布之积（从而 $X,Y$ 独立）。 -/
abbrev p3_3_2_stmt : Prop :=
  (∀ x : ℝ,
      marginalXPDF33 6 x =
        if 0 < x then 3 * Real.exp (-(3 * x)) else 0) ∧
    (∀ y : ℝ,
      marginalYPDF33 6 y =
        if 0 < y then 2 * Real.exp (-(2 * y)) else 0) ∧
    jointLaw33 6 = (marginalXLaw33 6).prod (marginalYLaw33 6)

/-- 第 3-3 题：两个小问的合取。 -/
abbrev p3_3_stmt : Prop :=
  p3_3_1_stmt ∧ p3_3_2_stmt

end

end awesome_exams.ma212.final.y2022_spring.p3_3
