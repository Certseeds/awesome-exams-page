module

public import awesome_exams.ma212.final.y2020_spring.p3_2.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_2

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 问答题 3-2

原题面：设二维随机变量 $(X,Y)$ 的联合概率密度
$f(x,y)=\begin{cases}3y,&0<x<2,\ 0<y<\frac x2,\\0,&\text{其他},\end{cases}$
试求边缘密度函数 $f_X(x)$ 和 $f_Y(y)$。

独立核算：
首先验证归一化：
$\int_0^2\int_0^{x/2}3y\,dy\,dx
=\int_0^2\frac{3x^2}{8}\,dx=1$。

对 $X$ 的边缘密度：当 $0<x<2$ 时，
$$
f_X(x)=\int_{-\infty}^{+\infty}f(x,y)\,dy
=\int_0^{x/2}3y\,dy
=\frac{3}{2}\left(\frac x2\right)^2
=\frac{3x^2}{8},
$$
其余 $x$ 处为 $0$。它满足 $\int_0^2\frac{3x^2}{8}\,dx=1$。

对 $Y$ 的边缘密度：给定 $y$，需 $0<y<x/2$ 且 $0<x<2$，即 $2y<x<2$，
这要求 $0<y<1$。因此当 $0<y<1$ 时，
$$
f_Y(y)=\int_{2y}^{2}3y\,dx
=3y(2-2y)=6y(1-y),
$$
其余 $y$ 处为 $0$。它满足 $\int_0^1 6y(1-y)\,dy=1$。

形式化命题断言：联合分布测度在 $X$ 与 $Y$ 投影下的推前分别等于上述两个
显式边缘密度测度。

答案：$f_X(x)=\frac{3x^2}{8}\ (0<x<2)$，其余为 $0$；
$f_Y(y)=6y(1-y)\ (0<y<1)$，其余为 $0$。
-/

/-- 第 3-2 题：联合分布确为概率分布，且其两个边缘分布分别具有密度
$\frac{3x^2}{8}\mathbf 1_{(0,2)}$ 与 $6y(1-y)\mathbf 1_{(0,1)}$。 -/
abbrev p3_2_stmt : Prop :=
  IsProbabilityMeasure jointMeasure32 ∧
    (jointMeasure32.map (fun p : ℝ × ℝ => p.1)) = marginalXMeasure32 ∧
    (jointMeasure32.map (fun p : ℝ × ℝ => p.2)) = marginalYMeasure32

end

end awesome_exams.ma212.final.y2020_spring.p3_2
