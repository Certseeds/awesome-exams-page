module

public import awesome_exams.ma212.final.y2020_spring.p3_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p3_1

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 问答题 3-1

原题面：已知随机变量 $X$ 的概率密度为
$f(x)=\frac12 e^{-|x|},-\infty<x<\infty$，求 $Y=X^2$ 的概率密度。

独立核算：
先求 $Y$ 的分布函数。当 $y<0$ 时 $F_Y(y)=P(X^2\le y)=0$；当 $y\ge0$ 时，
$$
F_Y(y)=P(-\sqrt y\le X\le\sqrt y)
=\int_{-\sqrt y}^{\sqrt y}\frac12 e^{-|x|}\,dx
=\int_0^{\sqrt y}e^{-x}\,dx
=1-e^{-\sqrt y}.
$$
对 $y>0$ 求导得密度
$$
f_Y(y)=F_Y'(y)
=\frac{d}{dy}\left(1-e^{-\sqrt y}\right)
=\frac{1}{2\sqrt y}e^{-\sqrt y},
$$
而当 $y\le0$ 时 $f_Y(y)=0$。故
$f_Y(y)=\begin{cases}\frac{1}{2\sqrt y}e^{-\sqrt y},&y>0,\\0,&y\le0.\end{cases}$

形式化命题断言：`X` 的密度测度在映射 $x\mapsto x^2$ 下的推前
等于上述显式密度 `imageDensity31` 定义的测度。

答案：$f_Y(y)=\frac{1}{2\sqrt y}e^{-\sqrt y}\ (y>0)$，其余处为 $0$。
-/

/-- 第 3-1 题：若 $X$ 具有密度 $\frac12 e^{-|x|}$，则 $Y=X^2$ 的分布等于
密度为 $\frac{e^{-\sqrt y}}{2\sqrt y}\mathbf 1_{y>0}$ 的分布。 -/
abbrev p3_1_stmt : Prop :=
  IsProbabilityMeasure laplaceMeasure31 ∧
    IsProbabilityMeasure imageMeasure31 ∧
    (laplaceMeasure31.map (fun x : ℝ => x ^ 2)) = imageMeasure31

end

end awesome_exams.ma212.final.y2020_spring.p3_1
