module

public import awesome_exams.ma212.final.y2019_spring.p3_2.defs
public import Mathlib.Probability.Moments.Covariance

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2019_spring.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2019 春 期末 问答题 3-2

原题面：设随机变量 $X$ 的概率密度为
$$f_X(x)=\begin{cases}
  \frac12, & -1<x<0,\\
  \frac14, & 0\le x<2,\\
  0, & \text{其它}.
\end{cases}$$
令 $Y=X^2$，$F(x,y)$ 为二维随机变量 $(X,Y)$ 的分布函数，求：
(A) $Y$ 的概率密度 $f_Y(y)$；
(B) $\operatorname{Cov}(X,Y)$；
(C) $F(-\frac12,4)$。

独立计算与答案：

**(A) $Y$ 的密度。** 先求分布函数
$F_Y(y)=P(X^2\le y)=P(-\sqrt y\le X\le\sqrt y)$（$y\ge0$；$y<0$ 时为 $0$）。
- $0<y<1$：$-\sqrt y\in(-1,0)$，$\sqrt y\in(0,2)$，故
  $$F_Y(y)=\int_{-\sqrt y}^0\frac12\,dx+\int_0^{\sqrt y}\frac14\,dx
    =\frac12\sqrt y+\frac14\sqrt y=\frac34\sqrt y,$$
  求导得 $f_Y(y)=\dfrac{3}{8\sqrt y}$。
- $1\le y<4$：下界被 $X$ 的支撑 $-1$ 截断，$\sqrt y<2$，故
  $$F_Y(y)=\int_{-1}^0\frac12\,dx+\int_0^{\sqrt y}\frac14\,dx
    =\frac12+\frac14\sqrt y,$$
  求导得 $f_Y(y)=\dfrac{1}{8\sqrt y}$。
- $y<0$ 或 $y\ge4$ 时 $f_Y(y)=0$（在 $y=4$ 有 $F_Y(4)=1$）。

即
$$f_Y(y)=\begin{cases}
  \dfrac{3}{8\sqrt y}, & 0<y<1,\\
  \dfrac{1}{8\sqrt y}, & 1\le y<4,\\
  0, & \text{其它}.
\end{cases}$$
积分校验：$\int_0^1\frac{3}{8\sqrt y}dy=\frac34$，
$\int_1^4\frac{1}{8\sqrt y}dy=\frac14$，总和为 $1$。

**(B) $\operatorname{Cov}(X,Y)$。** 由于 $Y=X^2$，
$$\operatorname{Cov}(X,Y)=E(X^3)-E(X)E(X^2).$$
计算矩：
$$E(X)=\int_{-1}^0\frac{x}{2}\,dx+\int_0^2\frac{x}{4}\,dx
 =-\frac14+\frac12=\frac14,$$
$$E(X^2)=\int_{-1}^0\frac{x^2}{2}\,dx+\int_0^2\frac{x^2}{4}\,dx
 =\frac16+\frac23=\frac56,$$
$$E(X^3)=\int_{-1}^0\frac{x^3}{2}\,dx+\int_0^2\frac{x^3}{4}\,dx
 =-\frac18+1=\frac78.$$
故
$$\operatorname{Cov}(X,Y)=\frac78-\frac14\cdot\frac56
 =\frac78-\frac5{24}=\frac{21-5}{24}
 =\frac{16}{24}=\frac23.$$

**(C) $F(-\frac12,4)$。** 由定义
$$F\left(-\frac12,4\right)
 =P\left(X\le-\frac12,\ X^2\le4\right).$$
由于 $X$ 几乎处处取值于 $(-1,2)$，故 $X^2<4$ 几乎处处成立，
$$F\left(-\frac12,4\right)=P\left(X\le-\frac12\right)
 =\int_{-1}^{-1/2}\frac12\,dx=\frac14.$$

形式化命题分为三个小问：
`p3_2_1_stmt` 断言推前分布 `μX32.map (x↦x²) = μY32`；
`p3_2_2_stmt` 断言 `covariance id (x↦x²) μX32 = 2/3`；
`p3_2_3_stmt` 断言 `jointCDF32 (-1/2) 4 = 1/4`；
总命题 `p3_2_stmt` 为三者合取。
-/

/-- 第 3-2(A) 题：$Y=X^2$ 的密度为 `fY32`。 -/
abbrev p3_2_1_stmt : Prop :=
  Measure.map (fun x : ℝ => x ^ 2) μX32 = μY32

/-- 第 3-2(B) 题：$\operatorname{Cov}(X,Y)=2/3$。 -/
abbrev p3_2_2_stmt : Prop :=
  ProbabilityTheory.covariance (fun x : ℝ => x) (fun x : ℝ => x ^ 2) μX32 =
    2 / 3

/-- 第 3-2(C) 题：$F(-1/2,4)=1/4$。 -/
abbrev p3_2_3_stmt : Prop :=
  jointCDF32 (-(1 / 2)) 4 = 1 / 4

/-- 第 3-2 题总命题：(A)(B)(C) 三个结论同时成立。 -/
abbrev p3_2_stmt : Prop :=
  p3_2_1_stmt ∧ p3_2_2_stmt ∧ p3_2_3_stmt

end

end awesome_exams.ma212.final.y2019_spring.p3_2
