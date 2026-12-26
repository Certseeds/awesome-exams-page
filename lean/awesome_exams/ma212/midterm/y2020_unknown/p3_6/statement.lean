module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-6

原题面：设随机变量 $X\sim U(0,1)$。给定 $X=x$ 时，随机变量 $Y$ 的条件密度为
$$f_{Y\mid X}(y\mid x)=\begin{cases}x,&0<y<x,\\0,&\text{其它}.\end{cases}$$
（回忆版笔误：$x$ 在 $0<y<x$ 上积分为 $x^2\ne1$；按归一化应为 $1/x$，
本形式化采用 $1/x$。）
(1) 求联合密度函数 $f(x,y)$；
(2) 求边缘密度函数 $f_Y(y)$；
(3) 计算 $P\{X\le Y\}$。

答案：(1) $f(x,y)=\frac1x\mathbf 1_{0<y<x<1}$；
(2) $f_Y(y)=\ln(1/y)\mathbf 1_{(0,1)}(y)$；
(3) $P\{X\le Y\}=0$。
-/

/-- 解答题 3-6(1)：联合密度为 $1/x$（$0<x<1,\ 0<y<x$），其它为 $0$。 -/
abbrev p3_6_1_stmt : Prop :=
  ∀ x y : ℝ, jointPDF36 x y =
    if 0 < x ∧ x < 1 ∧ 0 < y ∧ y < x then 1 / x else 0

/-- 解答题 3-6(2)：$Y$ 的边缘密度为
$f_Y(y)=\ln(1/y)$（$0<y<1$），其它为 $0$。 -/
abbrev p3_6_2_stmt : Prop :=
  ∀ y : ℝ, marginalY36 y =
    if 0 < y ∧ y < 1 then Real.log (1 / y) else 0

/-- 解答题 3-6(3)：$P\{X\le Y\}=0$。 -/
abbrev p3_6_3_stmt : Prop :=
  jointMeasure36.real {p : ℝ × ℝ | p.1 ≤ p.2} = 0

/-- 解答题 3-6 三个小问的合取。 -/
abbrev p3_6_stmt : Prop :=
  p3_6_1_stmt ∧ p3_6_2_stmt ∧ p3_6_3_stmt

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_6
