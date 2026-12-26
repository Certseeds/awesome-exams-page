module

public import Mathlib.Probability.Independence.Basic
public import awesome_exams.ma212.midterm.y2020_unknown.p3_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-5

原题面：设二维随机变量 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}2(x+y),&0<x<1,\ 0<y<x,\\0,&\text{其它}.\end{cases}$$
(1) 求边缘密度函数 $f_Y(y)$；
(2) 判断 $X$ 与 $Y$ 是否独立，并说明理由。

答案：(1) 当 $0<y<1$ 时
$f_Y(y)=\int_y^1 2(x+y)\,dx=1+2y-3y^2$，其它处为 $0$；
(2) $f_X(x)=3x^2$（$0<x<1$），
例如 $(1/2,1/4)$ 处联合密度与边缘密度乘积不相等，故不独立。
-/

/-- 解答题 3-5(1)：$Y$ 的边缘密度为
$f_Y(y)=(1+2y-3y^2)\mathbf 1_{(0,1)}(y)$。 -/
abbrev p3_5_1_stmt : Prop :=
  ∀ y : ℝ, marginalY35 y =
    if 0 < y ∧ y < 1 then 1 + 2 * y - 3 * y ^ 2 else 0

/-- 解答题 3-5(2)：$f_X(x)=3x^2\mathbf 1_{(0,1)}(x)$；
存在联合密度不等于边缘密度之积的点；且坐标投影不独立。 -/
abbrev p3_5_2_stmt : Prop :=
  (∀ x : ℝ, marginalX35 x = if 0 < x ∧ x < 1 then 3 * x ^ 2 else 0) ∧
    (∃ x y : ℝ, jointPDF35 x y ≠ marginalX35 x * marginalY35 y) ∧
    ¬ ProbabilityTheory.IndepFun (fun p : ℝ × ℝ => p.1) (fun p : ℝ × ℝ => p.2)
      jointMeasure35

/-- 解答题 3-5 两个小问的合取。 -/
abbrev p3_5_stmt : Prop := p3_5_1_stmt ∧ p3_5_2_stmt

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_5
