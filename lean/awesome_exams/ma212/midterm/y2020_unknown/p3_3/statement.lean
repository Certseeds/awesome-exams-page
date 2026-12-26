module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import awesome_exams.ma212.midterm.y2020_unknown.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_3

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-3

原题面：设随机变量 $X$ 的密度函数为
$$f(x)=\begin{cases}kx(1-x),&0<x<1,\\0,&\text{其它}.\end{cases}$$
(1) 求常数 $k$；(2) 求 $Y=-3X+3$ 的取值范围和密度函数。

答案：(1) $k=6$（因 $\int_0^1 x(1-x)\,dx=1/6$）；
(2) $Y$ 的取值范围为 $(0,3)$，其密度为
$$f_Y(y)=\begin{cases}\dfrac{2y(3-y)}9,&0<y<3,\\0,&\text{其它}.\end{cases}$$
-/

/-- 解答题 3-3(1)：由归一化 $\int_0^1 kx(1-x)\,dx=1$ 推出 $k=6$。 -/
abbrev p3_3_1_stmt : Prop :=
  ∀ k : ℝ, (∫ x in (0 : ℝ)..1, k * x * (1 - x)) = 1 → k = 6

/-- 解答题 3-3(2)：$Y=-3X+3$ 的密度在 $(0,3)$ 上为
$2y(3-y)/9$，在区间外为 $0$，且归一化为 $1$。 -/
abbrev p3_3_2_stmt : Prop :=
  (∫ y in (0 : ℝ)..3, fY33 y) = 1 ∧
    (∀ y : ℝ, 0 < y → y < 3 → fY33 y = 2 * y * (3 - y) / 9) ∧
    (∀ y : ℝ, y ≤ 0 ∨ 3 ≤ y → fY33 y = 0)

/-- 解答题 3-3 两个小问的合取。 -/
abbrev p3_3_stmt : Prop := p3_3_1_stmt ∧ p3_3_2_stmt

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_3
