module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p3

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2021 春 期中 第三题（心形线与圆的面积）

原题面：给定心形线 $r=a(1+\cos\theta)$ 与圆 $r=a$（$a>0$）。
- 3-1：求心形线内部、圆外部的区域面积；
- 3-2：求心形线内部、圆内部的区域面积。

答案：
- 3-1：由极坐标面积公式
  $$\frac12\int_{-\pi/2}^{\pi/2}
    \left[a^2(1+\cos\theta)^2-a^2\right]\,d\theta
    =a^2\left(2+\frac\pi4\right);$$
- 3-2：当 $|\theta|\le\pi/2$ 时 $r_{\text{card}}\ge a$，区域边界为圆；
  当 $\theta\in[\pi/2,3\pi/2]$ 时 $r_{\text{card}}\le a$，区域边界为心形线。
  故面积可分解为
  $$\frac12\int_{-\pi/2}^{\pi/2}a^2\,d\theta
    +\frac12\int_{\pi/2}^{3\pi/2}a^2(1+\cos\theta)^2\,d\theta
    =a^2\left(\frac{5\pi}{4}-2\right).$$

形式化约定：
- 两问均直接用极坐标区间积分断言面积值；
- 3-1 的积分区间取 $[-\pi/2,\pi/2]$，对应 $a(1+\cos\theta)\ge a$；
- 3-2 用上述两段积分之和表示“圆内且心形线内”的面积。
-/

/-- 第 3-1 题：心形线内部、圆外部的面积为
$a^2(2+\pi/4)$。 -/
abbrev p3_1_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ((1 : ℝ) / 2) * (a ^ 2 * (1 + Real.cos θ) ^ 2 - a ^ 2) =
      a ^ 2 * (2 + Real.pi / 4)

/-- 第 3-2 题：心形线内部、圆内部的面积为
$a^2(5\pi/4-2)$。 -/
abbrev p3_2_stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    ((1 : ℝ) / 2) * (∫ _ in (-(Real.pi / 2))..(Real.pi / 2), a ^ 2) +
      ((1 : ℝ) / 2) *
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          a ^ 2 * (1 + Real.cos θ) ^ 2) =
      a ^ 2 * (5 * Real.pi / 4 - 2)

end

end awesome_exams.ma127.midterm.y2021_spring.p3
