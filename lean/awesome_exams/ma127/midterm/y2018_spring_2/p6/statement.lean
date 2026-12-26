module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p6

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2018 春 期中（第 2 套）第六题

原题面：求圆 $r=2\sin\theta$ 在 $\dfrac{\pi}{4}\le\theta\le\dfrac{\pi}{2}$
上所围区域的面积。

答案：**$\dfrac{\pi}{4}+\dfrac{1}{2}$**。极坐标面积公式给出
$$A=\frac12\int_{\pi/4}^{\pi/2}r^2\,d\theta
 =\frac12\int_{\pi/4}^{\pi/2}(2\sin\theta)^2\,d\theta
 =\int_{\pi/4}^{\pi/2}2\sin^2\theta\,d\theta
 =\int_{\pi/4}^{\pi/2}(1-\cos 2\theta)\,d\theta
 =\frac{\pi}{4}+\frac12.$$
（$r=2\sin\theta$ 即 $x^2+(y-1)^2=1$；该区域为对应圆扇形，
亦可用扇形面积加三角形面积验证。）

形式化约定：命题直接断言极坐标面积积分等于 $\frac\pi4+\frac12$。
-/

/-- 第 6 题：区域 $r=2\sin\theta$（$\frac\pi4\le\theta\le\frac\pi2$）
的面积为 $\frac{\pi}{4}+\frac{1}{2}$。 -/
abbrev p6_stmt : Prop :=
  (1 / 2 : ℝ) * ∫ θ in (Real.pi / 4)..(Real.pi / 2), (2 * Real.sin θ) ^ 2 =
    Real.pi / 4 + 1 / 2

end

end awesome_exams.ma127.midterm.y2018_spring_2.p6
