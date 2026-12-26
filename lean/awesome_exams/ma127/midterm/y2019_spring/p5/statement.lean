module

public import awesome_exams.ma127.midterm.y2019_spring.p5.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p5

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2019 春 期中 第五题（星形线弧长与旋转曲面面积）

原题面：设 $x=\cos^3t,\ y=\sin^3t$（$0\le t\le\frac\pi2$）为曲线参数化，
- 5-1：求曲线的弧长；
- 5-2：求曲线绕 $x$ 轴旋转所得曲面的面积。

答案：
- 5-1：弧长
  $$L=\int_0^{\pi/2}\sqrt{(x')^2+(y')^2}\,dt
    =\int_0^{\pi/2}3\sin t\cos t\,dt=\frac32;$$
- 5-2：旋转曲面面积
  $$S=\int_0^{\pi/2}2\pi y\sqrt{(x')^2+(y')^2}\,dt
    =\int_0^{\pi/2}6\pi\sin^4t\cos t\,dt=\frac{6\pi}{5}.$$

形式化约定：
- $x,y$ 的导数与速率见 `defs.lean` 中的 `dx5`,`dy5`,`speed5`；
- 两小问都直接用区间积分 `∫ t in (0)..(π/2)` 断言结果；
  在 $[0,\pi/2]$ 上 $\sqrt{(x')^2+(y')^2}=3\sin t\cos t\ge0$。
-/

/-- 第 5-1 题：星形线弧长为 $\dfrac32$。 -/
abbrev p5_1_stmt : Prop :=
  ∫ t in (0 : ℝ)..(Real.pi / 2), speed5 t = (3 : ℝ) / 2

/-- 第 5-2 题：曲线绕 $x$ 轴旋转的曲面面积为 $\dfrac{6\pi}{5}$。 -/
abbrev p5_2_stmt : Prop :=
  ∫ t in (0 : ℝ)..(Real.pi / 2),
    2 * Real.pi * (Real.sin t) ^ 3 * speed5 t = 6 * Real.pi / 5

end

end awesome_exams.ma127.midterm.y2019_spring.p5
