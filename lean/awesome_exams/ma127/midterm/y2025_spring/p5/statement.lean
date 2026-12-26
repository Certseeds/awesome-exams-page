module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p5

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2025 春 期中 第五题

原题面：求同时在两个圆 $r=1$ 和 $r=2\sin\theta$ 内部的区域的面积。

答案：$\dfrac{2\pi}{3}-\dfrac{\sqrt3}{2}$（无答案文件，主代理演算核定）。
两圆交点满足 $2\sin\theta=1$，即 $\theta=\pi/6,\ 5\pi/6$。
公共区域在极坐标下：
- $\theta\in[0,\pi/6]$ 与 $[\frac{5\pi}{6},\pi]$ 上外边界为
  $r=2\sin\theta$；
- $\theta\in[\pi/6,\frac{5\pi}{6}]$ 上外边界为 $r=1$。

故面积
$$S=\frac12\int_0^{\pi/6}(2\sin\theta)^2\,d\theta
 +\frac12\int_{\pi/6}^{5\pi/6}1^2\,d\theta
 +\frac12\int_{5\pi/6}^{\pi}(2\sin\theta)^2\,d\theta
 =\frac{2\pi}{3}-\frac{\sqrt3}{2}.$$

形式化约定：
- 命题直接用区间积分 `∫ θ in a..b` 写出上述三段
  $\frac12\int r^2\,d\theta$；
- 积分值与答案的比较使用 `Real.pi` 与 `Real.sqrt 3`。
-/

/-- 第 5 题：圆 $r=1$ 与圆 $r=2\sin\theta$ 内部公共区域的面积为
$\dfrac{2\pi}{3}-\dfrac{\sqrt3}{2}$。 -/
abbrev p5_stmt : Prop :=
  (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 6), (2 * Real.sin θ) ^ 2) +
      (1 / 2 : ℝ) *
        (∫ _θ in (Real.pi / 6)..(5 * Real.pi / 6), (1 : ℝ) ^ 2) +
      (1 / 2 : ℝ) *
        (∫ θ in (5 * Real.pi / 6)..Real.pi, (2 * Real.sin θ) ^ 2) =
    2 * Real.pi / 3 - Real.sqrt 3 / 2

end

end awesome_exams.ma127.midterm.y2025_spring.p5
