module

public import awesome_exams.ma117.final.y2023_fall.p2_1.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p2_1

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 填空题 2-1

原题面：设区域 $D$ 是由曲线和直线 $y=x^2$、$y=0$、$x=2$ 所围成的区域。
把区域 $D$ 绕 $x$ 轴旋转所得到的旋转体的体积为
$\underline{\quad\quad\quad}$。

答案：$\dfrac{32\pi}{5}$。

计算：区域为 $0\le x\le2$、$0\le y\le x^2$。用圆盘法，垂直于 $x$ 轴的
截面是半径为 $y=x^2$ 的圆盘，故
$$V=\int_0^2\pi(x^2)^2\,dx
  =\pi\int_0^2x^4\,dx
  =\pi\left[\frac{x^5}{5}\right]_0^2
  =\frac{32\pi}{5}.$$

形式化约定：
- 上边界曲线定义在 `defs.lean` 的 `curve2_1` 中；
- 命题直接断言区间积分等式
  `∫ x in (0:ℝ)..2, Real.pi * (curve2_1 x)^2 = 32 * Real.pi / 5`。
-/

/-- 第 2-1 题：旋转体体积为
$\displaystyle\int_0^2\pi(x^2)^2\,dx=\frac{32\pi}{5}$。 -/
abbrev p2_1_stmt : Prop :=
  (∫ x in (0 : ℝ)..2, Real.pi * (curve2_1 x) ^ 2) =
    32 * Real.pi / 5

end

end awesome_exams.ma117.final.y2023_fall.p2_1
