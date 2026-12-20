module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2019_fall.p5

@[expose] public section

/-!
# MA117 2019 秋 期末 第 5 题

题面：求曲线 $y=|x^2-4|$ 与 $y=\frac{x^2}{2}+4$ 所围区域的面积。

计算：两曲线交点满足 $|x^2-4|=\frac{x^2}{2}+4$，解得 $x=-4,0,4$。
在 $[-4,4]$ 上恒有 $|x^2-4|\le \frac{x^2}{2}+4$，因此面积为
$$\int_{-4}^{4}\left(\frac{x^2}{2}+4-|x^2-4|\right)dx
=2\int_0^2\frac32x^2\,dx+2\int_2^4\left(8-\frac{x^2}{2}\right)dx
=\frac{64}{3}.$$

形式化约定：面积用区间积分表达，并写出精确值 $64/3$。
-/

/-- 上边界曲线 $y=\frac{x^2}{2}+4$。 -/
noncomputable def upperCurve (x : ℝ) : ℝ :=
  x ^ 2 / 2 + 4

/-- 下边界曲线 $y=|x^2-4|$。 -/
noncomputable def lowerCurve (x : ℝ) : ℝ :=
  |x ^ 2 - 4|

end

end awesome_exams.ma117.final.y2019_fall.p5
