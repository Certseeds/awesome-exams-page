module

public import awesome_exams.ma117.final.y2023_fall.p3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p3

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2023 秋 期末 第三题（面积计算）

原题面：求第一象限内由曲线 $y=\sqrt{x}$、$x$ 轴及直线 $y=x-2$
所围成的平面区域的面积。

计算：交点为 $(0,0)$、$(2,0)$（$y=x-2$ 与 $x$ 轴）、$(4,2)$
（$y=\sqrt{x}$ 与 $y=x-2$，由 $\sqrt x=x-2$ 平方解得 $x=4$，
另一根 $x=1$ 不满足原方程）。区域可看作
$$0\le x\le4,\qquad \max(0,x-2)\le y\le\sqrt{x},$$
或关于 $y$ 写为 $0\le y\le2$、$y^2\le x\le y+2$。因此面积为
$$\int_0^4\bigl(\sqrt{x}-\max(0,x-2)\bigr)\,dx
  =\int_0^4\sqrt{x}\,dx-\int_2^4(x-2)\,dx
  =\frac{16}{3}-2=\frac{10}{3}.$$
（按 $y$ 积分更直接：
$\int_0^2\bigl((y+2)-y^2\bigr)\,dy
 =\left[\frac{y^2}{2}+2y-\frac{y^3}{3}\right]_0^2
 =2+4-\frac83=\frac{10}{3}$。）

形式化约定：
- 上下边界定义在 `defs.lean` 的 `upper3`、`lower3` 中；
- 命题同时断言 $[0,4]$ 上下边界满足 `lower3 x ≤ upper3 x`、右侧交点关系
  `Real.sqrt 4 = 4 - 2`，以及区间积分等式
  `∫ x in (0:ℝ)..4, (upper3 x - lower3 x) = 10 / 3`。
-/

/-- 第 3 题：在 $[0,4]$ 上 $\max(0,x-2)\le\sqrt{x}$、右交点满足 $\sqrt{4}=4-2$，
且第一象限内由 $y=\sqrt{x}$、$x$ 轴与 $y=x-2$ 围成的区域面积为
$\displaystyle\int_0^4\bigl(\sqrt{x}-\max(0,x-2)\bigr)\,dx=\frac{10}{3}$。 -/
abbrev p3_stmt : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 4, lower3 x ≤ upper3 x) ∧
    Real.sqrt 4 = 4 - 2 ∧
    (∫ x in (0 : ℝ)..4, (upper3 x - lower3 x)) = 10 / 3

end

end awesome_exams.ma117.final.y2023_fall.p3
