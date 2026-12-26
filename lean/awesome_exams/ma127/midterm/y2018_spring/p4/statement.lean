module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p4

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2018 春 期中 第四题（曲线弧长）

原题面：求曲线
$$\mathbf r(t)=(\sqrt2\,t)\,\mathbf i+(\sqrt2\,t)\,\mathbf j+(1-t^2)\,\mathbf k$$
从 $(0,0,1)$ 到 $(\sqrt2,\sqrt2,0)$ 的长度。

答案：$\sqrt2+\ln(1+\sqrt2)$。

推导：起点对应 $t=0$，终点对应 $t=1$，故参数区间为 $[0,1]$；
$$\mathbf r'(t)=(\sqrt2,\sqrt2,-2t),\qquad
  |\mathbf r'(t)|=\sqrt{2+2+4t^2}=2\sqrt{1+t^2},$$
弧长为
$$\int_0^1 2\sqrt{1+t^2}\,dt
  =\Big[t\sqrt{1+t^2}+\ln\bigl(t+\sqrt{1+t^2}\bigr)\Big]_0^1
  =\sqrt2+\ln(1+\sqrt2).$$

形式化约定：命题直接断言定积分等于该弧长值。
-/

/-- 第 4 题：曲线 $\mathbf r(t)$ 从 $t=0$ 到 $t=1$ 的弧长为
$\sqrt2+\ln(1+\sqrt2)$。 -/
abbrev p4_stmt : Prop :=
  ∫ t in (0 : ℝ)..1, 2 * Real.sqrt (1 + t ^ 2) =
    Real.sqrt 2 + Real.log (1 + Real.sqrt 2)

end

end awesome_exams.ma127.midterm.y2018_spring.p4
