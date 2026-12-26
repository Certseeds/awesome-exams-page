module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_3

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-3 题

原题面：计算曲线 $x=t^{2}, y=t^{3}, (0 \leq t \leq 1)$ 的弧长。

参考结果：
$S=\int_0^1 \sqrt{(2t)^2+(3t^2)^2}\,dt
=\int_0^1 t\sqrt{9t^2+4}\,dt=\frac{13\sqrt{13}-8}{27}$。
-/

/-- 第 1-3 题：参数曲线 $(t^2, t^3)$（$0 \le t \le 1$）的弧长积分
等于 $\frac{13\sqrt{13}-8}{27}$。 -/
abbrev p1_3_stmt : Prop :=
  ∫ t in (0 : ℝ)..1, Real.sqrt ((2 * t) ^ 2 + (3 * t ^ 2) ^ 2) =
    (13 * Real.sqrt 13 - 8) / 27

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_3
