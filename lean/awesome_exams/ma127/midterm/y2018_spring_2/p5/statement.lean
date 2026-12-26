module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p5

@[expose] public section

open MeasureTheory
open scoped Interval

/-!
# MA127 2018 春 期中（第 2 套）第五题

原题面：求星形线
$$x=\cos^3 t,\qquad y=\sin^3 t,\qquad 0\le t\le 2\pi$$
的弧长。

答案：**$6$**。由参数曲线弧长公式
$$L=\int_0^{2\pi}\sqrt{(x'(t))^2+(y'(t))^2}\,dt,$$
其中
$$x'(t)=-3\cos^2 t\sin t,\qquad y'(t)=3\sin^2 t\cos t,$$
故
$$\sqrt{(x')^2+(y')^2}=3|\sin t\cos t|
 =\frac32|\sin 2t|,\qquad
 \int_0^{2\pi}\frac32|\sin 2t|\,dt=6.$$

形式化约定：命题直接断言弧长积分（用导数表达式）等于 $6$。
-/

/-- 第 5 题：星形线 $x=\cos^3 t,\ y=\sin^3 t$（$0\le t\le 2\pi$）
的弧长为 $6$。 -/
abbrev p5_stmt : Prop :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt ((-3 * Real.cos t ^ 2 * Real.sin t) ^ 2 +
        (3 * Real.sin t ^ 2 * Real.cos t) ^ 2) = 6

end

end awesome_exams.ma127.midterm.y2018_spring_2.p5
