module

public import awesome_exams.ma127.final.y2020_spring.p4.defs
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p4

@[expose] public section

/-!
# MA127 2020 春 期末 第 4 题

原题面：求位于圆 $r=3\sin\theta$ 内部、心形线 $r=1+\sin\theta$ 外部
的区域面积。

答案：$\pi$。

计算：交点 $\sin\theta=\frac12$，得 $\theta=\frac\pi6,\frac{5\pi}6$。
面积
$$A=\frac12\int_{\pi/6}^{5\pi/6}
\left(9\sin^2\theta-(1+\sin\theta)^2\right)d\theta
=\frac12\int_{\pi/6}^{5\pi/6}
\left(8\sin^2\theta-2\sin\theta-1\right)d\theta=\pi.$$
独立复核：被积函数的原函数为 $3\theta-2\sin2\theta+2\cos\theta$，
在 $\theta=\frac{5\pi}6$ 与 $\frac\pi6$ 处取值分别为 $\frac{5\pi}2$ 与
$\frac\pi2$，差为 $2\pi$，故面积恰为 $\frac12\cdot2\pi=\pi$
（不是 $\pi-\sqrt3$；$2\sqrt3$ 项在端点求值时相互抵消）。
-/

/-- 第 4 题：该区域面积为 $\pi$。 -/
abbrev p4_stmt : Prop :=
  polarArea4 = Real.pi

end

end awesome_exams.ma127.final.y2020_spring.p4
