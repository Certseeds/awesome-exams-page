module

public import awesome_exams.ma127.midterm.y2018_spring_2.p8.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p8

@[expose] public section

open Filter
open scoped Topology

/-!
# MA127 2018 春 期中（第 2 套）第八题

原题面：数列由 $x_1=1$，$x_{n+1}=\dfrac{x_n}{2}+\dfrac{1}{x_n}$ 给出。
它收敛吗？若收敛，极限为何？

答案：**收敛于 $\sqrt2$**。

证明要点：
- 由 $x_n>0$ 及均值不等式，
  $$x_{n+1}=\frac{x_n}{2}+\frac{1}{x_n}\ge\sqrt2,$$
  故 $n\ge2$ 时 $x_n\ge\sqrt2$；
- 对 $n\ge2$，$x_{n+1}-x_n=\dfrac{2-x_n^2}{2x_n}\le0$，
  故从 $x_2$ 起单调不增，且以 $\sqrt2$ 为下界，从而收敛；
- 设极限 $L>0$，则 $L=\dfrac L2+\dfrac1L$ 给出 $L^2=2$，
  结合 $L\ge\sqrt2>0$ 得 $L=\sqrt2$。

形式化约定：`seq8 0` 对应 $x_1$；命题 `Tendsto seq8 atTop (𝓝 (Real.sqrt 2))`
同时断言收敛性与极限值 $\sqrt2$。
-/

/-- 第 8 题：递推数列 $x_1=1$，$x_{n+1}=\frac{x_n}{2}+\frac{1}{x_n}$
收敛且极限为 $\sqrt2$。 -/
abbrev p8_stmt : Prop :=
  Tendsto seq8 atTop (𝓝 (Real.sqrt 2))

end

end awesome_exams.ma127.midterm.y2018_spring_2.p8
